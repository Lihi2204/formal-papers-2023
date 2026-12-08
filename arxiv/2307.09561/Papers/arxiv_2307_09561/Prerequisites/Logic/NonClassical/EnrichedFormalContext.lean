module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ineke van der Berg, Andrea De Domenico,
   Giuseppe Greco, Krishna B. Manoorkar, Alessandra Palmigiano, Mattia Panettiere,
   "Non-distributive description logic", arXiv:2307.09561 (v3), https://arxiv.org/abs/2307.09561v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Concept

/-!
# Enriched Formal Contexts and Basic Normal Non-Distributive Modal Logic

Formal concept analysis associates to any incidence relation $I \subseteq A \times X$ between a set
of objects $A$ and a set of features (attributes) $X$ a complete, generally non-distributive lattice
$\mathfrak{B}(A, X, I)$ of formal concepts (`Concept A X I`). Enriching $(A, X, I)$ with
$I$-compatible binary accessibility relations $R_\Box^g \subseteq A \times X$ ($g \in G$) and
$R_\Diamond^f \subseteq X \times A$ ($f \in F$) equips $\mathfrak{B}(A, X, I)$ with normal
necessity and possibility operators $\Box_g$ and $\Diamond_f$ admitting lower and upper Galois
adjoints $\blacklozenge_g$ and $\blacksquare_f$, yielding the algebraic and relational semantics of
basic normal non-distributive modal logic $\mathbf{LE}$.

## Main declarations

- `Order.mem_upperPolar_iff_forall`, `Order.mem_lowerPolar_iff_forall`,
  `Order.upperPolar_singleton_eq`, `Order.lowerPolar_singleton_eq`,
  `Order.upperPolar_eq_biInter_singleton`, `Order.lowerPolar_eq_biInter_singleton`:
  membership and singleton-intersection bridge lemmas for `upperPolar` and `lowerPolar`.
- `Concept.IsICompatibleBox`, `Concept.isICompatibleBox_def`, `Concept.isICompatibleBox_iff`,
  `Concept.IsICompatibleDia`, `Concept.isICompatibleDia_def`, `Concept.isICompatibleDia_iff`,
  `Concept.isExtent_lowerPolar_of_isICompatibleBox`,
  `Concept.isIntent_upperPolar_of_isICompatibleBox`,
  `Concept.isIntent_lowerPolar_of_isICompatibleDia`,
  `Concept.isExtent_upperPolar_of_isICompatibleDia`: $I$-compatibility and polar stability.
- `Concept.boxOp`, `Concept.diaOp`, `Concept.diaBlackOp`, `Concept.boxBlackOp`,
  `Concept.diaBlackOp_le_iff_le_boxOp`, `Concept.gc_diaBlackOp_boxOp`,
  `Concept.diaOp_le_iff_le_boxBlackOp`, `Concept.gc_diaOp_boxBlackOp`, `Concept.boxOp_top`,
  `Concept.boxOp_inf`, `Concept.boxOp_mono`, `Concept.diaOp_bot`, `Concept.diaOp_sup`,
  `Concept.diaOp_mono`, `Concept.diaBlackOp_bot`, `Concept.diaBlackOp_sup`,
  `Concept.diaBlackOp_mono`, `Concept.boxBlackOp_top`, `Concept.boxBlackOp_inf`,
  `Concept.boxBlackOp_mono`: normal modal operators on `Concept A X I` and their adjoints.
- `NonClassical.EnrichedConceptFrame`, `NonClassical.EnrichedConceptFrame.ComplexAlgebra`,
  `NonClassical.EnrichedConceptFrame.box`, `NonClassical.EnrichedConceptFrame.dia`,
  `NonClassical.EnrichedConceptFrame.diaBlack`, `NonClassical.EnrichedConceptFrame.boxBlack`:
  enriched formal concept frames and their complex concept algebras.
- `NonClassical.LEModalFormula`, `NonClassical.LEModalFormula.subst`,
  `NonClassical.LEModalFormula.subst_id`, `NonClassical.LEModalDerives`,
  `NonClassical.LEModalDerives.box_and_elim`, `NonClassical.LEModalDerives.dia_or_intro`,
  `NonClassical.LEModalDerives.box_top_elim`, `NonClassical.LEModalDerives.dia_bot_intro`: syntax,
  substitution, and sequent calculus for $\mathbf{LE}$.
- `NonClassical.LEModalInterpretation`, `NonClassical.LEModalFormula.eval`,
  `NonClassical.LEModalFormula.eval_subst`, `NonClassical.LEModalInterpretation.forcesPair`,
  `NonClassical.LEModalInterpretation.ForcesObj`, `NonClassical.LEModalInterpretation.ForcesFeat`,
  `NonClassical.LEModalInterpretation.forcesObj_and_forcesFeat_iff`,
  `NonClassical.LEModalInterpretation.forcesObj_iff_mem_extent`,
  `NonClassical.LEModalInterpretation.SatisfiesSequent`,
  `NonClassical.LEModalInterpretation.forcesFeat_iff_mem_intent`,
  `NonClassical.LEModalDerives.eval_le`,
  `NonClassical.LEModalInterpretation.satisfiesSequent_iff_eval_le`,
  `NonClassical.LEModalDerives.sound`,
  `NonClassical.LEModalInterpretation.satisfiesSequent_iff_forcesFeat`: relational forcing and
  soundness.
- `NonClassical.EnrichedConceptFrame.diamondContext`,
  `NonClassical.EnrichedConceptFrame.diamondContext_not_distrib`,
  `NonClassical.EnrichedConceptFrame.diamondContext_modal_nontrivial`,
  `NonClassical.EnrichedConceptFrame.diamondContext_not_derivable_distrib`: non-distributive $M_3$
  witness.
-/

@[expose] public section

/-! ### Polar bridge lemmas -/

namespace Order

section PolarBridge

variable {α β : Type*}

/-- Membership in `upperPolar r s` expressed with an explicit universal quantifier over `s`. -/
theorem mem_upperPolar_iff_forall {r : α → β → Prop} {s : Set α} {b : β} :
    b ∈ upperPolar r s ↔ ∀ a ∈ s, r a b := Iff.rfl

/-- Membership in `lowerPolar r t` expressed with an explicit universal quantifier over `t`. -/
theorem mem_lowerPolar_iff_forall {r : α → β → Prop} {t : Set β} {a : α} :
    a ∈ lowerPolar r t ↔ ∀ b ∈ t, r a b := Iff.rfl

/-- The upper polar of a singleton `{a}` is the fiber `{b | r a b}`. -/
@[scoped simp] theorem upperPolar_singleton_eq (r : α → β → Prop) (a : α) :
    upperPolar r {a} = {b | r a b} := by ext b; simp

/-- The lower polar of a singleton `{b}` is the fiber `{a | r a b}`. -/
@[scoped simp] theorem lowerPolar_singleton_eq (r : α → β → Prop) (b : β) :
    lowerPolar r {b} = {a | r a b} := by ext a; simp

/-- The upper polar of `s` is the intersection of the upper polars of its singletons. -/
theorem upperPolar_eq_biInter_singleton (r : α → β → Prop) (s : Set α) :
    upperPolar r s = ⋂ a ∈ s, upperPolar r {a} := by ext b; simp [mem_upperPolar_iff]

/-- The lower polar of `t` is the intersection of the lower polars of its singletons. -/
theorem lowerPolar_eq_biInter_singleton (r : α → β → Prop) (t : Set β) :
    lowerPolar r t = ⋂ b ∈ t, lowerPolar r {b} := by ext a; simp [mem_lowerPolar_iff]

end PolarBridge

end Order

/-! ### I-compatibility and modal operators on concept lattices -/

namespace Concept

open Order

section Compatibility

variable {A X : Type*}

/-- A box accessibility relation `rBox : A → X → Prop` is `I`-compatible if every singleton
lower polar `lowerPolar rBox {x}` is an `I`-extent and every singleton upper polar
`upperPolar rBox {a}` is an `I`-intent. -/
def IsICompatibleBox (I : A → X → Prop) (rBox : A → X → Prop) : Prop :=
  (∀ x : X, Order.IsExtent I (lowerPolar rBox {x})) ∧
    (∀ a : A, Order.IsIntent I (upperPolar rBox {a}))

/-- Definitional unfolding of `Concept.IsICompatibleBox`. -/
theorem isICompatibleBox_def (I : A → X → Prop) (rBox : A → X → Prop) :
    IsICompatibleBox I rBox =
      ((∀ x : X, Order.IsExtent I (lowerPolar rBox {x})) ∧
        (∀ a : A, Order.IsIntent I (upperPolar rBox {a}))) := rfl

/-- Characterization of `Concept.IsICompatibleBox`. -/
@[simp, grind =]
theorem isICompatibleBox_iff {I : A → X → Prop} {rBox : A → X → Prop} :
    IsICompatibleBox I rBox ↔
      (∀ x : X, Order.IsExtent I (lowerPolar rBox {x})) ∧
        (∀ a : A, Order.IsIntent I (upperPolar rBox {a})) := Iff.rfl

/-- Each singleton lower polar of an `I`-compatible box relation is an `I`-extent. -/
theorem IsICompatibleBox.isExtent_lowerPolar_singleton {I : A → X → Prop} {rBox : A → X → Prop}
    (hBox : IsICompatibleBox I rBox) (x : X) : Order.IsExtent I (lowerPolar rBox {x}) := hBox.1 x

/-- Each singleton upper polar of an `I`-compatible box relation is an `I`-intent. -/
theorem IsICompatibleBox.isIntent_upperPolar_singleton {I : A → X → Prop} {rBox : A → X → Prop}
    (hBox : IsICompatibleBox I rBox) (a : A) : Order.IsIntent I (upperPolar rBox {a}) := hBox.2 a

/-- A diamond accessibility relation `rDia : X → A → Prop` is `I`-compatible if every singleton
lower polar `lowerPolar rDia {a}` is an `I`-intent (subset of `X`) and every singleton upper polar
`upperPolar rDia {x}` is an `I`-extent (subset of `A`). -/
def IsICompatibleDia (I : A → X → Prop) (rDia : X → A → Prop) : Prop :=
  (∀ a : A, Order.IsIntent I (lowerPolar rDia {a})) ∧
    (∀ x : X, Order.IsExtent I (upperPolar rDia {x}))

/-- Definitional unfolding of `Concept.IsICompatibleDia`. -/
theorem isICompatibleDia_def (I : A → X → Prop) (rDia : X → A → Prop) :
    IsICompatibleDia I rDia =
      ((∀ a : A, Order.IsIntent I (lowerPolar rDia {a})) ∧
        (∀ x : X, Order.IsExtent I (upperPolar rDia {x}))) := rfl

/-- Characterization of `Concept.IsICompatibleDia`. -/
@[simp, grind =]
theorem isICompatibleDia_iff {I : A → X → Prop} {rDia : X → A → Prop} :
    IsICompatibleDia I rDia ↔
      (∀ a : A, Order.IsIntent I (lowerPolar rDia {a})) ∧
        (∀ x : X, Order.IsExtent I (upperPolar rDia {x})) := Iff.rfl

/-- Each singleton lower polar of an `I`-compatible diamond relation is an `I`-intent. -/
theorem IsICompatibleDia.isIntent_lowerPolar_singleton {I : A → X → Prop} {rDia : X → A → Prop}
    (hDia : IsICompatibleDia I rDia) (a : A) : Order.IsIntent I (lowerPolar rDia {a}) := hDia.1 a

/-- Each singleton upper polar of an `I`-compatible diamond relation is an `I`-extent. -/
theorem IsICompatibleDia.isExtent_upperPolar_singleton {I : A → X → Prop} {rDia : X → A → Prop}
    (hDia : IsICompatibleDia I rDia) (x : X) : Order.IsExtent I (upperPolar rDia {x}) := hDia.2 x

/-- For any `I`-compatible box relation `rBox` and subset `Y ⊆ X`, `lowerPolar rBox Y` is an
`I`-extent, as an intersection of singleton `I`-extents. -/
theorem isExtent_lowerPolar_of_isICompatibleBox {I : A → X → Prop} {rBox : A → X → Prop}
    (hBox : IsICompatibleBox I rBox) (Y : Set X) : Order.IsExtent I (lowerPolar rBox Y) := by
  rw [lowerPolar_eq_biInter_singleton]
  exact Order.IsExtent.iInter₂ _ fun y _ ↦ hBox.1 y

/-- For any `I`-compatible box relation `rBox` and subset `B ⊆ A`, `upperPolar rBox B` is an
`I`-intent, as an intersection of singleton `I`-intents. -/
theorem isIntent_upperPolar_of_isICompatibleBox {I : A → X → Prop} {rBox : A → X → Prop}
    (hBox : IsICompatibleBox I rBox) (B : Set A) : Order.IsIntent I (upperPolar rBox B) := by
  rw [upperPolar_eq_biInter_singleton]
  exact Order.IsIntent.iInter₂ _ fun b _ ↦ hBox.2 b

/-- For any `I`-compatible diamond relation `rDia` and subset `B ⊆ A`, `lowerPolar rDia B` is an
`I`-intent, as an intersection of singleton `I`-intents. -/
theorem isIntent_lowerPolar_of_isICompatibleDia {I : A → X → Prop} {rDia : X → A → Prop}
    (hDia : IsICompatibleDia I rDia) (B : Set A) : Order.IsIntent I (lowerPolar rDia B) := by
  rw [lowerPolar_eq_biInter_singleton]
  exact Order.IsIntent.iInter₂ _ fun b _ ↦ hDia.1 b

/-- For any `I`-compatible diamond relation `rDia` and subset `Y ⊆ X`, `upperPolar rDia Y` is an
`I`-extent, as an intersection of singleton `I`-extents. -/
theorem isExtent_upperPolar_of_isICompatibleDia {I : A → X → Prop} {rDia : X → A → Prop}
    (hDia : IsICompatibleDia I rDia) (Y : Set X) : Order.IsExtent I (upperPolar rDia Y) := by
  rw [upperPolar_eq_biInter_singleton]
  exact Order.IsExtent.iInter₂ _ fun y _ ↦ hDia.2 y

end Compatibility

section ModalOperators

variable {A X : Type*} (I : A → X → Prop)

/-- Necessity operator `□` on `Concept A X I` induced by an `I`-compatible relation
`rBox : A → X → Prop`, sending `c` to the concept with extent `lowerPolar rBox c.intent`. -/
def boxOp (rBox : A → X → Prop) (hBox : IsICompatibleBox I rBox)
    (c : Concept A X I) : Concept A X I :=
  ofIsExtent I (lowerPolar rBox c.intent) (isExtent_lowerPolar_of_isICompatibleBox hBox c.intent)

/-- Possibility operator `◇` on `Concept A X I` induced by an `I`-compatible relation
`rDia : X → A → Prop`, sending `c` to the concept with intent `lowerPolar rDia c.extent`. -/
def diaOp (rDia : X → A → Prop) (hDia : IsICompatibleDia I rDia)
    (c : Concept A X I) : Concept A X I :=
  ofIsIntent I (lowerPolar rDia c.extent) (isIntent_lowerPolar_of_isICompatibleDia hDia c.extent)

/-- Left Galois adjoint `♦` to `boxOp` on `Concept A X I`, sending `c` to the concept with
intent `upperPolar rBox c.extent`. -/
def diaBlackOp (rBox : A → X → Prop) (hBox : IsICompatibleBox I rBox)
    (c : Concept A X I) : Concept A X I :=
  ofIsIntent I (upperPolar rBox c.extent) (isIntent_upperPolar_of_isICompatibleBox hBox c.extent)

/-- Right Galois adjoint `■` to `diaOp` on `Concept A X I`, sending `c` to the concept with
extent `upperPolar rDia c.intent`. -/
def boxBlackOp (rDia : X → A → Prop) (hDia : IsICompatibleDia I rDia)
    (c : Concept A X I) : Concept A X I :=
  ofIsExtent I (upperPolar rDia c.intent) (isExtent_upperPolar_of_isICompatibleDia hDia c.intent)

section BoxAdjoint

variable (rBox : A → X → Prop) (hBox : IsICompatibleBox I rBox) (c c₁ c₂ : Concept A X I)

@[simp] theorem boxOp_extent : (boxOp I rBox hBox c).extent = lowerPolar rBox c.intent := rfl

@[simp] theorem boxOp_intent :
    (boxOp I rBox hBox c).intent = upperPolar I (lowerPolar rBox c.intent) := rfl

@[simp] theorem diaBlackOp_extent :
    (diaBlackOp I rBox hBox c).extent = lowerPolar I (upperPolar rBox c.extent) := rfl

@[simp] theorem diaBlackOp_intent :
    (diaBlackOp I rBox hBox c).intent = upperPolar rBox c.extent := rfl

/-- Residuation equivalence between `diaBlackOp` and `boxOp` on `Concept A X I`. -/
theorem diaBlackOp_le_iff_le_boxOp :
    diaBlackOp I rBox hBox c₁ ≤ c₂ ↔ c₁ ≤ boxOp I rBox hBox c₂ := by
  rw [← intent_subset_intent_iff, diaBlackOp_intent,
    subset_upperPolar_iff_subset_lowerPolar, ← boxOp_extent, extent_subset_extent_iff]

/-- Galois connection `(diaBlackOp, boxOp)` on `Concept A X I`. -/
theorem gc_diaBlackOp_boxOp : GaloisConnection (diaBlackOp I rBox hBox) (boxOp I rBox hBox) :=
  diaBlackOp_le_iff_le_boxOp I rBox hBox

/-- `boxOp` preserves the top concept `⊤`. -/
@[simp] theorem boxOp_top : boxOp I rBox hBox ⊤ = ⊤ := (gc_diaBlackOp_boxOp I rBox hBox).u_top

/-- `boxOp` distributes over binary meets `⊓`. -/
@[simp] theorem boxOp_inf : boxOp I rBox hBox (c₁ ⊓ c₂) =
    boxOp I rBox hBox c₁ ⊓ boxOp I rBox hBox c₂ := (gc_diaBlackOp_boxOp I rBox hBox).u_inf

/-- `boxOp` is monotone with respect to the concept order. -/
theorem boxOp_mono : Monotone (boxOp I rBox hBox) := (gc_diaBlackOp_boxOp I rBox hBox).monotone_u

/-- `diaBlackOp` preserves the bottom concept `⊥`. -/
@[simp] theorem diaBlackOp_bot :
    diaBlackOp I rBox hBox ⊥ = ⊥ := (gc_diaBlackOp_boxOp I rBox hBox).l_bot

/-- `diaBlackOp` distributes over binary joins `⊔`. -/
@[simp] theorem diaBlackOp_sup : diaBlackOp I rBox hBox (c₁ ⊔ c₂) =
    diaBlackOp I rBox hBox c₁ ⊔ diaBlackOp I rBox hBox c₂ := (gc_diaBlackOp_boxOp I rBox hBox).l_sup

/-- `diaBlackOp` is monotone with respect to the concept order. -/
theorem diaBlackOp_mono :
    Monotone (diaBlackOp I rBox hBox) := (gc_diaBlackOp_boxOp I rBox hBox).monotone_l

end BoxAdjoint

section DiaAdjoint

variable (rDia : X → A → Prop) (hDia : IsICompatibleDia I rDia) (c c₁ c₂ : Concept A X I)

@[simp] theorem diaOp_extent :
    (diaOp I rDia hDia c).extent = lowerPolar I (lowerPolar rDia c.extent) := rfl

@[simp] theorem diaOp_intent : (diaOp I rDia hDia c).intent = lowerPolar rDia c.extent := rfl

@[simp] theorem boxBlackOp_extent :
    (boxBlackOp I rDia hDia c).extent = upperPolar rDia c.intent := rfl

@[simp] theorem boxBlackOp_intent :
    (boxBlackOp I rDia hDia c).intent = upperPolar I (upperPolar rDia c.intent) := rfl

/-- Residuation equivalence between `diaOp` and `boxBlackOp` on `Concept A X I`. -/
theorem diaOp_le_iff_le_boxBlackOp :
    diaOp I rDia hDia c₁ ≤ c₂ ↔ c₁ ≤ boxBlackOp I rDia hDia c₂ := by
  rw [← intent_subset_intent_iff, diaOp_intent, ← extent_subset_extent_iff, boxBlackOp_extent,
    subset_upperPolar_iff_subset_lowerPolar]

/-- Galois connection `(diaOp, boxBlackOp)` on `Concept A X I`. -/
theorem gc_diaOp_boxBlackOp : GaloisConnection (diaOp I rDia hDia) (boxBlackOp I rDia hDia) :=
  diaOp_le_iff_le_boxBlackOp I rDia hDia

/-- `diaOp` preserves the bottom concept `⊥`. -/
@[simp] theorem diaOp_bot : diaOp I rDia hDia ⊥ = ⊥ := (gc_diaOp_boxBlackOp I rDia hDia).l_bot

/-- `diaOp` distributes over binary joins `⊔`. -/
@[simp] theorem diaOp_sup : diaOp I rDia hDia (c₁ ⊔ c₂) =
    diaOp I rDia hDia c₁ ⊔ diaOp I rDia hDia c₂ := (gc_diaOp_boxBlackOp I rDia hDia).l_sup

/-- `diaOp` is monotone with respect to the concept order. -/
theorem diaOp_mono : Monotone (diaOp I rDia hDia) := (gc_diaOp_boxBlackOp I rDia hDia).monotone_l

/-- `boxBlackOp` preserves the top concept `⊤`. -/
@[simp] theorem boxBlackOp_top :
    boxBlackOp I rDia hDia ⊤ = ⊤ := (gc_diaOp_boxBlackOp I rDia hDia).u_top

/-- `boxBlackOp` distributes over binary meets `⊓`. -/
@[simp] theorem boxBlackOp_inf : boxBlackOp I rDia hDia (c₁ ⊓ c₂) =
    boxBlackOp I rDia hDia c₁ ⊓ boxBlackOp I rDia hDia c₂ := (gc_diaOp_boxBlackOp I rDia hDia).u_inf

/-- `boxBlackOp` is monotone with respect to the concept order. -/
theorem boxBlackOp_mono :
    Monotone (boxBlackOp I rDia hDia) := (gc_diaOp_boxBlackOp I rDia hDia).monotone_u

end DiaAdjoint

end ModalOperators

end Concept

/-! ### Enriched concept frames and complex algebras -/

namespace NonClassical

open Order

/-- An enriched concept frame `(A, X, I, (R_□^g)_{g ∈ G}, (R_◇^f)_{f ∈ F})` consists of a formal
context `(A, X, I)` equipped with families of `I`-compatible box relations `rBox g : A → X → Prop`
and `I`-compatible diamond relations `rDia f : X → A → Prop`. -/
@[ext]
structure EnrichedConceptFrame (A X G F : Type*) where
  /-- The incidence relation between objects `A` and features `X`. -/
  I : A → X → Prop
  /-- The family of `G`-indexed box accessibility relations `R_□^g ⊆ A × X`. -/
  rBox : G → A → X → Prop
  /-- The family of `F`-indexed diamond accessibility relations `R_◇^f ⊆ X × A`. -/
  rDia : F → X → A → Prop
  /-- Every box accessibility relation is `I`-compatible. -/
  compatBox : ∀ g, Concept.IsICompatibleBox I (rBox g)
  /-- Every diamond accessibility relation is `I`-compatible. -/
  compatDia : ∀ f, Concept.IsICompatibleDia I (rDia f)

namespace EnrichedConceptFrame

variable {A X G F : Type*} (frame : EnrichedConceptFrame A X G F)

/-- The complex concept algebra of an enriched concept frame `frame`, given by the complete
lattice `Concept A X frame.I`. -/
abbrev ComplexAlgebra := Concept A X frame.I

/-- The `g`-indexed necessity operator `□_g` on `frame.ComplexAlgebra`. -/
def box (g : G) (c : frame.ComplexAlgebra) : frame.ComplexAlgebra :=
  Concept.boxOp frame.I (frame.rBox g) (frame.compatBox g) c

/-- The `f`-indexed possibility operator `◇_f` on `frame.ComplexAlgebra`. -/
def dia (f : F) (c : frame.ComplexAlgebra) : frame.ComplexAlgebra :=
  Concept.diaOp frame.I (frame.rDia f) (frame.compatDia f) c

/-- The `g`-indexed left adjoint `♦_g` to `frame.box g` on `frame.ComplexAlgebra`. -/
def diaBlack (g : G) (c : frame.ComplexAlgebra) : frame.ComplexAlgebra :=
  Concept.diaBlackOp frame.I (frame.rBox g) (frame.compatBox g) c

/-- The `f`-indexed right adjoint `■_f` to `frame.dia f` on `frame.ComplexAlgebra`. -/
def boxBlack (f : F) (c : frame.ComplexAlgebra) : frame.ComplexAlgebra :=
  Concept.boxBlackOp frame.I (frame.rDia f) (frame.compatDia f) c

section Ops

variable (g : G) (f : F) (c c₁ c₂ : frame.ComplexAlgebra)

/-- Definitional unfolding of `EnrichedConceptFrame.box`. -/
theorem box_def :
    frame.box g c = Concept.boxOp frame.I (frame.rBox g) (frame.compatBox g) c := rfl

/-- Definitional unfolding of `EnrichedConceptFrame.dia`. -/
theorem dia_def :
    frame.dia f c = Concept.diaOp frame.I (frame.rDia f) (frame.compatDia f) c := rfl

/-- The extent of `frame.box g c` is `lowerPolar (frame.rBox g) c.intent`. -/
@[simp] theorem box_extent : (frame.box g c).extent = lowerPolar (frame.rBox g) c.intent := rfl

/-- The intent of `frame.dia f c` is `lowerPolar (frame.rDia f) c.extent`. -/
@[simp] theorem dia_intent : (frame.dia f c).intent = lowerPolar (frame.rDia f) c.extent := rfl

/-- `frame.box g` preserves `⊤`. -/
@[simp] theorem box_top :
    frame.box g ⊤ = ⊤ := Concept.boxOp_top frame.I (frame.rBox g) (frame.compatBox g)

/-- `frame.box g` distributes over binary meets `⊓`. -/
@[simp] theorem box_inf : frame.box g (c₁ ⊓ c₂) = frame.box g c₁ ⊓ frame.box g c₂ :=
  Concept.boxOp_inf frame.I (frame.rBox g) (frame.compatBox g) c₁ c₂

/-- `frame.box g` is monotone. -/
theorem box_mono :
    Monotone (frame.box g) := Concept.boxOp_mono frame.I (frame.rBox g) (frame.compatBox g)

/-- `frame.dia f` preserves `⊥`. -/
@[simp] theorem dia_bot :
    frame.dia f ⊥ = ⊥ := Concept.diaOp_bot frame.I (frame.rDia f) (frame.compatDia f)

/-- `frame.dia f` distributes over binary joins `⊔`. -/
@[simp] theorem dia_sup : frame.dia f (c₁ ⊔ c₂) = frame.dia f c₁ ⊔ frame.dia f c₂ :=
  Concept.diaOp_sup frame.I (frame.rDia f) (frame.compatDia f) c₁ c₂

/-- `frame.dia f` is monotone. -/
theorem dia_mono :
    Monotone (frame.dia f) := Concept.diaOp_mono frame.I (frame.rDia f) (frame.compatDia f)

end Ops

end EnrichedConceptFrame

/-! ### Basic normal non-distributive modal logic LE -/

/-- Formulas of basic normal non-distributive modal logic `LE` over propositional variables
`PropVar`, necessity indices `G`, and possibility indices `F`. -/
inductive LEModalFormula (PropVar G F : Type*) : Type _
  | bot : LEModalFormula PropVar G F
  | top : LEModalFormula PropVar G F
  | var (p : PropVar) : LEModalFormula PropVar G F
  | and (φ ψ : LEModalFormula PropVar G F) : LEModalFormula PropVar G F
  | or (φ ψ : LEModalFormula PropVar G F) : LEModalFormula PropVar G F
  | box (g : G) (φ : LEModalFormula PropVar G F) : LEModalFormula PropVar G F
  | dia (f : F) (φ : LEModalFormula PropVar G F) : LEModalFormula PropVar G F
  deriving DecidableEq

namespace LEModalFormula

section Syntax

variable {PropVar G F : Type*}

/-- `LEModalFormula PropVar G F` is inhabited by `bot`. -/
instance instInhabited : Inhabited (LEModalFormula PropVar G F) := ⟨.bot⟩

/-- Uniform substitution of formulas for propositional variables in `LEModalFormula`. -/
def subst (σ : PropVar → LEModalFormula PropVar G F) :
    LEModalFormula PropVar G F → LEModalFormula PropVar G F
  | .bot => .bot
  | .top => .top
  | .var p => σ p
  | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
  | .or φ ψ => .or (φ.subst σ) (ψ.subst σ)
  | .box g φ => .box g (φ.subst σ)
  | .dia f φ => .dia f (φ.subst σ)

section SubstSimp

variable (σ : PropVar → LEModalFormula PropVar G F) (φ ψ : LEModalFormula PropVar G F)

@[simp] theorem subst_bot : (.bot : LEModalFormula PropVar G F).subst σ = .bot := rfl

@[simp] theorem subst_top : (.top : LEModalFormula PropVar G F).subst σ = .top := rfl

@[simp] theorem subst_var (p : PropVar) : (LEModalFormula.var p).subst σ = σ p := rfl

@[simp] theorem subst_and : (φ.and ψ).subst σ = (φ.subst σ).and (ψ.subst σ) := rfl

@[simp] theorem subst_or : (φ.or ψ).subst σ = (φ.subst σ).or (ψ.subst σ) := rfl

@[simp] theorem subst_box (g : G) : (φ.box g).subst σ = (φ.subst σ).box g := rfl

@[simp] theorem subst_dia (f : F) : (φ.dia f).subst σ = (φ.subst σ).dia f := rfl

end SubstSimp

/-- Uniform substitution along the variable inclusion `.var` is the identity. -/
@[simp]
theorem subst_id (φ : LEModalFormula PropVar G F) : φ.subst .var = φ := by
  induction φ with
  | bot | top | var _ => rfl
  | and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | box g φ ih => simp [ih]
  | dia f φ ih => simp [ih]

end Syntax

end LEModalFormula

/-- Hilbert-style sequent derivability `LEModalDerives φ ψ` (`φ ⊢ ψ`) for basic normal
non-distributive modal logic `LE`. -/
inductive LEModalDerives {PropVar G F : Type*} :
    LEModalFormula PropVar G F → LEModalFormula PropVar G F → Prop
  | refl (φ : LEModalFormula PropVar G F) : LEModalDerives φ φ
  | bot_left (φ : LEModalFormula PropVar G F) : LEModalDerives .bot φ
  | top_right (φ : LEModalFormula PropVar G F) : LEModalDerives φ .top
  | or_intro_left (φ ψ : LEModalFormula PropVar G F) : LEModalDerives φ (φ.or ψ)
  | or_intro_right (φ ψ : LEModalFormula PropVar G F) : LEModalDerives ψ (φ.or ψ)
  | and_elim_left (φ ψ : LEModalFormula PropVar G F) : LEModalDerives (φ.and ψ) φ
  | and_elim_right (φ ψ : LEModalFormula PropVar G F) : LEModalDerives (φ.and ψ) ψ
  | box_top (g : G) : LEModalDerives .top (LEModalFormula.box g .top)
  | box_and (g : G) (φ ψ : LEModalFormula PropVar G F) : LEModalDerives
      ((LEModalFormula.box g φ).and (LEModalFormula.box g ψ)) (LEModalFormula.box g (φ.and ψ))
  | dia_bot (f : F) : LEModalDerives (LEModalFormula.dia f .bot) .bot
  | dia_or (f : F) (φ ψ : LEModalFormula PropVar G F) : LEModalDerives
      (LEModalFormula.dia f (φ.or ψ)) ((LEModalFormula.dia f φ).or (LEModalFormula.dia f ψ))
  | trans {φ ψ χ : LEModalFormula PropVar G F} :
      LEModalDerives φ ψ → LEModalDerives ψ χ → LEModalDerives φ χ
  | subst {φ ψ : LEModalFormula PropVar G F} (σ : PropVar → LEModalFormula PropVar G F) :
      LEModalDerives φ ψ → LEModalDerives (φ.subst σ) (ψ.subst σ)
  | and_intro {φ ψ χ : LEModalFormula PropVar G F} :
      LEModalDerives φ ψ → LEModalDerives φ χ → LEModalDerives φ (ψ.and χ)
  | or_elim {φ ψ χ : LEModalFormula PropVar G F} :
      LEModalDerives φ χ → LEModalDerives ψ χ → LEModalDerives (φ.or ψ) χ
  | box_mono (g : G) {φ ψ : LEModalFormula PropVar G F} :
      LEModalDerives φ ψ → LEModalDerives (LEModalFormula.box g φ) (LEModalFormula.box g ψ)
  | dia_mono (f : F) {φ ψ : LEModalFormula PropVar G F} :
      LEModalDerives φ ψ → LEModalDerives (LEModalFormula.dia f φ) (LEModalFormula.dia f ψ)

namespace LEModalDerives

/-- Derived distribution of `□_g` over binary conjunctions: `□_g (φ ∧ ψ) ⊢ □_g φ ∧ □_g ψ`. -/
theorem box_and_elim {PropVar G F : Type*} (g : G) (φ ψ : LEModalFormula PropVar G F) :
    LEModalDerives (LEModalFormula.box g (φ.and ψ))
      ((LEModalFormula.box g φ).and (LEModalFormula.box g ψ)) :=
  and_intro (box_mono g (and_elim_left φ ψ)) (box_mono g (and_elim_right φ ψ))

/-- Derived distribution of `◇_f` over binary disjunctions: `◇_f φ ∨ ◇_f ψ ⊢ ◇_f (φ ∨ ψ)`. -/
theorem dia_or_intro {PropVar G F : Type*} (f : F) (φ ψ : LEModalFormula PropVar G F) :
    LEModalDerives ((LEModalFormula.dia f φ).or (LEModalFormula.dia f ψ))
      (LEModalFormula.dia f (φ.or ψ)) :=
  or_elim (dia_mono f (or_intro_left φ ψ)) (dia_mono f (or_intro_right φ ψ))

/-- Derived top elimination under necessity: `□_g ⊤ ⊢ ⊤`. -/
theorem box_top_elim {PropVar G F : Type*} (g : G) :
    LEModalDerives (LEModalFormula.box g (.top : LEModalFormula PropVar G F)) .top := top_right _

/-- Derived bottom introduction under possibility: `⊥ ⊢ ◇_f ⊥`. -/
theorem dia_bot_intro {PropVar G F : Type*} (f : F) :
    LEModalDerives (.bot : LEModalFormula PropVar G F) (LEModalFormula.dia f .bot) := bot_left _

end LEModalDerives

/-! ### Relational interpretations, forcing, adequacy, and soundness -/

/-- An interpretation `LEModalInterpretation PropVar A X G F` pairs an enriched concept frame
`frame` with a concept-valued propositional valuation `val : PropVar → Concept A X frame.I`. -/
@[ext]
structure LEModalInterpretation (PropVar A X G F : Type*) where
  /-- The underlying enriched concept frame. -/
  frame : EnrichedConceptFrame A X G F
  /-- Valuation assigning a formal concept in `frame.I` to each propositional variable. -/
  val : PropVar → Concept A X frame.I

namespace LEModalFormula

section Semantics

variable {PropVar A X G F : Type*} (M : LEModalInterpretation PropVar A X G F)

/-- Algebraic evaluation of an `LEModalFormula` in the complex concept algebra of `M`. -/
def eval : LEModalFormula PropVar G F → Concept A X M.frame.I
  | .bot => ⊥
  | .top => ⊤
  | .var p => M.val p
  | .and φ ψ => φ.eval ⊓ ψ.eval
  | .or φ ψ => φ.eval ⊔ ψ.eval
  | .box g φ => M.frame.box g φ.eval
  | .dia f φ => M.frame.dia f φ.eval

section EvalSimp

variable (φ ψ : LEModalFormula PropVar G F)

@[simp] theorem eval_bot : (.bot : LEModalFormula PropVar G F).eval M = ⊥ := rfl

@[simp] theorem eval_top : (.top : LEModalFormula PropVar G F).eval M = ⊤ := rfl

@[simp] theorem eval_var (p : PropVar) : (LEModalFormula.var p).eval M = M.val p := rfl

@[simp] theorem eval_and : (φ.and ψ).eval M = φ.eval M ⊓ ψ.eval M := rfl

@[simp] theorem eval_or : (φ.or ψ).eval M = φ.eval M ⊔ ψ.eval M := rfl

@[simp] theorem eval_box (g : G) : (φ.box g).eval M = M.frame.box g (φ.eval M) := rfl

@[simp] theorem eval_dia (f : F) : (φ.dia f).eval M = M.frame.dia f (φ.eval M) := rfl

end EvalSimp

/-- Algebraic substitution lemma: evaluating `φ.subst σ` in `M` agrees with evaluating `φ` under
the pulled-back valuation `p ↦ (σ p).eval M`. -/
theorem eval_subst (σ : PropVar → LEModalFormula PropVar G F)
    (φ : LEModalFormula PropVar G F) :
    (φ.subst σ).eval M = φ.eval ⟨M.frame, fun p ↦ (σ p).eval M⟩ := by
  induction φ with
  | bot | top | var _ => rfl
  | and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | box g φ ih => simp [ih]
  | dia f φ ih => simp [ih]

end Semantics

end LEModalFormula

namespace LEModalInterpretation

section Forcing

variable {PropVar A X G F : Type*} (M : LEModalInterpretation PropVar A X G F)

/-- Simultaneous recursive definition of object forcing and feature refutation predicates for
`LEModalFormula`. -/
def forcesPair : LEModalFormula PropVar G F → (A → Prop) × (X → Prop)
  | .bot => (fun a ↦ ∀ x, M.frame.I a x, fun _ ↦ True)
  | .top => (fun _ ↦ True, fun x ↦ ∀ a, M.frame.I a x)
  | .var p => (fun a ↦ a ∈ (M.val p).extent, fun x ↦ x ∈ (M.val p).intent)
  | .and φ ψ =>
      let pφ := forcesPair φ
      let pψ := forcesPair ψ
      (fun a ↦ pφ.1 a ∧ pψ.1 a, fun x ↦ ∀ a, pφ.1 a → pψ.1 a → M.frame.I a x)
  | .or φ ψ =>
      let pφ := forcesPair φ
      let pψ := forcesPair ψ
      (fun a ↦ ∀ x, pφ.2 x → pψ.2 x → M.frame.I a x, fun x ↦ pφ.2 x ∧ pψ.2 x)
  | .box g φ =>
      let pφ := forcesPair φ
      let fObj : A → Prop := fun a ↦ ∀ x, pφ.2 x → M.frame.rBox g a x
      (fObj, fun x ↦ ∀ a, fObj a → M.frame.I a x)
  | .dia f φ =>
      let pφ := forcesPair φ
      let fFeat : X → Prop := fun x ↦ ∀ a, pφ.1 a → M.frame.rDia f x a
      (fun a ↦ ∀ x, fFeat x → M.frame.I a x, fFeat)

/-- Object satisfaction (forcing) relation `M, a ⊩ φ` on objects `a : A`. -/
def ForcesObj (a : A) (φ : LEModalFormula PropVar G F) : Prop := (M.forcesPair φ).1 a

/-- Feature refutation (co-forcing) relation `M, x ≻ φ` on features `x : X`. -/
def ForcesFeat (x : X) (φ : LEModalFormula PropVar G F) : Prop := (M.forcesPair φ).2 x

section ForcingSimp

variable (a : A) (x : X) (p : PropVar) (g : G) (f : F) (φ ψ : LEModalFormula PropVar G F)

@[simp] theorem forcesObj_bot : M.ForcesObj a .bot ↔ ∀ x : X, M.frame.I a x := Iff.rfl

@[simp] theorem forcesFeat_bot : M.ForcesFeat x .bot ↔ True := Iff.rfl

@[simp] theorem forcesObj_top : M.ForcesObj a .top ↔ True := Iff.rfl

@[simp] theorem forcesFeat_top : M.ForcesFeat x .top ↔ ∀ a : A, M.frame.I a x := Iff.rfl

@[simp] theorem forcesObj_var : M.ForcesObj a (.var p) ↔ a ∈ (M.val p).extent := Iff.rfl

@[simp] theorem forcesFeat_var : M.ForcesFeat x (.var p) ↔ x ∈ (M.val p).intent := Iff.rfl

@[simp] theorem forcesObj_and :
    M.ForcesObj a (φ.and ψ) ↔ M.ForcesObj a φ ∧ M.ForcesObj a ψ := Iff.rfl

@[simp] theorem forcesFeat_and : M.ForcesFeat x (φ.and ψ) ↔
    ∀ a : A, M.ForcesObj a φ → M.ForcesObj a ψ → M.frame.I a x := Iff.rfl

@[simp] theorem forcesObj_or : M.ForcesObj a (φ.or ψ) ↔
    ∀ x : X, M.ForcesFeat x φ → M.ForcesFeat x ψ → M.frame.I a x := Iff.rfl

@[simp] theorem forcesFeat_or :
    M.ForcesFeat x (φ.or ψ) ↔ M.ForcesFeat x φ ∧ M.ForcesFeat x ψ := Iff.rfl

@[simp] theorem forcesObj_box :
    M.ForcesObj a (φ.box g) ↔ ∀ x : X, M.ForcesFeat x φ → M.frame.rBox g a x := Iff.rfl

@[simp] theorem forcesFeat_box :
    M.ForcesFeat x (φ.box g) ↔ ∀ a : A, M.ForcesObj a (φ.box g) → M.frame.I a x := Iff.rfl

@[simp] theorem forcesObj_dia :
    M.ForcesObj a (φ.dia f) ↔ ∀ x : X, M.ForcesFeat x (φ.dia f) → M.frame.I a x := Iff.rfl

@[simp] theorem forcesFeat_dia :
    M.ForcesFeat x (φ.dia f) ↔ ∀ a : A, M.ForcesObj a φ → M.frame.rDia f x a := Iff.rfl

end ForcingSimp

/-- Simultaneous adequacy theorem: object forcing `M, a ⊩ φ` coincides with membership in the
extent of `φ.eval M`, and feature refutation `M, x ≻ φ` coincides with membership in the intent
of `φ.eval M`. -/
theorem forcesObj_and_forcesFeat_iff (φ : LEModalFormula PropVar G F) :
    (∀ a : A, M.ForcesObj a φ ↔ a ∈ (φ.eval M).extent) ∧
      (∀ x : X, M.ForcesFeat x φ ↔ x ∈ (φ.eval M).intent) := by
  induction φ with
  | bot => refine ⟨fun a ↦ ?_, fun x ↦ ?_⟩ <;> simp [mem_lowerPolar_iff_forall]
  | top => refine ⟨fun a ↦ ?_, fun x ↦ ?_⟩ <;> simp [mem_upperPolar_iff_forall]
  | var p => exact ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
  | and φ ψ ihφ ihψ =>
    refine ⟨fun a ↦ ?_, fun x ↦ ?_⟩
    · simp [ihφ.1 a, ihψ.1 a]
    · simp only [forcesFeat_and, LEModalFormula.eval_and, Concept.intent_inf,
        mem_upperPolar_iff_forall, Set.mem_inter_iff, and_imp]
      exact ⟨fun h a ha hb ↦ h a ((ihφ.1 a).2 ha) ((ihψ.1 a).2 hb),
        fun h a ha hb ↦ h a ((ihφ.1 a).1 ha) ((ihψ.1 a).1 hb)⟩
  | or φ ψ ihφ ihψ =>
    refine ⟨fun a ↦ ?_, fun x ↦ ?_⟩
    · simp only [forcesObj_or, LEModalFormula.eval_or, Concept.extent_sup,
        mem_lowerPolar_iff_forall, Set.mem_inter_iff, and_imp]
      exact ⟨fun h x hx hy ↦ h x ((ihφ.2 x).2 hx) ((ihψ.2 x).2 hy),
        fun h x hx hy ↦ h x ((ihφ.2 x).1 hx) ((ihψ.2 x).1 hy)⟩
    · simp [ihφ.2 x, ihψ.2 x]
  | box g φ ih =>
    refine ⟨fun a ↦ ?_, fun x ↦ ?_⟩
    · simp only [forcesObj_box, LEModalFormula.eval_box, EnrichedConceptFrame.box_def,
        Concept.boxOp_extent, mem_lowerPolar_iff_forall]
      exact ⟨fun h x hx ↦ h x ((ih.2 x).2 hx), fun h x hx ↦ h x ((ih.2 x).1 hx)⟩
    · simp only [forcesFeat_box, forcesObj_box, LEModalFormula.eval_box,
        EnrichedConceptFrame.box_def, Concept.boxOp_intent, mem_upperPolar_iff_forall,
        mem_lowerPolar_iff_forall]
      exact ⟨fun h a ha ↦ h a fun y hy ↦ ha y ((ih.2 y).1 hy),
        fun h a ha ↦ h a fun y hy ↦ ha y ((ih.2 y).2 hy)⟩
  | dia f φ ih =>
    refine ⟨fun a ↦ ?_, fun x ↦ ?_⟩
    · simp only [forcesObj_dia, forcesFeat_dia, LEModalFormula.eval_dia,
        EnrichedConceptFrame.dia_def, Concept.diaOp_extent, mem_lowerPolar_iff_forall]
      exact ⟨fun h x hx ↦ h x fun a ha ↦ hx a ((ih.1 a).1 ha),
        fun h x hx ↦ h x fun a ha ↦ hx a ((ih.1 a).2 ha)⟩
    · simp only [forcesFeat_dia, LEModalFormula.eval_dia, EnrichedConceptFrame.dia_def,
        Concept.diaOp_intent, mem_lowerPolar_iff_forall]
      exact ⟨fun h a ha ↦ h a ((ih.1 a).2 ha), fun h a ha ↦ h a ((ih.1 a).1 ha)⟩

/-- Adequacy for objects: `M, a ⊩ φ` if and only if `a ∈ (φ.eval M).extent`. -/
theorem forcesObj_iff_mem_extent (a : A) (φ : LEModalFormula PropVar G F) :
    M.ForcesObj a φ ↔ a ∈ (φ.eval M).extent := (M.forcesObj_and_forcesFeat_iff φ).1 a

/-- Adequacy for features: `M, x ≻ φ` if and only if `x ∈ (φ.eval M).intent`. -/
theorem forcesFeat_iff_mem_intent (x : X) (φ : LEModalFormula PropVar G F) :
    M.ForcesFeat x φ ↔ x ∈ (φ.eval M).intent := (M.forcesObj_and_forcesFeat_iff φ).2 x

/-- Sequent satisfaction in an interpretation `M`: `M` satisfies `φ ⊢ ψ` if every object forcing
`φ` also forces `ψ`. -/
def SatisfiesSequent (φ ψ : LEModalFormula PropVar G F) : Prop :=
  ∀ a : A, M.ForcesObj a φ → M.ForcesObj a ψ

/-- Sequent satisfaction in `M` is equivalent to the concept-lattice inequality
`φ.eval M ≤ ψ.eval M`. -/
@[simp] theorem satisfiesSequent_iff_eval_le (φ ψ : LEModalFormula PropVar G F) :
    M.SatisfiesSequent φ ψ ↔ φ.eval M ≤ ψ.eval M := by
  rw [← Concept.extent_subset_extent_iff]
  simp only [SatisfiesSequent, forcesObj_iff_mem_extent, Set.subset_def]

/-- Sequent satisfaction in `M` is equivalent to contravariant feature refutation
`∀ x : X, M.ForcesFeat x ψ → M.ForcesFeat x φ`. -/
theorem satisfiesSequent_iff_forcesFeat (φ ψ : LEModalFormula PropVar G F) :
    M.SatisfiesSequent φ ψ ↔ ∀ x : X, M.ForcesFeat x ψ → M.ForcesFeat x φ := by
  rw [satisfiesSequent_iff_eval_le, ← Concept.intent_subset_intent_iff]
  simp only [forcesFeat_iff_mem_intent, Set.subset_def]

end Forcing

end LEModalInterpretation

namespace LEModalDerives

variable {PropVar A X G F : Type*}

private theorem sound_eval_le {φ ψ : LEModalFormula PropVar G F} (h : LEModalDerives φ ψ)
    (frame : EnrichedConceptFrame A X G F) (val : PropVar → Concept A X frame.I) :
    φ.eval ⟨frame, val⟩ ≤ ψ.eval ⟨frame, val⟩ := by
  induction h generalizing val with
  | refl _ => exact le_rfl
  | bot_left _ => exact bot_le
  | top_right _ => exact le_top
  | or_intro_left _ _ => exact le_sup_left
  | or_intro_right _ _ => exact le_sup_right
  | and_elim_left _ _ => exact inf_le_left
  | and_elim_right _ _ => exact inf_le_right
  | box_top _ | box_and _ _ _ | dia_bot _ | dia_or _ _ _ => simp
  | trans _ _ ih₁ ih₂ => exact (ih₁ val).trans (ih₂ val)
  | subst σ _ ih => rw [LEModalFormula.eval_subst, LEModalFormula.eval_subst]; exact ih _
  | and_intro _ _ ih₁ ih₂ => exact le_inf (ih₁ val) (ih₂ val)
  | or_elim _ _ ih₁ ih₂ => exact sup_le (ih₁ val) (ih₂ val)
  | box_mono g _ ih => exact frame.box_mono g (ih val)
  | dia_mono f _ ih => exact frame.dia_mono f (ih val)

/-- Algebraic soundness of `LEModalDerives`: every derivable sequent `φ ⊢ ψ` validates
`φ.eval M ≤ ψ.eval M` in every `LEModalInterpretation`. -/
theorem eval_le {φ ψ : LEModalFormula PropVar G F} (h : LEModalDerives φ ψ)
    (M : LEModalInterpretation PropVar A X G F) : φ.eval M ≤ ψ.eval M :=
  sound_eval_le h M.frame M.val

/-- Relational soundness of `LEModalDerives`: every derivable sequent `φ ⊢ ψ` is satisfied in
every `LEModalInterpretation`. -/
theorem sound {φ ψ : LEModalFormula PropVar G F} (h : LEModalDerives φ ψ)
    (M : LEModalInterpretation PropVar A X G F) : M.SatisfiesSequent φ ψ :=
  (M.satisfiesSequent_iff_eval_le φ ψ).2 (h.eval_le M)

end LEModalDerives

/-! ### Non-distributive diamond witness M₃ with nontrivial modal operators -/

namespace EnrichedConceptFrame

private lemma eq_lowerPolar_upperPolar_singleton (a : Fin 3) :
    lowerPolar (fun x y : Fin 3 ↦ x = y)
      (upperPolar (fun x y : Fin 3 ↦ x = y) {a}) = {a} := by
  ext b; simp only [mem_lowerPolar_iff_forall, mem_upperPolar_singleton, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h a rfl, fun h y hy ↦ hy ▸ h⟩

private lemma eq_upperPolar_lowerPolar_singleton (x : Fin 3) :
    upperPolar (fun a y : Fin 3 ↦ a = y)
      (lowerPolar (fun a y : Fin 3 ↦ a = y) {x}) = {x} := by
  ext y; simp only [mem_upperPolar_iff_forall, mem_lowerPolar_singleton, Set.mem_singleton_iff]
  exact ⟨fun h ↦ (h x rfl).symm, fun h a ha ↦ ha.trans h.symm⟩

private lemma fin3_add_one_eq_iff (a x : Fin 3) : a + 1 = x ↔ a = x - 1 := by
  simp only [Fin.ext_iff, Fin.val_add, Fin.val_sub, Fin.val_one]; omega

/-- The five-element diamond context `M₃` on `Fin 3 × Fin 3` with diagonal incidence
`I a x ↔ a = x` and cyclic `I`-compatible modal relations `a + 1 = x` and `x + 1 = a`. -/
def diamondContext : EnrichedConceptFrame (Fin 3) (Fin 3) Unit Unit where
  I a x := a = x
  rBox _ a x := a + 1 = x
  rDia _ x a := x + 1 = a
  compatBox _ := by
    refine ⟨fun x ↦ ?_, fun a ↦ ?_⟩
    · have h : lowerPolar (fun a y : Fin 3 ↦ a + 1 = y) {x} = {x - 1} := by
        ext a; simp [fin3_add_one_eq_iff]
      exact h ▸ eq_lowerPolar_upperPolar_singleton (x - 1) ▸ Order.isExtent_lowerPolar
    · have h : upperPolar (fun b x : Fin 3 ↦ b + 1 = x) {a} = {a + 1} := by
        ext x; simp [eq_comm]
      exact h ▸ eq_upperPolar_lowerPolar_singleton (a + 1) ▸ Order.isIntent_upperPolar
  compatDia _ := by
    refine ⟨fun a ↦ ?_, fun x ↦ ?_⟩
    · have h : lowerPolar (fun x b : Fin 3 ↦ x + 1 = b) {a} = {a - 1} := by
        ext x; simp [fin3_add_one_eq_iff]
      exact h ▸ eq_upperPolar_lowerPolar_singleton (a - 1) ▸ Order.isIntent_upperPolar
    · have h : upperPolar (fun y a : Fin 3 ↦ y + 1 = a) {x} = {x + 1} := by
        ext a; simp [eq_comm]
      exact h ▸ eq_lowerPolar_upperPolar_singleton (x + 1) ▸ Order.isExtent_lowerPolar

private lemma ofObject_diamondContext_extent (i : Fin 3) :
    (Concept.ofObject diamondContext.I i).extent = {i} := eq_lowerPolar_upperPolar_singleton i

private lemma ofObject_diamondContext_intent (i : Fin 3) :
    (Concept.ofObject diamondContext.I i).intent = {i} := by ext x; simp [diamondContext, eq_comm]

/-- The complex concept algebra of `diamondContext` is non-distributive (`M₃`). -/
theorem diamondContext_not_distrib :
    ∃ c₁ c₂ c₃ : diamondContext.ComplexAlgebra,
      c₁ ⊓ (c₂ ⊔ c₃) ≠ (c₁ ⊓ c₂) ⊔ (c₁ ⊓ c₃) := by
  let f : Fin 3 → diamondContext.ComplexAlgebra := Concept.ofObject diamondContext.I
  refine ⟨f 0, f 1, f 2, fun heq ↦ ?_⟩
  have hmem : (0 : Fin 3) ∈ (f 0 ⊓ (f 1 ⊔ f 2)).extent := by
    rw [Concept.extent_inf, Set.mem_inter_iff]
    refine ⟨subset_lowerPolar_upperPolar diamondContext.I {0} rfl, ?_⟩
    rw [Concept.extent_sup, mem_lowerPolar_iff_forall]
    intro x hx
    rw [Set.mem_inter_iff, ofObject_diamondContext_intent, ofObject_diamondContext_intent,
      Set.mem_singleton_iff, Set.mem_singleton_iff] at hx
    exact absurd (hx.1.symm.trans hx.2) (by decide)
  rw [heq, Concept.extent_sup, mem_lowerPolar_iff_forall] at hmem
  have hdisj : ∀ (i j : Fin 3), i ≠ j → (f i ⊓ f j).intent = Set.univ := by
    intro i j hij; ext x
    rw [Concept.intent_inf, mem_upperPolar_iff_forall]
    simp only [f, Set.mem_inter_iff, ofObject_diamondContext_extent, Set.mem_singleton_iff,
      Set.mem_univ, iff_true, and_imp]
    exact fun a ha hb ↦ absurd (ha.symm.trans hb) hij
  have h01 : (1 : Fin 3) ∈ (f 0 ⊓ f 1).intent := (hdisj 0 1 (by decide)).symm ▸ Set.mem_univ 1
  have h02 : (1 : Fin 3) ∈ (f 0 ⊓ f 2).intent := (hdisj 0 2 (by decide)).symm ▸ Set.mem_univ 1
  have hbot : (0 : Fin 3) = 1 := hmem 1 (Set.mem_inter h01 h02)
  exact absurd hbot (by decide)

private lemma set_ne_of_singleton_and_univ {s : Set (Fin 3)} (hs : s = {2}) :
    s ≠ {0} ∧ s ≠ Set.univ := by
  subst hs
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact absurd ((Set.ext_iff.mp h 2).mp rfl : (2 : Fin 3) = 0) (by decide)
  · exact absurd ((Set.ext_iff.mp h 0).mpr (Set.mem_univ 0) : (0 : Fin 3) = 2) (by decide)

/-- The modal operators `box ()` and `dia ()` on `diamondContext.ComplexAlgebra` are nontrivial:
neither fixes all atoms nor collapses them to `⊥` or `⊤`. -/
theorem diamondContext_modal_nontrivial :
    (∃ c : diamondContext.ComplexAlgebra,
      diamondContext.box () c ≠ c ∧ diamondContext.box () c ≠ ⊥ ∧ diamondContext.box () c ≠ ⊤) ∧
    (∃ c : diamondContext.ComplexAlgebra,
      diamondContext.dia () c ≠ c ∧ diamondContext.dia () c ≠ ⊥ ∧ diamondContext.dia () c ≠ ⊤) := by
  let c₀ : diamondContext.ComplexAlgebra := Concept.ofObject diamondContext.I 0
  have hbox_ext : (diamondContext.box () c₀).extent = {2} := by
    ext a
    rw [box_extent, ofObject_diamondContext_intent, lowerPolar_singleton_eq,
      Set.mem_ofPred_eq, Set.mem_singleton_iff]
    simp only [diamondContext, Fin.ext_iff, Fin.val_add, Fin.val_one]; omega
  have hdia_int : (diamondContext.dia () c₀).intent = {2} := by
    ext x
    rw [dia_intent, ofObject_diamondContext_extent, lowerPolar_singleton_eq,
      Set.mem_ofPred_eq, Set.mem_singleton_iff]
    simp only [diamondContext, Fin.ext_iff, Fin.val_add, Fin.val_one]; omega
  obtain ⟨hbox_ne0, hbox_neu⟩ := set_ne_of_singleton_and_univ hbox_ext
  obtain ⟨hdia_ne0, hdia_neu⟩ := set_ne_of_singleton_and_univ hdia_int
  refine ⟨⟨c₀, ?_, ?_, ?_⟩, ⟨c₀, ?_, ?_, ?_⟩⟩
  · exact fun h ↦ hbox_ne0 (congrArg Concept.extent h |>.trans (ofObject_diamondContext_extent 0))
  · intro h
    have h2 : (2 : Fin 3) ∈ (⊥ : diamondContext.ComplexAlgebra).extent :=
      h ▸ hbox_ext ▸ Set.mem_singleton 2
    have h21 : (2 : Fin 3) = 1 := h2 (Set.mem_univ 1)
    exact absurd h21 (by decide)
  · exact fun h ↦ hbox_neu (congrArg Concept.extent h |>.trans Concept.extent_top)
  · exact fun h ↦ hdia_ne0 (congrArg Concept.intent h |>.trans (ofObject_diamondContext_intent 0))
  · exact fun h ↦ hdia_neu (congrArg Concept.intent h |>.trans Concept.intent_bot)
  · intro h
    have h2 : (2 : Fin 3) ∈ (⊤ : diamondContext.ComplexAlgebra).intent :=
      h ▸ hdia_int ▸ Set.mem_singleton 2
    have h12 : (1 : Fin 3) = 2 := h2 (Set.mem_univ 1)
    exact absurd h12 (by decide)

/-- The lattice distributivity sequent is underivable in `LEModalDerives`, as witnessed by
`diamondContext`. -/
theorem diamondContext_not_derivable_distrib :
    ¬ LEModalDerives
      ((LEModalFormula.var 0 : LEModalFormula (Fin 3) Unit Unit).and
        ((LEModalFormula.var 1).or (LEModalFormula.var 2)))
      (((LEModalFormula.var 0 : LEModalFormula (Fin 3) Unit Unit).and (LEModalFormula.var 1)).or
        ((LEModalFormula.var 0).and (LEModalFormula.var 2))) := by
  intro hder
  obtain ⟨c₀, c₁, c₂, hne⟩ := diamondContext_not_distrib
  let val : Fin 3 → diamondContext.ComplexAlgebra | 0 => c₀ | 1 => c₁ | 2 => c₂
  let M : LEModalInterpretation (Fin 3) (Fin 3) (Fin 3) Unit Unit := ⟨diamondContext, val⟩
  have hle : c₀ ⊓ (c₁ ⊔ c₂) ≤ (c₀ ⊓ c₁) ⊔ (c₀ ⊓ c₂) := by simpa [M, val] using hder.eval_le M
  exact hne (le_antisymm hle (sup_le (inf_le_inf_left c₀ le_sup_left)
    (inf_le_inf_left c₀ le_sup_right)))

end EnrichedConceptFrame

end NonClassical

end
