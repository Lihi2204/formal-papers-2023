module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Howlader, Churn-Jung Liau,
   "Two-sorted Modal Logic for Formal and Rough Concepts", arXiv:2309.04115v1,
   https://arxiv.org/abs/2309.04115v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.ObjectOrientedConcept
public import Mathlib.Basic.Rel
public import Mathlib.Order.Concept

/-!
# Formal Contexts, Approximation Operators, and Concept Lattices

This module formalizes the formal concept analysis (FCA) and rough set theory (RST) foundations
of Section 1 of Howlader and Liau (*Two-sorted Modal Logic for Formal and Rough Concepts*,
`arXiv:2309.04115v1`) on Mathlib's canonical binary relation carrier `SetRel G M`, delegating
formal concepts and object-oriented concepts to Mathlib's `Concept` and PaperLib's
`Concept.ObjOrientedConcept`:

- The FCA polarity operators `polarPos` ($A^+$) and `polarNeg` ($B^-$), defined as transparent
  abbreviations of Mathlib's `upperPolar` and `lowerPolar` and forming an antitone Galois
  connection between `Set G` and `Set M`.
- The dual rough-set approximation operators `approxDia` ($A^\lozenge$), `approxBox` ($A^\square$),
  `approxDiaInv` ($B^{\lozenge^{-1}}$), and `approxBoxInv` ($B^{\square^{-1}}$), defined as
  transparent abbreviations of `Concept.objPos`, `Concept.objNec`, `Concept.propPos`, and
  `Concept.propNec`, forming covariant Galois connections between `Set G` and `Set M`.
- Formal concepts `FormalConcept I` ($\mathcal{FC}$), property-oriented concepts
  `PropertyOrientedConcept I` ($\mathcal{PC}$), and object-oriented concepts
  `ObjectOrientedConcept I` ($\mathcal{OC}$), their extent/intent characterizations, their
  `CompleteLattice` structures (inherited from `Concept` and `Concept.ObjOrientedConcept` for
  `FormalConcept` and `ObjectOrientedConcept`), and Yao's lattice isomorphisms / dual isomorphisms
  between $\mathcal{FC}(\mathbb{K})$, $\mathcal{PC}(\mathbb{K}^c)$, $\mathcal{OC}(\mathbb{K})$,
  and $\mathcal{OC}(\mathbb{K}^c)$.

## Main declarations

- `polarPos`, `polarNeg`, `galoisConnection_polarPos_polarNeg`: FCA derivation operators and
  antitone Galois connection.
- `approxDia`, `approxBox`, `approxDiaInv`, `approxBoxInv`,
  `galoisConnection_approxDia_approxBoxInv`, `galoisConnection_approxDiaInv_approxBox`: rough-set
  approximation operators and covariant Galois connections.
- `FormalConcept`, `PropertyOrientedConcept`, `ObjectOrientedConcept`: the three concept types
  for a formal context `I : SetRel G M` with `CompleteLattice` instances.
- `formalConceptExtents_eq`, `formalConceptIntents_eq`, `propertyConceptExtents_eq`,
  `propertyConceptIntents_eq`, `objectConceptExtents_eq`, `objectConceptIntents_eq`:
  double-operator fixed-point characterizations of extents and intents.
- `formalConceptIsoPropertyConceptCompl`, `propertyConceptIsoObjectConceptDual`,
  `formalConceptIsoObjectConceptComplDual`: order isomorphisms and dual isomorphisms across a
  context `I` and its complement `Iᶜ`.
- `contextOperators_nontrivial_witness`: unconditional finite non-degeneracy witness on
  `Fin 2 × Fin 2` showing nontrivial `FormalConcept`, `PropertyOrientedConcept`, and
  `ObjectOrientedConcept` lattices for a proper nonempty context `I`.

## Source correspondence

- `main.tex` (Section 1, lines 82–113): `polarPos`, `polarNeg`,
  `approxDia`, `approxBox`, `approxDiaInv`, `approxBoxInv`, `FormalConcept`,
  `PropertyOrientedConcept`, `ObjectOrientedConcept`.
- `main.tex` (Section 1, Proposition 1, lines 115–122):
  `formalConceptExtents_eq`, `formalConceptIntents_eq`, `propertyConceptExtents_eq`,
  `propertyConceptIntents_eq`, `objectConceptExtents_eq`, `objectConceptIntents_eq`.
- `main.tex` (Section 1, Theorem 1, lines 132–139):
  `formalConceptIsoPropertyConceptCompl`, `propertyConceptIsoObjectConceptDual`,
  `formalConceptIsoObjectConceptComplDual`.

## Formalization notes

All results in this module are proved under standard Lean axioms. `FormalConcept` and
`ObjectOrientedConcept` are transparent abbreviations of `Concept` and
`Concept.ObjOrientedConcept`, inheriting their canonical `CompleteLattice` instances.
-/

@[expose] public section

namespace Papers.arxiv_2309_04115

universe u v

section PolarityAndApproximation

variable {G : Type u} {M : Type v}

/-- The FCA intent derivation operator $A^+ = \{m \in M \mid \forall g \in A,\ (g, m) \in I\}$
induced by a formal context `I : SetRel G M`. -/
abbrev polarPos (I : SetRel G M) (A : Set G) : Set M :=
  upperPolar (fun g m ↦ (g, m) ∈ I) A

/-- Definitional expansion of `polarPos`. -/
lemma polarPos_def (I : SetRel G M) (A : Set G) :
    polarPos I A = {m : M | ∀ g ∈ A, (g, m) ∈ I} := rfl

/-- Membership characterization for `polarPos`. -/
theorem mem_polarPos_iff {I : SetRel G M} {A : Set G} {m : M} :
    m ∈ polarPos I A ↔ ∀ g ∈ A, (g, m) ∈ I := Iff.rfl

/-- The FCA extent derivation operator $B^- = \{g \in G \mid \forall m \in B,\ (g, m) \in I\}$
induced by a formal context `I : SetRel G M`. -/
abbrev polarNeg (I : SetRel G M) (B : Set M) : Set G :=
  lowerPolar (fun g m ↦ (g, m) ∈ I) B

/-- Definitional expansion of `polarNeg`. -/
lemma polarNeg_def (I : SetRel G M) (B : Set M) :
    polarNeg I B = {g : G | ∀ m ∈ B, (g, m) ∈ I} := rfl

/-- Membership characterization for `polarNeg`. -/
theorem mem_polarNeg_iff {I : SetRel G M} {B : Set M} {g : G} :
    g ∈ polarNeg I B ↔ ∀ m ∈ B, (g, m) ∈ I := Iff.rfl

/-- The FCA derivation operators `(polarPos I, polarNeg I)` form an antitone Galois connection
between `Set G` and `(Set M)ᵒᵈ`. -/
theorem galoisConnection_polarPos_polarNeg (I : SetRel G M) :
    GaloisConnection (OrderDual.toDual ∘ polarPos I) (polarNeg I ∘ OrderDual.ofDual) :=
  gc_upperPolar_lowerPolar (fun g m ↦ (g, m) ∈ I)

/-- The property-oriented possibility operator $A^\lozenge = \{y \in M \mid \exists x \in A,\
(x, y) \in I\}$ for a context `I : SetRel G M`. -/
abbrev approxDia (I : SetRel G M) (A : Set G) : Set M :=
  Concept.objPos (fun g m ↦ (g, m) ∈ I) A

/-- Definitional expansion of `approxDia`. -/
lemma approxDia_def (I : SetRel G M) (A : Set G) :
    approxDia I A = {y : M | ∃ x ∈ A, (x, y) ∈ I} := rfl

/-- Membership characterization for `approxDia`. -/
theorem mem_approxDia_iff {I : SetRel G M} {A : Set G} {y : M} :
    y ∈ approxDia I A ↔ ∃ x ∈ A, (x, y) ∈ I := Iff.rfl

/-- The object-oriented necessity operator $A^\square = \{y \in M \mid \forall x,\ (x, y) \in I \to
x \in A\}$ for a context `I : SetRel G M`. -/
abbrev approxBox (I : SetRel G M) (A : Set G) : Set M :=
  Concept.objNec (fun g m ↦ (g, m) ∈ I) A

/-- Definitional expansion of `approxBox`. -/
lemma approxBox_def (I : SetRel G M) (A : Set G) :
    approxBox I A = {y : M | ∀ x, (x, y) ∈ I → x ∈ A} := rfl

/-- Membership characterization for `approxBox`. -/
theorem mem_approxBox_iff {I : SetRel G M} {A : Set G} {y : M} :
    y ∈ approxBox I A ↔ ∀ x, (x, y) ∈ I → x ∈ A := Iff.rfl

/-- The object-oriented possibility operator $B^{\lozenge^{-1}} = \{x \in G \mid \exists y \in B,\
(x, y) \in I\}$ for a context `I : SetRel G M`. -/
abbrev approxDiaInv (I : SetRel G M) (B : Set M) : Set G :=
  Concept.propPos (fun g m ↦ (g, m) ∈ I) B

/-- Definitional expansion of `approxDiaInv`. -/
lemma approxDiaInv_def (I : SetRel G M) (B : Set M) :
    approxDiaInv I B = {x : G | ∃ y ∈ B, (x, y) ∈ I} := rfl

/-- Membership characterization for `approxDiaInv`. -/
theorem mem_approxDiaInv_iff {I : SetRel G M} {B : Set M} {x : G} :
    x ∈ approxDiaInv I B ↔ ∃ y ∈ B, (x, y) ∈ I := Iff.rfl

/-- The property-oriented necessity operator $B^{\square^{-1}} = \{x \in G \mid \forall y,\
(x, y) \in I \to y \in B\}$ for a context `I : SetRel G M`. -/
abbrev approxBoxInv (I : SetRel G M) (B : Set M) : Set G :=
  Concept.propNec (fun g m ↦ (g, m) ∈ I) B

/-- Definitional expansion of `approxBoxInv`. -/
lemma approxBoxInv_def (I : SetRel G M) (B : Set M) :
    approxBoxInv I B = {x : G | ∀ y, (x, y) ∈ I → y ∈ B} := rfl

/-- Membership characterization for `approxBoxInv`. -/
theorem mem_approxBoxInv_iff {I : SetRel G M} {B : Set M} {x : G} :
    x ∈ approxBoxInv I B ↔ ∀ y, (x, y) ∈ I → y ∈ B := Iff.rfl

/-- `(approxDia I, approxBoxInv I)` is a covariant Galois connection between `Set G` and
`Set M`. -/
theorem galoisConnection_approxDia_approxBoxInv (I : SetRel G M) :
    GaloisConnection (approxDia I) (approxBoxInv I) :=
  Concept.gc_objPos_propNec (fun g m ↦ (g, m) ∈ I)

/-- `(approxDiaInv I, approxBox I)` is a covariant Galois connection between `Set M` and
`Set G`. -/
theorem galoisConnection_approxDiaInv_approxBox (I : SetRel G M) :
    GaloisConnection (approxDiaInv I) (approxBox I) :=
  Concept.gc_propPos_objNec (fun g m ↦ (g, m) ∈ I)

/-- Polarity `polarPos I A` equals `approxBox Iᶜ Aᶜ` on the complemented context `Iᶜ`. -/
theorem polarPos_eq_approxBox_compl (I : SetRel G M) (A : Set G) :
    polarPos I A = approxBox Iᶜ Aᶜ := by
  ext m
  simp only [mem_polarPos_iff, mem_approxBox_iff, Set.mem_compl_iff]
  exact ⟨fun h g hgm hgA ↦ hgm (h g hgA), fun h g hgA ↦ by_contra fun hgm ↦ h g hgm hgA⟩

/-- Polarity `polarNeg I B` equals `(approxDiaInv Iᶜ B)ᶜ` on the complemented context `Iᶜ`. -/
theorem polarNeg_eq_compl_approxDiaInv_compl (I : SetRel G M) (B : Set M) :
    polarNeg I B = (approxDiaInv Iᶜ B)ᶜ := by
  ext g
  simp [mem_polarNeg_iff]

/-- On `Iᶜ`, `approxDia Iᶜ A = (polarPos I A)ᶜ`. -/
theorem approxDia_compl_eq_compl_polarPos (I : SetRel G M) (A : Set G) :
    approxDia Iᶜ A = (polarPos I A)ᶜ := by
  ext m
  simp [mem_polarPos_iff]

/-- On `Iᶜ`, `approxBoxInv Iᶜ B = polarNeg I Bᶜ`. -/
theorem approxBoxInv_compl_eq_polarNeg_compl (I : SetRel G M) (B : Set M) :
    approxBoxInv Iᶜ B = polarNeg I Bᶜ := by
  ext g
  simp only [mem_approxBoxInv_iff, Set.mem_compl_iff, mem_polarNeg_iff]
  exact ⟨fun h m hm ↦ by_contra fun hgm ↦ hm (h m hgm),
    fun h m hgm ↦ by_contra fun hm ↦ hgm (h m hm)⟩

/-- De Morgan duality between `approxBox I` and `approxDia I` on the same context `I`. -/
theorem approxBox_compl_set_eq (I : SetRel G M) (A : Set G) :
    approxBox I Aᶜ = (approxDia I A)ᶜ :=
  (Concept.objNec_eq_compl_objPos_compl _ _).trans (by rw [compl_compl])

/-- De Morgan duality between `approxBoxInv I` and `approxDiaInv I` on the same context `I`. -/
theorem approxBoxInv_compl_set_eq (I : SetRel G M) (B : Set M) :
    approxBoxInv I Bᶜ = (approxDiaInv I B)ᶜ :=
  (Concept.propNec_eq_compl_propPos_compl _ _).trans (by rw [compl_compl])

/-- De Morgan duality between `approxDiaInv Iᶜ` and `approxBoxInv Iᶜ`. -/
theorem approxDiaInv_compl_eq_compl_approxBoxInv_compl (I : SetRel G M) (B : Set M) :
    approxDiaInv Iᶜ B = (approxBoxInv Iᶜ Bᶜ)ᶜ :=
  Concept.propPos_eq_compl_propNec_compl (fun g m ↦ (g, m) ∈ Iᶜ) B

end PolarityAndApproximation

section ConceptStructures

variable {G : Type u} {M : Type v}

/-- A formal concept $(A, B)$ of a formal context `I : SetRel G M`, satisfying $A^+ = B$ and
$B^- = A$. -/
abbrev FormalConcept (I : SetRel G M) :=
  Concept G M (fun g m ↦ (g, m) ∈ I)

/-- A property-oriented concept $(A, B)$ of a formal context `I : SetRel G M`, satisfying
$A^\lozenge = B$ and $B^{\square^{-1}} = A$. -/
@[ext]
structure PropertyOrientedConcept (I : SetRel G M) where
  /-- The extent $A \subseteq G$ of the property-oriented concept. -/
  extent : Set G
  /-- The intent $B \subseteq M$ of the property-oriented concept. -/
  intent : Set M
  /-- The intent is the possibility image of the extent ($A^\lozenge = B$). -/
  approxDia_extent : approxDia I extent = intent
  /-- The extent is the necessity image of the intent ($B^{\square^{-1}} = A$). -/
  approxBoxInv_intent : approxBoxInv I intent = extent

/-- An object-oriented concept $(A, B)$ of a formal context `I : SetRel G M`, satisfying
$A^\square = B$ and $B^{\lozenge^{-1}} = A$. -/
abbrev ObjectOrientedConcept (I : SetRel G M) :=
  Concept.ObjOrientedConcept G M (fun g m ↦ (g, m) ∈ I)

/-- The set $\mathcal{FC}_{ext}$ of extents of formal concepts of `I`. -/
def formalConceptExtents (I : SetRel G M) : Set (Set G) :=
  Set.range (fun c : FormalConcept I ↦ c.extent)

/-- The set $\mathcal{FC}_{int}$ of intents of formal concepts of `I`. -/
def formalConceptIntents (I : SetRel G M) : Set (Set M) :=
  Set.range (fun c : FormalConcept I ↦ c.intent)

/-- The set $\mathcal{PC}_{ext}$ of extents of property-oriented concepts of `I`. -/
def propertyConceptExtents (I : SetRel G M) : Set (Set G) :=
  Set.range (fun c : PropertyOrientedConcept I ↦ c.extent)

/-- The set $\mathcal{PC}_{int}$ of intents of property-oriented concepts of `I`. -/
def propertyConceptIntents (I : SetRel G M) : Set (Set M) :=
  Set.range (fun c : PropertyOrientedConcept I ↦ c.intent)

/-- The set $\mathcal{OC}_{ext}$ of extents of object-oriented concepts of `I`. -/
def objectConceptExtents (I : SetRel G M) : Set (Set G) :=
  Set.range (fun c : ObjectOrientedConcept I ↦ c.extent)

/-- The set $\mathcal{OC}_{int}$ of intents of object-oriented concepts of `I`. -/
def objectConceptIntents (I : SetRel G M) : Set (Set M) :=
  Set.range (fun c : ObjectOrientedConcept I ↦ c.intent)

/-- Proposition 1(a), first part: $\mathcal{FC}_{ext} = \{A \subseteq G \mid A^{+-} = A\}$. -/
theorem formalConceptExtents_eq (I : SetRel G M) :
    formalConceptExtents I = {A : Set G | polarNeg I (polarPos I A) = A} := by
  ext A
  simp only [formalConceptExtents, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, rfl⟩
    dsimp only [polarPos, polarNeg]
    rw [c.upperPolar_extent, c.lowerPolar_intent]
  · intro hA
    exact ⟨⟨A, polarPos I A, rfl, hA⟩, rfl⟩

/-- Proposition 1(a), second part: $\mathcal{FC}_{int} = \{B \subseteq M \mid B^{-+} = B\}$. -/
theorem formalConceptIntents_eq (I : SetRel G M) :
    formalConceptIntents I = {B : Set M | polarPos I (polarNeg I B) = B} := by
  ext B
  simp only [formalConceptIntents, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, rfl⟩
    dsimp only [polarPos, polarNeg]
    rw [c.lowerPolar_intent, c.upperPolar_extent]
  · intro hB
    exact ⟨⟨polarNeg I B, B, hB, rfl⟩, rfl⟩

/-- Proposition 1(b), first part:
$\mathcal{PC}_{ext} = \{A \subseteq G \mid A^{\lozenge\square^{-1}} = A\}$. -/
theorem propertyConceptExtents_eq (I : SetRel G M) :
    propertyConceptExtents I = {A : Set G | approxBoxInv I (approxDia I A) = A} := by
  ext A
  simp only [propertyConceptExtents, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, rfl⟩
    rw [c.approxDia_extent, c.approxBoxInv_intent]
  · intro hA
    exact ⟨⟨A, approxDia I A, rfl, hA⟩, rfl⟩

/-- Proposition 1(b), second part:
$\mathcal{PC}_{int} = \{B \subseteq M \mid B^{\square^{-1}\lozenge} = B\}$. -/
theorem propertyConceptIntents_eq (I : SetRel G M) :
    propertyConceptIntents I = {B : Set M | approxDia I (approxBoxInv I B) = B} := by
  ext B
  simp only [propertyConceptIntents, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, rfl⟩
    rw [c.approxBoxInv_intent, c.approxDia_extent]
  · intro hB
    exact ⟨⟨approxBoxInv I B, B, hB, rfl⟩, rfl⟩

/-- Proposition 1(c), first part:
$\mathcal{OC}_{ext} = \{A \subseteq G \mid A^{\square\lozenge^{-1}} = A\}$. -/
theorem objectConceptExtents_eq (I : SetRel G M) :
    objectConceptExtents I = {A : Set G | approxDiaInv I (approxBox I A) = A} := by
  ext A
  simp only [objectConceptExtents, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, rfl⟩
    dsimp only [approxBox, approxDiaInv]
    rw [c.objNec_extent, c.propPos_intent]
  · intro hA
    exact ⟨⟨A, approxBox I A, rfl, hA⟩, rfl⟩

/-- Proposition 1(c), second part:
$\mathcal{OC}_{int} = \{B \subseteq M \mid B^{\lozenge^{-1}\square} = B\}$. -/
theorem objectConceptIntents_eq (I : SetRel G M) :
    objectConceptIntents I = {B : Set M | approxBox I (approxDiaInv I B) = B} := by
  ext B
  simp only [objectConceptIntents, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, rfl⟩
    dsimp only [approxBox, approxDiaInv]
    rw [c.propPos_intent, c.objNec_extent]
  · intro hB
    exact ⟨⟨approxDiaInv I B, B, hB, rfl⟩, rfl⟩

/-- Order on `FormalConcept I` is inclusion of extents. -/
theorem formalConcept_le_iff {I : SetRel G M} {c₁ c₂ : FormalConcept I} :
    c₁ ≤ c₂ ↔ c₁.extent ⊆ c₂.extent :=
  Concept.extent_subset_extent_iff.symm

/-- Constructor mapping any `A : Set G` to the formal concept $(A^{+-}, A^+)$. -/
def formalConceptOfExtent (I : SetRel G M) (A : Set G) : FormalConcept I :=
  Concept.ofObjects (fun g m ↦ (g, m) ∈ I) A

/-- Galois insertion from `Set G` onto `FormalConcept I`. -/
def giFormalConcept (I : SetRel G M) :
    GaloisInsertion (formalConceptOfExtent I) Concept.extent where
  choice A _ := formalConceptOfExtent I A
  choice_eq _ _ := rfl
  gc _ _ := Concept.ofObjects_le_iff
  le_l_u c := by
    rw [formalConceptOfExtent, Concept.ofObjects_extent]

/-- Partial order on `PropertyOrientedConcept I` given by inclusion of extents. -/
instance instPartialOrderPropertyOrientedConcept (I : SetRel G M) :
    PartialOrder (PropertyOrientedConcept I) :=
  PartialOrder.lift PropertyOrientedConcept.extent fun c₁ c₂ h ↦
    PropertyOrientedConcept.ext h (by rw [← c₁.approxDia_extent, h, c₂.approxDia_extent])

/-- Order on `PropertyOrientedConcept I` is inclusion of extents. -/
@[simp, grind =]
theorem propertyOrientedConcept_le_iff {I : SetRel G M} {c₁ c₂ : PropertyOrientedConcept I} :
    c₁ ≤ c₂ ↔ c₁.extent ⊆ c₂.extent := Iff.rfl

/-- Constructor mapping any `A : Set G` to the property-oriented concept
$(A^{\lozenge\square^{-1}}, A^\lozenge)$. -/
def propertyConceptOfExtent (I : SetRel G M) (A : Set G) : PropertyOrientedConcept I where
  extent := approxBoxInv I (approxDia I A)
  intent := approxDia I A
  approxDia_extent := (galoisConnection_approxDia_approxBoxInv I).l_u_l_eq_l A
  approxBoxInv_intent := rfl

/-- Galois insertion from `Set G` onto `PropertyOrientedConcept I`. -/
def giPropertyOrientedConcept (I : SetRel G M) :
    GaloisInsertion (propertyConceptOfExtent I) PropertyOrientedConcept.extent where
  choice A _ := propertyConceptOfExtent I A
  choice_eq _ _ := rfl
  gc A c := by
    change approxBoxInv I (approxDia I A) ⊆ c.extent ↔ A ⊆ c.extent
    constructor
    · intro h
      exact ((galoisConnection_approxDia_approxBoxInv I).le_u_l A).trans h
    · intro h
      have h1 := (galoisConnection_approxDia_approxBoxInv I).monotone_u
        ((galoisConnection_approxDia_approxBoxInv I).monotone_l h)
      simpa [c.approxDia_extent, c.approxBoxInv_intent] using h1
  le_l_u c := by
    change c.extent ⊆ approxBoxInv I (approxDia I c.extent)
    rw [c.approxDia_extent, c.approxBoxInv_intent]

/-- Complete lattice structure on `PropertyOrientedConcept I` lifted via
`giPropertyOrientedConcept`. -/
instance instCompleteLatticePropertyOrientedConcept (I : SetRel G M) :
    CompleteLattice (PropertyOrientedConcept I) :=
  (giPropertyOrientedConcept I).liftCompleteLattice (α := Set G) (β := PropertyOrientedConcept I)

/-- Order on `ObjectOrientedConcept I` is inclusion of extents. -/
theorem objectOrientedConcept_le_iff {I : SetRel G M} {c₁ c₂ : ObjectOrientedConcept I} :
    c₁ ≤ c₂ ↔ c₁.extent ⊆ c₂.extent :=
  Concept.ObjOrientedConcept.le_iff_extent_subset c₁ c₂

/-- Order on `ObjectOrientedConcept I` is equivalent to inclusion of intents. -/
theorem objectOrientedConcept_le_iff_intent {I : SetRel G M} {c₁ c₂ : ObjectOrientedConcept I} :
    c₁ ≤ c₂ ↔ c₁.intent ⊆ c₂.intent :=
  Concept.ObjOrientedConcept.le_iff_intent_subset c₁ c₂

/-- Constructor mapping any `B : Set M` to the object-oriented concept
$(B^{\lozenge^{-1}}, B^{\lozenge^{-1}\square})$. -/
def objectConceptOfIntent (I : SetRel G M) (B : Set M) : ObjectOrientedConcept I where
  extent := approxDiaInv I B
  intent := approxBox I (approxDiaInv I B)
  objNec_extent := rfl
  propPos_intent := (galoisConnection_approxDiaInv_approxBox I).l_u_l_eq_l B

/-- Galois insertion from `Set M` onto `ObjectOrientedConcept I`. -/
def giObjectOrientedConcept (I : SetRel G M) :
    GaloisInsertion (objectConceptOfIntent I) Concept.ObjOrientedConcept.intent where
  choice B _ := objectConceptOfIntent I B
  choice_eq _ _ := rfl
  gc B c := by
    rw [objectOrientedConcept_le_iff_intent]
    change approxBox I (approxDiaInv I B) ⊆ c.intent ↔ B ⊆ c.intent
    constructor
    · intro h
      exact ((galoisConnection_approxDiaInv_approxBox I).le_u_l B).trans h
    · intro h
      have h1 := (galoisConnection_approxDiaInv_approxBox I).monotone_u
        ((galoisConnection_approxDiaInv_approxBox I).monotone_l h)
      simpa [c.propPos_intent, c.objNec_extent] using h1
  le_l_u c := by
    rw [objectOrientedConcept_le_iff_intent]
    change c.intent ⊆ Concept.objNec _ (Concept.propPos _ c.intent)
    rw [c.propPos_intent, c.objNec_extent]

/-- Theorem 1(a) (Yao 2004): the concept lattice `FormalConcept I` is order-isomorphic to the
property-oriented concept lattice `PropertyOrientedConcept Iᶜ` via $(A, B) \mapsto (A, B^c)$. -/
def formalConceptIsoPropertyConceptCompl (I : SetRel G M) :
    FormalConcept I ≃o PropertyOrientedConcept Iᶜ where
  toFun c :=
    { extent := c.extent
      intent := c.intentᶜ
      approxDia_extent :=
        (approxDia_compl_eq_compl_polarPos I c.extent).trans (congrArg compl c.upperPolar_extent)
      approxBoxInv_intent :=
        (approxBoxInv_compl_eq_polarNeg_compl I c.intentᶜ).trans
          (by rw [compl_compl]; exact c.lowerPolar_intent) }
  invFun c :=
    { extent := c.extent
      intent := c.intentᶜ
      upperPolar_extent := by
        simpa [approxDia_compl_eq_compl_polarPos] using congrArg compl c.approxDia_extent
      lowerPolar_intent :=
        (approxBoxInv_compl_eq_polarNeg_compl I c.intent).symm.trans c.approxBoxInv_intent }
  left_inv c := Concept.ext rfl
  right_inv c := by ext <;> simp
  map_rel_iff' {_ _} := Iff.rfl

/-- Theorem 1(b) (Yao 2004): the property-oriented concept lattice `PropertyOrientedConcept I` is
dually order-isomorphic to `ObjectOrientedConcept I` via $(A, B) \mapsto (A^c, B^c)$. -/
def propertyConceptIsoObjectConceptDual (I : SetRel G M) :
    PropertyOrientedConcept I ≃o (ObjectOrientedConcept I)ᵒᵈ where
  toFun c := OrderDual.toDual
    { extent := c.extentᶜ
      intent := c.intentᶜ
      objNec_extent :=
        (approxBox_compl_set_eq I c.extent).trans (congrArg compl c.approxDia_extent)
      propPos_intent :=
        (Concept.propPos_eq_compl_propNec_compl _ _).trans
          (by rw [compl_compl]; exact congrArg compl c.approxBoxInv_intent) }
  invFun c :=
    { extent := (OrderDual.ofDual c).extentᶜ
      intent := (OrderDual.ofDual c).intentᶜ
      approxDia_extent :=
        (Concept.objPos_eq_compl_objNec_compl _ _).trans
          (by rw [compl_compl]; exact congrArg compl (OrderDual.ofDual c).objNec_extent)
      approxBoxInv_intent :=
        (approxBoxInv_compl_set_eq I (OrderDual.ofDual c).intent).trans
          (congrArg compl (OrderDual.ofDual c).propPos_intent) }
  left_inv c := by ext <;> simp
  right_inv c := by
    apply OrderDual.ofDual.injective
    exact Concept.ObjOrientedConcept.ext (compl_compl _)
  map_rel_iff' {c₁ c₂} := by
    change (c₂.extentᶜ ⊆ c₁.extentᶜ) ↔ (c₁.extent ⊆ c₂.extent)
    exact Set.compl_subset_compl

/-- Theorem 1(c) (Yao 2004): `FormalConcept I` is dually order-isomorphic to
`ObjectOrientedConcept Iᶜ` via $(A, B) \mapsto (A^c, B)$. -/
def formalConceptIsoObjectConceptComplDual (I : SetRel G M) :
    FormalConcept I ≃o (ObjectOrientedConcept Iᶜ)ᵒᵈ where
  toFun c := OrderDual.toDual
    { extent := c.extentᶜ
      intent := c.intent
      objNec_extent :=
        (polarPos_eq_approxBox_compl I c.extent).symm.trans c.upperPolar_extent
      propPos_intent := by
        have h := congrArg compl
          ((polarNeg_eq_compl_approxDiaInv_compl I c.intent).symm.trans c.lowerPolar_intent)
        rwa [compl_compl] at h }
  invFun c :=
    { extent := (OrderDual.ofDual c).extentᶜ
      intent := (OrderDual.ofDual c).intent
      upperPolar_extent :=
        (polarPos_eq_approxBox_compl I _).trans
          (by rw [compl_compl]; exact (OrderDual.ofDual c).objNec_extent)
      lowerPolar_intent :=
        (polarNeg_eq_compl_approxDiaInv_compl I _).trans
          (congrArg compl (OrderDual.ofDual c).propPos_intent) }
  left_inv c := Concept.ext (compl_compl _)
  right_inv c := by
    apply OrderDual.ofDual.injective
    exact Concept.ObjOrientedConcept.ext (compl_compl _)
  map_rel_iff' {c₁ c₂} := by
    change (c₂.extentᶜ ⊆ c₁.extentᶜ) ↔ (c₁.extent ⊆ c₂.extent)
    exact Set.compl_subset_compl

/-- Unconditional finite non-degeneracy witness: on `Fin 2 × Fin 2` with the proper nonempty
context `I = {p | p.1 = 0 ∨ p.2 = 0}`, `I` is neither `⊥` nor `⊤`, and each of `FormalConcept I`,
`PropertyOrientedConcept I`, and `ObjectOrientedConcept I` contains strictly ordered concepts
`c₁ < c₂`. -/
theorem contextOperators_nontrivial_witness :
    let I : SetRel (Fin 2) (Fin 2) := {p : Fin 2 × Fin 2 | p.1 = 0 ∨ p.2 = 0}
    I ≠ ⊥ ∧ I ≠ ⊤ ∧
      (∃ c₁ c₂ : FormalConcept I, c₁ < c₂) ∧
      (∃ c₁ c₂ : PropertyOrientedConcept I, c₁ < c₂) ∧
      (∃ c₁ c₂ : ObjectOrientedConcept I, c₁ < c₂) := by
  intro I
  have hI_ne_bot : I ≠ ⊥ := by
    intro h
    have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ I := Or.inl rfl
    rw [h] at h00
    exact h00
  have hI_ne_top : I ≠ ⊤ := by
    intro h
    have h11 : ((1 : Fin 2), (1 : Fin 2)) ∈ I := by
      rw [h]
      trivial
    rcases h11 with h1 | h1 <;> exact absurd h1 (by decide)
  have hFC : ∃ c₁ c₂ : FormalConcept I, c₁ < c₂ := by
    refine ⟨formalConceptOfExtent I {0}, formalConceptOfExtent I Set.univ, ?_⟩
    rw [← Concept.extent_ssubset_extent_iff, Set.ssubset_iff_subset_ne]
    refine ⟨fun x _ ↦ subset_lowerPolar_upperPolar _ Set.univ (Set.mem_univ x), ?_⟩
    intro heq
    have h1 : (1 : Fin 2) ∈ (formalConceptOfExtent I {0}).extent :=
      heq ▸ subset_lowerPolar_upperPolar _ Set.univ (Set.mem_univ (1 : Fin 2))
    have h11 : ((1 : Fin 2), (1 : Fin 2)) ∈ I :=
      h1 (b := (1 : Fin 2)) fun g hg ↦ Or.inl (Set.mem_singleton_iff.mp hg)
    rcases h11 with h | h <;> exact absurd h (by decide)
  have hPC : ∃ c₁ c₂ : PropertyOrientedConcept I, c₁ < c₂ := by
    refine ⟨propertyConceptOfExtent I ∅, propertyConceptOfExtent I Set.univ, ?_⟩
    rw [lt_iff_le_not_ge, propertyOrientedConcept_le_iff, propertyOrientedConcept_le_iff]
    refine ⟨fun _ _ ↦ fun _ _ ↦ ⟨0, trivial, Or.inl rfl⟩, ?_⟩
    intro hle
    have h0 : (0 : Fin 2) ∈ (propertyConceptOfExtent I ∅).extent :=
      hle (fun _ _ ↦ ⟨0, trivial, Or.inl rfl⟩)
    obtain ⟨x, hx, _⟩ := h0 (y := (0 : Fin 2)) (Or.inl rfl)
    exact hx
  have hOC : ∃ c₁ c₂ : ObjectOrientedConcept I, c₁ < c₂ := by
    refine ⟨objectConceptOfIntent I ∅, objectConceptOfIntent I Set.univ, ?_⟩
    rw [lt_iff_le_not_ge, objectOrientedConcept_le_iff, objectOrientedConcept_le_iff]
    refine ⟨fun _ ⟨_, hy, _⟩ ↦ hy.elim, ?_⟩
    intro hle
    have h0 : (0 : Fin 2) ∈ (objectConceptOfIntent I ∅).extent :=
      hle ⟨(0 : Fin 2), trivial, Or.inl rfl⟩
    obtain ⟨_, hy, _⟩ := h0
    exact hy
  exact ⟨hI_ne_bot, hI_ne_top, hFC, hPC, hOC⟩

end ConceptStructures

end Papers.arxiv_2309_04115
