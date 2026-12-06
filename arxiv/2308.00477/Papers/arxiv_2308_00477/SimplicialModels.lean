module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Goubault, Roman Kniazev, Jérémy
   Ledent, "A many-sorted epistemic logic for chromatic hypergraphs", arXiv:2308.00477 (v1),
   https://arxiv.org/abs/2308.00477. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NeighborhoodModal.Semantics
public import PaperLib.Logic.NeighborhoodModal.Syntax
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# Epistemic Kripke Models, Pure Simplicial Models, and Hypergraph Downward Closure

This module formalizes the general structures and semantic results of Section 1 of Éric Goubault,
Roman Kniazev, and Jérémy Ledent, *A many-sorted epistemic logic for chromatic hypergraphs*
(`arXiv:2308.00477v1`), on canonical `Mathlib` and `PaperLib` carriers under standard Lean
axioms:
1. **Multi-agent $\mathsf{S5}$ Kripke models (Section 1)**: `S5KripkeModel` evaluated over
   `MultiModal.Formula` via `MultiModal.Formula.KripkeSatisfies` (`S5KripkeModel.satisfies`).
2. **Pure chromatic simplicial models (Section 1)**: `PureSimplicialModel` built over
   `AbstractSimplicialComplex`, facets (`IsFacet`, `Facet`), the facet sharing relation
   `SharesAgentView` and its equivalence under $|A| = n + 1$ yielding an `S5KripkeModel`
   (`toS5KripkeModel`), and semantic agreement (`toS5KripkeModel_satisfies_iff`).
3. **Hypergraphs and downward closure (Section 1)**: `hypergraphIsDownwardClosed`,
   `hypergraphDownClosure` on Mathlib `Hypergraph V`, `hypergraphDownClosureHypergraph`, and
   `hypergraphSimplicialComplex : PreAbstractSimplicialComplex V`.

## Main declarations
- `Papers.arxiv_2308_00477.S5KripkeModel`, `S5KripkeModel.satisfies`
- `Papers.arxiv_2308_00477.PureSimplicialModel`, `PureSimplicialModel.IsFacet`,
  `PureSimplicialModel.Facet`, `PureSimplicialModel.toS5KripkeModel`,
  `PureSimplicialModel.toS5KripkeModel_satisfies_iff`
- `Papers.arxiv_2308_00477.hypergraphIsDownwardClosed`,
  `Papers.arxiv_2308_00477.hypergraphDownClosure`,
  `Papers.arxiv_2308_00477.hypergraphSimplicialComplex`

## Source correspondence
- Section 1, Equation 1 (`arxiv.tex:115`) ↔ `S5KripkeModel.satisfies_box_iff`
- Section 1, Definition 1 (`arxiv.tex:211–219`) ↔ `PureSimplicialModel`,
  `PureSimplicialModel.toS5KripkeModel`, `PureSimplicialModel.toS5KripkeModel_satisfies_iff`
- Section 1, Equation 2 (`arxiv.tex:224`) ↔
  `PureSimplicialModel.satisfies_box_iff`, `PureSimplicialModel.satisfies_box_iff_finsetInter`
- Section 1, Definition 2 (`arxiv.tex:292–294`) ↔ `Mathlib` `Hypergraph`,
  `hypergraphIsDownwardClosed`, `hypergraphDownClosure`, `hypergraphSimplicialComplex`,
  `isDownwardClosed_hypergraphDownClosure`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2308_00477

universe u v w

/-! ### Section 1: Multi-Agent Epistemic S5 Kripke Models -/

/-- A multi-agent $\mathsf{S5}$ Kripke model consists of a type of possible worlds, an equivalence
relation $\sim_a$ for each agent $a \in A$, and an atomic valuation on worlds. -/
structure S5KripkeModel (A : Type u) (Ap : Type w) : Type (max u (v + 1) w) where
  /-- The carrier type of possible worlds. -/
  World : Type v
  /-- The indistinguishability relation $\sim_a$ for each agent $a \in A$. -/
  setRel : A → SetRel World World
  /-- Each agent's indistinguishability relation is an equivalence relation. -/
  equiv : ∀ a : A, Equivalence (fun w w' => (w, w') ∈ setRel a)
  /-- Atomic valuation assigning to each world the set of true atomic propositions. -/
  val : World → Set Ap

namespace S5KripkeModel

variable {A : Type u} {Ap : Type w}

/-- Accessibility relation $\sim_a$ of an `S5KripkeModel` as a curried binary predicate. -/
@[expose] def rel (M : S5KripkeModel.{u, v, w} A Ap) (a : A) (w w' : M.World) : Prop :=
  (w, w') ∈ M.setRel a

lemma rel_def (M : S5KripkeModel.{u, v, w} A Ap) (a : A) (w w' : M.World) :
    M.rel a w w' = ((w, w') ∈ M.setRel a) := rel.eq_def M a w w'

@[simp, grind =] theorem mem_setRel_iff (M : S5KripkeModel.{u, v, w} A Ap) (a : A)
    (w w' : M.World) : (w, w') ∈ M.setRel a ↔ M.rel a w w' := Iff.rfl

/-- Atomic truth-set map `Ap → Set M.World` induced by `M.val`. -/
def valSet (M : S5KripkeModel.{u, v, w} A Ap) (p : Ap) : Set M.World :=
  {w | p ∈ M.val w}

@[simp, grind =] theorem mem_valSet_iff (M : S5KripkeModel.{u, v, w} A Ap) (p : Ap)
    (w : M.World) : w ∈ M.valSet p ↔ p ∈ M.val w := Iff.rfl

/-- Possible-worlds satisfaction relation $M, w \models \varphi$ for multi-agent epistemic logic,
delegated to `MultiModal.Formula.KripkeSatisfies`. -/
def satisfies (M : S5KripkeModel.{u, v, w} A Ap) (w : M.World)
    (φ : MultiModal.Formula A Ap) : Prop :=
  φ.KripkeSatisfies M.setRel M.valSet w

lemma satisfies_def (M : S5KripkeModel.{u, v, w} A Ap) (w : M.World)
    (φ : MultiModal.Formula A Ap) :
    M.satisfies w φ = φ.KripkeSatisfies M.setRel M.valSet w := satisfies.eq_def M w φ

@[simp, grind =] theorem satisfies_var_iff (M : S5KripkeModel.{u, v, w} A Ap) (w : M.World)
    (p : Ap) : M.satisfies w (.var p) ↔ p ∈ M.val w := Iff.rfl

@[simp, grind =] theorem satisfies_bot_iff (M : S5KripkeModel.{u, v, w} A Ap) (w : M.World) :
    M.satisfies w .bot ↔ False := Iff.rfl

@[simp, grind =] theorem satisfies_neg_iff (M : S5KripkeModel.{u, v, w} A Ap) (w : M.World)
    (φ : MultiModal.Formula A Ap) : M.satisfies w (.neg φ) ↔ ¬ M.satisfies w φ := Iff.rfl

@[simp, grind =] theorem satisfies_and_iff (M : S5KripkeModel.{u, v, w} A Ap) (w : M.World)
    (φ ψ : MultiModal.Formula A Ap) :
    M.satisfies w (.and φ ψ) ↔ M.satisfies w φ ∧ M.satisfies w ψ := Iff.rfl

/-- An agent $a$ knows $\varphi$ at world $w$ if and only if $\varphi$ holds at every world $w'$
indistinguishable from $w$ for agent $a$. -/
@[simp, grind =] theorem satisfies_box_iff (M : S5KripkeModel.{u, v, w} A Ap) (w : M.World)
    (a : A) (φ : MultiModal.Formula A Ap) :
    M.satisfies w (.box a φ) ↔ ∀ w' : M.World, M.rel a w w' → M.satisfies w' φ := Iff.rfl

@[simp, grind =] theorem satisfies_top_iff (M : S5KripkeModel.{u, v, w} A Ap) (w : M.World) :
    M.satisfies w .top ↔ True := MultiModal.Formula.kripkeSatisfies_top

@[simp, grind =] theorem satisfies_or_iff (M : S5KripkeModel.{u, v, w} A Ap) (w : M.World)
    (φ ψ : MultiModal.Formula A Ap) :
    M.satisfies w (.or φ ψ) ↔ M.satisfies w φ ∨ M.satisfies w ψ :=
  MultiModal.Formula.kripkeSatisfies_or

@[simp, grind =] theorem satisfies_imp_iff (M : S5KripkeModel.{u, v, w} A Ap) (w : M.World)
    (φ ψ : MultiModal.Formula A Ap) :
    M.satisfies w (.imp φ ψ) ↔ (M.satisfies w φ → M.satisfies w ψ) :=
  MultiModal.Formula.kripkeSatisfies_imp

@[simp, grind =] theorem satisfies_iff_iff (M : S5KripkeModel.{u, v, w} A Ap) (w : M.World)
    (φ ψ : MultiModal.Formula A Ap) :
    M.satisfies w (.iff φ ψ) ↔ (M.satisfies w φ ↔ M.satisfies w ψ) :=
  MultiModal.Formula.kripkeSatisfies_iff

@[simp, grind =] theorem satisfies_dia_iff (M : S5KripkeModel.{u, v, w} A Ap) (w : M.World)
    (a : A) (φ : MultiModal.Formula A Ap) :
    M.satisfies w (.dia a φ) ↔ ∃ w' : M.World, M.rel a w w' ∧ M.satisfies w' φ :=
  MultiModal.Formula.kripkeSatisfies_dia

@[simp, grind =] theorem satisfies_conjList_iff (M : S5KripkeModel.{u, v, w} A Ap) (w : M.World)
    (l : List (MultiModal.Formula A Ap)) :
    M.satisfies w (.conjList l) ↔ ∀ φ ∈ l, M.satisfies w φ :=
  MultiModal.Formula.kripkeSatisfies_conjList

@[simp, grind =] theorem satisfies_disjList_iff (M : S5KripkeModel.{u, v, w} A Ap) (w : M.World)
    (l : List (MultiModal.Formula A Ap)) :
    M.satisfies w (.disjList l) ↔ ∃ φ ∈ l, M.satisfies w φ :=
  MultiModal.Formula.kripkeSatisfies_disjList

end S5KripkeModel

/-! ### Section 1: Pure Simplicial Models -/

/-- A pure chromatic simplicial model of dimension $n$ over agent set `A` and atomic propositions
`Ap` consists of a vertex type `V`, a nonempty `AbstractSimplicialComplex V` pure of dimension $n$,
a coloring $\chi : V \to A$ injective on every simplex, and a vertex valuation
$\ell : V \to \mathcal{P}(\mathrm{Ap})$. -/
structure PureSimplicialModel (A : Type u) (Ap : Type w) (n : ℕ) :
    Type (max u (v + 1) w) where
  /-- The type of vertices (local views). -/
  V : Type v
  /-- The underlying abstract simplicial complex of compatible local views. -/
  complex : AbstractSimplicialComplex V
  /-- The simplicial complex has at least one simplex. -/
  nonempty_complex : complex.faces.Nonempty
  /-- Purity upper bound: every simplex has cardinality at most $n + 1$. -/
  card_le : ∀ σ ∈ complex, σ.card ≤ n + 1
  /-- Purity extension: every simplex is contained in a simplex of cardinality $n + 1$. -/
  pure_sub_facet : ∀ σ ∈ complex, ∃ w ∈ complex, σ ⊆ w ∧ w.card = n + 1
  /-- Chromatic coloring assigning an agent to each vertex. -/
  χ : V → A
  /-- Every simplex has vertices of pairwise distinct colors. -/
  chromatic : ∀ σ ∈ complex, Set.InjOn χ (σ : Set V)
  /-- Valuation assigning a set of atomic propositions to each vertex. -/
  ℓ : V → Set Ap

namespace PureSimplicialModel

variable {A : Type u} {Ap : Type w} {n : ℕ}

/-- Every face of `M.complex` is nonempty. -/
theorem nonempty_of_mem (M : PureSimplicialModel.{u, v, w} A Ap n) {σ : Finset M.V}
    (hσ : σ ∈ M.complex) : σ.Nonempty :=
  (M.complex.isRelLowerSet_faces hσ).1

/-- Downward closure of `M.complex`: every nonempty subset of a face is a face. -/
theorem downward_closed (M : PureSimplicialModel.{u, v, w} A Ap n) {σ τ : Finset M.V}
    (hσ : σ ∈ M.complex) (hτσ : τ ⊆ σ) (hτ : τ.Nonempty) : τ ∈ M.complex :=
  (M.complex.isRelLowerSet_faces hσ).2 hτσ hτ

/-- A facet (world) of a pure simplicial model is a maximal simplex under inclusion. -/
def IsFacet (M : PureSimplicialModel.{u, v, w} A Ap n) (w : Finset M.V) : Prop :=
  w ∈ M.complex ∧ ∀ σ ∈ M.complex, w ⊆ σ → σ = w

theorem isFacet_def (M : PureSimplicialModel.{u, v, w} A Ap n) (w : Finset M.V) :
    M.IsFacet w ↔ w ∈ M.complex ∧ ∀ σ ∈ M.complex, w ⊆ σ → σ = w :=
  ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩⟩

/-- In a pure simplicial model of dimension $n$, facets are the simplices of card $n + 1$. -/
theorem isFacet_iff_card (M : PureSimplicialModel.{u, v, w} A Ap n) (w : Finset M.V) :
    M.IsFacet w ↔ w ∈ M.complex ∧ w.card = n + 1 := by
  constructor
  · rintro ⟨hwS, hmax⟩
    rcases M.pure_sub_facet w hwS with ⟨w', hw'S, hww', hcard⟩
    exact ⟨hwS, (hmax w' hw'S hww') ▸ hcard⟩
  · rintro ⟨hwS, hcard⟩
    refine ⟨hwS, fun σ hσS hwσ => ?_⟩
    exact (Finset.eq_of_subset_of_card_le hwσ ((M.card_le σ hσS).trans hcard.symm.le)).symm

/-- The type of facets (possible worlds) of a pure simplicial model. -/
abbrev Facet (M : PureSimplicialModel.{u, v, w} A Ap n) : Type v :=
  {w : Finset M.V // M.IsFacet w}

/-- Every pure simplicial model has at least one facet. -/
theorem nonempty_facet (M : PureSimplicialModel.{u, v, w} A Ap n) : Nonempty M.Facet := by
  rcases M.nonempty_complex with ⟨σ, hσ⟩
  rcases M.pure_sub_facet σ hσ with ⟨w, hw, _, hcard⟩
  exact ⟨⟨w, (M.isFacet_iff_card w).2 ⟨hw, hcard⟩⟩⟩

/-- Two facets share an $a$-colored vertex if there is $v \in w \cap w'$ with $\chi(v) = a$. -/
def SharesAgentView (M : PureSimplicialModel.{u, v, w} A Ap n) (a : A) (w w' : M.Facet) : Prop :=
  ∃ v ∈ w.1, v ∈ w'.1 ∧ M.χ v = a

lemma sharesAgentView_def (M : PureSimplicialModel.{u, v, w} A Ap n) (a : A) (w w' : M.Facet) :
    M.SharesAgentView a w w' = (∃ v ∈ w.1, v ∈ w'.1 ∧ M.χ v = a) :=
  SharesAgentView.eq_def M a w w'

@[simp, grind =] theorem sharesAgentView_iff_mem_image (M : PureSimplicialModel.{u, v, w} A Ap n)
    (a : A) (w w' : M.Facet) :
    M.SharesAgentView a w w' ↔ a ∈ M.χ '' ((w.1 : Set M.V) ∩ (w'.1 : Set M.V)) := by
  simp only [SharesAgentView, Set.mem_image, Set.mem_inter_iff, Finset.mem_coe, and_assoc]

/-- Accessibility relation `SharesAgentView` packaged as a `SetRel`. -/
def sharesSetRel (M : PureSimplicialModel.{u, v, w} A Ap n) (a : A) : SetRel M.Facet M.Facet :=
  {p | M.SharesAgentView a p.1 p.2}

@[simp, grind =] theorem mem_sharesSetRel_iff (M : PureSimplicialModel.{u, v, w} A Ap n)
    (a : A) (w w' : M.Facet) :
    (w, w') ∈ M.sharesSetRel a ↔ M.SharesAgentView a w w' := Iff.rfl

/-- Atomic truth-set map on facets induced by vertex valuations. -/
def facetValSet (M : PureSimplicialModel.{u, v, w} A Ap n) (p : Ap) : Set M.Facet :=
  {w | ∃ v ∈ w.1, p ∈ M.ℓ v}

@[simp, grind =] theorem mem_facetValSet_iff (M : PureSimplicialModel.{u, v, w} A Ap n)
    (p : Ap) (w : M.Facet) :
    w ∈ M.facetValSet p ↔ ∃ v ∈ w.1, p ∈ M.ℓ v := Iff.rfl

/-- When $|A| = n + 1$, every agent $a \in A$ appears in every facet of `M`. -/
theorem exists_mem_facet_color [Fintype A] (hA : Fintype.card A = n + 1)
    (M : PureSimplicialModel.{u, v, w} A Ap n) (a : A) (w : M.Facet) :
    ∃ v ∈ w.1, M.χ v = a := by
  classical
  rcases (M.isFacet_iff_card w.1).1 w.2 with ⟨hwS, hwCard⟩
  have hInj : Set.InjOn M.χ (w.1 : Set M.V) := M.chromatic w.1 hwS
  have hImgCard : (w.1.image M.χ).card = Fintype.card A := by
    rw [Finset.card_image_of_injOn hInj, hwCard, hA]
  have haUniv : a ∈ (w.1.image M.χ) := by
    rw [Finset.eq_univ_of_card (w.1.image M.χ) hImgCard]
    exact Finset.mem_univ a
  exact Finset.mem_image.1 haUniv

/-- Symmetry of `SharesAgentView`. -/
theorem sharesAgentView_symm (M : PureSimplicialModel.{u, v, w} A Ap n) (a : A)
    {w w' : M.Facet} (h : M.SharesAgentView a w w') : M.SharesAgentView a w' w :=
  let ⟨v, hv, hv', hχ⟩ := h
  ⟨v, hv', hv, hχ⟩

/-- Transitivity of `SharesAgentView` (by injectivity of $\chi$ on every simplex). -/
theorem sharesAgentView_trans (M : PureSimplicialModel.{u, v, w} A Ap n) (a : A)
    {w₁ w₂ w₃ : M.Facet} (h₁₂ : M.SharesAgentView a w₁ w₂)
    (h₂₃ : M.SharesAgentView a w₂ w₃) : M.SharesAgentView a w₁ w₃ := by
  rcases h₁₂ with ⟨v₁, hv₁₁, hv₁₂, hχ₁⟩
  rcases h₂₃ with ⟨v₂, hv₂₂, hv₂₃, hχ₂⟩
  have hvEq : v₁ = v₂ := M.chromatic w₂.1 w₂.2.1 hv₁₂ hv₂₂ (hχ₁.trans hχ₂.symm)
  exact ⟨v₁, hv₁₁, hvEq ▸ hv₂₃, hχ₁⟩

/-- When $|A| = n + 1$, `SharesAgentView a` is an equivalence relation on facets. -/
theorem sharesAgentView_equivalence [Fintype A] (hA : Fintype.card A = n + 1)
    (M : PureSimplicialModel.{u, v, w} A Ap n) (a : A) :
    Equivalence (M.SharesAgentView a) where
  refl w := let ⟨v, hv, hχ⟩ := M.exists_mem_facet_color hA a w; ⟨v, hv, hv, hχ⟩
  symm := M.sharesAgentView_symm a
  trans := M.sharesAgentView_trans a

/-- Satisfaction of an epistemic formula at a facet (world) $w$ of a pure simplicial model,
delegated to `MultiModal.Formula.KripkeSatisfies`. -/
def satisfies (M : PureSimplicialModel.{u, v, w} A Ap n) (w : M.Facet)
    (φ : MultiModal.Formula A Ap) : Prop :=
  φ.KripkeSatisfies M.sharesSetRel M.facetValSet w

lemma satisfies_def (M : PureSimplicialModel.{u, v, w} A Ap n) (w : M.Facet)
    (φ : MultiModal.Formula A Ap) :
    M.satisfies w φ = φ.KripkeSatisfies M.sharesSetRel M.facetValSet w := satisfies.eq_def M w φ

@[simp, grind =] theorem satisfies_var_iff (M : PureSimplicialModel.{u, v, w} A Ap n)
    (w : M.Facet) (p : Ap) : M.satisfies w (.var p) ↔ ∃ v ∈ w.1, p ∈ M.ℓ v := Iff.rfl

@[simp, grind =] theorem satisfies_bot_iff (M : PureSimplicialModel.{u, v, w} A Ap n)
    (w : M.Facet) : M.satisfies w .bot ↔ False := Iff.rfl

@[simp, grind =] theorem satisfies_neg_iff (M : PureSimplicialModel.{u, v, w} A Ap n)
    (w : M.Facet) (φ : MultiModal.Formula A Ap) :
    M.satisfies w (.neg φ) ↔ ¬ M.satisfies w φ := Iff.rfl

@[simp, grind =] theorem satisfies_and_iff (M : PureSimplicialModel.{u, v, w} A Ap n)
    (w : M.Facet) (φ ψ : MultiModal.Formula A Ap) :
    M.satisfies w (.and φ ψ) ↔ M.satisfies w φ ∧ M.satisfies w ψ := Iff.rfl

/-- Simplicial knowledge characterization: $M, w \models K_a \varphi$ iff $M, w' \models \varphi$
for every world (facet) $w'$ such that $a \in \chi(w \cap w')$. -/
@[simp, grind =] theorem satisfies_box_iff (M : PureSimplicialModel.{u, v, w} A Ap n)
    (w : M.Facet) (a : A) (φ : MultiModal.Formula A Ap) :
    M.satisfies w (.box a φ) ↔
      ∀ w' : M.Facet, a ∈ M.χ '' ((w.1 : Set M.V) ∩ (w'.1 : Set M.V)) → M.satisfies w' φ := by
  simp [satisfies, sharesAgentView_iff_mem_image]

/-- Facet-sharing characterization of simplicial knowledge. -/
theorem satisfies_box_iff_sharesAgentView (M : PureSimplicialModel.{u, v, w} A Ap n)
    (w : M.Facet) (a : A) (φ : MultiModal.Formula A Ap) :
    M.satisfies w (.box a φ) ↔
      ∀ w' : M.Facet, M.SharesAgentView a w w' → M.satisfies w' φ := by
  simp only [satisfies_box_iff, sharesAgentView_iff_mem_image]

/-- Finset-intersection formulation of $a \in \chi(w \cap w')$. -/
theorem satisfies_box_iff_finsetInter [DecidableEq A]
    (M : PureSimplicialModel.{u, v, w} A Ap n) [DecidableEq M.V] (w : M.Facet) (a : A)
    (φ : MultiModal.Formula A Ap) :
    M.satisfies w (.box a φ) ↔
      ∀ w' : M.Facet, a ∈ (w.1 ∩ w'.1).image M.χ → M.satisfies w' φ := by
  rw [M.satisfies_box_iff]
  refine forall_congr' fun w' => imp_congr_left ?_
  simp only [Finset.mem_image, Finset.mem_inter, Set.mem_image, Set.mem_inter_iff,
    Finset.mem_coe, and_assoc]

@[simp, grind =] theorem satisfies_top_iff (M : PureSimplicialModel.{u, v, w} A Ap n)
    (w : M.Facet) : M.satisfies w .top ↔ True :=
  MultiModal.Formula.kripkeSatisfies_top

@[simp, grind =] theorem satisfies_or_iff (M : PureSimplicialModel.{u, v, w} A Ap n)
    (w : M.Facet) (φ ψ : MultiModal.Formula A Ap) :
    M.satisfies w (.or φ ψ) ↔ M.satisfies w φ ∨ M.satisfies w ψ :=
  MultiModal.Formula.kripkeSatisfies_or

@[simp, grind =] theorem satisfies_imp_iff (M : PureSimplicialModel.{u, v, w} A Ap n)
    (w : M.Facet) (φ ψ : MultiModal.Formula A Ap) :
    M.satisfies w (.imp φ ψ) ↔ (M.satisfies w φ → M.satisfies w ψ) :=
  MultiModal.Formula.kripkeSatisfies_imp

@[simp, grind =] theorem satisfies_iff_iff (M : PureSimplicialModel.{u, v, w} A Ap n)
    (w : M.Facet) (φ ψ : MultiModal.Formula A Ap) :
    M.satisfies w (.iff φ ψ) ↔ (M.satisfies w φ ↔ M.satisfies w ψ) :=
  MultiModal.Formula.kripkeSatisfies_iff

@[simp, grind =] theorem satisfies_dia_iff (M : PureSimplicialModel.{u, v, w} A Ap n)
    (w : M.Facet) (a : A) (φ : MultiModal.Formula A Ap) :
    M.satisfies w (.dia a φ) ↔ ∃ w' : M.Facet, M.SharesAgentView a w w' ∧ M.satisfies w' φ := by
  simp only [satisfies, MultiModal.Formula.kripkeSatisfies_dia, mem_sharesSetRel_iff]

@[simp, grind =] theorem satisfies_conjList_iff (M : PureSimplicialModel.{u, v, w} A Ap n)
    (w : M.Facet) (l : List (MultiModal.Formula A Ap)) :
    M.satisfies w (.conjList l) ↔ ∀ φ ∈ l, M.satisfies w φ :=
  MultiModal.Formula.kripkeSatisfies_conjList

@[simp, grind =] theorem satisfies_disjList_iff (M : PureSimplicialModel.{u, v, w} A Ap n)
    (w : M.Facet) (l : List (MultiModal.Formula A Ap)) :
    M.satisfies w (.disjList l) ↔ ∃ φ ∈ l, M.satisfies w φ :=
  MultiModal.Formula.kripkeSatisfies_disjList

/-- The $\mathsf{S5}$ Kripke model associated to a pure simplicial model when $|A| = n + 1$. -/
@[expose] def toS5KripkeModel [Fintype A] (hA : Fintype.card A = n + 1)
    (M : PureSimplicialModel.{u, v, w} A Ap n) : S5KripkeModel.{u, v, w} A Ap where
  World := M.Facet
  setRel a := {p | M.SharesAgentView a p.1 p.2}
  equiv := M.sharesAgentView_equivalence hA
  val w := {p : Ap | ∃ v ∈ w.1, p ∈ M.ℓ v}

@[simp, grind =] theorem toS5KripkeModel_world [Fintype A] (hA : Fintype.card A = n + 1)
    (M : PureSimplicialModel.{u, v, w} A Ap n) :
    (M.toS5KripkeModel hA).World = M.Facet := rfl

@[simp, grind =] theorem toS5KripkeModel_rel [Fintype A] (hA : Fintype.card A = n + 1)
    (M : PureSimplicialModel.{u, v, w} A Ap n) (a : A) (w w' : M.Facet) :
    (M.toS5KripkeModel hA).rel a w w' ↔ M.SharesAgentView a w w' := Iff.rfl

@[simp, grind =] theorem toS5KripkeModel_val [Fintype A] (hA : Fintype.card A = n + 1)
    (M : PureSimplicialModel.{u, v, w} A Ap n) (w : M.Facet) (p : Ap) :
    p ∈ (M.toS5KripkeModel hA).val w ↔ ∃ v ∈ w.1, p ∈ M.ℓ v := Iff.rfl

/-- Satisfaction in `(M.toS5KripkeModel hA)` coincides with simplicial satisfaction in `M`. -/
theorem toS5KripkeModel_satisfies_iff [Fintype A] (hA : Fintype.card A = n + 1)
    (M : PureSimplicialModel.{u, v, w} A Ap n) (w : M.Facet)
    (φ : MultiModal.Formula A Ap) :
    (M.toS5KripkeModel hA).satisfies w φ ↔ M.satisfies w φ := by
  induction φ generalizing w with
  | bot =>
    rw [S5KripkeModel.satisfies_bot_iff (M.toS5KripkeModel hA) w, satisfies_bot_iff]
  | var p =>
    rw [S5KripkeModel.satisfies_var_iff (M.toS5KripkeModel hA) w p, satisfies_var_iff,
      toS5KripkeModel_val]
  | neg φ ih =>
    rw [S5KripkeModel.satisfies_neg_iff (M.toS5KripkeModel hA) w φ, satisfies_neg_iff, ih w]
  | and φ ψ ih₁ ih₂ =>
    rw [S5KripkeModel.satisfies_and_iff (M.toS5KripkeModel hA) w φ ψ, satisfies_and_iff,
      ih₁ w, ih₂ w]
  | box a φ ih =>
    rw [S5KripkeModel.satisfies_box_iff (M.toS5KripkeModel hA) w a φ,
      satisfies_box_iff_sharesAgentView]
    exact forall₂_congr fun w' _ => ih w'

end PureSimplicialModel

/-! ### Section 1: Hypergraphs and Downward Closure -/

section HypergraphDownClosure

variable {V : Type u}

/-- A family of subsets of `V` is downward-closed if every subset of a member is a member. -/
def hypergraphIsDownwardClosed (S : Set (Set V)) : Prop :=
  ∀ e ∈ S, ∀ s ⊆ e, s ∈ S

lemma hypergraphIsDownwardClosed_def (S : Set (Set V)) :
    hypergraphIsDownwardClosed S = ∀ e ∈ S, ∀ s ⊆ e, s ∈ S :=
  hypergraphIsDownwardClosed.eq_def S

/-- A family of subsets of `V` is downward-closed for nonempty subsets if every nonempty subset of
a member is a member. -/
def hypergraphIsDownwardClosedNonempty (S : Set (Set V)) : Prop :=
  ∀ e ∈ S, ∀ s ⊆ e, s.Nonempty → s ∈ S

lemma hypergraphIsDownwardClosedNonempty_def (S : Set (Set V)) :
    hypergraphIsDownwardClosedNonempty S = ∀ e ∈ S, ∀ s ⊆ e, s.Nonempty → s ∈ S :=
  hypergraphIsDownwardClosedNonempty.eq_def S

/-- Every family that is downward-closed is also downward-closed for nonempty subsets. -/
theorem hypergraphIsDownwardClosed.nonempty {S : Set (Set V)}
    (h : hypergraphIsDownwardClosed S) : hypergraphIsDownwardClosedNonempty S :=
  fun e he s hse _ => h e he s hse

/-- The downward closure $\downarrow E = \{s \subseteq V \mid \exists e \in E, s \subseteq e\}$
of a Mathlib `Hypergraph V`. -/
def hypergraphDownClosure (H : Hypergraph V) : Set (Set V) :=
  {s : Set V | ∃ e ∈ H.edgeSet, s ⊆ e}

lemma hypergraphDownClosure_def (H : Hypergraph V) :
    hypergraphDownClosure H = {s : Set V | ∃ e ∈ H.edgeSet, s ⊆ e} :=
  hypergraphDownClosure.eq_def H

@[simp, grind =] theorem mem_hypergraphDownClosure_iff (H : Hypergraph V) (s : Set V) :
    s ∈ hypergraphDownClosure H ↔ ∃ e ∈ H.edgeSet, s ⊆ e := Iff.rfl

/-- Every hyperedge of `H` belongs to its downward closure $\downarrow E$. -/
theorem edgeSet_subset_hypergraphDownClosure (H : Hypergraph V) :
    H.edgeSet ⊆ hypergraphDownClosure H :=
  fun e he => ⟨e, he, Set.Subset.rfl⟩

/-- The downward closure $\downarrow E$ of any `Hypergraph V` is downward-closed. -/
theorem isDownwardClosed_hypergraphDownClosure (H : Hypergraph V) :
    hypergraphIsDownwardClosed (hypergraphDownClosure H) := by
  rintro s ⟨e, he, hse⟩ t hts
  exact ⟨e, he, hts.trans hse⟩

/-- The downward-closed `Hypergraph V` associated with $(V, E)$, namely $(V, \downarrow E)$. -/
def hypergraphDownClosureHypergraph (H : Hypergraph V) : Hypergraph V where
  vertexSet := H.vertexSet
  edgeSet := hypergraphDownClosure H
  subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, he, hse⟩ =>
    hse.trans (H.subset_vertexSet_of_mem_edgeSet he)

@[simp, grind =] theorem hypergraphDownClosureHypergraph_vertexSet (H : Hypergraph V) :
    (hypergraphDownClosureHypergraph H).vertexSet = H.vertexSet := by
  rw [hypergraphDownClosureHypergraph.eq_def]

@[simp, grind =] theorem hypergraphDownClosureHypergraph_edgeSet (H : Hypergraph V) :
    (hypergraphDownClosureHypergraph H).edgeSet = hypergraphDownClosure H := by
  rw [hypergraphDownClosureHypergraph.eq_def]

/-- The pre-abstract simplicial complex $(V, \downarrow E)$ obtained from the finite nonempty
subsets of hyperedges of a Mathlib `Hypergraph V`. -/
def hypergraphSimplicialComplex (H : Hypergraph V) : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ ∃ e ∈ H.edgeSet, (σ : Set V) ⊆ e}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, e, he, hσe⟩
    exact ⟨hσ, fun τ hτσ hτ => ⟨hτ, e, he, (Finset.coe_subset.2 hτσ).trans hσe⟩⟩

@[simp, grind =] theorem mem_hypergraphSimplicialComplex_iff (H : Hypergraph V) (σ : Finset V) :
    σ ∈ hypergraphSimplicialComplex H ↔ σ.Nonempty ∧ ∃ e ∈ H.edgeSet, (σ : Set V) ⊆ e :=
  Iff.rfl

end HypergraphDownClosure

end Papers.arxiv_2308_00477
