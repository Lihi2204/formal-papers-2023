module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William H. Wheeler, "Unlimited Category
   Theories for Mathematics are Inconsistent: A Discussion of Michael Ernst's "The Prospects for
   Unlimited Category Theory: Doing What Remains to be Done"", arXiv:2301.10952,
   https://arxiv.org/abs/2301.10952v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Order
public import Papers.arxiv_2301_10952.RGraphTopos

/-!
# Lawvere's Diagonal Argument, Exponential Tournaments, and the Unlimited RGraph Contradiction

This module formalizes Subsection 2.4 of William H. Wheeler's paper
*Unlimited Category Theories for Mathematics are Inconsistent* (`arXiv:2301.10952v1`) in Lean with
standard axioms, establishing the Ernst–Wheeler diagonal contradiction against any reflexive
directed graph $U$ in `RGraph.{u}` that represents all objects and morphisms of `RGraph.{u}`.

## Main declarations

- `Papers.arxiv_2301_10952.graphK2`, `Papers.arxiv_2301_10952.vert1`,
  `Papers.arxiv_2301_10952.vert2`, `Papers.arxiv_2301_10952.graphK2EdgeEquivFin4`,
  `Papers.arxiv_2301_10952.isComplete_graphK2`,
  `Papers.arxiv_2301_10952.not_isTournament_graphK2`,
  `Papers.arxiv_2301_10952.not_isDiscrete_graphK2`,
  `Papers.arxiv_2301_10952.homGraphK2Equiv`: the complete two-vertex, four-edge rgraph $K_2$ and
  its morphism classification by Boolean vertex labelings.
- `Papers.arxiv_2301_10952.IsOntoForGlobalElementsOf`,
  `Papers.arxiv_2301_10952.isOntoForGlobalElementsOf_def`,
  `Papers.arxiv_2301_10952.isOntoForGlobalElementsOf_iff_of_iso`,
  `Papers.arxiv_2301_10952.isOntoForGlobalElementsOf_iff_of_isTerminal`,
  `Papers.arxiv_2301_10952.IsOntoForGlobalElements`,
  `Papers.arxiv_2301_10952.isOntoForGlobalElements_def`,
  `Papers.arxiv_2301_10952.isOntoForGlobalElements_iff_isOntoForGlobalElementsOf`,
  `Papers.arxiv_2301_10952.isOntoForGlobalElements_rgraph_iff`: surjectivity on global elements
  and its equivalence with vertex surjectivity in `RGraph.{u}`.
- `Papers.arxiv_2301_10952.lawvere_no_onto_global_elements_cartesianClosed`,
  `Papers.arxiv_2301_10952.lawvere_no_onto_global_elements_of_isLeftAdjoint_prod`,
  `Papers.arxiv_2301_10952.lawvere_topos_no_onto_global_elements`,
  `Papers.arxiv_2301_10952.swapK2`,
  `Papers.arxiv_2301_10952.swapK2_no_fixed_globalElement`,
  `Papers.arxiv_2301_10952.swapK2_no_fixed_top_globalElement`,
  `Papers.arxiv_2301_10952.no_onto_global_elements_exp_graphK2`: Lawvere's fixed-point / diagonal
  obstruction in Cartesian closed categories and elementary topoi, together with its specialization
  to the vertex-swapping involution $p_{K_2} : K_2 \to K_2$.
- `Papers.arxiv_2301_10952.exponentialCompleteness`,
  `Papers.arxiv_2301_10952.isComplete_expRGraph_graphK2`,
  `Papers.arxiv_2301_10952.uniqueCompleteEdge`,
  `Papers.arxiv_2301_10952.completeRGraphHomOfObj`,
  `Papers.arxiv_2301_10952.Subrgraph`,
  `Papers.arxiv_2301_10952.closedInitialTournament`,
  `Papers.arxiv_2301_10952.isTournament_closedInitialTournament`,
  `Papers.arxiv_2301_10952.closedInitialTournament_not_iso`,
  `Papers.arxiv_2301_10952.tournamentSubrgraph`,
  `Papers.arxiv_2301_10952.tournament_lemma`,
  `Papers.arxiv_2301_10952.strengthenedTournamentMap`,
  `Papers.arxiv_2301_10952.strengthenedTournament`: completeness of exponential rgraphs $G^H$
  with complete codomain, sub-rgraphs, pairwise non-isomorphic closed-initial-segment tournament
  sub-rgraphs via `WellOrderingRel`, and the injective reflexive-quiver embedding into
  `rgraphAsRGraph`.
- `Papers.arxiv_2301_10952.RepresentsAllRGraphs`,
  `Papers.arxiv_2301_10952.exists_onto_global_elements_of_representsAllRGraphs`,
  `Papers.arxiv_2301_10952.theContradiction`,
  `Papers.arxiv_2301_10952.not_exists_representsAllRGraphs`: the piecewise retraction morphism
  $F : U \to K_2^U$ onto for global elements under an unlimited representation hypothesis on $U$,
  the resulting conjunction $(\neg \varphi) \wedge \varphi$, and the nonexistence of any universal
  representing rgraph $U$ in `RGraph.{u}`.

## Source correspondence

- `Ernst.tex`, Subsection 2.4:
  - Definition 2.17: `graphK2`, `vert1`, `vert2`, `vert1_ne_vert2`, `loopK2One`, `loopK2Two`,
    `edgeK2OneTwo`, `edgeK2TwoOne`, `graphK2EdgeEquivFin4`, `isComplete_graphK2`,
    `not_isTournament_graphK2`, `not_isDiscrete_graphK2`, `homGraphK2Equiv`.
  - Step 1 and Lawvere's theorem (Theorem 2.19): `IsOntoForGlobalElementsOf`,
    `IsOntoForGlobalElements`, `isOntoForGlobalElements_rgraph_iff`,
    `lawvere_no_onto_global_elements_cartesianClosed`,
    `lawvere_no_onto_global_elements_of_isLeftAdjoint_prod`,
    `lawvere_topos_no_onto_global_elements`, `swapK2`, `swapK2_no_fixed_globalElement`,
    `swapK2_no_fixed_top_globalElement`, `no_onto_global_elements_exp_graphK2`.
  - Lemma 2.20: `exponentialCompleteness`, `isComplete_expRGraph_graphK2`,
    `uniqueCompleteEdge`, `uniqueCompleteEdge_eq`, `uniqueCompleteEdge_self`,
    `completeRGraphHomOfObj`.
  - Lemma 2.21: `Subrgraph`, `Subrgraph.toRGraph`, `Subrgraph.incl`,
    `closedInitialTournament`, `isTournament_closedInitialTournament`,
    `closedInitialTournament_not_iso`, `closedInitialTournament_injective`,
    `tournamentSubrgraph`, `isTournament_tournamentSubrgraph`, `tournamentSubrgraph_not_iso`,
    `tournamentSubrgraph_injective`, `tournament_lemma`.
  - Lemma 2.22: `constRGraphHom`, `strengthenedTournamentMap`,
    `strengthenedTournamentMap_obj`, `strengthenedTournamentMap_not_iso`,
    `strengthenedTournamentMap_injective`, `strengthenedTournament`.
  - Theorem 2.18: `RepresentsAllRGraphs`, `retractCompleteRGraphHom`,
    `exists_onto_global_elements_of_representsAllRGraphs`, `theContradiction`,
    `not_exists_representsAllRGraphs`.

## Formalization Notes

None.
-/

public section

universe u v₁ u₁

namespace Papers.arxiv_2301_10952

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ### 1. The Complete Two-Vertex RGraph $K_2$ -/

/-- The complete two-vertex reflexive directed graph $K_2$, having vertices `vert1` (`false`) and
`vert2` (`true`) and a unique directed edge between every ordered pair of vertices. -/
@[expose]
def graphK2 : RGraph.{u} :=
  ⟨ULift.{u} Bool, { Hom := fun _ _ ↦ PUnit.{u + 1}, id := fun _ ↦ PUnit.unit }⟩

/-- First vertex $\mathcal{1}$ of `graphK2`. -/
@[expose]
def vert1 : graphK2.{u} := ULift.up false

/-- Second vertex $\mathcal{2}$ of `graphK2`. -/
@[expose]
def vert2 : graphK2.{u} := ULift.up true

/-- The two vertices `vert1` and `vert2` of `graphK2` are distinct. -/
theorem vert1_ne_vert2 : (vert1.{u} : graphK2.{u}) ≠ vert2.{u} :=
  fun h ↦ Bool.noConfusion (ULift.up.inj h)

/-- Every vertex of `graphK2` is either `vert1` or `vert2`. -/
theorem graphK2_vert_cases (v : graphK2.{u}) : v = vert1 ∨ v = vert2 := by
  rcases v with ⟨false | true⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Between any two vertices of `graphK2` there is a unique directed edge. -/
scoped instance instUniqueGraphK2Hom (x y : graphK2.{u}) : Unique (x ⟶ y) where
  default := PUnit.unit
  uniq := by intro e; rcases e with ⟨⟩; rfl

/-- The distinguished loop edge $l_{\mathcal{1}} : \mathcal{1} \to \mathcal{1}$ in `graphK2`. -/
@[expose]
def loopK2One : (vert1.{u} ⟶ vert1.{u}) := PUnit.unit

/-- The distinguished loop edge $l_{\mathcal{2}} : \mathcal{2} \to \mathcal{2}$ in `graphK2`. -/
@[expose]
def loopK2Two : (vert2.{u} ⟶ vert2.{u}) := PUnit.unit

/-- The unique directed edge $\mathcal{1} \to \mathcal{2}$ in `graphK2`. -/
@[expose]
def edgeK2OneTwo : (vert1.{u} ⟶ vert2.{u}) := PUnit.unit

/-- The unique directed edge $\mathcal{2} \to \mathcal{1}$ in `graphK2`. -/
@[expose]
def edgeK2TwoOne : (vert2.{u} ⟶ vert1.{u}) := PUnit.unit

/-- `loopK2One` coincides with the reflexive quiver identity loop `𝟙rq vert1`. -/
@[simp, grind =]
theorem loopK2One_eq_id : (loopK2One.{u} : vert1.{u} ⟶ vert1.{u}) = 𝟙rq vert1.{u} := rfl

/-- `loopK2Two` coincides with the reflexive quiver identity loop `𝟙rq vert2`. -/
@[simp, grind =]
theorem loopK2Two_eq_id : (loopK2Two.{u} : vert2.{u} ⟶ vert2.{u}) = 𝟙rq vert2.{u} := rfl

/-- Explicit bijection `RGraphEdge graphK2 ≃ ULift.{u} (Fin 4)` enumerating the four directed edges
`loopK2One`, `loopK2Two`, `edgeK2OneTwo`, and `edgeK2TwoOne` of `graphK2`. -/
def graphK2EdgeEquivFin4 : RGraphEdge graphK2.{u} ≃ ULift.{u} (Fin 4) where
  toFun
    | ⟨⟨false⟩, ⟨false⟩, ⟨⟩⟩ => ULift.up 0
    | ⟨⟨true⟩, ⟨true⟩, ⟨⟩⟩ => ULift.up 1
    | ⟨⟨false⟩, ⟨true⟩, ⟨⟩⟩ => ULift.up 2
    | ⟨⟨true⟩, ⟨false⟩, ⟨⟩⟩ => ULift.up 3
  invFun
    | ⟨⟨0, _⟩⟩ => ⟨vert1, vert1, loopK2One⟩
    | ⟨⟨1, _⟩⟩ => ⟨vert2, vert2, loopK2Two⟩
    | ⟨⟨2, _⟩⟩ => ⟨vert1, vert2, edgeK2OneTwo⟩
    | ⟨⟨3, _⟩⟩ => ⟨vert2, vert1, edgeK2TwoOne⟩
  left_inv := by
    rintro ⟨⟨false | true⟩, ⟨false | true⟩, ⟨⟩⟩ <;> rfl
  right_inv := by
    intro ⟨⟨i, hi⟩⟩
    match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- The two-vertex rgraph `graphK2` is complete. -/
theorem isComplete_graphK2 : IsComplete graphK2.{u} :=
  (isComplete_def graphK2.{u}).mpr fun x y ↦ ⟨inferInstanceAs (Unique (x ⟶ y))⟩

/-- The complete two-vertex rgraph `graphK2` is not a tournament because both `edgeK2OneTwo` and
`edgeK2TwoOne` connect the distinct vertices `vert1` and `vert2`. -/
theorem not_isTournament_graphK2 : ¬ IsTournament graphK2.{u} := by
  rw [isTournament_iff]
  rintro ⟨_, hdist⟩
  rcases hdist vert1 vert2 vert1_ne_vert2 with ⟨_, hempty⟩ | ⟨hempty, _⟩
  · exact hempty.false edgeK2TwoOne
  · exact hempty.false edgeK2OneTwo

/-- The complete two-vertex rgraph `graphK2` is not discrete because `edgeK2OneTwo` connects
`vert1 ≠ vert2`. -/
theorem not_isDiscrete_graphK2 : ¬ IsDiscrete graphK2.{u} :=
  fun hD ↦ vert1_ne_vert2 (hD.eq_of_hom edgeK2OneTwo)

/-- Canonical equivalence `(G ⟶ graphK2) ≃ (G → Bool)` identifying rgraph morphisms into $K_2$ with
arbitrary Boolean labelings of the vertices of `G`. -/
@[expose]
def homGraphK2Equiv (G : RGraph.{u}) : (G ⟶ graphK2.{u}) ≃ (G → Bool) where
  toFun M v := (M.obj v).down
  invFun f :=
    { obj := fun v ↦ ULift.up (f v)
      map := fun _ ↦ PUnit.unit
      map_id := by intro _; rfl }
  left_inv := by
    intro M
    exact ReflPrefunctor.ext' (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  right_inv := by
    intro _
    rfl

/-- Evaluating `homGraphK2Equiv G` on `M : G ⟶ graphK2` at `v : G` extracts `(M.obj v).down`. -/
@[simp, grind =]
theorem homGraphK2Equiv_apply (G : RGraph.{u}) (M : G ⟶ graphK2.{u}) (v : G) :
    homGraphK2Equiv G M v = (M.obj v).down := rfl

/-- The inverse of `homGraphK2Equiv G` acts on vertices by `v ↦ ULift.up (f v)`. -/
@[simp, grind =]
theorem homGraphK2Equiv_symm_obj (G : RGraph.{u}) (f : G → Bool) (v : G) :
    ((homGraphK2Equiv G).symm f).obj v = ULift.up (f v) := rfl

/-! ### 2. Global-Element Surjectivity ("Onto for Global Elements") -/

/-- A morphism `F : X ⟶ Y` in a category `C` is *onto for global elements relative to `T`* if every
morphism `g : T ⟶ Y` factors through `F` as `x ≫ F = g` for some `x : T ⟶ X`. -/
def IsOntoForGlobalElementsOf {C : Type u₁} [Category.{v₁} C] (T : C) {X Y : C} (F : X ⟶ Y) :
    Prop :=
  ∀ g : T ⟶ Y, ∃ x : T ⟶ X, x ≫ F = g

/-- Definitional unfolding of `IsOntoForGlobalElementsOf T F`. -/
theorem isOntoForGlobalElementsOf_def {C : Type u₁} [Category.{v₁} C] (T : C) {X Y : C}
    (F : X ⟶ Y) :
    IsOntoForGlobalElementsOf T F ↔ ∀ g : T ⟶ Y, ∃ x : T ⟶ X, x ≫ F = g := Iff.rfl

/-- Invariance of `IsOntoForGlobalElementsOf` under isomorphism of the reference object `T`. -/
theorem isOntoForGlobalElementsOf_iff_of_iso {C : Type u₁} [Category.{v₁} C] {T₁ T₂ X Y : C}
    (e : T₁ ≅ T₂) (F : X ⟶ Y) :
    IsOntoForGlobalElementsOf T₁ F ↔ IsOntoForGlobalElementsOf T₂ F := by
  constructor
  · intro h₁ g
    obtain ⟨x₁, hx₁⟩ := h₁ (e.hom ≫ g)
    exact ⟨e.inv ≫ x₁, by rw [Category.assoc, hx₁, Iso.inv_hom_id_assoc]⟩
  · intro h₂ g
    obtain ⟨x₂, hx₂⟩ := h₂ (e.inv ≫ g)
    exact ⟨e.hom ≫ x₂, by rw [Category.assoc, hx₂, Iso.hom_inv_id_assoc]⟩

/-- Any two terminal objects `T₁` and `T₂` of `C` induce equivalent global-element surjectivity
predicates. -/
theorem isOntoForGlobalElementsOf_iff_of_isTerminal {C : Type u₁} [Category.{v₁} C]
    {T₁ T₂ X Y : C} (hT₁ : Limits.IsTerminal T₁) (hT₂ : Limits.IsTerminal T₂) (F : X ⟶ Y) :
    IsOntoForGlobalElementsOf T₁ F ↔ IsOntoForGlobalElementsOf T₂ F :=
  isOntoForGlobalElementsOf_iff_of_iso (hT₁.uniqueUpToIso hT₂) F

/-- A morphism `F : X ⟶ Y` in a category `C` with a terminal object `⊤_ C` is *onto for global
elements* if every global element `g : ⊤_ C ⟶ Y` lifts to a global element `x : ⊤_ C ⟶ X` satisfying
`x ≫ F = g`. -/
def IsOntoForGlobalElements {C : Type u₁} [Category.{v₁} C] [Limits.HasTerminal C] {X Y : C}
    (F : X ⟶ Y) : Prop :=
  ∀ g : ⊤_ C ⟶ Y, ∃ x : ⊤_ C ⟶ X, x ≫ F = g

/-- Definitional unfolding of `IsOntoForGlobalElements F`. -/
theorem isOntoForGlobalElements_def {C : Type u₁} [Category.{v₁} C] [Limits.HasTerminal C]
    {X Y : C} (F : X ⟶ Y) :
    IsOntoForGlobalElements F ↔ ∀ g : ⊤_ C ⟶ Y, ∃ x : ⊤_ C ⟶ X, x ≫ F = g := Iff.rfl

/-- Equivalence between `IsOntoForGlobalElements F` (using `⊤_ C`) and
`IsOntoForGlobalElementsOf T F` for any chosen terminal object `T`. -/
theorem isOntoForGlobalElements_iff_isOntoForGlobalElementsOf {C : Type u₁} [Category.{v₁} C]
    [Limits.HasTerminal C] {T X Y : C} (hT : Limits.IsTerminal T) (F : X ⟶ Y) :
    IsOntoForGlobalElements F ↔ IsOntoForGlobalElementsOf T F :=
  isOntoForGlobalElementsOf_iff_of_isTerminal Limits.terminalIsTerminal hT F

/-- Relative to `terminalRGraph`, an rgraph morphism `F : X ⟶ Y` is onto for global elements if and
only if its vertex map `F.obj : X → Y` is surjective. -/
theorem isOntoForGlobalElementsOf_terminalRGraph_iff {X Y : RGraph.{u}} (F : X ⟶ Y) :
    IsOntoForGlobalElementsOf terminalRGraph.{u} F ↔ Function.Surjective F.obj := by
  constructor
  · intro hF y
    obtain ⟨x, hx⟩ := hF (globalElementOfVertex y)
    exact ⟨x.obj bangOne, ReflPrefunctor.congr_obj hx bangOne⟩
  · intro hsurj g
    obtain ⟨v, hv⟩ := hsurj (g.obj bangOne)
    refine ⟨globalElementOfVertex v, ?_⟩
    rw [globalElementOfVertex_comp, hv]
    exact (globalElementEquiv Y).left_inv g

/-- An rgraph morphism `F : X ⟶ Y` in `RGraph.{u}` is onto for global elements if and only if its
vertex map `F.obj : X → Y` is surjective. -/
theorem isOntoForGlobalElements_rgraph_iff {X Y : RGraph.{u}} (F : X ⟶ Y) :
    IsOntoForGlobalElements F ↔ Function.Surjective F.obj :=
  (isOntoForGlobalElements_iff_isOntoForGlobalElementsOf isTerminalTerminalRGraph F).trans
    (isOntoForGlobalElementsOf_terminalRGraph_iff F)

/-! ### 3. Step 1: Lawvere's Diagonal Theorem and Fixed-Point-Free Permutation of $K_2$ -/

/-- Lawvere's diagonal theorem in any Cartesian closed category `C`: if `B : C` admits an
endomorphism `f : B ⟶ B` having no fixed global element `b : 𝟙_ C ⟶ B`, then for every object
`A : C` there is no morphism `F : A ⟶ (ihom A).obj B` onto for global elements relative to
`𝟙_ C`. -/
theorem lawvere_no_onto_global_elements_cartesianClosed {C : Type u₁} [Category.{v₁} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] {B : C}
    (hf : ∃ f : B ⟶ B, ∀ b : 𝟙_ C ⟶ B, b ≫ f ≠ b) (A : C) :
    ¬ ∃ F : A ⟶ (CategoryTheory.ihom A).obj B, IsOntoForGlobalElementsOf (𝟙_ C) F := by
  obtain ⟨f, hbf⟩ := hf
  rintro ⟨F, hF⟩
  let d : A ⊗ 𝟙_ C ⟶ B :=
    CartesianMonoidalCategory.fst A (𝟙_ C) ≫
      CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A) ≫
      MonoidalClosed.uncurry F ≫ f
  let g : 𝟙_ C ⟶ (CategoryTheory.ihom A).obj B := MonoidalClosed.curry d
  obtain ⟨a, ha⟩ := hF g
  have hu : (A ◁ a) ≫ MonoidalClosed.uncurry F = d := by
    rw [← MonoidalClosed.uncurry_natural_left, ha, MonoidalClosed.uncurry_curry]
  let b : 𝟙_ C ⟶ B := CartesianMonoidalCategory.lift a a ≫ MonoidalClosed.uncurry F
  have hp := CartesianMonoidalCategory.lift a (𝟙 (𝟙_ C)) ≫= hu
  have hlhs :
      CartesianMonoidalCategory.lift a (𝟙 (𝟙_ C)) ≫ (A ◁ a) ≫ MonoidalClosed.uncurry F = b := by
    rw [CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.id_comp]
  have hrhs : CartesianMonoidalCategory.lift a (𝟙 (𝟙_ C)) ≫ d = b ≫ f := by
    dsimp only [d, b]
    rw [CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.comp_lift_assoc,
      Category.comp_id, Category.assoc]
  exact hbf b (hrhs.symm.trans (hp.symm.trans hlhs))

/-- Lawvere's diagonal theorem in any category `C` with finite products whose binary product
functors `Limits.prod.functor.obj X` are left adjoints: if `B : C` admits an endomorphism
`f : B ⟶ B` with no fixed global element `b : ⊤_ C ⟶ B`, then for every `A : C` no morphism
`F : A ⟶ ((Limits.prod.functor.obj A).rightAdjoint).obj B` is onto for global elements. -/
theorem lawvere_no_onto_global_elements_of_isLeftAdjoint_prod {C : Type u₁} [Category.{v₁} C]
    [Limits.HasFiniteProducts C] [∀ X : C, (Limits.prod.functor.obj X).IsLeftAdjoint] {B : C}
    (hf : ∃ f : B ⟶ B, ∀ b : ⊤_ C ⟶ B, b ≫ f ≠ b) (A : C) :
    ¬ ∃ F : A ⟶ ((Limits.prod.functor.obj A).rightAdjoint).obj B, IsOntoForGlobalElements F := by
  obtain ⟨f, hbf⟩ := hf
  rintro ⟨F, hF⟩
  let adj : Limits.prod.functor.obj A ⊣ (Limits.prod.functor.obj A).rightAdjoint :=
    Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj A)
  let uF : Limits.prod A A ⟶ B := (adj.homEquiv A B).symm F
  let d : Limits.prod A (⊤_ C) ⟶ B :=
    Limits.prod.fst ≫ Limits.prod.lift (𝟙 A) (𝟙 A) ≫ uF ≫ f
  let g : ⊤_ C ⟶ ((Limits.prod.functor.obj A).rightAdjoint).obj B := adj.homEquiv (⊤_ C) B d
  obtain ⟨a, ha⟩ := hF g
  have hu : Limits.prod.map (𝟙 A) a ≫ uF = d := by
    change (Limits.prod.functor.obj A).map a ≫ (adj.homEquiv A B).symm F = d
    rw [← adj.homEquiv_naturality_left_symm, ha, Equiv.symm_apply_apply]
  let b : ⊤_ C ⟶ B := Limits.prod.lift a a ≫ uF
  have hp := Limits.prod.lift a (𝟙 (⊤_ C)) ≫= hu
  have hlhs : Limits.prod.lift a (𝟙 (⊤_ C)) ≫ Limits.prod.map (𝟙 A) a ≫ uF = b := by
    rw [Limits.prod.lift_map_assoc, Category.comp_id, Category.id_comp]
  have hrhs : Limits.prod.lift a (𝟙 (⊤_ C)) ≫ d = b ≫ f := by
    dsimp only [d, b]
    rw [Limits.prod.lift_fst_assoc, Limits.prod.comp_lift_assoc, Category.comp_id, Category.assoc]
  exact hbf b (hrhs.symm.trans (hp.symm.trans hlhs))

/-- Lawvere's diagonal theorem in any Lawvere–Tierney elementary topos `C`: if `B : C` admits an
endomorphism `f : B ⟶ B` satisfying `b ≫ f ≠ b` for every global element `b : ⊤_ C ⟶ B`, then for
no object `A : C` does there exist a morphism
`F : A ⟶ ((Limits.prod.functor.obj A).rightAdjoint).obj B` onto for global elements. -/
theorem lawvere_topos_no_onto_global_elements {C : Type u₁} [Category.{v₁} C]
    [CategoryTheory.IsElementaryTopos C] {B : C}
    (hf : ∃ f : B ⟶ B, ∀ b : ⊤_ C ⟶ B, b ≫ f ≠ b) (A : C) :
    ¬ ∃ F : A ⟶ ((Limits.prod.functor.obj A).rightAdjoint).obj B, IsOntoForGlobalElements F :=
  lawvere_no_onto_global_elements_of_isLeftAdjoint_prod hf A

/-- The vertex-permuting rgraph morphism $p_{K_2} : K_2 \to K_2$ swapping `vert1` and `vert2`. -/
@[expose]
def swapK2 : graphK2.{u} ⟶ graphK2.{u} where
  obj b := ULift.up (!b.down)
  map _ := PUnit.unit
  map_id _ := by rfl

/-- `swapK2` maps `vert1` to `vert2`. -/
@[simp, grind =]
theorem swapK2_obj_vert1 : swapK2.{u}.obj vert1.{u} = vert2.{u} := rfl

/-- `swapK2` maps `vert2` to `vert1`. -/
@[simp, grind =]
theorem swapK2_obj_vert2 : swapK2.{u}.obj vert2.{u} = vert1.{u} := rfl

/-- `swapK2` is an involution on `graphK2`. -/
@[simp, grind =]
theorem swapK2_comp_swapK2 : swapK2.{u} ≫ swapK2.{u} = 𝟙 graphK2.{u} := by
  refine ReflPrefunctor.ext' (fun v ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  rcases graphK2_vert_cases v with rfl | rfl <;> rfl

/-- No global element `b : terminalRGraph ⟶ graphK2` is fixed by `swapK2`. -/
theorem swapK2_no_fixed_globalElement :
    ∀ b : terminalRGraph.{u} ⟶ graphK2.{u}, b ≫ swapK2.{u} ≠ b := by
  intro b hb
  have h := ReflPrefunctor.congr_obj hb bangOne
  change swapK2.obj (b.obj bangOne) = b.obj bangOne at h
  rcases graphK2_vert_cases (b.obj bangOne) with hv | hv
  · rw [hv, swapK2_obj_vert1] at h
    exact vert1_ne_vert2 h.symm
  · rw [hv, swapK2_obj_vert2] at h
    exact vert1_ne_vert2 h

/-- No global element `b : ⊤_ RGraph ⟶ graphK2` from the categorical terminal rgraph is fixed by
`swapK2`. -/
theorem swapK2_no_fixed_top_globalElement :
    ∀ b : ⊤_ RGraph.{u} ⟶ graphK2.{u}, b ≫ swapK2.{u} ≠ b := by
  intro b hb
  let e : terminalRGraph.{u} ≅ ⊤_ RGraph.{u} :=
    isTerminalTerminalRGraph.uniqueUpToIso Limits.terminalIsTerminal
  exact swapK2_no_fixed_globalElement (e.hom ≫ b) (by rw [Category.assoc, hb])

/-- For every rgraph `A`, there is no rgraph morphism `F : A ⟶ expRGraph A graphK2` that is onto
for global elements. -/
theorem no_onto_global_elements_exp_graphK2 (A : RGraph.{u}) :
    ¬ ∃ F : A ⟶ expRGraph A graphK2.{u}, IsOntoForGlobalElements F := by
  rintro ⟨F, hF⟩
  have hF' : IsOntoForGlobalElementsOf (𝟙_ RGraph.{u}) F := by
    rw [rgraph_tensorUnit_def]
    exact (isOntoForGlobalElements_iff_isOntoForGlobalElementsOf isTerminalTerminalRGraph F).mp hF
  exact lawvere_no_onto_global_elements_cartesianClosed (C := RGraph.{u}) (B := graphK2.{u})
    ⟨swapK2, by rw [rgraph_tensorUnit_def]; exact swapK2_no_fixed_globalElement⟩ A ⟨F, hF'⟩

/-- Specialization of `lawvere_topos_no_onto_global_elements` to the elementary topos `RGraph.{u}`
and `graphK2`. -/
theorem no_onto_global_elements_rightAdjoint_graphK2 (A : RGraph.{u}) :
    ¬ ∃ F : A ⟶ ((Limits.prod.functor.obj A).rightAdjoint).obj graphK2.{u},
      IsOntoForGlobalElements F :=
  lawvere_topos_no_onto_global_elements ⟨swapK2, swapK2_no_fixed_top_globalElement⟩ A

/-! ### 4. Step 2: Exponential Completeness, Sub-RGraphs, and Closed-Initial-Segment Tournaments -/

/-- If `G` is a complete rgraph, then the exponential rgraph `expRGraph H G` ($G^H$) is complete
for every rgraph `H`. -/
theorem exponentialCompleteness {G H : RGraph.{u}} (hG : IsComplete G) :
    IsComplete (expRGraph H G) := by
  rw [isComplete_def] at hG ⊢
  intro f g
  exact ⟨{ default := fun ⦃x y : H⦄ _ ↦ (hG (f.obj x) (g.obj y)).some.default
           uniq := fun η ↦ funext fun x ↦ funext fun y ↦ funext fun e ↦
             (hG (f.obj x) (g.obj y)).some.uniq (η e) }⟩

/-- For every rgraph `G`, the exponential rgraph `expRGraph G graphK2` ($K_2^G$) is complete. -/
theorem isComplete_expRGraph_graphK2 (G : RGraph.{u}) :
    IsComplete (expRGraph G graphK2.{u}) :=
  exponentialCompleteness isComplete_graphK2

/-- The unique directed edge $\prec u, v \succ : u \to v$ between any ordered pair of vertices `u`
and `v` in a complete rgraph `K`. -/
@[expose]
noncomputable def uniqueCompleteEdge {K : RGraph.{u}} (hK : IsComplete K) (u v : K) : u ⟶ v :=
  (((isComplete_def K).mp hK) u v).some.default

/-- Every directed edge `e : u ⟶ v` in a complete rgraph `K` equals `uniqueCompleteEdge hK u v`. -/
theorem uniqueCompleteEdge_eq {K : RGraph.{u}} (hK : IsComplete K) {u v : K} (e : u ⟶ v) :
    e = uniqueCompleteEdge hK u v :=
  (((isComplete_def K).mp hK) u v).some.uniq e

/-- On equal endpoints, `uniqueCompleteEdge hK u u` coincides with the distinguished loop
`𝟙rq u`. -/
@[simp, grind =]
theorem uniqueCompleteEdge_self {K : RGraph.{u}} (hK : IsComplete K) (u : K) :
    uniqueCompleteEdge hK u u = 𝟙rq u :=
  (uniqueCompleteEdge_eq hK (𝟙rq u)).symm

/-- Construct an rgraph morphism `G ⟶ K` into a complete rgraph `K` from an arbitrary vertex map
`f : G → K`, sending every edge `e : u ⟶ v` of `G` to `uniqueCompleteEdge hK (f u) (f v)`. -/
@[expose]
noncomputable def completeRGraphHomOfObj {G K : RGraph.{u}} (hK : IsComplete K) (f : G → K) :
    G ⟶ K where
  obj := f
  map {u v} _ := uniqueCompleteEdge hK (f u) (f v)
  map_id u := by exact uniqueCompleteEdge_self hK (f u)

/-- `completeRGraphHomOfObj hK f` acts on vertices by `f`. -/
@[simp, grind =]
theorem completeRGraphHomOfObj_obj {G K : RGraph.{u}} (hK : IsComplete K) (f : G → K) (v : G) :
    (completeRGraphHomOfObj hK f).obj v = f v := rfl

/-- `completeRGraphHomOfObj hK f` maps any edge `e : u ⟶ v` to
`uniqueCompleteEdge hK (f u) (f v)`. -/
@[simp, grind =]
theorem completeRGraphHomOfObj_map {G K : RGraph.{u}} (hK : IsComplete K) (f : G → K) {u v : G}
    (e : u ⟶ v) :
    (completeRGraphHomOfObj hK f).map e = uniqueCompleteEdge hK (f u) (f v) := rfl

/-- A sub-rgraph of an rgraph `H`, consisting of a subset of vertices `verts` and endpoint-indexed
subsets of directed edges `edges` closed under source/target incidences and distinguished loops. -/
@[ext]
structure Subrgraph (H : RGraph.{u}) where
  /-- Subset of vertices belonging to the sub-rgraph. -/
  verts : Set H
  /-- Family of subsets of directed edges belonging to the sub-rgraph. -/
  edges {x y : H} : Set (x ⟶ y)
  /-- Source vertex of every edge in `edges` belongs to `verts`. -/
  src_mem : ∀ ⦃x y : H⦄ ⦃e : x ⟶ y⦄, e ∈ @edges x y → x ∈ verts
  /-- Target vertex of every edge in `edges` belongs to `verts`. -/
  tgt_mem : ∀ ⦃x y : H⦄ ⦃e : x ⟶ y⦄, e ∈ @edges x y → y ∈ verts
  /-- Distinguished loop `𝟙rq x` at every vertex `x ∈ verts` belongs to `edges`. -/
  id_mem : ∀ ⦃x : H⦄, x ∈ verts → (𝟙rq x : x ⟶ x) ∈ @edges x x

/-- The underlying reflexive directed graph `RGraph.{u}` determined by a sub-rgraph `S` of `H`. -/
@[expose]
def Subrgraph.toRGraph {H : RGraph.{u}} (S : Subrgraph H) : RGraph.{u} :=
  ⟨{ x : H // x ∈ S.verts },
    { Hom := fun u v ↦ { e : u.1 ⟶ v.1 // e ∈ S.edges }
      id := fun u ↦ ⟨𝟙rq u.1, by exact S.id_mem u.2⟩ }⟩

/-- Canonical faithful inclusion morphism `S.toRGraph ⟶ H` of a sub-rgraph `S`. -/
@[expose]
def Subrgraph.incl {H : RGraph.{u}} (S : Subrgraph H) : S.toRGraph ⟶ H where
  obj := Subtype.val
  map := Subtype.val
  map_id _ := by rfl

/-- `Subrgraph.incl` acts on vertices by `Subtype.val`. -/
@[simp, grind =]
theorem Subrgraph.incl_obj {H : RGraph.{u}} (S : Subrgraph H) (u : S.toRGraph) :
    S.incl.obj u = u.1 := rfl

/-- `Subrgraph.incl` acts on edges by `Subtype.val`. -/
@[simp, grind =]
theorem Subrgraph.incl_map {H : RGraph.{u}} (S : Subrgraph H) {u v : S.toRGraph} (e : u ⟶ v) :
    S.incl.map e = e.1 := rfl

/-- The canonical inclusion `S.incl : S.toRGraph ⟶ H` of any sub-rgraph is a categorical
monomorphism in `RGraph.{u}`. -/
instance Subrgraph.instMonoIncl {H : RGraph.{u}} (S : Subrgraph H) : Mono S.incl := by
  rw [mono_iff_injective]
  exact ⟨Subtype.val_injective, fun _ _ ↦ Subtype.val_injective⟩

/-- Closed-initial-segment tournament sub-rgraph $Q_x$ of a complete rgraph `K` cut out at vertex
`x : K` by `WellOrderingRel`: its vertices are `{ y : K | WellOrderingRel y x ∨ y = x }` and its
directed edges connect `u` to `v` inside this segment precisely when
`WellOrderingRel u v ∨ u = v`. -/
@[expose]
noncomputable def closedInitialTournament {K : RGraph.{u}} (hK : IsComplete K) (x : K) :
    Subrgraph K where
  verts := { y : K | WellOrderingRel y x ∨ y = x }
  edges {u v} :=
    { e : u ⟶ v | e = uniqueCompleteEdge hK u v ∧
      (WellOrderingRel u x ∨ u = x) ∧ (WellOrderingRel v x ∨ v = x) ∧
      (WellOrderingRel u v ∨ u = v) }
  src_mem := by intro _ _ _ he; exact he.2.1
  tgt_mem := by intro _ _ _ he; exact he.2.2.1
  id_mem := by
    intro u hu
    exact ⟨(uniqueCompleteEdge_self hK u).symm, hu, hu, Or.inr rfl⟩

/-- Vertex membership in `closedInitialTournament hK x`. -/
@[simp, grind =]
theorem mem_verts_closedInitialTournament_iff {K : RGraph.{u}} (hK : IsComplete K) (x y : K) :
    y ∈ (closedInitialTournament hK x).verts ↔ WellOrderingRel y x ∨ y = x := Iff.rfl

/-- Edge membership in `closedInitialTournament hK x`. -/
@[simp, grind =]
theorem mem_edges_closedInitialTournament_iff {K : RGraph.{u}} (hK : IsComplete K) (x : K)
    {u v : K} (e : u ⟶ v) :
    e ∈ (closedInitialTournament hK x).edges ↔
      (WellOrderingRel u x ∨ u = x) ∧ (WellOrderingRel v x ∨ v = x) ∧
        (WellOrderingRel u v ∨ u = v) := by
  change (e = uniqueCompleteEdge hK u v ∧ _) ↔ _
  exact and_iff_right (uniqueCompleteEdge_eq hK e)

/-- Distinguished top vertex `⟨x, Or.inr rfl⟩` of `(closedInitialTournament hK x).toRGraph`. -/
@[expose]
def closedInitialBasepoint {K : RGraph.{u}} (hK : IsComplete K) (x : K) :
    (closedInitialTournament hK x).toRGraph :=
  ⟨x, Or.inr rfl⟩

/-- Underlying vertex of `closedInitialBasepoint hK x` in `K` is `x`. -/
@[simp, grind =]
theorem closedInitialBasepoint_val {K : RGraph.{u}} (hK : IsComplete K) (x : K) :
    (closedInitialBasepoint hK x).1 = x := rfl

private theorem subsingleton_closedInitialTournament_hom {K : RGraph.{u}} (hK : IsComplete K)
    (x : K) (u v : (closedInitialTournament hK x).toRGraph) :
    Subsingleton (u ⟶ v) :=
  ⟨fun φ₁ φ₂ ↦ Subtype.ext
    ((uniqueCompleteEdge_eq hK φ₁.1).trans (uniqueCompleteEdge_eq hK φ₂.1).symm)⟩

private noncomputable def closedInitialTournamentEdgeOfLe {K : RGraph.{u}} (hK : IsComplete K)
    {x : K} {u v : (closedInitialTournament hK x).toRGraph}
    (huv : WellOrderingRel u.1 v.1 ∨ u.1 = v.1) : u ⟶ v :=
  ⟨uniqueCompleteEdge hK u.1 v.1,
    (mem_edges_closedInitialTournament_iff hK x (uniqueCompleteEdge hK u.1 v.1)).mpr
      ⟨u.2, v.2, huv⟩⟩

/-- For every vertex `x` of a complete rgraph `K`, `(closedInitialTournament hK x).toRGraph` is a
tournament rgraph. -/
theorem isTournament_closedInitialTournament {K : RGraph.{u}} (hK : IsComplete K) (x : K) :
    IsTournament (closedInitialTournament hK x).toRGraph := by
  rw [isTournament_iff]
  refine ⟨fun u ↦ subsingleton_closedInitialTournament_hom hK x u u, fun u v huv ↦ ?_⟩
  have huv_val : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
  rcases trichotomous_of WellOrderingRel u.1 v.1 with hlt | heq | hgt
  · left
    refine ⟨⟨{ default := closedInitialTournamentEdgeOfLe hK (Or.inl hlt)
               uniq := fun φ ↦
                 @Subsingleton.elim _ (subsingleton_closedInitialTournament_hom hK x u v) _ _ }⟩,
      ⟨fun ψ ↦ ?_⟩⟩
    rcases ((mem_edges_closedInitialTournament_iff hK x ψ.1).mp ψ.2).2.2 with hvu | hvu
    · exact asymm_of WellOrderingRel hlt hvu
    · exact huv_val hvu.symm
  · exact (huv_val heq).elim
  · right
    refine ⟨⟨fun φ ↦ ?_⟩,
      ⟨{ default := closedInitialTournamentEdgeOfLe hK (Or.inl hgt)
         uniq := fun ψ ↦
           @Subsingleton.elim _ (subsingleton_closedInitialTournament_hom hK x v u) _ _ }⟩⟩
    rcases ((mem_edges_closedInitialTournament_iff hK x φ.1).mp φ.2).2.2 with huv' | huv'
    · exact asymm_of WellOrderingRel hgt huv'
    · exact huv_val huv'

private theorem closedInitialTournament_not_iso_of_lt {K : RGraph.{u}} (hK : IsComplete K)
    {a b : K} (hab : WellOrderingRel a b)
    (iso : (closedInitialTournament hK a).toRGraph ≅ (closedInitialTournament hK b).toRGraph) :
    False := by
  let Qa := (closedInitialTournament hK a).toRGraph
  let Qb := (closedInitialTournament hK b).toRGraph
  let M : Qb ⟶ Qa := iso.inv
  have hM_inj : Function.Injective M.obj := fun u v huv ↦ by
    have h₁ := ReflPrefunctor.congr_obj iso.inv_hom_id u
    have h₂ := ReflPrefunctor.congr_obj iso.inv_hom_id v
    exact h₁.symm.trans ((congrArg iso.hom.obj huv).trans h₂)
  have hQa_lt_b : ∀ w : Qa, WellOrderingRel w.1 b := by
    intro w
    rcases w.2 with hwa | hwa
    · exact _root_.trans hwa hab
    · rw [hwa]; exact hab
  let g : Qb → Qb := fun u ↦ ⟨(M.obj u).1, Or.inl (hQa_lt_b (M.obj u))⟩
  have hg_mono : ∀ {u v : Qb}, WellOrderingRel u.1 v.1 → WellOrderingRel (g u).1 (g v).1 := by
    intro u v huv
    let φ : u ⟶ v := closedInitialTournamentEdgeOfLe hK (Or.inl huv)
    have hmem := ((mem_edges_closedInitialTournament_iff hK a (M.map φ).1).mp (M.map φ).2).2.2
    rcases hmem with hlt | heq
    · exact hlt
    · have huv_eq : u = v := hM_inj (Subtype.ext heq)
      rw [huv_eq] at huv
      exact (irrefl_of WellOrderingRel v.1 huv).elim
  have wfQb : WellFounded (fun u v : Qb ↦ WellOrderingRel u.1 v.1) :=
    InvImage.wf Subtype.val (WellOrderingRel.isWellOrder (α := K)).wf
  have hno_desc : ∀ u : Qb, ¬ WellOrderingRel (g u).1 u.1 := fun u ↦
    wfQb.induction (C := fun z ↦ ¬ WellOrderingRel (g z).1 z.1) u
      fun v ih hlt ↦ ih (g v) hlt (hg_mono hlt)
  exact hno_desc (closedInitialBasepoint hK b) (hQa_lt_b (M.obj (closedInitialBasepoint hK b)))

/-- Distinct vertices `x ≠ y` of a complete rgraph `K` determine non-isomorphic tournament rgraphs
`(closedInitialTournament hK x).toRGraph` and `(closedInitialTournament hK y).toRGraph`. -/
theorem closedInitialTournament_not_iso {K : RGraph.{u}} (hK : IsComplete K) {x y : K}
    (hxy : x ≠ y) :
    IsEmpty
      ((closedInitialTournament hK x).toRGraph ≅ (closedInitialTournament hK y).toRGraph) := by
  rcases trichotomous_of WellOrderingRel x y with hlt | heq | hgt
  · exact ⟨closedInitialTournament_not_iso_of_lt hK hlt⟩
  · exact (hxy heq).elim
  · exact ⟨fun iso ↦ closedInitialTournament_not_iso_of_lt hK hgt iso.symm⟩

/-- The assignment `x ↦ (closedInitialTournament hK x).toRGraph` into `RGraph.{u}` is injective on
vertices of any complete rgraph `K`. -/
theorem closedInitialTournament_toRGraph_injective {K : RGraph.{u}} (hK : IsComplete K) :
    Function.Injective (fun x : K ↦ (closedInitialTournament hK x).toRGraph) := by
  intro x y h
  by_contra hxy
  exact (closedInitialTournament_not_iso hK hxy).false (eqToIso h)

/-- The sub-rgraph assignment `closedInitialTournament hK : K → Subrgraph K` is injective. -/
theorem closedInitialTournament_injective {K : RGraph.{u}} (hK : IsComplete K) :
    Function.Injective (closedInitialTournament hK) :=
  fun _ _ h ↦ closedInitialTournament_toRGraph_injective hK (congrArg Subrgraph.toRGraph h)

/-- Closed-initial-segment tournament sub-rgraph $Q_x$ of $K_2^G$ (`expRGraph G graphK2`)
associated to a vertex `x : expRGraph G graphK2`. -/
@[expose]
noncomputable def tournamentSubrgraph (G : RGraph.{u}) (x : expRGraph G graphK2.{u}) :
    Subrgraph (expRGraph G graphK2.{u}) :=
  closedInitialTournament (isComplete_expRGraph_graphK2 G) x

/-- Every `tournamentSubrgraph G x` defines a tournament rgraph. -/
theorem isTournament_tournamentSubrgraph (G : RGraph.{u}) (x : expRGraph G graphK2.{u}) :
    IsTournament (tournamentSubrgraph G x).toRGraph :=
  isTournament_closedInitialTournament (isComplete_expRGraph_graphK2 G) x

/-- For distinct vertices `x ≠ y` of `expRGraph G graphK2`, the tournament rgraphs
`(tournamentSubrgraph G x).toRGraph` and `(tournamentSubrgraph G y).toRGraph` are non-isomorphic. -/
theorem tournamentSubrgraph_not_iso (G : RGraph.{u}) {x y : expRGraph G graphK2.{u}}
    (hxy : x ≠ y) :
    IsEmpty ((tournamentSubrgraph G x).toRGraph ≅ (tournamentSubrgraph G y).toRGraph) :=
  closedInitialTournament_not_iso (isComplete_expRGraph_graphK2 G) hxy

/-- The sub-rgraph assignment `tournamentSubrgraph G` on `expRGraph G graphK2` is injective. -/
theorem tournamentSubrgraph_injective (G : RGraph.{u}) :
    Function.Injective (tournamentSubrgraph G) :=
  closedInitialTournament_injective (isComplete_expRGraph_graphK2 G)

/-- The rgraph-valued assignment `x ↦ (tournamentSubrgraph G x).toRGraph` on `expRGraph G graphK2`
is injective. -/
theorem tournamentSubrgraph_toRGraph_injective (G : RGraph.{u}) :
    Function.Injective (fun x : expRGraph G graphK2.{u} ↦ (tournamentSubrgraph G x).toRGraph) :=
  closedInitialTournament_toRGraph_injective (isComplete_expRGraph_graphK2 G)

/-- Existential tournament lemma for $K_2^G$: for every rgraph `G`, there is an injective family
`Q : expRGraph G graphK2  → Subrgraph (expRGraph G graphK2)` of tournament sub-rgraphs of
`expRGraph G graphK2`. -/
theorem tournament_lemma (G : RGraph.{u}) :
    ∃ Q : expRGraph G graphK2.{u} → Subrgraph (expRGraph G graphK2.{u}),
      (∀ x, IsTournament (Q x).toRGraph) ∧ Function.Injective Q :=
  ⟨tournamentSubrgraph G, isTournament_tournamentSubrgraph G, tournamentSubrgraph_injective G⟩

/-- Constant rgraph morphism `X ⟶ Y` sending every vertex of `X` to `y₀` and every directed edge of
`X` to the distinguished loop `𝟙rq y₀`. -/
@[expose]
def constRGraphHom (X : RGraph.{u}) {Y : RGraph.{u}} (y₀ : Y) : X ⟶ Y where
  obj _ := y₀
  map _ := 𝟙rq y₀
  map_id _ := by rfl

/-- `constRGraphHom X y₀` sends every vertex of `X` to `y₀`. -/
@[simp, grind =]
theorem constRGraphHom_obj (X : RGraph.{u}) {Y : RGraph.{u}} (y₀ : Y) (x : X) :
    (constRGraphHom X y₀).obj x = y₀ := rfl

/-- `constRGraphHom X y₀` sends every directed edge of `X` to `𝟙rq y₀`. -/
@[simp, grind =]
theorem constRGraphHom_map (X : RGraph.{u}) {Y : RGraph.{u}} (y₀ : Y) {a b : X} (e : a ⟶ b) :
    (constRGraphHom X y₀).map e = 𝟙rq y₀ := rfl

/-- For any nonempty rgraph `G`, the constant morphisms into `vert1` and `vert2` are distinct
vertices of `expRGraph G graphK2`, witnessing non-degeneracy of the tournament family. -/
theorem constRGraphHom_vert1_ne_vert2 (G : RGraph.{u}) [Nonempty G] :
    (constRGraphHom G vert1.{u} : expRGraph G graphK2.{u}) ≠ constRGraphHom G vert2.{u} := by
  intro h
  obtain ⟨g₀⟩ := ‹Nonempty G›
  exact vert1_ne_vert2 (ReflPrefunctor.congr_obj h g₀)

/-- Non-vacuity witness: for every nonempty rgraph `G`, `expRGraph G graphK2` contains two distinct
vertices whose associated tournament rgraphs are non-isomorphic. -/
theorem exists_nonIso_tournamentSubrgraphs (G : RGraph.{u}) [Nonempty G] :
    ∃ x y : expRGraph G graphK2.{u}, x ≠ y ∧
      IsEmpty ((tournamentSubrgraph G x).toRGraph ≅ (tournamentSubrgraph G y).toRGraph) :=
  ⟨constRGraphHom G vert1, constRGraphHom G vert2, constRGraphHom_vert1_ne_vert2 G,
    tournamentSubrgraph_not_iso G (constRGraphHom_vert1_ne_vert2 G)⟩

/-- Reflexive-quiver morphism (`ReflPrefunctor`) from `expRGraph G graphK2` into `rgraphAsRGraph`
sending each vertex `x` to `(tournamentSubrgraph G x).toRGraph`, equal-endpoint edges `w = x` to
`eqToHom`, and distinct-endpoint edges `w ≠ x` to the constant rgraph morphism at
`closedInitialBasepoint (isComplete_expRGraph_graphK2 G) x`. -/
@[expose]
noncomputable def strengthenedTournamentMap (G : RGraph.{u}) :
    expRGraph G graphK2.{u} ⥤rq rgraphAsRGraph.{u} where
  obj x := (tournamentSubrgraph G x).toRGraph
  map {w x} _ := by
    classical
    exact if h : w = x then
      eqToHom (C := RGraph.{u}) (congrArg (fun z ↦ (tournamentSubrgraph G z).toRGraph) h)
    else
      constRGraphHom (tournamentSubrgraph G w).toRGraph
        (closedInitialBasepoint (isComplete_expRGraph_graphK2 G) x)
  map_id x := by
    classical
    simp only [↓reduceDIte]
    rfl

/-- `strengthenedTournamentMap G` sends `x` to `(tournamentSubrgraph G x).toRGraph`. -/
@[simp, grind =]
theorem strengthenedTournamentMap_obj (G : RGraph.{u}) (x : expRGraph G graphK2.{u}) :
    (strengthenedTournamentMap G).obj x = (tournamentSubrgraph G x).toRGraph := rfl

/-- Distinct vertices `x ≠ y` of `expRGraph G graphK2` map under `strengthenedTournamentMap G` to
non-isomorphic rgraphs. -/
theorem strengthenedTournamentMap_not_iso (G : RGraph.{u}) {x y : expRGraph G graphK2.{u}}
    (hxy : x ≠ y) :
    IsEmpty
      (CategoryTheory.Iso (C := RGraph.{u})
        ((strengthenedTournamentMap G).obj x) ((strengthenedTournamentMap G).obj y)) :=
  tournamentSubrgraph_not_iso G hxy

/-- The vertex action of `strengthenedTournamentMap G` is injective. -/
theorem strengthenedTournamentMap_injective (G : RGraph.{u}) :
    Function.Injective (strengthenedTournamentMap G).obj :=
  tournamentSubrgraph_toRGraph_injective G

/-- Strengthened tournament lemma: for every rgraph `G`, there exists a reflexive-quiver morphism
`I : expRGraph G graphK2 ⥤rq rgraphAsRGraph` whose vertex map is injective and sends every vertex
`x` of $K_2^G$ to the underlying rgraph of a tournament sub-rgraph of $K_2^G$. -/
theorem strengthenedTournament (G : RGraph.{u}) :
    ∃ I : expRGraph G graphK2.{u} ⥤rq rgraphAsRGraph.{u},
      (∀ x : expRGraph G graphK2.{u},
        ∃ S : Subrgraph (expRGraph G graphK2.{u}),
          I.obj x = S.toRGraph ∧ IsTournament (I.obj x)) ∧
      Function.Injective I.obj :=
  ⟨strengthenedTournamentMap G,
    fun x ↦ ⟨tournamentSubrgraph G x, rfl, isTournament_tournamentSubrgraph G x⟩,
    strengthenedTournamentMap_injective G⟩

/-! ### 5. Step 2 and the Ernst–Wheeler Contradiction -/

/-- Hypothesis expressing that a single rgraph `U : RGraph.{u}` represents the entire category
`RGraph.{u}` as an rgraph: `U` is equipped with bijections on vertices `eObj : RGraph.{u} ≃ U` and
on directed edges `eHom G H : (G ⟶ H) ≃ (eObj G ⟶ eObj H)` preserving distinguished identity
loops. -/
def RepresentsAllRGraphs (U : RGraph.{u}) : Prop :=
  ∃ (eObj : RGraph.{u} ≃ U) (eHom : ∀ G H : RGraph.{u}, (G ⟶ H) ≃ (eObj G ⟶ eObj H)),
    ∀ G : RGraph.{u}, eHom G G (𝟙 G) = 𝟙rq (eObj G)

/-- Definitional unfolding of `RepresentsAllRGraphs U`. -/
theorem representsAllRGraphs_def (U : RGraph.{u}) :
    RepresentsAllRGraphs U ↔
      ∃ (eObj : RGraph.{u} ≃ U) (eHom : ∀ G H : RGraph.{u}, (G ⟶ H) ≃ (eObj G ⟶ eObj H)),
        ∀ G : RGraph.{u}, eHom G G (𝟙 G) = 𝟙rq (eObj G) := Iff.rfl

/-- Piecewise retraction rgraph morphism `X ⟶ K` into a complete rgraph `K` associated to an
injective morphism `J : K ⟶ X` and fallback vertex `vOther : K`, sending `J.obj y` to `y`, vertices
outside `Set.range J.obj` to `vOther`, and edges `u ⟶ v` to `uniqueCompleteEdge hK (F u) (F v)`. -/
noncomputable def retractCompleteRGraphHom {X K : RGraph.{u}} (hK : IsComplete K)
    (J : K ⟶ X) (vOther : K) : X ⟶ K := by
  classical
  exact completeRGraphHomOfObj hK fun x ↦
    if hx : ∃ y : K, x = J.obj y then hx.choose else vOther

/-- When `J.obj` is injective, `retractCompleteRGraphHom hK J vOther` satisfies `F(J(y)) = y` on
every vertex `y : K`. -/
@[simp, grind =]
theorem retractCompleteRGraphHom_obj_apply {X K : RGraph.{u}} (hK : IsComplete K) {J : K ⟶ X}
    (hJ : Function.Injective J.obj) (vOther : K) (y : K) :
    (retractCompleteRGraphHom hK J vOther).obj (J.obj y) = y := by
  classical
  change (if hx : ∃ y' : K, J.obj y = J.obj y' then hx.choose else vOther) = y
  split_ifs with hx
  · exact hJ hx.choose_spec.symm
  · exact (hx ⟨y, rfl⟩).elim

/-- On vertices `x : X` outside the vertex image of `J`, `retractCompleteRGraphHom hK J vOther`
evaluates to `vOther`. -/
theorem retractCompleteRGraphHom_obj_of_forall_ne {X K : RGraph.{u}} (hK : IsComplete K)
    (J : K ⟶ X) (vOther : K) {x : X} (hx : ∀ y : K, x ≠ J.obj y) :
    (retractCompleteRGraphHom hK J vOther).obj x = vOther := by
  classical
  change (if h : ∃ y : K, x = J.obj y then h.choose else vOther) = vOther
  split_ifs with h
  · obtain ⟨y, hy⟩ := h
    exact (hx y hy).elim
  · rfl

/-- Any `retractCompleteRGraphHom hK J vOther` associated to an rgraph morphism `J : K ⟶ X` with
injective vertex map `J.obj` is onto for global elements. -/
theorem isOntoForGlobalElements_retractCompleteRGraphHom {X K : RGraph.{u}} (hK : IsComplete K)
    {J : K ⟶ X} (hJ : Function.Injective J.obj) (vOther : K) :
    IsOntoForGlobalElements (retractCompleteRGraphHom hK J vOther) :=
  (isOntoForGlobalElements_rgraph_iff _).mpr fun y ↦
    ⟨J.obj y, retractCompleteRGraphHom_obj_apply hK hJ vOther y⟩

/-- Step 2 of the contradiction: if `U : RGraph.{u}` satisfies `RepresentsAllRGraphs U`, then
transporting `strengthenedTournamentMap U` into `U` and applying the piecewise retraction yields an
rgraph morphism `F : U ⟶ expRGraph U graphK2` that is onto for global elements. -/
theorem exists_onto_global_elements_of_representsAllRGraphs {U : RGraph.{u}}
    (hU : RepresentsAllRGraphs U) :
    ∃ F : U ⟶ expRGraph U graphK2.{u}, IsOntoForGlobalElements F := by
  obtain ⟨eObj, eHom, hid⟩ := hU
  let I := strengthenedTournamentMap U
  let J : expRGraph U graphK2.{u} ⟶ U :=
    { obj := fun y ↦ eObj (I.obj y)
      map := fun {y₁ y₂} e ↦ eHom (I.obj y₁) (I.obj y₂) (I.map e)
      map_id := fun y ↦ (congrArg (eHom (I.obj y) (I.obj y)) (I.map_id y)).trans (hid (I.obj y)) }
  have hJ_inj : Function.Injective J.obj :=
    eObj.injective.comp (strengthenedTournamentMap_injective U)
  let vOther : expRGraph U graphK2.{u} := constRGraphHom U vert1
  exact ⟨retractCompleteRGraphHom (isComplete_expRGraph_graphK2 U) J vOther,
    isOntoForGlobalElements_retractCompleteRGraphHom (isComplete_expRGraph_graphK2 U)
      hJ_inj vOther⟩

/-- The Ernst–Wheeler Contradiction: if an rgraph `U : RGraph.{u}` represents all rgraphs and
rgraph morphisms (`RepresentsAllRGraphs U`), then both
`¬ ∃ F : U ⟶ expRGraph U graphK2, IsOntoForGlobalElements F` and
`∃ F : U ⟶ expRGraph U graphK2, IsOntoForGlobalElements F` hold simultaneously. -/
theorem theContradiction {U : RGraph.{u}} (hU : RepresentsAllRGraphs U) :
    (¬ ∃ F : U ⟶ expRGraph U graphK2.{u}, IsOntoForGlobalElements F) ∧
      (∃ F : U ⟶ expRGraph U graphK2.{u}, IsOntoForGlobalElements F) :=
  ⟨no_onto_global_elements_exp_graphK2 U, exists_onto_global_elements_of_representsAllRGraphs hU⟩

/-- No rgraph `U : RGraph.{u}` can represent all objects and morphisms of `RGraph.{u}`. -/
theorem not_exists_representsAllRGraphs : ¬ ∃ U : RGraph.{u}, RepresentsAllRGraphs U := by
  rintro ⟨U, hU⟩
  obtain ⟨h₁, h₂⟩ := theContradiction hU
  exact h₁ h₂

attribute [nolint defsWithUnderscore] IsOntoForGlobalElements IsOntoForGlobalElementsOf
attribute [nolint defsWithUnderscore] RepresentsAllRGraphs Subrgraph.edges Subrgraph.incl
attribute [nolint defsWithUnderscore] Subrgraph.toRGraph Subrgraph.verts closedInitialBasepoint
attribute [nolint defsWithUnderscore] closedInitialTournament completeRGraphHomOfObj constRGraphHom
attribute [nolint defsWithUnderscore] edgeK2OneTwo edgeK2TwoOne graphK2 graphK2EdgeEquivFin4
attribute [nolint defsWithUnderscore] homGraphK2Equiv instUniqueGraphK2Hom loopK2One loopK2Two
attribute [nolint defsWithUnderscore] retractCompleteRGraphHom strengthenedTournamentMap swapK2
attribute [nolint defsWithUnderscore] tournamentSubrgraph uniqueCompleteEdge vert1 vert2

end Papers.arxiv_2301_10952
