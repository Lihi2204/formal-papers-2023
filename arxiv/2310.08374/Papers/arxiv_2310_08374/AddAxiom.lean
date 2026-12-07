module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Guffanti, "Rich doctrines and
   Henkin's Theorem", arXiv:2310.08374 (v2), https://arxiv.org/abs/2310.08374v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Logic.Doctrine

/-!
# Adding an Axiom, Topologies, and Double-Negation Booleanization

This module formalizes two doctrine constructions from Francesca Guffanti's *Rich doctrines and
Henkin's Theorem* (`arXiv:2310.08374v2`) under standard Lean axioms:

1. **Adding an axiom** (`addAxiom`, `addAxiomHom`, `addAxiomDesc`): given a primary doctrine `P`
   and a closed formula `φ ∈ P(⊤)`, the doctrine `P_φ` has fibers
   `P_φ(A) = { α ∈ P(A) | α ≤ P(!_A) φ }` with reindexing restricted from `P`. We prove its
   universal property (strict factorization uniqueness and uniqueness up to unique 2-cell
   isomorphism), and show that `addAxiom P φ`, `addAxiomHom P φ`, and `addAxiomDesc P φ ψ`
   preserve all additional logical structures (`IsPrimary`, `HasBot`, `IsBounded`,
   `HasFiniteJoins`, `IsImplicative`, `IsHeyting`, `IsBoolean`, `IsElementary`, `IsExistential`,
   `IsUniversal`).
2. **Doctrine topologies and double-negation Booleanization** (`DoctrineTopology`,
   `closedSubdoctrine`, `closedSubdoctrineHom`, `doubleNegTopology`, `doubleNegDoctrine`,
   `doubleNegHom`): given a Lawvere–Tierney topology `j` on a primary doctrine `P`, the
   subdoctrine `P_j` of `j`-closed predicates is primary and inherits implicational, elementary,
   and existential structure. Specializing to `j = ¬¬` on a bounded implicational doctrine `P`
   yields a Boolean doctrine `P_{¬¬}` together with a bounded implicational morphism
   `P → P_{¬¬}` preserving elementary and existential structure and fiber nontriviality.
-/

public section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u' v' w'

/-! ### Private base-category and negation helpers -/

private lemma terminal_from_comp {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    {A B : C} (f : A ⟶ B) : f ≫ terminal.from B = terminal.from A :=
  terminal.hom_ext _ _

private lemma prodComparison_id {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (A B : C) : prodComparison (𝟭 C) A B = 𝟙 (A ⨯ B) := by
  apply prod.hom_ext <;> simp [prodComparison]

private lemma inv_prodComparison_id {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (A B : C) : inv (prodComparison (𝟭 C) A B) = 𝟙 (A ⨯ B) := by
  apply IsIso.inv_eq_of_hom_inv_id
  apply prod.hom_ext <;> simp [prodComparison]

private lemma reindex_terminal_from_comp (P : Doctrine.{u, v, w})
    (φ : P.fiber (⊤_ P.C)) {A B : P.C} (f : A ⟶ B) :
    P.reindex f (P.reindex (terminal.from B) φ) = P.reindex (terminal.from A) φ := by
  rw [← P.reindex_comp, terminal_from_comp]

private lemma reindex_terminal_from_terminal (P : Doctrine.{u, v, w})
    (φ : P.fiber (⊤_ P.C)) :
    P.reindex (terminal.from (⊤_ P.C)) φ = φ := by
  have h : terminal.from (⊤_ P.C) = 𝟙 (⊤_ P.C) := terminal.hom_ext _ _
  rw [h, P.reindex_id]

private lemma heyting_inf_sup (P : Doctrine.{u, v, w}) [P.IsHeyting] (A : P.C)
    (c a b : P.fiber A) :
    P.inf A c (P.sup A a b) = P.sup A (P.inf A c a) (P.inf A c b) := by
  apply le_antisymm
  · rw [P.inf_comm, ← P.le_imp_iff, P.sup_le_iff, P.le_imp_iff, P.le_imp_iff]
    exact ⟨by rw [P.inf_comm]; exact P.le_sup_left _ _,
      by rw [P.inf_comm]; exact P.le_sup_right _ _⟩
  · exact P.sup_le (P.inf_le_inf le_rfl (P.le_sup_left a b))
      (P.inf_le_inf le_rfl (P.le_sup_right a b))

private lemma neg_anti (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    {X : P.C} {a b : P.fiber X} (h : a ≤ b) :
    P.neg X b ≤ P.neg X a :=
  P.imp_anti_left h

private lemma semilatticeImp_eq_imp (P : Doctrine.{u, v, w}) [P.IsImplicative] (X : P.C)
    (a b : P.fiber X) :
    let _ : SemilatticeInf (P.fiber X) := P.fiberSemilatticeInf X
    let _ : Order.IsImplicativeSemilattice (P.fiber X) := P.fiberIsImplicativeSemilattice X
    Order.semilatticeImp a b = P.imp X a b := by
  intro _ _
  exact (Order.eq_semilatticeImp_iff.mpr fun _ ↦ P.le_imp_iff).symm

private lemma pseudocompl_eq_neg (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (X : P.C) (a : P.fiber X) :
    let _ : SemilatticeInf (P.fiber X) := P.fiberSemilatticeInf X
    let _ : BoundedOrder (P.fiber X) := P.fiberBoundedOrder X
    let _ : Order.IsImplicativeSemilattice (P.fiber X) := P.fiberIsImplicativeSemilattice X
    pseudocompl a = P.neg X a := by
  intro _ _ _
  rw [← Order.semilatticeImp_bot_eq_pseudocompl]
  exact semilatticeImp_eq_imp P X a (P.bot X)

private lemma le_neg_neg (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (X : P.C) (a : P.fiber X) :
    a ≤ P.neg X (P.neg X a) := by
  let _ : SemilatticeInf (P.fiber X) := P.fiberSemilatticeInf X
  let _ : BoundedOrder (P.fiber X) := P.fiberBoundedOrder X
  have _ : Order.IsImplicativeSemilattice (P.fiber X) := P.fiberIsImplicativeSemilattice X
  simpa only [pseudocompl_eq_neg P X] using (le_pseudocompl_pseudocompl (a := a))

private lemma neg_neg_neg (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (X : P.C) (a : P.fiber X) :
    P.neg X (P.neg X (P.neg X a)) = P.neg X a := by
  let _ : SemilatticeInf (P.fiber X) := P.fiberSemilatticeInf X
  let _ : BoundedOrder (P.fiber X) := P.fiberBoundedOrder X
  have _ : Order.IsImplicativeSemilattice (P.fiber X) := P.fiberIsImplicativeSemilattice X
  simpa only [pseudocompl_eq_neg P X] using pseudocompl_pseudocompl_pseudocompl a

private lemma neg_bot (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] (X : P.C) :
    P.neg X (P.bot X) = P.top X := by
  let _ : SemilatticeInf (P.fiber X) := P.fiberSemilatticeInf X
  let _ : BoundedOrder (P.fiber X) := P.fiberBoundedOrder X
  have _ : Order.IsImplicativeSemilattice (P.fiber X) := P.fiberIsImplicativeSemilattice X
  have h : pseudocompl (⊥ : P.fiber X) = (⊤ : P.fiber X) := pseudocompl_bot
  rw [pseudocompl_eq_neg P X] at h
  exact h

private lemma neg_top (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] (X : P.C) :
    P.neg X (P.top X) = P.bot X := by
  let _ : SemilatticeInf (P.fiber X) := P.fiberSemilatticeInf X
  let _ : BoundedOrder (P.fiber X) := P.fiberBoundedOrder X
  have _ : Order.IsImplicativeSemilattice (P.fiber X) := P.fiberIsImplicativeSemilattice X
  have h : pseudocompl (⊤ : P.fiber X) = (⊥ : P.fiber X) := pseudocompl_top
  rw [pseudocompl_eq_neg P X] at h
  exact h

private lemma neg_neg_bot (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] (X : P.C) :
    P.neg X (P.neg X (P.bot X)) = P.bot X := by
  rw [neg_bot, neg_top]

private lemma neg_neg_top (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] (X : P.C) :
    P.neg X (P.neg X (P.top X)) = P.top X := by
  rw [neg_top, neg_bot]

private lemma neg_neg_inf (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (X : P.C) (a b : P.fiber X) :
    P.neg X (P.neg X (P.inf X a b)) =
      P.inf X (P.neg X (P.neg X a)) (P.neg X (P.neg X b)) := by
  let _ : SemilatticeInf (P.fiber X) := P.fiberSemilatticeInf X
  let _ : BoundedOrder (P.fiber X) := P.fiberBoundedOrder X
  have _ : Order.IsImplicativeSemilattice (P.fiber X) := P.fiberIsImplicativeSemilattice X
  have h := pseudocompl_pseudocompl_inf a b
  rw [pseudocompl_eq_neg P X, pseudocompl_eq_neg P X, pseudocompl_eq_neg P X,
    pseudocompl_eq_neg P X, pseudocompl_eq_neg P X, pseudocompl_eq_neg P X] at h
  exact h

private lemma neg_neg_imp (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (X : P.C) (a b : P.fiber X) :
    P.neg X (P.neg X (P.imp X a b)) =
      P.imp X (P.neg X (P.neg X a)) (P.neg X (P.neg X b)) := by
  let _ : SemilatticeInf (P.fiber X) := P.fiberSemilatticeInf X
  let _ : BoundedOrder (P.fiber X) := P.fiberBoundedOrder X
  have _ : Order.IsImplicativeSemilattice (P.fiber X) := P.fiberIsImplicativeSemilattice X
  have h := Order.pseudocompl_pseudocompl_semilatticeImp a b
  rw [pseudocompl_eq_neg P X, pseudocompl_eq_neg P X, pseudocompl_eq_neg P X,
    pseudocompl_eq_neg P X, pseudocompl_eq_neg P X, pseudocompl_eq_neg P X,
    semilatticeImp_eq_imp P X, semilatticeImp_eq_imp P X] at h
  exact h

/-! ### Part A: Adding an axiom `P_φ` -/

/-- The fiber of `addAxiom P φ` over `A : P.C`, consisting of predicates `α ∈ P(A)` below
`P(!_A)(φ)`. -/
abbrev AddAxiomFiber (P : Doctrine.{u, v, w}) (φ : P.fiber (⊤_ P.C)) (A : P.C) : Type w :=
  { α : P.fiber A // α ≤ P.reindex (terminal.from A) φ }

/-- Functor `P_φ : P.Cᵒᵖ ⥤ PartOrd` underlying `addAxiom P φ`. -/
@[expose] def addAxiomFunctor (P : Doctrine.{u, v, w}) (φ : P.fiber (⊤_ P.C)) :
    P.Cᵒᵖ ⥤ PartOrd.{w} where
  obj X := PartOrd.of (AddAxiomFiber P φ (unop X))
  map {X Y} f := PartOrd.ofHom
    ⟨fun α ↦ ⟨P.reindex f.unop α.1,
        (P.reindex_mono f.unop α.2).trans_eq (by
          rw [← P.reindex_comp, terminal.hom_ext (f.unop ≫ terminal.from (unop X))
            (terminal.from (unop Y))])⟩,
      fun _ _ h ↦ P.reindex_mono f.unop h⟩
  map_id X := by ext α; exact P.reindex_id (unop X) α.1
  map_comp f g := by ext α; exact P.reindex_comp g.unop f.unop α.1

/-- The doctrine `P_φ` obtained by forcing a closed formula `φ ∈ P(⊤)` to hold, with base
category `P.C`, fibers `P_φ(A) = { α ∈ P(A) | α ≤ P(!_A)(φ) }`, and reindexing restricted from
`P`. -/
abbrev addAxiom (P : Doctrine.{u, v, w}) (φ : P.fiber (⊤_ P.C)) : Doctrine.{u, v, w} :=
  ⟨P.C, addAxiomFunctor P φ⟩

/-- The base category of `addAxiom P φ` is `P.C`. -/
theorem addAxiom_C (P : Doctrine.{u, v, w}) (φ : P.fiber (⊤_ P.C)) :
    (addAxiom P φ).C = P.C := rfl

/-- Fiber identification for `addAxiom P φ`. -/
theorem addAxiom_fiber (P : Doctrine.{u, v, w}) (φ : P.fiber (⊤_ P.C)) (A : P.C) :
    ((addAxiom P φ).fiber A : Type w) = AddAxiomFiber P φ A := rfl

/-- The order in a fiber of `addAxiom P φ` is inherited from `P`. -/
@[simp] theorem addAxiom_le_iff {P : Doctrine.{u, v, w}} {φ : P.fiber (⊤_ P.C)} {A : P.C}
    {α β : (addAxiom P φ).fiber A} :
    α ≤ β ↔ α.1 ≤ β.1 := Iff.rfl

/-- Reindexing in `addAxiom P φ` is computed on underlying elements by `P.reindex`. -/
@[simp] theorem addAxiom_reindex_val (P : Doctrine.{u, v, w}) (φ : P.fiber (⊤_ P.C))
    {A B : P.C} (f : A ⟶ B) (α : (addAxiom P φ).fiber B) :
    ((addAxiom P φ).reindex f α).1 = P.reindex f α.1 := rfl

/-- Adding an axiom to a primary doctrine yields a primary doctrine. -/
instance addAxiom_isPrimary (P : Doctrine.{u, v, w}) [P.IsPrimary] (φ : P.fiber (⊤_ P.C)) :
    (addAxiom P φ).IsPrimary where
  exists_top A := ⟨⟨P.reindex (terminal.from A) φ, le_rfl⟩, fun a ↦ a.2⟩
  exists_inf A a b := ⟨⟨P.inf A a.1 b.1, (P.inf_le_left _ _).trans a.2⟩,
    fun _ ↦ P.le_inf_iff⟩
  reindex_top {X Y} f tY htY a := by
    have ht : tY.1 = P.reindex (terminal.from Y) φ :=
      le_antisymm tY.2 (htY ⟨P.reindex (terminal.from Y) φ, le_rfl⟩)
    rw [addAxiom_le_iff, addAxiom_reindex_val, ht, reindex_terminal_from_comp]
    exact a.2
  reindex_inf {X Y} f a b m hm x := by
    have hmeq : m.1 = P.inf Y a.1 b.1 :=
      le_antisymm (P.le_inf ((hm m).mp le_rfl).1 ((hm m).mp le_rfl).2)
        ((hm ⟨P.inf Y a.1 b.1, (P.inf_le_left _ _).trans a.2⟩).mpr
          ⟨P.inf_le_left _ _, P.inf_le_right _ _⟩)
    rw [addAxiom_le_iff, addAxiom_le_iff, addAxiom_le_iff, addAxiom_reindex_val,
      addAxiom_reindex_val, addAxiom_reindex_val, hmeq, P.reindex_inf, P.le_inf_iff]

/-- The top element of `addAxiom P φ` over `A` has underlying value `P(!_A)(φ)`. -/
@[simp] theorem addAxiom_top_val (P : Doctrine.{u, v, w}) [P.IsPrimary] (φ : P.fiber (⊤_ P.C))
    (A : P.C) :
    ((addAxiom P φ).top A).1 = P.reindex (terminal.from A) φ := by
  have h : (⟨P.reindex (terminal.from A) φ, le_rfl⟩ : (addAxiom P φ).fiber A) =
      (addAxiom P φ).top A :=
    (addAxiom P φ).eq_top_of_forall_le fun a ↦ a.2
  exact (congrArg Subtype.val h).symm

/-- Over the terminal object, the top element of `addAxiom P φ` has underlying value `φ`. -/
theorem addAxiom_top_terminal_val (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (φ : P.fiber (⊤_ P.C)) :
    ((addAxiom P φ).top (⊤_ P.C)).1 = φ := by
  rw [addAxiom_top_val, reindex_terminal_from_terminal]

/-- Binary meets in `addAxiom P φ` are computed in `P`. -/
@[simp] theorem addAxiom_inf_val (P : Doctrine.{u, v, w}) [P.IsPrimary] (φ : P.fiber (⊤_ P.C))
    (A : P.C) (a b : (addAxiom P φ).fiber A) :
    ((addAxiom P φ).inf A a b).1 = P.inf A a.1 b.1 := by
  have h : (⟨P.inf A a.1 b.1, (P.inf_le_left _ _).trans a.2⟩ : (addAxiom P φ).fiber A) =
      (addAxiom P φ).inf A a b :=
    (addAxiom P φ).eq_inf_of_iff fun _ ↦ P.le_inf_iff
  exact (congrArg Subtype.val h).symm

/-- The canonical primary doctrine morphism `(id_C, f_φ) : P → P_φ` sending `α ∈ P(A)` to
`P(!_A)(φ) ∧ α`. -/
@[expose] noncomputable def addAxiomHom (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (φ : P.fiber (⊤_ P.C)) : Doctrine.Hom P (addAxiom P φ) where
  base := 𝟭 P.C
  preservesFiniteProducts := (Doctrine.Hom.id P).preservesFiniteProducts
  app A := ⟨fun α ↦ ⟨P.inf A (P.reindex (terminal.from A) φ) α, P.inf_le_left _ _⟩,
    fun _ _ h ↦ P.inf_le_inf le_rfl h⟩
  naturality f α := by
    apply Subtype.ext
    change P.inf _ (P.reindex (terminal.from _) φ) (P.reindex f α) =
      P.reindex f (P.inf _ (P.reindex (terminal.from _) φ) α)
    rw [P.reindex_inf, ← P.reindex_comp, terminal.hom_ext (f ≫ terminal.from _) (terminal.from _)]

/-- The base functor of `addAxiomHom P φ` is the identity functor on `P.C`. -/
theorem addAxiomHom_base (P : Doctrine.{u, v, w}) [P.IsPrimary] (φ : P.fiber (⊤_ P.C)) :
    (addAxiomHom P φ).base = 𝟭 P.C := rfl

/-- Underlying value of `(addAxiomHom P φ).app A α`. -/
@[simp] theorem addAxiomHom_app_val (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (φ : P.fiber (⊤_ P.C)) (A : P.C) (α : P.fiber A) :
    ((addAxiomHom P φ).app A α).1 = P.inf A (P.reindex (terminal.from A) φ) α := rfl

/-- On elements already in `addAxiom P φ`, `addAxiomHom P φ` acts as the identity. -/
@[simp] theorem addAxiomHom_app_of_le (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (φ : P.fiber (⊤_ P.C)) (A : P.C) (α : (addAxiom P φ).fiber A) :
    (addAxiomHom P φ).app A α.1 = α := by
  apply Subtype.ext
  rw [addAxiomHom_app_val]
  exact le_antisymm (P.inf_le_right _ _) (P.le_inf α.2 le_rfl)

/-- The canonical morphism `addAxiomHom P φ : P → P_φ` is primary. -/
theorem addAxiomHom_isPrimary (P : Doctrine.{u, v, w}) [P.IsPrimary] (φ : P.fiber (⊤_ P.C)) :
    (addAxiomHom P φ).IsPrimary where
  map_top A := by
    apply Subtype.ext
    rw [addAxiomHom_app_val, addAxiom_top_val, P.inf_top]
    rfl
  map_inf A a b := by
    apply Subtype.ext
    rw [addAxiomHom_app_val, addAxiom_inf_val, addAxiomHom_app_val, addAxiomHom_app_val]
    apply le_antisymm
    · exact P.le_inf (P.inf_le_inf le_rfl (P.inf_le_left _ _))
        (P.inf_le_inf le_rfl (P.inf_le_right _ _))
    · exact P.le_inf ((P.inf_le_left _ _).trans (P.inf_le_left _ _))
        (P.le_inf ((P.inf_le_left _ _).trans (P.inf_le_right _ _))
          ((P.inf_le_right _ _).trans (P.inf_le_right _ _)))

/-- The image of `φ` under `addAxiomHom P φ` over the terminal object equals the top element. -/
@[simp] theorem addAxiomHom_self_eq_top (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (φ : P.fiber (⊤_ P.C)) :
    (addAxiomHom P φ).app (⊤_ P.C) φ = (addAxiom P φ).top (⊤_ P.C) := by
  apply Subtype.ext
  rw [addAxiomHom_app_val, reindex_terminal_from_terminal, P.inf_idem, addAxiom_top_terminal_val]

/-- The top element over `⊤` lies below `(addAxiomHom P φ).app (⊤_ P.C) φ`. -/
theorem top_le_addAxiomHom_self (P : Doctrine.{u, v, w}) [P.IsPrimary] (φ : P.fiber (⊤_ P.C)) :
    (addAxiom P φ).top (⊤_ P.C) ≤ (addAxiomHom P φ).app (⊤_ P.C) φ :=
  (addAxiomHom_self_eq_top P φ).symm.le

/-! ### Universal property of `addAxiom` -/

/-- Equivalence between validity of `ψ_⊤(φ)` in the fiber over `ψ.base.obj (⊤_ P.C)` and validity
in the fiber over `⊤_ R.C` via the canonical terminal-object comparison isomorphism. -/
theorem top_le_app_terminal_iff {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [R.IsPrimary] (ψ : Doctrine.Hom P R) (φ : P.fiber (⊤_ P.C)) :
    R.top (ψ.base.obj (⊤_ P.C)) ≤ ψ.app (⊤_ P.C) φ ↔
      R.top (⊤_ R.C) ≤ R.reindex (inv (terminalComparison ψ.base)) (ψ.app (⊤_ P.C) φ) := by
  constructor
  · intro h
    have hr := R.reindex_mono (inv (terminalComparison ψ.base)) h
    rwa [R.reindex_top] at hr
  · intro h
    have hr := R.reindex_mono (terminalComparison ψ.base) h
    rwa [R.reindex_top, ← R.reindex_comp, IsIso.hom_inv_id, R.reindex_id] at hr

/-- If `⊤ ≤ ψ_⊤(φ)`, then `ψ` maps every reindexing `P(!_A)(φ)` to the top element of `R(F A)`. -/
theorem app_reindex_terminal_eq_top {P : Doctrine.{u, v, w}} {R : Doctrine.{u', v', w'}}
    [R.IsPrimary] (ψ : Doctrine.Hom P R) {φ : P.fiber (⊤_ P.C)}
    (hφ : R.top (ψ.base.obj (⊤_ P.C)) ≤ ψ.app (⊤_ P.C) φ) (A : P.C) :
    ψ.app A (P.reindex (terminal.from A) φ) = R.top (ψ.base.obj A) := by
  rw [ψ.app_reindex]
  apply le_antisymm (R.le_top _)
  have h := R.reindex_mono (ψ.base.map (terminal.from A)) hφ
  rwa [R.reindex_top] at h

/-- The mediating doctrine morphism `addAxiomDesc P φ ψ : P_φ → R` induced by restricting
`ψ : P → R` to the fibers of `P_φ`. -/
@[expose] def addAxiomDesc (P : Doctrine.{u, v, w}) (φ : P.fiber (⊤_ P.C))
    {R : Doctrine.{u', v', w'}} (ψ : Doctrine.Hom P R) :
    Doctrine.Hom (addAxiom P φ) R where
  base := ψ.base
  preservesFiniteProducts := ψ.preservesFiniteProducts
  app A := ⟨fun α ↦ ψ.app A α.1, fun _ _ h ↦ ψ.app_mono A h⟩
  naturality f α := ψ.naturality f α.1

/-- The base functor of `addAxiomDesc P φ ψ` is `ψ.base`. -/
theorem addAxiomDesc_base (P : Doctrine.{u, v, w}) (φ : P.fiber (⊤_ P.C))
    {R : Doctrine.{u', v', w'}} (ψ : Doctrine.Hom P R) :
    (addAxiomDesc P φ ψ).base = ψ.base := rfl

/-- Action of `addAxiomDesc P φ ψ` on fiber elements. -/
@[simp] theorem addAxiomDesc_app (P : Doctrine.{u, v, w}) (φ : P.fiber (⊤_ P.C))
    {R : Doctrine.{u', v', w'}} (ψ : Doctrine.Hom P R) (A : P.C)
    (α : (addAxiom P φ).fiber A) :
    (addAxiomDesc P φ ψ).app A α = ψ.app A α.1 := rfl

/-- When `ψ` is primary and validates `φ`, the mediating morphism `addAxiomDesc P φ ψ` is
primary. -/
theorem addAxiomDesc_isPrimary (P : Doctrine.{u, v, w}) [P.IsPrimary] (φ : P.fiber (⊤_ P.C))
    {R : Doctrine.{u', v', w'}} [R.IsPrimary] (ψ : Doctrine.Hom P R) (hψ : ψ.IsPrimary)
    (hφ : R.top (ψ.base.obj (⊤_ P.C)) ≤ ψ.app (⊤_ P.C) φ) :
    (addAxiomDesc P φ ψ).IsPrimary where
  map_top A := by
    rw [addAxiomDesc_app, addAxiom_top_val]
    exact app_reindex_terminal_eq_top ψ hφ A
  map_inf A a b := by
    rw [addAxiomDesc_app, addAxiom_inf_val, hψ.map_inf]
    rfl

/-- Factorization identity `(addAxiomHom P φ).comp (addAxiomDesc P φ ψ) = ψ` whenever `ψ` is
primary and validates `φ`. -/
theorem addAxiomHom_comp_addAxiomDesc (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (φ : P.fiber (⊤_ P.C)) {R : Doctrine.{u', v', w'}} [R.IsPrimary]
    (ψ : Doctrine.Hom P R) (hψ : ψ.IsPrimary)
    (hφ : R.top (ψ.base.obj (⊤_ P.C)) ≤ ψ.app (⊤_ P.C) φ) :
    (addAxiomHom P φ).comp (addAxiomDesc P φ ψ) = ψ := by
  cases ψ with
  | mk base app nat =>
    cases base with
    | mk obj map map_id map_comp =>
      refine Doctrine.Hom.ext rfl (heq_of_eq ?_)
      funext A
      apply OrderHom.ext
      funext α
      change app A (P.inf A (P.reindex (terminal.from A) φ) α) = app A α
      have htop : app A (P.reindex (terminal.from A) φ) = R.top (obj A) :=
        app_reindex_terminal_eq_top ⟨⟨obj, map, map_id, map_comp⟩, app, nat⟩ hφ A
      rw [hψ.map_inf, htop, R.top_inf]

/-- Strict uniqueness of the mediating morphism out of `addAxiom P φ`: any morphism `χ : P_φ → R`
satisfying `(addAxiomHom P φ).comp χ = ψ` equals `addAxiomDesc P φ ψ`. -/
theorem addAxiomDesc_unique (P : Doctrine.{u, v, w}) [P.IsPrimary] (φ : P.fiber (⊤_ P.C))
    {R : Doctrine.{u', v', w'}} (ψ : Doctrine.Hom P R)
    (χ : Doctrine.Hom (addAxiom P φ) R) (hχ : (addAxiomHom P φ).comp χ = ψ) :
    χ = addAxiomDesc P φ ψ := by
  subst hχ
  cases χ with
  | mk base app nat =>
    cases base with
    | mk obj map map_id map_comp =>
      refine Doctrine.Hom.ext rfl (heq_of_eq ?_)
      funext A
      apply OrderHom.ext
      funext α
      change app A α = app A ((addAxiomHom P φ).app A α.1)
      rw [addAxiomHom_app_of_le]

/-- Left whiskering of 2-cells along `addAxiomHom P φ` is a bijection on 2-cells. -/
noncomputable def addAxiomHom_whiskerLeft_equiv (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (φ : P.fiber (⊤_ P.C)) {R : Doctrine.{u', v', w'}}
    (χ₁ χ₂ : Doctrine.Hom (addAxiom P φ) R) :
    Doctrine.TwoCell χ₁ χ₂ ≃
      Doctrine.TwoCell ((addAxiomHom P φ).comp χ₁) ((addAxiomHom P φ).comp χ₂) where
  toFun := Doctrine.TwoCell.whiskerLeft (addAxiomHom P φ)
  invFun θ :=
    { natTrans :=
        { app := fun X ↦ θ.natTrans.app X
          naturality := fun _ _ f ↦ θ.natTrans.naturality f }
      le_reindex := fun X α ↦ by
        have h := θ.le_reindex X α.1
        change χ₁.app X ((addAxiomHom P φ).app X α.1) ≤
          R.reindex (θ.natTrans.app X) (χ₂.app X ((addAxiomHom P φ).app X α.1)) at h
        rw [addAxiomHom_app_of_le] at h
        exact h }
  left_inv θ := by apply Doctrine.TwoCell.ext; ext X; rfl
  right_inv θ := by apply Doctrine.TwoCell.ext; ext X; rfl

/-- Universal property of adding an axiom: every primary morphism `ψ : P → R` validating `φ`
factors uniquely through `addAxiomHom P φ` via a primary morphism. -/
theorem addAxiom_universal (P : Doctrine.{u, v, w}) [P.IsPrimary] (φ : P.fiber (⊤_ P.C))
    {R : Doctrine.{u', v', w'}} [R.IsPrimary] (ψ : Doctrine.Hom P R) (hψ : ψ.IsPrimary)
    (hφ : R.top (ψ.base.obj (⊤_ P.C)) ≤ ψ.app (⊤_ P.C) φ) :
    ∃! χ : Doctrine.Hom (addAxiom P φ) R,
      χ.IsPrimary ∧ (addAxiomHom P φ).comp χ = ψ :=
  ⟨addAxiomDesc P φ ψ,
    ⟨addAxiomDesc_isPrimary P φ ψ hψ hφ, addAxiomHom_comp_addAxiomDesc P φ ψ hψ hφ⟩,
    fun χ ⟨_, hχ⟩ ↦ addAxiomDesc_unique P φ ψ χ hχ⟩

/-- Two-categorical uniqueness up to unique compatible 2-cell isomorphism for factorizations
through `addAxiomHom P φ`. -/
theorem addAxiom_universal_twoCellIso (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (φ : P.fiber (⊤_ P.C)) {R : Doctrine.{u', v', w'}}
    {ψ : Doctrine.Hom P R} {χ₁ χ₂ : Doctrine.Hom (addAxiom P φ) R}
    (h₁ : (addAxiomHom P φ).comp χ₁ = ψ) (h₂ : (addAxiomHom P φ).comp χ₂ = ψ) :
    ∃! e : χ₁ ≅ χ₂,
      Doctrine.TwoCell.whiskerLeft (addAxiomHom P φ) e.hom = eqToHom (h₁.trans h₂.symm) := by
  have heq : χ₁ = χ₂ :=
    (addAxiomDesc_unique P φ ψ χ₁ h₁).trans (addAxiomDesc_unique P φ ψ χ₂ h₂).symm
  subst heq
  refine ⟨Iso.refl χ₁, by apply Doctrine.TwoCell.ext; ext X; rfl, fun e he ↦ ?_⟩
  apply Iso.ext
  exact (addAxiomHom_whiskerLeft_equiv P φ χ₁ χ₁).injective
    (he.trans (by apply Doctrine.TwoCell.ext; ext X; rfl))

/-! ### Preservation of additional logical structures under adding an axiom -/

/-- Adding an axiom to a doctrine with bottom elements yields a doctrine with bottom elements. -/
instance addAxiom_hasBot (P : Doctrine.{u, v, w}) [P.HasBot] (φ : P.fiber (⊤_ P.C)) :
    (addAxiom P φ).HasBot where
  exists_bot A := ⟨⟨P.bot A, P.bot_le _⟩, fun a ↦ P.bot_le a.1⟩
  reindex_bot {X Y} f bY hbY a := by
    have hb : bY.1 = P.bot Y := le_antisymm (hbY ⟨P.bot Y, P.bot_le _⟩) (P.bot_le bY.1)
    rw [addAxiom_le_iff, addAxiom_reindex_val, hb, P.reindex_bot]
    exact P.bot_le a.1

/-- Bottom elements in `addAxiom P φ` are computed in `P`. -/
@[simp] theorem addAxiom_bot_val (P : Doctrine.{u, v, w}) [P.HasBot] (φ : P.fiber (⊤_ P.C))
    (A : P.C) :
    ((addAxiom P φ).bot A).1 = P.bot A := by
  have h : (⟨P.bot A, P.bot_le _⟩ : (addAxiom P φ).fiber A) = (addAxiom P φ).bot A :=
    (addAxiom P φ).eq_bot_of_forall_le fun a ↦ P.bot_le a.1
  exact (congrArg Subtype.val h).symm

/-- Bounded top elements in `addAxiom P φ` agree with `P(!_A)(φ)`. -/
@[simp] theorem addAxiom_boundedTop_val (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.HasBot]
    (φ : P.fiber (⊤_ P.C)) (A : P.C) :
    ((addAxiom P φ).boundedTop A).1 = P.reindex (terminal.from A) φ := by
  rw [(addAxiom P φ).boundedTop_eq_top, addAxiom_top_val]

/-- `addAxiomHom P φ` preserves bottom elements. -/
theorem addAxiomHom_hasBot (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.HasBot]
    (φ : P.fiber (⊤_ P.C)) :
    (addAxiomHom P φ).HasBot where
  map_bot A := by
    apply Subtype.ext
    rw [addAxiomHom_app_val, addAxiom_bot_val]
    exact le_antisymm (P.inf_le_right _ _) (P.bot_le _)

/-- `addAxiomDesc P φ ψ` preserves bottom elements whenever `ψ` does. -/
theorem addAxiomDesc_hasBot (P : Doctrine.{u, v, w}) [P.HasBot] (φ : P.fiber (⊤_ P.C))
    {R : Doctrine.{u', v', w'}} [R.HasBot] (ψ : Doctrine.Hom P R) (hψ : ψ.HasBot) :
    (addAxiomDesc P φ ψ).HasBot where
  map_bot A := by rw [addAxiomDesc_app, addAxiom_bot_val, hψ.map_bot]; rfl

/-- `addAxiomHom P φ` is a bounded doctrine morphism when `P` is primary and bounded. -/
theorem addAxiomHom_isBounded (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.HasBot]
    (φ : P.fiber (⊤_ P.C)) :
    (addAxiomHom P φ).IsBounded :=
  Doctrine.Hom.IsBounded.of_isPrimary_hasBot
    (addAxiomHom_isPrimary P φ) (addAxiomHom_hasBot P φ)

/-- `addAxiomDesc P φ ψ` is bounded whenever `ψ` is primary, bounded, and validates `φ`. -/
theorem addAxiomDesc_isBounded (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.HasBot]
    (φ : P.fiber (⊤_ P.C)) {R : Doctrine.{u', v', w'}} [R.IsPrimary] [R.HasBot]
    (ψ : Doctrine.Hom P R) (hψp : ψ.IsPrimary) (hψb : ψ.IsBounded)
    (hφ : R.top (ψ.base.obj (⊤_ P.C)) ≤ ψ.app (⊤_ P.C) φ) :
    (addAxiomDesc P φ ψ).IsBounded :=
  Doctrine.Hom.IsBounded.of_isPrimary_hasBot
    (addAxiomDesc_isPrimary P φ ψ hψp hφ) (addAxiomDesc_hasBot P φ ψ hψb.toHasBot)

/-- Adding an axiom to a doctrine with finite joins yields a doctrine with finite joins. -/
instance addAxiom_hasFiniteJoins (P : Doctrine.{u, v, w}) [P.HasFiniteJoins]
    (φ : P.fiber (⊤_ P.C)) :
    (addAxiom P φ).HasFiniteJoins where
  exists_sup A a b := ⟨⟨P.sup A a.1 b.1, P.sup_le a.2 b.2⟩, fun _ ↦ P.sup_le_iff⟩
  reindex_sup {X Y} f a b j hj x := by
    have hjeq : j.1 = P.sup Y a.1 b.1 :=
      le_antisymm ((hj ⟨P.sup Y a.1 b.1, P.sup_le a.2 b.2⟩).mpr
          ⟨P.le_sup_left _ _, P.le_sup_right _ _⟩)
        (P.sup_le ((hj j).mp le_rfl).1 ((hj j).mp le_rfl).2)
    rw [addAxiom_le_iff, addAxiom_le_iff, addAxiom_le_iff, addAxiom_reindex_val,
      addAxiom_reindex_val, addAxiom_reindex_val, hjeq, P.reindex_sup, P.sup_le_iff]

/-- Binary joins in `addAxiom P φ` are computed in `P`. -/
@[simp] theorem addAxiom_sup_val (P : Doctrine.{u, v, w}) [P.HasFiniteJoins]
    (φ : P.fiber (⊤_ P.C)) (A : P.C) (a b : (addAxiom P φ).fiber A) :
    ((addAxiom P φ).sup A a b).1 = P.sup A a.1 b.1 := by
  have h : (⟨P.sup A a.1 b.1, P.sup_le a.2 b.2⟩ : (addAxiom P φ).fiber A) =
      (addAxiom P φ).sup A a b :=
    (addAxiom P φ).eq_sup_of_iff fun _ ↦ P.sup_le_iff
  exact (congrArg Subtype.val h).symm

/-- `addAxiomHom P φ` preserves finite joins on any Heyting doctrine (using distributivity). -/
theorem addAxiomHom_hasFiniteJoins (P : Doctrine.{u, v, w}) [P.IsHeyting]
    (φ : P.fiber (⊤_ P.C)) :
    (addAxiomHom P φ).HasFiniteJoins where
  toHasBot := addAxiomHom_hasBot P φ
  map_sup A a b := by
    apply Subtype.ext
    rw [addAxiomHom_app_val, addAxiom_sup_val, addAxiomHom_app_val, addAxiomHom_app_val]
    exact heyting_inf_sup P A (P.reindex (terminal.from A) φ) a b

/-- `addAxiomDesc P φ ψ` preserves finite joins whenever `ψ` does. -/
theorem addAxiomDesc_hasFiniteJoins (P : Doctrine.{u, v, w}) [P.HasFiniteJoins]
    (φ : P.fiber (⊤_ P.C)) {R : Doctrine.{u', v', w'}} [R.HasFiniteJoins]
    (ψ : Doctrine.Hom P R) (hψ : ψ.HasFiniteJoins) :
    (addAxiomDesc P φ ψ).HasFiniteJoins where
  toHasBot := addAxiomDesc_hasBot P φ ψ hψ.toHasBot
  map_sup A a b := by rw [addAxiomDesc_app, addAxiom_sup_val, hψ.map_sup]; rfl

/-- Adding an axiom to an implicational doctrine yields an implicational doctrine, with
implication `(a → b) ∧ P(!_A)(φ)`. -/
instance addAxiom_isImplicative (P : Doctrine.{u, v, w}) [P.IsImplicative]
    (φ : P.fiber (⊤_ P.C)) :
    (addAxiom P φ).IsImplicative where
  exists_imp A a b :=
    ⟨⟨P.inf A (P.imp A a.1 b.1) (P.reindex (terminal.from A) φ), P.inf_le_right _ _⟩,
      fun x ↦ by
        change x.1 ≤ P.inf A (P.imp A a.1 b.1) (P.reindex (terminal.from A) φ) ↔
          ((addAxiom P φ).inf A x a).1 ≤ b.1
        rw [addAxiom_inf_val, P.le_inf_iff, and_iff_left x.2, P.le_imp_iff]⟩
  reindex_imp {X Y} f a b c hc x := by
    let cand : (addAxiom P φ).fiber Y :=
      ⟨P.inf Y (P.imp Y a.1 b.1) (P.reindex (terminal.from Y) φ), P.inf_le_right _ _⟩
    have hceq : c.1 = P.inf Y (P.imp Y a.1 b.1) (P.reindex (terminal.from Y) φ) := by
      apply le_antisymm
      · refine P.le_inf ?_ c.2
        rw [P.le_imp_iff]
        have h := (hc c).mp le_rfl
        rwa [addAxiom_le_iff, addAxiom_inf_val] at h
      · have h : cand ≤ c := (hc cand).mpr (by
          rw [addAxiom_le_iff, addAxiom_inf_val]
          exact (P.inf_le_inf (P.inf_le_left _ _) le_rfl).trans (P.inf_imp_le a.1 b.1))
        exact h
    rw [addAxiom_le_iff, addAxiom_le_iff, addAxiom_reindex_val, addAxiom_inf_val,
      addAxiom_reindex_val, addAxiom_reindex_val, hceq, P.reindex_inf, P.reindex_imp,
      reindex_terminal_from_comp, P.le_inf_iff, and_iff_left x.2, P.le_imp_iff]

/-- Relative pseudocomplement in `addAxiom P φ` is `(a → b) ∧ P(!_A)(φ)`. -/
@[simp] theorem addAxiom_imp_val (P : Doctrine.{u, v, w}) [P.IsImplicative]
    (φ : P.fiber (⊤_ P.C)) (A : P.C) (a b : (addAxiom P φ).fiber A) :
    ((addAxiom P φ).imp A a b).1 =
      P.inf A (P.imp A a.1 b.1) (P.reindex (terminal.from A) φ) := by
  have h : (⟨P.inf A (P.imp A a.1 b.1) (P.reindex (terminal.from A) φ), P.inf_le_right _ _⟩ :
      (addAxiom P φ).fiber A) = (addAxiom P φ).imp A a b :=
    (addAxiom P φ).eq_imp_of_iff fun x ↦ by
      change x.1 ≤ P.inf A (P.imp A a.1 b.1) (P.reindex (terminal.from A) φ) ↔
        ((addAxiom P φ).inf A x a).1 ≤ b.1
      rw [addAxiom_inf_val, P.le_inf_iff, and_iff_left x.2, P.le_imp_iff]
  exact (congrArg Subtype.val h).symm

/-- Pseudocomplement in `addAxiom P φ` is `¬a ∧ P(!_A)(φ)`. -/
@[simp] theorem addAxiom_neg_val (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (φ : P.fiber (⊤_ P.C)) (A : P.C) (a : (addAxiom P φ).fiber A) :
    ((addAxiom P φ).neg A a).1 =
      P.inf A (P.neg A a.1) (P.reindex (terminal.from A) φ) := by
  rw [Doctrine.neg_def, addAxiom_imp_val, addAxiom_bot_val, P.neg_def]

/-- `addAxiomHom P φ` is an implicational doctrine morphism. -/
theorem addAxiomHom_isImplicative (P : Doctrine.{u, v, w}) [P.IsImplicative]
    (φ : P.fiber (⊤_ P.C)) :
    (addAxiomHom P φ).IsImplicative where
  toIsPrimary := addAxiomHom_isPrimary P φ
  map_imp A a b := by
    apply Subtype.ext
    rw [addAxiomHom_app_val, addAxiom_imp_val, addAxiomHom_app_val, addAxiomHom_app_val]
    set p := P.reindex (terminal.from A) φ
    have hiff : ∀ x : P.fiber A,
        x ≤ P.inf A p (P.imp A a b) ↔
          x ≤ P.inf A (P.imp A (P.inf A p a) (P.inf A p b)) p := fun x ↦ by
      rw [P.le_inf_iff, P.le_inf_iff, P.le_imp_iff, P.le_imp_iff]
      rw [and_comm (a := P.inf A x (P.inf A p a) ≤ P.inf A p b) (b := x ≤ p)]
      refine and_congr_right fun hxp ↦ ?_
      have hxpa : P.inf A x (P.inf A p a) = P.inf A x a :=
        le_antisymm (P.inf_le_inf le_rfl (P.inf_le_right _ _))
          (P.le_inf (P.inf_le_left _ _)
            (P.le_inf ((P.inf_le_left _ _).trans hxp) (P.inf_le_right _ _)))
      rw [hxpa, P.le_inf_iff, and_iff_right ((P.inf_le_left _ _).trans hxp)]
    exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- `addAxiomDesc P φ ψ` is implicational whenever `ψ` is implicational and validates `φ`. -/
theorem addAxiomDesc_isImplicative (P : Doctrine.{u, v, w}) [P.IsImplicative]
    (φ : P.fiber (⊤_ P.C)) {R : Doctrine.{u', v', w'}} [R.IsImplicative]
    (ψ : Doctrine.Hom P R) (hψ : ψ.IsImplicative)
    (hφ : R.top (ψ.base.obj (⊤_ P.C)) ≤ ψ.app (⊤_ P.C) φ) :
    (addAxiomDesc P φ ψ).IsImplicative where
  toIsPrimary := addAxiomDesc_isPrimary P φ ψ hψ.toIsPrimary hφ
  map_imp A a b := by
    rw [addAxiomDesc_app, addAxiom_imp_val, hψ.map_inf, hψ.map_imp,
      app_reindex_terminal_eq_top ψ hφ A, R.inf_top]
    rfl

/-- Adding an axiom to a Heyting doctrine yields a Heyting doctrine. -/
instance addAxiom_isHeyting (P : Doctrine.{u, v, w}) [P.IsHeyting] (φ : P.fiber (⊤_ P.C)) :
    (addAxiom P φ).IsHeyting where

/-- `addAxiomHom P φ` is a Heyting doctrine morphism. -/
theorem addAxiomHom_isHeyting (P : Doctrine.{u, v, w}) [P.IsHeyting] (φ : P.fiber (⊤_ P.C)) :
    (addAxiomHom P φ).IsHeyting :=
  ⟨addAxiomHom_isImplicative P φ, addAxiomHom_hasFiniteJoins P φ⟩

/-- `addAxiomDesc P φ ψ` is Heyting whenever `ψ` is Heyting and validates `φ`. -/
theorem addAxiomDesc_isHeyting (P : Doctrine.{u, v, w}) [P.IsHeyting] (φ : P.fiber (⊤_ P.C))
    {R : Doctrine.{u', v', w'}} [R.IsHeyting] (ψ : Doctrine.Hom P R) (hψ : ψ.IsHeyting)
    (hφ : R.top (ψ.base.obj (⊤_ P.C)) ≤ ψ.app (⊤_ P.C) φ) :
    (addAxiomDesc P φ ψ).IsHeyting :=
  ⟨addAxiomDesc_isImplicative P φ ψ hψ.toIsImplicative hφ,
    addAxiomDesc_hasFiniteJoins P φ ψ hψ.toHasFiniteJoins⟩

/-- Adding an axiom to a Boolean doctrine yields a Boolean doctrine. -/
instance addAxiom_isBoolean (P : Doctrine.{u, v, w}) [P.IsBoolean] (φ : P.fiber (⊤_ P.C)) :
    (addAxiom P φ).IsBoolean where
  neg_neg A a := by
    apply Subtype.ext
    rw [addAxiom_neg_val, addAxiom_neg_val]
    set p := P.reindex (terminal.from A) φ
    apply le_antisymm
    · have hle : P.inf A (P.neg A (P.inf A (P.neg A a.1) p)) p ≤ P.neg A (P.neg A a.1) := by
        rw [P.neg_def A (P.neg A a.1), P.le_imp_iff]
        have h1 : P.inf A (P.inf A (P.neg A (P.inf A (P.neg A a.1) p)) p) (P.neg A a.1) ≤
            P.neg A (P.inf A (P.neg A a.1) p) :=
          (P.inf_le_left _ _).trans (P.inf_le_left _ _)
        have h2 : P.inf A (P.inf A (P.neg A (P.inf A (P.neg A a.1) p)) p) (P.neg A a.1) ≤
            P.inf A (P.neg A a.1) p :=
          P.le_inf (P.inf_le_right _ _) ((P.inf_le_left _ _).trans (P.inf_le_right _ _))
        exact (P.le_inf h1 h2).trans (P.inf_imp_le _ (P.bot A))
      exact hle.trans_eq (P.neg_neg A a.1)
    · refine P.le_inf ?_ a.2
      rw [P.neg_def, P.le_imp_iff]
      exact (P.inf_le_inf le_rfl (P.inf_le_left _ _)).trans (P.imp_inf_le a.1 (P.bot A))

/-- `addAxiomHom P φ` is a Boolean doctrine morphism. -/
theorem addAxiomHom_isBoolean (P : Doctrine.{u, v, w}) [P.IsBoolean] (φ : P.fiber (⊤_ P.C)) :
    (addAxiomHom P φ).IsBoolean :=
  addAxiomHom_isHeyting P φ

/-- `addAxiomDesc P φ ψ` is Boolean whenever `ψ` is Boolean and validates `φ`. -/
theorem addAxiomDesc_isBoolean (P : Doctrine.{u, v, w}) [P.IsBoolean] (φ : P.fiber (⊤_ P.C))
    {R : Doctrine.{u', v', w'}} [R.IsBoolean] (ψ : Doctrine.Hom P R) (hψ : ψ.IsBoolean)
    (hφ : R.top (ψ.base.obj (⊤_ P.C)) ≤ ψ.app (⊤_ P.C) φ) :
    (addAxiomDesc P φ ψ).IsBoolean :=
  addAxiomDesc_isHeyting P φ ψ hψ hφ

private noncomputable def addAxiomEq (P : Doctrine.{u, v, w}) [P.IsElementary]
    (φ : P.fiber (⊤_ P.C)) (A : P.C) : (addAxiom P φ).fiber (A ⨯ A) :=
  ⟨P.inf (A ⨯ A) (Doctrine.IsElementary.eq P A) (P.reindex (terminal.from (A ⨯ A)) φ),
    P.inf_le_right _ _⟩

private lemma addAxiomEq_refl (P : Doctrine.{u, v, w}) [P.IsElementary]
    (φ : P.fiber (⊤_ P.C)) (A : P.C) :
    (addAxiom P φ).top A ≤
      (addAxiom P φ).reindex (prod.lift (𝟙 A) (𝟙 A)) (addAxiomEq P φ A) := by
  rw [addAxiom_le_iff, addAxiom_top_val, addAxiom_reindex_val]
  change P.reindex (terminal.from A) φ ≤
    P.reindex (prod.lift (𝟙 A) (𝟙 A))
      (P.inf (A ⨯ A) (Doctrine.IsElementary.eq P A) (P.reindex (terminal.from (A ⨯ A)) φ))
  rw [P.reindex_inf, Doctrine.IsElementary.reindex_diag_eq,
    reindex_terminal_from_comp, P.top_inf]

private lemma addAxiomEq_subst (P : Doctrine.{u, v, w}) [P.IsElementary]
    (φ : P.fiber (⊤_ P.C)) (A : P.C) (α : (addAxiom P φ).fiber A) :
    (addAxiom P φ).inf (A ⨯ A) ((addAxiom P φ).reindex prod.fst α) (addAxiomEq P φ A) ≤
      (addAxiom P φ).reindex prod.snd α := by
  rw [addAxiom_le_iff, addAxiom_inf_val, addAxiom_reindex_val, addAxiom_reindex_val]
  exact (P.inf_le_inf le_rfl (P.inf_le_left _ _)).trans
    (Doctrine.IsElementary.reindex_fst_inf_eq_le P A α.1)

private lemma addAxiomEq_prod (P : Doctrine.{u, v, w}) [P.IsElementary]
    (φ : P.fiber (⊤_ P.C)) (A B : P.C) :
    (addAxiom P φ).inf ((A ⨯ B) ⨯ (A ⨯ B))
        ((addAxiom P φ).reindex (prod.map prod.fst prod.fst) (addAxiomEq P φ A))
        ((addAxiom P φ).reindex (prod.map prod.snd prod.snd) (addAxiomEq P φ B)) ≤
      addAxiomEq P φ (A ⨯ B) := by
  rw [addAxiom_le_iff, addAxiom_inf_val, addAxiom_reindex_val, addAxiom_reindex_val]
  change P.inf ((A ⨯ B) ⨯ (A ⨯ B))
      (P.reindex (prod.map prod.fst prod.fst)
        (P.inf (A ⨯ A) (Doctrine.IsElementary.eq P A) (P.reindex (terminal.from (A ⨯ A)) φ)))
      (P.reindex (prod.map prod.snd prod.snd)
        (P.inf (B ⨯ B) (Doctrine.IsElementary.eq P B) (P.reindex (terminal.from (B ⨯ B)) φ))) ≤
    P.inf ((A ⨯ B) ⨯ (A ⨯ B)) (Doctrine.IsElementary.eq P (A ⨯ B))
      (P.reindex (terminal.from ((A ⨯ B) ⨯ (A ⨯ B))) φ)
  rw [P.reindex_inf, P.reindex_inf, reindex_terminal_from_comp, reindex_terminal_from_comp]
  refine P.le_inf ?_ ((P.inf_le_left _ _).trans (P.inf_le_right _ _))
  exact (P.inf_le_inf (P.inf_le_left _ _) (P.inf_le_left _ _)).trans
    (Doctrine.IsElementary.eq_box_le_eq_prod P A B)

/-- Adding an axiom to an elementary doctrine yields an elementary doctrine. -/
instance addAxiom_isElementary (P : Doctrine.{u, v, w}) [P.IsElementary]
    (φ : P.fiber (⊤_ P.C)) :
    (addAxiom P φ).IsElementary where
  exists_eq := ⟨addAxiomEq P φ, addAxiomEq_refl P φ, addAxiomEq_subst P φ, addAxiomEq_prod P φ⟩

/-- Fibered equality in `addAxiom P φ` is `δ_A ∧ P(!_{A ⨯ A})(φ)`. -/
@[simp] theorem addAxiom_eq_val (P : Doctrine.{u, v, w}) [P.IsElementary]
    (φ : P.fiber (⊤_ P.C)) (A : P.C) :
    (Doctrine.IsElementary.eq (addAxiom P φ) A).1 =
      P.inf (A ⨯ A) (Doctrine.IsElementary.eq P A) (P.reindex (terminal.from (A ⨯ A)) φ) := by
  have h := Doctrine.IsElementary.eq_unique (addAxiom P φ) (addAxiomEq P φ)
    (addAxiomEq_refl P φ) (addAxiomEq_subst P φ) (addAxiomEq_prod P φ) A
  exact (congrArg Subtype.val h).symm

/-- `addAxiomHom P φ` is an elementary doctrine morphism. -/
theorem addAxiomHom_isElementary (P : Doctrine.{u, v, w}) [P.IsElementary]
    (φ : P.fiber (⊤_ P.C)) :
    (addAxiomHom P φ).IsElementary where
  toIsPrimary := addAxiomHom_isPrimary P φ
  map_eq A := by
    apply Subtype.ext
    rw [addAxiomHom_app_val, addAxiom_reindex_val, addAxiom_eq_val]
    change P.inf (A ⨯ A) (P.reindex (terminal.from (A ⨯ A)) φ) (Doctrine.IsElementary.eq P A) =
      P.reindex (prodComparison (𝟭 P.C) A A)
        (P.inf (A ⨯ A) (Doctrine.IsElementary.eq P A) (P.reindex (terminal.from (A ⨯ A)) φ))
    rw [prodComparison_id, P.reindex_id (A ⨯ A), P.inf_comm]

/-- `addAxiomDesc P φ ψ` is elementary whenever `ψ` is elementary and validates `φ`. -/
theorem addAxiomDesc_isElementary (P : Doctrine.{u, v, w}) [P.IsElementary]
    (φ : P.fiber (⊤_ P.C)) {R : Doctrine.{u', v', w'}} [R.IsElementary]
    (ψ : Doctrine.Hom P R) (hψ : ψ.IsElementary)
    (hφ : R.top (ψ.base.obj (⊤_ P.C)) ≤ ψ.app (⊤_ P.C) φ) :
    (addAxiomDesc P φ ψ).IsElementary where
  toIsPrimary := addAxiomDesc_isPrimary P φ ψ hψ.toIsPrimary hφ
  map_eq A := by
    rw [addAxiomDesc_app, addAxiom_eq_val, hψ.map_inf, hψ.map_eq,
      app_reindex_terminal_eq_top ψ hφ (A ⨯ A), R.inf_top]
    rfl

private noncomputable def addAxiomExists (P : Doctrine.{u, v, w}) [P.IsExistential]
    (φ : P.fiber (⊤_ P.C)) (C B : P.C) :
    (addAxiom P φ).fiber (C ⨯ B) →o (addAxiom P φ).fiber C where
  toFun α := ⟨P.existsQuant C B α.1,
    P.existsQuant_le_iff.mpr (α.2.trans_eq (reindex_terminal_from_comp P φ prod.fst).symm)⟩
  monotone' _ _ h := (P.existsQuant C B).monotone h

/-- Adding an axiom to an existential doctrine yields an existential doctrine. -/
instance addAxiom_isExistential (P : Doctrine.{u, v, w}) [P.IsExistential]
    (φ : P.fiber (⊤_ P.C)) :
    (addAxiom P φ).IsExistential where
  exists_quant := by
    refine ⟨addAxiomExists P φ, ?_, ?_, ?_⟩
    · intro C B α β
      exact P.existsQuant_le_iff
    · intro C C' B f α
      apply Subtype.ext
      exact P.existsQuant_reindex_map_id B f α.1
    · intro C B α β
      apply Subtype.ext
      change P.existsQuant C B
          ((addAxiom P φ).inf (C ⨯ B) α ((addAxiom P φ).reindex prod.fst β)).1
        = ((addAxiom P φ).inf C (addAxiomExists P φ C B α) β).1
      rw [addAxiom_inf_val, addAxiom_inf_val, addAxiom_reindex_val]
      exact P.existsQuant_inf_reindex_fst C B α.1 β.1

/-- Existential quantification in `addAxiom P φ` is computed in `P`. -/
@[simp] theorem addAxiom_existsQuant_val (P : Doctrine.{u, v, w}) [P.IsExistential]
    (φ : P.fiber (⊤_ P.C)) (C B : P.C) (α : (addAxiom P φ).fiber (C ⨯ B)) :
    ((addAxiom P φ).existsQuant C B α).1 = P.existsQuant C B α.1 := by
  have h : addAxiomExists P φ C B α = (addAxiom P φ).existsQuant C B α :=
    (addAxiom P φ).eq_existsQuant_of_adj fun _ ↦ P.existsQuant_le_iff
  exact (congrArg Subtype.val h).symm

/-- `addAxiomHom P φ` is an existential doctrine morphism. -/
theorem addAxiomHom_isExistential (P : Doctrine.{u, v, w}) [P.IsExistential]
    (φ : P.fiber (⊤_ P.C)) :
    (addAxiomHom P φ).IsExistential where
  toIsPrimary := addAxiomHom_isPrimary P φ
  map_exists C B α := by
    apply Subtype.ext
    rw [addAxiomHom_app_val, addAxiom_existsQuant_val, addAxiom_reindex_val, addAxiomHom_app_val]
    change P.inf C (P.reindex (terminal.from C) φ) (P.existsQuant C B α) =
      P.existsQuant C B (P.reindex (inv (prodComparison (𝟭 P.C) C B))
        (P.inf (C ⨯ B) (P.reindex (terminal.from (C ⨯ B)) φ) α))
    rw [inv_prodComparison_id, P.reindex_id (C ⨯ B),
      ← reindex_terminal_from_comp P φ (prod.fst : C ⨯ B ⟶ C),
      P.inf_comm (X := C ⨯ B), P.existsQuant_inf_reindex_fst, P.inf_comm]

/-- `addAxiomDesc P φ ψ` is existential whenever `ψ` is existential and validates `φ`. -/
theorem addAxiomDesc_isExistential (P : Doctrine.{u, v, w}) [P.IsExistential]
    (φ : P.fiber (⊤_ P.C)) {R : Doctrine.{u', v', w'}} [R.IsExistential]
    (ψ : Doctrine.Hom P R) (hψ : ψ.IsExistential)
    (hφ : R.top (ψ.base.obj (⊤_ P.C)) ≤ ψ.app (⊤_ P.C) φ) :
    (addAxiomDesc P φ ψ).IsExistential where
  toIsPrimary := addAxiomDesc_isPrimary P φ ψ hψ.toIsPrimary hφ
  map_exists C B α := by rw [addAxiomDesc_app, addAxiom_existsQuant_val, hψ.map_exists]; rfl

private noncomputable def addAxiomForall (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.IsUniversal]
    (φ : P.fiber (⊤_ P.C)) (C B : P.C) :
    (addAxiom P φ).fiber (C ⨯ B) →o (addAxiom P φ).fiber C where
  toFun α := ⟨P.inf C (P.forallQuant C B α.1) (P.reindex (terminal.from C) φ), P.inf_le_right _ _⟩
  monotone' _ _ h := P.inf_le_inf ((P.forallQuant C B).monotone h) le_rfl

/-- Adding an axiom to a primary universal doctrine yields a universal doctrine, with
universal quantifier `(∀_C^B α) ∧ P(!_C)(φ)`. -/
instance addAxiom_isUniversal (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.IsUniversal]
    (φ : P.fiber (⊤_ P.C)) :
    (addAxiom P φ).IsUniversal where
  exists_quant := by
    refine ⟨addAxiomForall P φ, ?_, ?_⟩
    · intro C B β α
      change β.1 ≤ P.inf C (P.forallQuant C B α.1) (P.reindex (terminal.from C) φ) ↔
        P.reindex prod.fst β.1 ≤ α.1
      rw [P.le_inf_iff, and_iff_left β.2, P.le_forallQuant_iff]
    · intro C C' B f α
      apply Subtype.ext
      change P.reindex f (P.inf C' (P.forallQuant C' B α.1) (P.reindex (terminal.from C') φ)) =
        P.inf C (P.forallQuant C B (P.reindex (prod.map f (𝟙 B)) α.1))
          (P.reindex (terminal.from C) φ)
      rw [P.reindex_inf, P.forallQuant_reindex_map_id, reindex_terminal_from_comp]

/-- Universal quantification in `addAxiom P φ` is `(∀_C^B α) ∧ P(!_C)(φ)`. -/
@[simp] theorem addAxiom_forallQuant_val (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.IsUniversal]
    (φ : P.fiber (⊤_ P.C)) (C B : P.C) (α : (addAxiom P φ).fiber (C ⨯ B)) :
    ((addAxiom P φ).forallQuant C B α).1 =
      P.inf C (P.forallQuant C B α.1) (P.reindex (terminal.from C) φ) := by
  have h : addAxiomForall P φ C B α = (addAxiom P φ).forallQuant C B α :=
    (addAxiom P φ).eq_forallQuant_of_adj fun β ↦ by
      change β.1 ≤ P.inf C (P.forallQuant C B α.1) (P.reindex (terminal.from C) φ) ↔
        P.reindex prod.fst β.1 ≤ α.1
      rw [P.le_inf_iff, and_iff_left β.2, P.le_forallQuant_iff]
  exact (congrArg Subtype.val h).symm

/-- `addAxiomHom P φ` is a universal doctrine morphism. -/
theorem addAxiomHom_isUniversal (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.IsUniversal]
    (φ : P.fiber (⊤_ P.C)) :
    (addAxiomHom P φ).IsUniversal where
  map_forall C B α := by
    apply Subtype.ext
    rw [addAxiomHom_app_val, addAxiom_forallQuant_val, addAxiom_reindex_val, addAxiomHom_app_val]
    change P.inf C (P.reindex (terminal.from C) φ) (P.forallQuant C B α) =
      P.inf C (P.forallQuant C B (P.reindex (inv (prodComparison (𝟭 P.C) C B))
        (P.inf (C ⨯ B) (P.reindex (terminal.from (C ⨯ B)) φ) α)))
        (P.reindex (terminal.from C) φ)
    rw [inv_prodComparison_id, P.reindex_id (C ⨯ B)]
    set pC := P.reindex (terminal.from C) φ
    have hiff : ∀ x : P.fiber C,
        x ≤ P.inf C pC (P.forallQuant C B α) ↔
          x ≤ P.inf C (P.forallQuant C B (P.inf (C ⨯ B) (P.reindex (terminal.from (C ⨯ B)) φ) α))
            pC := fun x ↦ by
      rw [P.le_inf_iff, P.le_inf_iff, P.le_forallQuant_iff, P.le_forallQuant_iff, P.le_inf_iff]
      rw [and_comm (a := P.reindex prod.fst x ≤ P.reindex (terminal.from (C ⨯ B)) φ ∧
        P.reindex prod.fst x ≤ α) (b := x ≤ pC)]
      refine and_congr_right fun hxp ↦ ?_
      have hxp' : P.reindex (prod.fst : C ⨯ B ⟶ C) x ≤ P.reindex (terminal.from (C ⨯ B)) φ :=
        (P.reindex_mono prod.fst hxp).trans_eq (reindex_terminal_from_comp P φ prod.fst)
      exact (and_iff_right hxp').symm
    exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- `addAxiomDesc P φ ψ` is universal whenever `ψ` is primary, universal, and validates `φ`. -/
theorem addAxiomDesc_isUniversal (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.IsUniversal]
    (φ : P.fiber (⊤_ P.C)) {R : Doctrine.{u', v', w'}} [R.IsPrimary] [R.IsUniversal]
    (ψ : Doctrine.Hom P R) (hψp : ψ.IsPrimary) (hψu : ψ.IsUniversal)
    (hφ : R.top (ψ.base.obj (⊤_ P.C)) ≤ ψ.app (⊤_ P.C) φ) :
    (addAxiomDesc P φ ψ).IsUniversal where
  map_forall C B α := by
    rw [addAxiomDesc_app, addAxiom_forallQuant_val, hψp.map_inf, hψu.map_forall,
      app_reindex_terminal_eq_top ψ hφ C, R.inf_top]
    rfl

/-! ### Part B: Doctrine topologies `P_j` and double-negation Booleanization `P_{¬¬}` -/

/-- A Lawvere–Tierney topology on a primary doctrine `P` is a natural family of monotone,
meet- and top-preserving closure operators `j_X : P(X) →o P(X)`. -/
@[ext]
structure DoctrineTopology (P : Doctrine.{u, v, w}) [P.IsPrimary] : Type (max u v w) where
  /-- Fiberwise closure operator `j_X : P(X) →o P(X)`. -/
  app : ∀ X : P.C, P.fiber X →o P.fiber X
  /-- Naturality of `j` with respect to reindexing. -/
  naturality : ∀ {X Y : P.C} (f : X ⟶ Y) (α : P.fiber Y),
    app X (P.reindex f α) = P.reindex f (app Y α)
  /-- Preservation of fiber top elements. -/
  map_top : ∀ X : P.C, app X (P.top X) = P.top X
  /-- Preservation of fiber binary meets. -/
  map_inf : ∀ (X : P.C) (a b : P.fiber X),
    app X (P.inf X a b) = P.inf X (app X a) (app X b)
  /-- Inflationarity: `α ≤ j_X(α)`. -/
  le_app : ∀ (X : P.C) (α : P.fiber X), α ≤ app X α
  /-- Idempotence: `j_X(j_X(α)) = j_X(α)`. -/
  idemp : ∀ (X : P.C) (α : P.fiber X), app X (app X α) = app X α

namespace DoctrineTopology

/-- Naturality of a doctrine topology with respect to reindexing. -/
@[simp] theorem app_reindex {P : Doctrine.{u, v, w}} [P.IsPrimary] (j : DoctrineTopology P)
    {X Y : P.C} (f : X ⟶ Y) (α : P.fiber Y) :
    j.app X (P.reindex f α) = P.reindex f (j.app Y α) :=
  j.naturality f α

/-- Monotonicity of each component `j.app X`. -/
theorem app_mono {P : Doctrine.{u, v, w}} [P.IsPrimary] (j : DoctrineTopology P) (X : P.C) :
    Monotone (j.app X) :=
  (j.app X).monotone

/-- Closure adjunction into a `j`-closed predicate: `j_X(α) ≤ β ↔ α ≤ β` when `j_X(β) = β`. -/
theorem app_le_iff {P : Doctrine.{u, v, w}} [P.IsPrimary] (j : DoctrineTopology P) {X : P.C}
    {α β : P.fiber X} (hβ : j.app X β = β) :
    j.app X α ≤ β ↔ α ≤ β :=
  ⟨fun h ↦ (j.le_app X α).trans h, fun h ↦ (j.app_mono X h).trans_eq hβ⟩

/-- View a topology `j` on `P` as a primary doctrine endomorphism `(id_C, j) : P → P`. -/
@[expose] def toHom {P : Doctrine.{u, v, w}} [P.IsPrimary] (j : DoctrineTopology P) :
    Doctrine.Hom P P where
  base := 𝟭 P.C
  preservesFiniteProducts := (Doctrine.Hom.id P).preservesFiniteProducts
  app := j.app
  naturality := j.naturality

/-- The base functor of `j.toHom` is `𝟭 P.C`. -/
theorem toHom_base {P : Doctrine.{u, v, w}} [P.IsPrimary] (j : DoctrineTopology P) :
    j.toHom.base = 𝟭 P.C := rfl

/-- Action of `j.toHom` on fibers. -/
@[simp] theorem toHom_app {P : Doctrine.{u, v, w}} [P.IsPrimary] (j : DoctrineTopology P)
    (X : P.C) (α : P.fiber X) :
    j.toHom.app X α = j.app X α := rfl

/-- Every doctrine topology yields a primary doctrine endomorphism. -/
theorem toHom_isPrimary {P : Doctrine.{u, v, w}} [P.IsPrimary] (j : DoctrineTopology P) :
    j.toHom.IsPrimary :=
  ⟨j.map_top, j.map_inf⟩

/-- In an implicational doctrine, any implication `a → b` into a `j`-closed consequent `b` is
already `j`-closed. -/
theorem app_imp_of_closed {P : Doctrine.{u, v, w}} [P.IsImplicative] (j : DoctrineTopology P)
    {X : P.C} (a : P.fiber X) {b : P.fiber X} (hb : j.app X b = b) :
    j.app X (P.imp X a b) = P.imp X a b := by
  apply le_antisymm _ (j.le_app X _)
  rw [P.le_imp_iff]
  calc P.inf X (j.app X (P.imp X a b)) a
      ≤ P.inf X (j.app X (P.imp X a b)) (j.app X a) := P.inf_le_inf le_rfl (j.le_app X a)
    _ = j.app X (P.inf X (P.imp X a b) a) := (j.map_inf X _ _).symm
    _ ≤ j.app X b := j.app_mono X (P.inf_imp_le a b)
    _ = b := hb

end DoctrineTopology

/-- The fiber of `j`-closed predicates over `X : P.C`. -/
abbrev ClosedFiber (P : Doctrine.{u, v, w}) [P.IsPrimary] (j : DoctrineTopology P)
    (X : P.C) : Type w :=
  { α : P.fiber X // j.app X α = α }

/-- Functor `P_j : P.Cᵒᵖ ⥤ PartOrd` underlying `closedSubdoctrine P j`. -/
@[expose] def closedSubdoctrineFunctor (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (j : DoctrineTopology P) : P.Cᵒᵖ ⥤ PartOrd.{w} where
  obj X := PartOrd.of (ClosedFiber P j (unop X))
  map {X Y} f := PartOrd.ofHom
    ⟨fun α ↦ ⟨P.reindex f.unop α.1, by rw [j.naturality, α.2]⟩,
      fun _ _ h ↦ P.reindex_mono f.unop h⟩
  map_id X := by ext α; exact P.reindex_id (unop X) α.1
  map_comp f g := by ext α; exact P.reindex_comp g.unop f.unop α.1

/-- The doctrine `P_j` of `j`-closed predicates for a topology `j` on a primary doctrine `P`. -/
abbrev closedSubdoctrine (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (j : DoctrineTopology P) : Doctrine.{u, v, w} :=
  ⟨P.C, closedSubdoctrineFunctor P j⟩

/-- The base category of `closedSubdoctrine P j` is `P.C`. -/
theorem closedSubdoctrine_C (P : Doctrine.{u, v, w}) [P.IsPrimary] (j : DoctrineTopology P) :
    (closedSubdoctrine P j).C = P.C := rfl

/-- Fiber identification for `closedSubdoctrine P j`. -/
theorem closedSubdoctrine_fiber (P : Doctrine.{u, v, w}) [P.IsPrimary] (j : DoctrineTopology P)
    (X : P.C) :
    ((closedSubdoctrine P j).fiber X : Type w) = ClosedFiber P j X := rfl

/-- The order on fibers of `closedSubdoctrine P j` is inherited from `P`. -/
@[simp] theorem closedSubdoctrine_le_iff {P : Doctrine.{u, v, w}} [P.IsPrimary]
    {j : DoctrineTopology P} {X : P.C} {α β : (closedSubdoctrine P j).fiber X} :
    α ≤ β ↔ α.1 ≤ β.1 := Iff.rfl

/-- Reindexing in `closedSubdoctrine P j` is computed by `P.reindex`. -/
@[simp] theorem closedSubdoctrine_reindex_val (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (j : DoctrineTopology P) {X Y : P.C} (f : X ⟶ Y) (α : (closedSubdoctrine P j).fiber Y) :
    ((closedSubdoctrine P j).reindex f α).1 = P.reindex f α.1 := rfl

/-- The canonical sheafification morphism `(id_C, j) : P → P_j`. -/
@[expose] def closedSubdoctrineHom (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (j : DoctrineTopology P) : Doctrine.Hom P (closedSubdoctrine P j) where
  base := 𝟭 P.C
  preservesFiniteProducts := (Doctrine.Hom.id P).preservesFiniteProducts
  app X := ⟨fun α ↦ ⟨j.app X α, j.idemp X α⟩, fun _ _ h ↦ j.app_mono X h⟩
  naturality f α := Subtype.ext (j.naturality f α)

/-- The base functor of `closedSubdoctrineHom P j` is `𝟭 P.C`. -/
theorem closedSubdoctrineHom_base (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (j : DoctrineTopology P) :
    (closedSubdoctrineHom P j).base = 𝟭 P.C := rfl

/-- Action of `closedSubdoctrineHom P j` on fiber elements. -/
@[simp] theorem closedSubdoctrineHom_app_val (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (j : DoctrineTopology P) (X : P.C) (α : P.fiber X) :
    ((closedSubdoctrineHom P j).app X α).1 = j.app X α := rfl

/-- `closedSubdoctrineHom P j` fixes every `j`-closed predicate. -/
@[simp] theorem closedSubdoctrineHom_app_of_closed (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (j : DoctrineTopology P) (X : P.C) (α : (closedSubdoctrine P j).fiber X) :
    (closedSubdoctrineHom P j).app X α.1 = α :=
  Subtype.ext α.2

/-- The doctrine `P_j` of `j`-closed elements is primary, with `⊤` and `∧` computed in `P`. -/
instance closedSubdoctrine_isPrimary (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (j : DoctrineTopology P) :
    (closedSubdoctrine P j).IsPrimary where
  exists_top X := ⟨⟨P.top X, j.map_top X⟩, fun a ↦ P.le_top a.1⟩
  exists_inf X a b := ⟨⟨P.inf X a.1 b.1, by rw [j.map_inf, a.2, b.2]⟩, fun _ ↦ P.le_inf_iff⟩
  reindex_top {X Y} f tY htY a := by
    have ht : tY.1 = P.top Y := le_antisymm (P.le_top _) (htY ⟨P.top Y, j.map_top Y⟩)
    rw [closedSubdoctrine_le_iff, closedSubdoctrine_reindex_val, ht, P.reindex_top]
    exact P.le_top a.1
  reindex_inf {X Y} f a b m hm x := by
    have hmeq : m.1 = P.inf Y a.1 b.1 :=
      le_antisymm (P.le_inf ((hm m).mp le_rfl).1 ((hm m).mp le_rfl).2)
        ((hm ⟨P.inf Y a.1 b.1, by rw [j.map_inf, a.2, b.2]⟩).mpr
          ⟨P.inf_le_left _ _, P.inf_le_right _ _⟩)
    rw [closedSubdoctrine_le_iff, closedSubdoctrine_le_iff, closedSubdoctrine_le_iff,
      closedSubdoctrine_reindex_val, closedSubdoctrine_reindex_val,
      closedSubdoctrine_reindex_val, hmeq, P.reindex_inf, P.le_inf_iff]

/-- Top elements in `closedSubdoctrine P j` are computed in `P`. -/
@[simp] theorem closedSubdoctrine_top_val (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (j : DoctrineTopology P) (X : P.C) :
    ((closedSubdoctrine P j).top X).1 = P.top X := by
  have h : (⟨P.top X, j.map_top X⟩ : (closedSubdoctrine P j).fiber X) =
      (closedSubdoctrine P j).top X :=
    (closedSubdoctrine P j).eq_top_of_forall_le fun a ↦ P.le_top a.1
  exact (congrArg Subtype.val h).symm

/-- Binary meets in `closedSubdoctrine P j` are computed in `P`. -/
@[simp] theorem closedSubdoctrine_inf_val (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (j : DoctrineTopology P) (X : P.C) (a b : (closedSubdoctrine P j).fiber X) :
    ((closedSubdoctrine P j).inf X a b).1 = P.inf X a.1 b.1 := by
  have h : (⟨P.inf X a.1 b.1, by rw [j.map_inf, a.2, b.2]⟩ : (closedSubdoctrine P j).fiber X) =
      (closedSubdoctrine P j).inf X a b :=
    (closedSubdoctrine P j).eq_inf_of_iff fun _ ↦ P.le_inf_iff
  exact (congrArg Subtype.val h).symm

/-- `closedSubdoctrineHom P j` is a primary doctrine morphism. -/
theorem closedSubdoctrineHom_isPrimary (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (j : DoctrineTopology P) :
    (closedSubdoctrineHom P j).IsPrimary where
  map_top X := Subtype.ext (by
    change j.app X (P.top X) = ((closedSubdoctrine P j).top X).1
    rw [closedSubdoctrine_top_val, j.map_top])
  map_inf X a b := Subtype.ext (by
    let fa : (closedSubdoctrine P j).fiber X := (closedSubdoctrineHom P j).app X a
    let fb : (closedSubdoctrine P j).fiber X := (closedSubdoctrineHom P j).app X b
    change j.app X (P.inf X a b) = ((closedSubdoctrine P j).inf X fa fb).1
    rw [closedSubdoctrine_inf_val]
    exact j.map_inf X a b)

/-- If `P` is implicational, then `closedSubdoctrine P j` is implicational with implication
computed in `P`. -/
instance closedSubdoctrine_isImplicative (P : Doctrine.{u, v, w}) [P.IsImplicative]
    (j : DoctrineTopology P) :
    (closedSubdoctrine P j).IsImplicative where
  exists_imp X a b :=
    ⟨⟨P.imp X a.1 b.1, j.app_imp_of_closed a.1 b.2⟩, fun x ↦ by
      change x.1 ≤ P.imp X a.1 b.1 ↔ ((closedSubdoctrine P j).inf X x a).1 ≤ b.1
      rw [closedSubdoctrine_inf_val, P.le_imp_iff]⟩
  reindex_imp {X Y} f a b c hc x := by
    let cand : (closedSubdoctrine P j).fiber Y :=
      ⟨P.imp Y a.1 b.1, j.app_imp_of_closed a.1 b.2⟩
    have hceq : c.1 = P.imp Y a.1 b.1 := by
      apply le_antisymm
      · rw [P.le_imp_iff]
        have h := (hc c).mp le_rfl
        rwa [closedSubdoctrine_le_iff, closedSubdoctrine_inf_val] at h
      · have h : cand ≤ c := (hc cand).mpr (by
          rw [closedSubdoctrine_le_iff, closedSubdoctrine_inf_val]
          exact P.inf_imp_le a.1 b.1)
        exact h
    rw [closedSubdoctrine_le_iff, closedSubdoctrine_le_iff, closedSubdoctrine_reindex_val,
      closedSubdoctrine_inf_val, closedSubdoctrine_reindex_val, closedSubdoctrine_reindex_val,
      hceq, P.reindex_imp, P.le_imp_iff]

/-- Implication in `closedSubdoctrine P j` is computed in `P`. -/
@[simp] theorem closedSubdoctrine_imp_val (P : Doctrine.{u, v, w}) [P.IsImplicative]
    (j : DoctrineTopology P) (X : P.C) (a b : (closedSubdoctrine P j).fiber X) :
    ((closedSubdoctrine P j).imp X a b).1 = P.imp X a.1 b.1 := by
  have h : (⟨P.imp X a.1 b.1, j.app_imp_of_closed a.1 b.2⟩ : (closedSubdoctrine P j).fiber X) =
      (closedSubdoctrine P j).imp X a b :=
    (closedSubdoctrine P j).eq_imp_of_iff fun x ↦ by
      change x.1 ≤ P.imp X a.1 b.1 ↔ ((closedSubdoctrine P j).inf X x a).1 ≤ b.1
      rw [closedSubdoctrine_inf_val, P.le_imp_iff]
  exact (congrArg Subtype.val h).symm

private noncomputable def closedEq (P : Doctrine.{u, v, w}) [P.IsElementary]
    (j : DoctrineTopology P) (A : P.C) : (closedSubdoctrine P j).fiber (A ⨯ A) :=
  ⟨j.app (A ⨯ A) (Doctrine.IsElementary.eq P A), j.idemp _ _⟩

private lemma closedEq_refl (P : Doctrine.{u, v, w}) [P.IsElementary]
    (j : DoctrineTopology P) (A : P.C) :
    (closedSubdoctrine P j).top A ≤
      (closedSubdoctrine P j).reindex (prod.lift (𝟙 A) (𝟙 A)) (closedEq P j A) := by
  rw [closedSubdoctrine_le_iff, closedSubdoctrine_top_val, closedSubdoctrine_reindex_val]
  change P.top A ≤
    P.reindex (prod.lift (𝟙 A) (𝟙 A)) (j.app (A ⨯ A) (Doctrine.IsElementary.eq P A))
  rw [← j.naturality, Doctrine.IsElementary.reindex_diag_eq, j.map_top]

private lemma closedEq_subst (P : Doctrine.{u, v, w}) [P.IsElementary]
    (j : DoctrineTopology P) (A : P.C) (α : (closedSubdoctrine P j).fiber A) :
    (closedSubdoctrine P j).inf (A ⨯ A)
        ((closedSubdoctrine P j).reindex prod.fst α) (closedEq P j A) ≤
      (closedSubdoctrine P j).reindex prod.snd α := by
  rw [closedSubdoctrine_le_iff, closedSubdoctrine_inf_val, closedSubdoctrine_reindex_val,
    closedSubdoctrine_reindex_val]
  change P.inf (A ⨯ A) (P.reindex prod.fst α.1) (j.app (A ⨯ A) (Doctrine.IsElementary.eq P A)) ≤
    P.reindex prod.snd α.1
  calc P.inf (A ⨯ A) (P.reindex prod.fst α.1) (j.app (A ⨯ A) (Doctrine.IsElementary.eq P A))
      ≤ P.inf (A ⨯ A) (j.app (A ⨯ A) (P.reindex prod.fst α.1))
          (j.app (A ⨯ A) (Doctrine.IsElementary.eq P A)) :=
        P.inf_le_inf (j.le_app _ _) le_rfl
    _ = j.app (A ⨯ A) (P.inf (A ⨯ A) (P.reindex prod.fst α.1) (Doctrine.IsElementary.eq P A)) :=
        (j.map_inf _ _ _).symm
    _ ≤ j.app (A ⨯ A) (P.reindex prod.snd α.1) :=
        j.app_mono _ (Doctrine.IsElementary.reindex_fst_inf_eq_le P A α.1)
    _ = P.reindex prod.snd (j.app A α.1) := j.naturality _ _
    _ = P.reindex prod.snd α.1 := by rw [α.2]

private lemma closedEq_prod (P : Doctrine.{u, v, w}) [P.IsElementary]
    (j : DoctrineTopology P) (A B : P.C) :
    (closedSubdoctrine P j).inf ((A ⨯ B) ⨯ (A ⨯ B))
        ((closedSubdoctrine P j).reindex (prod.map prod.fst prod.fst) (closedEq P j A))
        ((closedSubdoctrine P j).reindex (prod.map prod.snd prod.snd) (closedEq P j B)) ≤
      closedEq P j (A ⨯ B) := by
  rw [closedSubdoctrine_le_iff, closedSubdoctrine_inf_val, closedSubdoctrine_reindex_val,
    closedSubdoctrine_reindex_val]
  change P.inf ((A ⨯ B) ⨯ (A ⨯ B))
      (P.reindex (prod.map prod.fst prod.fst) (j.app (A ⨯ A) (Doctrine.IsElementary.eq P A)))
      (P.reindex (prod.map prod.snd prod.snd) (j.app (B ⨯ B) (Doctrine.IsElementary.eq P B))) ≤
    j.app ((A ⨯ B) ⨯ (A ⨯ B)) (Doctrine.IsElementary.eq P (A ⨯ B))
  rw [← j.naturality, ← j.naturality, ← j.map_inf]
  exact j.app_mono _ (Doctrine.IsElementary.eq_box_le_eq_prod P A B)

/-- If `P` is elementary, then `closedSubdoctrine P j` is elementary with fibered equality
`j_{A ⨯ A}(δ_A)`. -/
instance closedSubdoctrine_isElementary (P : Doctrine.{u, v, w}) [P.IsElementary]
    (j : DoctrineTopology P) :
    (closedSubdoctrine P j).IsElementary where
  exists_eq := ⟨closedEq P j, closedEq_refl P j, closedEq_subst P j, closedEq_prod P j⟩

/-- Fibered equality in `closedSubdoctrine P j` is `j_{A ⨯ A}(δ_A)`. -/
@[simp] theorem closedSubdoctrine_eq_val (P : Doctrine.{u, v, w}) [P.IsElementary]
    (j : DoctrineTopology P) (A : P.C) :
    (Doctrine.IsElementary.eq (closedSubdoctrine P j) A).1 =
      j.app (A ⨯ A) (Doctrine.IsElementary.eq P A) := by
  have h := Doctrine.IsElementary.eq_unique (closedSubdoctrine P j) (closedEq P j)
    (closedEq_refl P j) (closedEq_subst P j) (closedEq_prod P j) A
  exact (congrArg Subtype.val h).symm

/-- `closedSubdoctrineHom P j` is an elementary doctrine morphism. -/
theorem closedSubdoctrineHom_isElementary (P : Doctrine.{u, v, w}) [P.IsElementary]
    (j : DoctrineTopology P) :
    (closedSubdoctrineHom P j).IsElementary where
  toIsPrimary := closedSubdoctrineHom_isPrimary P j
  map_eq A := by
    apply Subtype.ext
    rw [closedSubdoctrineHom_app_val, closedSubdoctrine_reindex_val, closedSubdoctrine_eq_val]
    change j.app (A ⨯ A) (Doctrine.IsElementary.eq P A) =
      P.reindex (prodComparison (𝟭 P.C) A A) (j.app (A ⨯ A) (Doctrine.IsElementary.eq P A))
    rw [prodComparison_id]
    exact (P.reindex_id (A ⨯ A) _).symm

private noncomputable def closedExists (P : Doctrine.{u, v, w}) [P.IsExistential]
    (j : DoctrineTopology P) (C B : P.C) :
    (closedSubdoctrine P j).fiber (C ⨯ B) →o (closedSubdoctrine P j).fiber C where
  toFun α := ⟨j.app C (P.existsQuant C B α.1), j.idemp _ _⟩
  monotone' _ _ h := j.app_mono C ((P.existsQuant C B).monotone h)

/-- If `P` is existential, then `closedSubdoctrine P j` is existential with quantifier
`j_C(∃_C^B α)`. -/
instance closedSubdoctrine_isExistential (P : Doctrine.{u, v, w}) [P.IsExistential]
    (j : DoctrineTopology P) :
    (closedSubdoctrine P j).IsExistential where
  exists_quant := by
    refine ⟨closedExists P j, ?_, ?_, ?_⟩
    · intro C B α β
      change j.app C (P.existsQuant C B α.1) ≤ β.1 ↔ α.1 ≤ P.reindex prod.fst β.1
      rw [j.app_le_iff β.2, P.existsQuant_le_iff]
    · intro C C' B f α
      apply Subtype.ext
      change j.app C (P.existsQuant C B (P.reindex (prod.map f (𝟙 B)) α.1)) =
        P.reindex f (j.app C' (P.existsQuant C' B α.1))
      rw [P.existsQuant_reindex_map_id, j.naturality]
    · intro C B α β
      apply Subtype.ext
      change j.app C (P.existsQuant C B
          ((closedSubdoctrine P j).inf (C ⨯ B) α
            ((closedSubdoctrine P j).reindex prod.fst β)).1) =
        ((closedSubdoctrine P j).inf C (closedExists P j C B α) β).1
      rw [closedSubdoctrine_inf_val, closedSubdoctrine_inf_val, closedSubdoctrine_reindex_val,
        P.existsQuant_inf_reindex_fst, j.map_inf, β.2]
      rfl

/-- Existential quantification in `closedSubdoctrine P j` is `j_C(∃_C^B α)`. -/
@[simp] theorem closedSubdoctrine_existsQuant_val (P : Doctrine.{u, v, w}) [P.IsExistential]
    (j : DoctrineTopology P) (C B : P.C) (α : (closedSubdoctrine P j).fiber (C ⨯ B)) :
    ((closedSubdoctrine P j).existsQuant C B α).1 = j.app C (P.existsQuant C B α.1) := by
  have h : closedExists P j C B α = (closedSubdoctrine P j).existsQuant C B α :=
    (closedSubdoctrine P j).eq_existsQuant_of_adj fun β ↦ by
      change j.app C (P.existsQuant C B α.1) ≤ β.1 ↔ α.1 ≤ P.reindex prod.fst β.1
      rw [j.app_le_iff β.2, P.existsQuant_le_iff]
  exact (congrArg Subtype.val h).symm

/-- `closedSubdoctrineHom P j` is an existential doctrine morphism. -/
theorem closedSubdoctrineHom_isExistential (P : Doctrine.{u, v, w}) [P.IsExistential]
    (j : DoctrineTopology P) :
    (closedSubdoctrineHom P j).IsExistential where
  toIsPrimary := closedSubdoctrineHom_isPrimary P j
  map_exists C B α := by
    apply Subtype.ext
    rw [closedSubdoctrineHom_app_val, closedSubdoctrine_existsQuant_val,
      closedSubdoctrine_reindex_val, closedSubdoctrineHom_app_val]
    change j.app C (P.existsQuant C B α) =
      j.app C (P.existsQuant C B (P.reindex (inv (prodComparison (𝟭 P.C) C B)) (j.app (C ⨯ B) α)))
    rw [inv_prodComparison_id, P.reindex_id (C ⨯ B)]
    apply le_antisymm
    · exact j.app_mono C ((P.existsQuant C B).monotone (j.le_app (C ⨯ B) α))
    · rw [j.app_le_iff (j.idemp C _), P.existsQuant_le_iff, ← j.naturality]
      exact j.app_mono (C ⨯ B) (P.le_reindex_fst_existsQuant α)

/-! ### Double-negation topology `¬¬` and Booleanization `P_{¬¬}` -/

/-- The double-negation Lawvere–Tierney topology `α ↦ ¬¬α` on a bounded implicational doctrine. -/
noncomputable def doubleNegTopology (P : Doctrine.{u, v, w}) [P.IsImplicative]
    [P.HasBot] : DoctrineTopology P where
  app X := ⟨fun α ↦ P.neg X (P.neg X α), fun _ _ h ↦ P.imp_anti_left (P.imp_anti_left h)⟩
  naturality f α := by
    change P.neg _ (P.neg _ (P.reindex f α)) = P.reindex f (P.neg _ (P.neg _ α))
    rw [P.reindex_neg, P.reindex_neg]
  map_top X := neg_neg_top P X
  map_inf X a b := neg_neg_inf P X a b
  le_app X α := le_neg_neg P X α
  idemp X α := neg_neg_neg P X (P.neg X α)

/-- Evaluation of `doubleNegTopology P` on a fiber element. -/
@[simp] theorem doubleNegTopology_app (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (X : P.C) (α : P.fiber X) :
    (doubleNegTopology P).app X α = P.neg X (P.neg X α) := by
  rfl

/-- The double-negation Booleanization `P_{¬¬}` of a bounded implicational doctrine `P`. -/
noncomputable abbrev doubleNegDoctrine (P : Doctrine.{u, v, w})
    [P.IsImplicative] [P.HasBot] : Doctrine.{u, v, w} :=
  closedSubdoctrine P (doubleNegTopology P)

/-- The canonical Booleanization morphism `(id_C, ¬¬) : P → P_{¬¬}`. -/
@[expose] noncomputable def doubleNegHom (P : Doctrine.{u, v, w})
    [P.IsImplicative] [P.HasBot] : Doctrine.Hom P (doubleNegDoctrine P) :=
  closedSubdoctrineHom P (doubleNegTopology P)

/-- The base category of `doubleNegDoctrine P` is `P.C`. -/
theorem doubleNegDoctrine_C (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] :
    (doubleNegDoctrine P).C = P.C := rfl

/-- Reindexing in `doubleNegDoctrine P` is computed in `P`. -/
@[simp] theorem doubleNegDoctrine_reindex_val (P : Doctrine.{u, v, w})
    [P.IsImplicative] [P.HasBot] {X Y : P.C} (f : X ⟶ Y) (α : (doubleNegDoctrine P).fiber Y) :
    ((doubleNegDoctrine P).reindex f α).1 = P.reindex f α.1 := rfl

/-- The base functor of `doubleNegHom P` is `𝟭 P.C`. -/
theorem doubleNegHom_base (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] :
    (doubleNegHom P).base = 𝟭 P.C := rfl

/-- Action of `doubleNegHom P` on fiber elements. -/
@[simp] theorem doubleNegHom_app_val (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (X : P.C) (α : P.fiber X) :
    ((doubleNegHom P).app X α).1 = P.neg X (P.neg X α) :=
  doubleNegTopology_app P X α

/-- `doubleNegDoctrine P` has bottom elements inherited from `P`. -/
instance doubleNegDoctrine_hasBot (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] :
    (doubleNegDoctrine P).HasBot where
  exists_bot X := ⟨⟨P.bot X, (doubleNegTopology_app P X _).trans (neg_neg_bot P X)⟩,
    fun a ↦ P.bot_le a.1⟩
  reindex_bot {X Y} f bY hbY a := by
    have hb : bY.1 = P.bot Y :=
      le_antisymm (hbY ⟨P.bot Y, (doubleNegTopology_app P Y _).trans (neg_neg_bot P Y)⟩)
        (P.bot_le bY.1)
    rw [closedSubdoctrine_le_iff, closedSubdoctrine_reindex_val, hb, P.reindex_bot]
    exact P.bot_le a.1

/-- Bottom elements in `doubleNegDoctrine P` are computed in `P`. -/
@[simp] theorem doubleNegDoctrine_bot_val (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (X : P.C) :
    ((doubleNegDoctrine P).bot X).1 = P.bot X := by
  have h : (⟨P.bot X, (doubleNegTopology_app P X _).trans (neg_neg_bot P X)⟩ :
      (doubleNegDoctrine P).fiber X) = (doubleNegDoctrine P).bot X :=
    (doubleNegDoctrine P).eq_bot_of_forall_le fun a ↦ P.bot_le a.1
  exact (congrArg Subtype.val h).symm

/-- Negation in `doubleNegDoctrine P` is computed in `P`. -/
@[simp] theorem doubleNegDoctrine_neg_val (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (X : P.C) (a : (doubleNegDoctrine P).fiber X) :
    ((doubleNegDoctrine P).neg X a).1 = P.neg X a.1 := by
  rw [Doctrine.neg_def, closedSubdoctrine_imp_val, doubleNegDoctrine_bot_val, P.neg_def]

private lemma doubleNeg_prop (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    {X : P.C} (a : (doubleNegDoctrine P).fiber X) :
    P.neg X (P.neg X a.1) = a.1 :=
  (doubleNegTopology_app P X a.1).symm.trans a.2

private lemma doubleNeg_sup_iff (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (X : P.C) (a b x : (doubleNegDoctrine P).fiber X) :
    P.neg X (P.inf X (P.neg X a.1) (P.neg X b.1)) ≤ x.1 ↔ a.1 ≤ x.1 ∧ b.1 ≤ x.1 := by
  have hax : a.1 ≤ P.neg X (P.inf X (P.neg X a.1) (P.neg X b.1)) := by
    have h1 : P.neg X (P.neg X a.1) ≤ P.neg X (P.inf X (P.neg X a.1) (P.neg X b.1)) :=
      neg_anti P (P.inf_le_left (P.neg X a.1) (P.neg X b.1))
    rwa [doubleNeg_prop P a] at h1
  have hbx : b.1 ≤ P.neg X (P.inf X (P.neg X a.1) (P.neg X b.1)) := by
    have h1 : P.neg X (P.neg X b.1) ≤ P.neg X (P.inf X (P.neg X a.1) (P.neg X b.1)) :=
      neg_anti P (P.inf_le_right (P.neg X a.1) (P.neg X b.1))
    rwa [doubleNeg_prop P b] at h1
  constructor
  · intro h; exact ⟨hax.trans h, hbx.trans h⟩
  · rintro ⟨ha, hb⟩
    have h1 : P.neg X (P.inf X (P.neg X a.1) (P.neg X b.1)) ≤ P.neg X (P.neg X x.1) :=
      neg_anti P (P.le_inf (neg_anti P ha) (neg_anti P hb))
    rwa [doubleNeg_prop P x] at h1

/-- `doubleNegDoctrine P` has finite joins via De Morgan's formula `a ⊔ b = ¬(¬a ∧ ¬b)`. -/
instance doubleNegDoctrine_hasFiniteJoins (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] :
    (doubleNegDoctrine P).HasFiniteJoins where
  exists_sup X a b :=
    ⟨⟨P.neg X (P.inf X (P.neg X a.1) (P.neg X b.1)),
        (doubleNegTopology_app P X _).trans (neg_neg_neg P X _)⟩,
      fun x ↦ doubleNeg_sup_iff P X a b x⟩
  reindex_sup {X Y} f a b j hj x := by
    let cand : (doubleNegDoctrine P).fiber Y :=
      ⟨P.neg Y (P.inf Y (P.neg Y a.1) (P.neg Y b.1)),
        (doubleNegTopology_app P Y _).trans (neg_neg_neg P Y _)⟩
    have hjeq : j.1 = P.neg Y (P.inf Y (P.neg Y a.1) (P.neg Y b.1)) := by
      apply le_antisymm
      · exact (hj cand).mpr ((doubleNeg_sup_iff P Y a b cand).mp le_rfl)
      · exact (doubleNeg_sup_iff P Y a b j).mpr ((hj j).mp le_rfl)
    rw [closedSubdoctrine_le_iff, closedSubdoctrine_le_iff, closedSubdoctrine_le_iff,
      closedSubdoctrine_reindex_val, closedSubdoctrine_reindex_val,
      closedSubdoctrine_reindex_val, hjeq, P.reindex_neg, P.reindex_inf,
      P.reindex_neg, P.reindex_neg]
    exact doubleNeg_sup_iff P X ((doubleNegDoctrine P).reindex f a)
      ((doubleNegDoctrine P).reindex f b) x

/-- Binary joins in `doubleNegDoctrine P` are given by `¬(¬a ∧ ¬b)`. -/
@[simp] theorem doubleNegDoctrine_sup_val (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (X : P.C) (a b : (doubleNegDoctrine P).fiber X) :
    ((doubleNegDoctrine P).sup X a b).1 = P.neg X (P.inf X (P.neg X a.1) (P.neg X b.1)) := by
  have h : (⟨P.neg X (P.inf X (P.neg X a.1) (P.neg X b.1)),
      (doubleNegTopology_app P X _).trans (neg_neg_neg P X _)⟩ :
      (doubleNegDoctrine P).fiber X) = (doubleNegDoctrine P).sup X a b :=
    (doubleNegDoctrine P).eq_sup_of_iff fun x ↦ doubleNeg_sup_iff P X a b x
  exact (congrArg Subtype.val h).symm

/-- `doubleNegDoctrine P` is Heyting. -/
instance doubleNegDoctrine_isHeyting (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] :
    (doubleNegDoctrine P).IsHeyting where

/-- The double-negation subdoctrine `P_{¬¬}` of any bounded implicational doctrine is Boolean. -/
instance doubleNegDoctrine_isBoolean (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] :
    (doubleNegDoctrine P).IsBoolean where
  neg_neg X a := by
    apply Subtype.ext
    rw [doubleNegDoctrine_neg_val, doubleNegDoctrine_neg_val]
    exact doubleNeg_prop P a

/-- `doubleNegHom P` is primary. -/
theorem doubleNegHom_isPrimary (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] :
    (doubleNegHom P).IsPrimary :=
  closedSubdoctrineHom_isPrimary P (doubleNegTopology P)

/-- `doubleNegHom P` preserves bottom elements. -/
theorem doubleNegHom_hasBot (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] :
    (doubleNegHom P).HasBot where
  map_bot X := Subtype.ext (by
    change P.neg X (P.neg X (P.bot X)) = ((doubleNegDoctrine P).bot X).1
    rw [doubleNegDoctrine_bot_val, neg_neg_bot])

/-- `doubleNegHom P` is a bounded doctrine morphism. -/
theorem doubleNegHom_isBounded (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] :
    (doubleNegHom P).IsBounded :=
  Doctrine.Hom.IsBounded.of_isPrimary_hasBot
    (doubleNegHom_isPrimary P) (doubleNegHom_hasBot P)

/-- `doubleNegHom P` is an implicational doctrine morphism (by Glivenko's implication
identity). -/
theorem doubleNegHom_isImplicative (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot] :
    (doubleNegHom P).IsImplicative where
  toIsPrimary := doubleNegHom_isPrimary P
  map_imp X a b := Subtype.ext (by
    let fa : (doubleNegDoctrine P).fiber X := (doubleNegHom P).app X a
    let fb : (doubleNegDoctrine P).fiber X := (doubleNegHom P).app X b
    change ((doubleNegHom P).app X (P.imp X a b)).1 = ((doubleNegDoctrine P).imp X fa fb).1
    rw [doubleNegHom_app_val, closedSubdoctrine_imp_val]
    exact neg_neg_imp P X a b)

/-- `doubleNegHom P` is elementary whenever `P` is elementary. -/
theorem doubleNegHom_isElementary (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    [P.IsElementary] :
    (doubleNegHom P).IsElementary :=
  closedSubdoctrineHom_isElementary P (doubleNegTopology P)

/-- `doubleNegHom P` is existential whenever `P` is existential. -/
theorem doubleNegHom_isExistential (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    [P.IsExistential] :
    (doubleNegHom P).IsExistential :=
  closedSubdoctrineHom_isExistential P (doubleNegTopology P)

/-- A fiber of `doubleNegDoctrine P` is nontrivial whenever the corresponding fiber of `P` is
nontrivial (since both `⊥` and `⊤` are `¬¬`-closed). -/
theorem doubleNegDoctrine_nontrivial_fiber (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (X : P.C) [Nontrivial (P.fiber X)] :
    Nontrivial ((doubleNegDoctrine P).fiber X) := by
  refine ⟨⟨(doubleNegDoctrine P).bot X, (doubleNegDoctrine P).top X, fun h ↦ ?_⟩⟩
  have hbt : P.bot X = P.top X := by
    have h1 := congrArg Subtype.val h
    simpa only [doubleNegDoctrine_bot_val, closedSubdoctrine_top_val] using h1
  obtain ⟨a, b, hab⟩ := exists_pair_ne (P.fiber X)
  exact hab (le_antisymm
    ((P.le_top a).trans (hbt.symm.le.trans (P.bot_le b)))
    ((P.le_top b).trans (hbt.symm.le.trans (P.bot_le a))))

/-- Fiber nontriviality is preserved and reflected by double-negation Booleanization. -/
theorem doubleNegDoctrine_nontrivial_fiber_iff (P : Doctrine.{u, v, w})
    [P.IsImplicative] [P.HasBot] (X : P.C) :
    Nontrivial ((doubleNegDoctrine P).fiber X) ↔ Nontrivial (P.fiber X) := by
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := exists_pair_ne ((doubleNegDoctrine P).fiber X)
    exact ⟨⟨a.1, b.1, fun h1 ↦ hab (Subtype.ext h1)⟩⟩
  · intro h
    exact doubleNegDoctrine_nontrivial_fiber P X

end Papers.arxiv_2310_08374
