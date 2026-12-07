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
public import PaperLib.Order.Semilattice.Implicative
public import Papers.arxiv_2310_08374.AddAxiom
public import Mathlib.Order.Antisymmetrization

/-!
# Quotient of a Doctrine over a Filter

This module formalizes filters and ultrafilters on the terminal fiber of a doctrine and the
quotient doctrine `P/∇` of a primary doctrine `P` over a filter `∇ ⊆ P(⊤)` from Francesca
Guffanti's *Rich doctrines and Henkin's Theorem* (`arXiv:2310.08374v2`) under standard Lean axioms:

1. **Terminal-fiber filters and ultrafilters**: bridge from
   `PaperLib.Order.Semilattice.Implicative` (`Order.PFilter`, `Order.PFilter.span`,
   `Order.PFilter.IsProper`, `Order.PFilter.IsMaximal`, `Order.PFilter.IsImplicativeUltrafilter`)
   to the terminal fiber `P.fiber (⊤_ P.C)`, including generated filters, equivalence of maximal
   filters and ultrafilters, Zorn's Ultrafilter Lemma, existence of an ultrafilter in any
   consistent bounded implicational doctrine, and the three-element chain counterexample to
   ultrafilter separation.
2. **Quotient doctrine `filterQuotient P F` (`P/∇`)**: fiberwise preorder `α ⊑_∇ β` and poset
   reflection `FilterQuotientFiber P F X`, quotient morphism `filterQuotientHom P F`, primary
   structure, universal property (`filterQuotientDesc`, strict and 2-categorical uniqueness), and
   the principal-filter isomorphism `filterQuotient P (Order.PFilter.principal φ) ≅ addAxiom P φ`.
3. **Preservation of logical structure**: `filterQuotient P F`, `filterQuotientHom P F`, and
   `filterQuotientDesc` preserve bottom elements, boundedness, implication, finite joins and
   Heyting/Boolean structure, fibered equality, existential quantification, and universal
   quantification.
-/

public section

namespace Papers.arxiv_2310_08374

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u' v' w'

/-! ### Private base-category and implicative-fiber helpers -/

private lemma terminal_from_comp' {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    {A B : C} (f : A ⟶ B) : f ≫ terminal.from B = terminal.from A :=
  terminal.hom_ext _ _

private lemma reindex_terminal_from_comp' (P : Doctrine.{u, v, w})
    (θ : P.fiber (⊤_ P.C)) {A B : P.C} (f : A ⟶ B) :
    P.reindex f (P.reindex (terminal.from B) θ) = P.reindex (terminal.from A) θ := by
  rw [← P.reindex_comp, terminal_from_comp']

private lemma reindex_terminal_from_terminal' (P : Doctrine.{u, v, w})
    (θ : P.fiber (⊤_ P.C)) :
    P.reindex (terminal.from (⊤_ P.C)) θ = θ := by
  have h : terminal.from (⊤_ P.C) = 𝟙 (⊤_ P.C) := terminal.hom_ext _ _
  rw [h, P.reindex_id]

private lemma prodComparison_id' {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (A B : C) : prodComparison (𝟭 C) A B = 𝟙 (A ⨯ B) := by
  apply prod.hom_ext <;> simp [prodComparison]

private lemma inv_prodComparison_id' {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (A B : C) : inv (prodComparison (𝟭 C) A B) = 𝟙 (A ⨯ B) := by
  apply IsIso.inv_eq_of_hom_inv_id
  apply prod.hom_ext <;> simp [prodComparison]

private lemma semilatticeImp_eq_imp' (P : Doctrine.{u, v, w}) [P.IsImplicative] (X : P.C)
    (a b : P.fiber X) :
    let _ : SemilatticeInf (P.fiber X) := P.fiberSemilatticeInf X
    let _ : Order.IsImplicativeSemilattice (P.fiber X) := P.fiberIsImplicativeSemilattice X
    Order.semilatticeImp a b = P.imp X a b := by
  intro _ _
  exact (Order.eq_semilatticeImp_iff.mpr fun _ ↦ P.le_imp_iff).symm

private lemma pseudocompl_eq_neg' (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (X : P.C) (a : P.fiber X) :
    let _ : SemilatticeInf (P.fiber X) := P.fiberSemilatticeInf X
    let _ : BoundedOrder (P.fiber X) := P.fiberBoundedOrder X
    let _ : Order.IsImplicativeSemilattice (P.fiber X) := P.fiberIsImplicativeSemilattice X
    pseudocompl a = P.neg X a := by
  intro _ _ _
  rw [← Order.semilatticeImp_bot_eq_pseudocompl]
  exact semilatticeImp_eq_imp' P X a (P.bot X)

/-! ### Part 1: Filters and ultrafilters on the terminal fiber -/

/-- An order filter in the terminal fiber `P(⊤)` of a doctrine `P`. -/
abbrev TerminalFilter (P : Doctrine.{u, v, w}) : Type w :=
  Order.PFilter (P.fiber (⊤_ P.C))

/-- Every filter in the terminal fiber of a primary doctrine contains `⊤`. -/
theorem terminalFilter_top_mem (P : Doctrine.{u, v, w}) [P.IsPrimary] (F : TerminalFilter P) :
    P.top (⊤_ P.C) ∈ F := by
  let _ : SemilatticeInf (P.fiber (⊤_ P.C)) := P.fiberSemilatticeInf (⊤_ P.C)
  let _ : OrderTop (P.fiber (⊤_ P.C)) := P.fiberOrderTop (⊤_ P.C)
  exact F.top_mem

/-- Every filter in the terminal fiber of a primary doctrine is closed under binary meets. -/
theorem terminalFilter_inf_mem (P : Doctrine.{u, v, w}) [P.IsPrimary] {F : TerminalFilter P}
    {a b : P.fiber (⊤_ P.C)} (ha : a ∈ F) (hb : b ∈ F) :
    P.inf (⊤_ P.C) a b ∈ F := by
  let _ : SemilatticeInf (P.fiber (⊤_ P.C)) := P.fiberSemilatticeInf (⊤_ P.C)
  exact F.inf_mem ha hb

/-- Every filter in the terminal fiber is upward closed. -/
theorem terminalFilter_mem_of_le {P : Doctrine.{u, v, w}} {F : TerminalFilter P}
    {a b : P.fiber (⊤_ P.C)} (ha : a ∈ F) (hab : a ≤ b) :
    b ∈ F :=
  F.mem_of_le hab ha

/-- Membership of a binary meet in a terminal filter holds iff both factors belong to it. -/
@[simp] theorem terminalFilter_inf_mem_iff (P : Doctrine.{u, v, w}) [P.IsPrimary]
    {F : TerminalFilter P} {a b : P.fiber (⊤_ P.C)} :
    P.inf (⊤_ P.C) a b ∈ F ↔ a ∈ F ∧ b ∈ F :=
  ⟨fun h ↦ ⟨terminalFilter_mem_of_le h (P.inf_le_left _ _),
      terminalFilter_mem_of_le h (P.inf_le_right _ _)⟩,
    fun ⟨ha, hb⟩ ↦ terminalFilter_inf_mem P ha hb⟩

/-- In a doctrine with bottom elements, a filter in `P(⊤)` is proper iff `⊥ ∉ F`. -/
theorem terminalFilter_isProper_iff_bot_not_mem (P : Doctrine.{u, v, w}) [P.HasBot]
    (F : TerminalFilter P) :
    F.IsProper ↔ P.bot (⊤_ P.C) ∉ F := by
  let _ : OrderBot (P.fiber (⊤_ P.C)) := P.fiberOrderBot (⊤_ P.C)
  exact Order.PFilter.isProper_iff_bot_notMem

/-- The order filter generated by a subset `E ⊆ P(⊤)` in the terminal fiber of a primary
doctrine. -/
noncomputable def terminalFilterSpan (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (E : Set (P.fiber (⊤_ P.C))) : TerminalFilter P :=
  let _ : SemilatticeInf (P.fiber (⊤_ P.C)) := P.fiberSemilatticeInf (⊤_ P.C)
  let _ : OrderTop (P.fiber (⊤_ P.C)) := P.fiberOrderTop (⊤_ P.C)
  Order.PFilter.span E

/-- Definitional unfolding of `terminalFilterSpan`. -/
theorem terminalFilterSpan_def (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (E : Set (P.fiber (⊤_ P.C))) :
    terminalFilterSpan P E =
      @Order.PFilter.span (P.fiber (⊤_ P.C)) (P.fiberSemilatticeInf (⊤_ P.C))
        (P.fiberOrderTop (⊤_ P.C)) E := by
  rfl

/-- Finite-meet characterization of the filter generated by `E ⊆ P(⊤)`: `y ∈ ⟨E⟩` iff `y = ⊤` or
`y` lies above the meet of a nonempty finite subset of `E`. -/
theorem mem_terminalFilterSpan_iff_finset (P : Doctrine.{u, v, w}) [P.IsPrimary]
    {E : Set (P.fiber (⊤_ P.C))} {y : P.fiber (⊤_ P.C)} :
    y ∈ terminalFilterSpan P E ↔
      y = P.top (⊤_ P.C) ∨
        ∃ s : Finset (P.fiber (⊤_ P.C)), (↑s : Set (P.fiber (⊤_ P.C))) ⊆ E ∧
          ∃ hs : s.Nonempty, @Finset.inf' _ _ (P.fiberSemilatticeInf (⊤_ P.C)) s hs id ≤ y := by
  let _ : SemilatticeInf (P.fiber (⊤_ P.C)) := P.fiberSemilatticeInf (⊤_ P.C)
  let _ : OrderTop (P.fiber (⊤_ P.C)) := P.fiberOrderTop (⊤_ P.C)
  exact Order.PFilter.mem_span_iff_finset

/-- A filter `F` in the terminal fiber `P(⊤)` is *maximal* if it is a maximal proper filter. -/
def IsTerminalMaximal (P : Doctrine.{u, v, w}) [P.HasBot] (F : TerminalFilter P) : Prop :=
  @Order.PFilter.IsMaximal (P.fiber (⊤_ P.C)) _ (P.fiberOrderBot (⊤_ P.C)) F

/-- Definitional unfolding of `IsTerminalMaximal`. -/
theorem isTerminalMaximal_def (P : Doctrine.{u, v, w}) [P.HasBot] (F : TerminalFilter P) :
    IsTerminalMaximal P F =
      @Order.PFilter.IsMaximal (P.fiber (⊤_ P.C)) _ (P.fiberOrderBot (⊤_ P.C)) F := by
  rfl

/-- Inclusion characterization of maximal filters in `P(⊤)`. -/
theorem isTerminalMaximal_iff (P : Doctrine.{u, v, w}) [P.HasBot] (F : TerminalFilter P) :
    IsTerminalMaximal P F ↔
      (F : Set (P.fiber (⊤_ P.C))) ≠ Set.univ ∧
        ∀ G : TerminalFilter P,
          (F : Set (P.fiber (⊤_ P.C))) ⊂ G → (G : Set (P.fiber (⊤_ P.C))) = Set.univ := by
  let _ : OrderBot (P.fiber (⊤_ P.C)) := P.fiberOrderBot (⊤_ P.C)
  exact Order.PFilter.isMaximal_iff_univ

/-- A filter `F` in the terminal fiber `P(⊤)` of a bounded implicational doctrine is an
*ultrafilter* if it is an `Order.PFilter.IsImplicativeUltrafilter` on `P(⊤)`. -/
def IsTerminalUltrafilter (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (F : TerminalFilter P) : Prop :=
  @Order.PFilter.IsImplicativeUltrafilter (P.fiber (⊤_ P.C)) (P.fiberSemilatticeInf (⊤_ P.C))
    (P.fiberBoundedOrder (⊤_ P.C)) (P.fiberIsImplicativeSemilattice (⊤_ P.C)) F

/-- Definitional unfolding of `IsTerminalUltrafilter`. -/
theorem isTerminalUltrafilter_def (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (F : TerminalFilter P) :
    IsTerminalUltrafilter P F =
      @Order.PFilter.IsImplicativeUltrafilter (P.fiber (⊤_ P.C)) (P.fiberSemilatticeInf (⊤_ P.C))
        (P.fiberBoundedOrder (⊤_ P.C)) (P.fiberIsImplicativeSemilattice (⊤_ P.C)) F := by
  rfl

/-- Characterization of `IsTerminalUltrafilter` via properness and `a ∈ F ∨ ¬a ∈ F`. -/
theorem isTerminalUltrafilter_iff (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    {F : TerminalFilter P} :
    IsTerminalUltrafilter P F ↔
      F.IsProper ∧ ∀ a : P.fiber (⊤_ P.C), a ∈ F ∨ P.neg (⊤_ P.C) a ∈ F := by
  let _ : SemilatticeInf (P.fiber (⊤_ P.C)) := P.fiberSemilatticeInf (⊤_ P.C)
  let _ : BoundedOrder (P.fiber (⊤_ P.C)) := P.fiberBoundedOrder (⊤_ P.C)
  have _ : Order.IsImplicativeSemilattice (P.fiber (⊤_ P.C)) :=
    P.fiberIsImplicativeSemilattice (⊤_ P.C)
  change Order.PFilter.IsImplicativeUltrafilter F ↔ _
  rw [Order.PFilter.isImplicativeUltrafilter_def]
  refine and_congr_right fun _ ↦ forall_congr' fun a ↦ ?_
  rw [pseudocompl_eq_neg' P (⊤_ P.C) a]

/-- Exclusive-or characterization of terminal ultrafilters: `Xor (a ∈ F) (¬a ∈ F)` for every
`a ∈ P(⊤)`. -/
theorem isTerminalUltrafilter_iff_xor (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    {F : TerminalFilter P} :
    IsTerminalUltrafilter P F ↔
      ∀ a : P.fiber (⊤_ P.C), Xor (a ∈ F) (P.neg (⊤_ P.C) a ∈ F) := by
  let _ : SemilatticeInf (P.fiber (⊤_ P.C)) := P.fiberSemilatticeInf (⊤_ P.C)
  let _ : BoundedOrder (P.fiber (⊤_ P.C)) := P.fiberBoundedOrder (⊤_ P.C)
  have _ : Order.IsImplicativeSemilattice (P.fiber (⊤_ P.C)) :=
    P.fiberIsImplicativeSemilattice (⊤_ P.C)
  change Order.PFilter.IsImplicativeUltrafilter F ↔ _
  rw [Order.PFilter.isImplicativeUltrafilter_iff_xor]
  refine forall_congr' fun a ↦ ?_
  rw [pseudocompl_eq_neg' P (⊤_ P.C) a]

/-- Every terminal ultrafilter is proper. -/
theorem IsTerminalUltrafilter.isProper {P : Doctrine.{u, v, w}} [P.IsImplicative] [P.HasBot]
    {F : TerminalFilter P} (hF : IsTerminalUltrafilter P F) : F.IsProper :=
  ((isTerminalUltrafilter_iff P).mp hF).1

/-- A terminal ultrafilter does not contain `⊥`. -/
theorem IsTerminalUltrafilter.bot_not_mem {P : Doctrine.{u, v, w}} [P.IsImplicative] [P.HasBot]
    {F : TerminalFilter P} (hF : IsTerminalUltrafilter P F) : P.bot (⊤_ P.C) ∉ F :=
  (terminalFilter_isProper_iff_bot_not_mem P F).mp hF.isProper

/-- For every `a ∈ P(⊤)` and terminal ultrafilter `F`, either `a ∈ F` or `¬a ∈ F`. -/
theorem IsTerminalUltrafilter.mem_or_neg_mem {P : Doctrine.{u, v, w}} [P.IsImplicative] [P.HasBot]
    {F : TerminalFilter P} (hF : IsTerminalUltrafilter P F) (a : P.fiber (⊤_ P.C)) :
    a ∈ F ∨ P.neg (⊤_ P.C) a ∈ F :=
  ((isTerminalUltrafilter_iff P).mp hF).2 a

/-- If `a ∉ F` for a terminal ultrafilter `F`, then `¬a ∈ F`. -/
theorem IsTerminalUltrafilter.neg_mem_of_not_mem {P : Doctrine.{u, v, w}} [P.IsImplicative]
    [P.HasBot] {F : TerminalFilter P} (hF : IsTerminalUltrafilter P F)
    {a : P.fiber (⊤_ P.C)} (ha : a ∉ F) : P.neg (⊤_ P.C) a ∈ F :=
  (hF.mem_or_neg_mem a).resolve_left ha

/-- An implication `a → b` lies in a terminal ultrafilter `F` iff `a ∈ F → b ∈ F`. -/
theorem IsTerminalUltrafilter.imp_mem_iff {P : Doctrine.{u, v, w}} [P.IsImplicative] [P.HasBot]
    {F : TerminalFilter P} (hF : IsTerminalUltrafilter P F) {a b : P.fiber (⊤_ P.C)} :
    P.imp (⊤_ P.C) a b ∈ F ↔ (a ∈ F → b ∈ F) := by
  constructor
  · intro hab ha
    exact terminalFilter_mem_of_le (terminalFilter_inf_mem P hab ha) (P.inf_imp_le a b)
  · intro h
    by_cases ha : a ∈ F
    · exact terminalFilter_mem_of_le (h ha) (P.le_imp_self_right a b)
    · exact terminalFilter_mem_of_le (hF.neg_mem_of_not_mem ha) (P.neg_le_imp a b)

/-- A filter in the terminal fiber of a bounded implicational doctrine is maximal iff it is an
ultrafilter. -/
theorem isTerminalMaximal_iff_isTerminalUltrafilter (P : Doctrine.{u, v, w}) [P.IsImplicative]
    [P.HasBot] (F : TerminalFilter P) :
    IsTerminalMaximal P F ↔ IsTerminalUltrafilter P F := by
  let _ : SemilatticeInf (P.fiber (⊤_ P.C)) := P.fiberSemilatticeInf (⊤_ P.C)
  let _ : BoundedOrder (P.fiber (⊤_ P.C)) := P.fiberBoundedOrder (⊤_ P.C)
  have _ : Order.IsImplicativeSemilattice (P.fiber (⊤_ P.C)) :=
    P.fiberIsImplicativeSemilattice (⊤_ P.C)
  exact Order.PFilter.isMaximal_iff_isImplicativeUltrafilter

/-- Ultrafilter Lemma for the terminal fiber: every proper filter `F ⊆ P(⊤)` in a bounded
implicational doctrine extends to an ultrafilter `U ≥ F`. -/
theorem exists_terminalUltrafilter_ge (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    {F : TerminalFilter P} (hF : F.IsProper) :
    ∃ U : TerminalFilter P, F ≤ U ∧ IsTerminalUltrafilter P U := by
  let _ : SemilatticeInf (P.fiber (⊤_ P.C)) := P.fiberSemilatticeInf (⊤_ P.C)
  let _ : BoundedOrder (P.fiber (⊤_ P.C)) := P.fiberBoundedOrder (⊤_ P.C)
  have _ : Order.IsImplicativeSemilattice (P.fiber (⊤_ P.C)) :=
    P.fiberIsImplicativeSemilattice (⊤_ P.C)
  exact Order.PFilter.exists_isImplicativeUltrafilter_ge hF

/-- Every consistent bounded implicational doctrine (`⊥ ≠ ⊤` in `P(⊤)`) admits an ultrafilter in
its terminal fiber. -/
theorem exists_terminalUltrafilter_of_bot_ne_top (P : Doctrine.{u, v, w}) [P.IsImplicative]
    [P.HasBot] (hcons : P.bot (⊤_ P.C) ≠ P.top (⊤_ P.C)) :
    ∃ U : TerminalFilter P, IsTerminalUltrafilter P U := by
  have hprop : (Order.PFilter.principal (P.top (⊤_ P.C))).IsProper :=
    (terminalFilter_isProper_iff_bot_not_mem P _).mpr fun h ↦
      hcons (le_antisymm (P.bot_le _) (Order.PFilter.mem_principal.mp h))
  obtain ⟨U, -, hU⟩ := exists_terminalUltrafilter_ge P hprop
  exact ⟨U, hU⟩

/-- Counterexample to ultrafilter separation for bounded implicative meet-semilattices: in the
three-element chain `Fin 3` (`0 < 1 < 2`), `2 ¬≤ 1`, yet no implicative ultrafilter contains `2`
and omits `1`. -/
theorem ultrafilter_separation_counterexample :
    ¬ ((2 : Fin 3) ≤ 1) ∧
      ¬ ∃ U : Order.PFilter (Fin 3),
          U.IsImplicativeUltrafilter ∧ (2 : Fin 3) ∈ U ∧ (1 : Fin 3) ∉ U :=
  ⟨Order.fin3_two_not_le_one, Order.fin3_not_exists_isImplicativeUltrafilter_separating_two_one⟩

/-! ### Part 2: Quotient doctrine `P/∇` over a filter -/

/-- Carrier wrapping `P.fiber X` to equip it with the filter preorder
`α ⊑_∇ β ↔ ∃ θ ∈ ∇, P(!_X)(θ) ∧ α ≤ β`. -/
structure FilterQuotientPre (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) (X : P.C) : Type w where
  /-- Underlying predicate in `P.fiber X`. -/
  val : P.fiber X

/-- The filter preorder `⊑_∇` on `FilterQuotientPre P F X`. -/
instance instPreorderFilterQuotientPre (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) (X : P.C) :
    Preorder (FilterQuotientPre P F X) where
  le a b := ∃ θ ∈ F, P.inf X (P.reindex (terminal.from X) θ) a.val ≤ b.val
  le_refl a := ⟨P.top (⊤_ P.C), terminalFilter_top_mem P F, by rw [P.reindex_top, P.top_inf]⟩
  le_trans a b c := by
    rintro ⟨θ₁, hθ₁, h₁⟩ ⟨θ₂, hθ₂, h₂⟩
    refine ⟨P.inf (⊤_ P.C) θ₁ θ₂, terminalFilter_inf_mem P hθ₁ hθ₂, ?_⟩
    rw [P.reindex_inf]
    have hstep :
        P.inf X
            (P.inf X (P.reindex (terminal.from X) θ₁) (P.reindex (terminal.from X) θ₂)) a.val ≤
          P.inf X (P.reindex (terminal.from X) θ₂)
            (P.inf X (P.reindex (terminal.from X) θ₁) a.val) :=
      P.le_inf ((P.inf_le_left _ _).trans (P.inf_le_right _ _))
        (P.le_inf ((P.inf_le_left _ _).trans (P.inf_le_left _ _)) (P.inf_le_right _ _))
    exact hstep.trans ((P.inf_le_inf le_rfl h₁).trans h₂)

/-- The quotient fiber `P/∇(X)`, defined as the poset reflection (antisymmetrization) of
`FilterQuotientPre P F X`. -/
abbrev FilterQuotientFiber (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) (X : P.C) : Type w :=
  Antisymmetrization (FilterQuotientPre P F X) (· ≤ ·)

/-- Indexed-poset functor `P/∇ : P.Cᵒᵖ ⥤ PartOrd` underlying `filterQuotient P F`. -/
@[expose] def filterQuotientFunctor (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) : P.Cᵒᵖ ⥤ PartOrd.{w} where
  obj X := PartOrd.of (FilterQuotientFiber P F (unop X))
  map {X Y} f :=
    PartOrd.ofHom (OrderHom.antisymmetrization
      ⟨fun a ↦ ⟨P.reindex f.unop a.val⟩, fun a b ↦ by
        rintro ⟨θ, hθ, hle⟩
        refine ⟨θ, hθ, ?_⟩
        change P.inf (unop Y) (P.reindex (terminal.from (unop Y)) θ) (P.reindex f.unop a.val) ≤
          P.reindex f.unop b.val
        rw [← reindex_terminal_from_comp' P θ f.unop, ← P.reindex_inf]
        exact P.reindex_mono f.unop hle⟩)
  map_id X := by
    ext x
    refine Quotient.inductionOn' x fun a ↦ ?_
    change toAntisymmetrization (· ≤ ·)
      (FilterQuotientPre.mk (P.reindex (𝟙 (unop X)) a.val)) = toAntisymmetrization (· ≤ ·) a
    rw [P.reindex_id]
  map_comp f g := by
    ext x
    refine Quotient.inductionOn' x fun a ↦ ?_
    change toAntisymmetrization (· ≤ ·)
        (FilterQuotientPre.mk (P.reindex (g.unop ≫ f.unop) a.val)) =
      toAntisymmetrization (· ≤ ·)
        (FilterQuotientPre.mk (P.reindex g.unop (P.reindex f.unop a.val)))
    rw [P.reindex_comp]

/-- The quotient doctrine `P/∇` of a primary doctrine `P` over a filter `F ⊆ P(⊤)`. -/
abbrev filterQuotient (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) : Doctrine.{u, v, w} :=
  ⟨P.C, filterQuotientFunctor P F⟩

/-- The base category of `filterQuotient P F` is `P.C`. -/
theorem filterQuotient_C (P : Doctrine.{u, v, w}) [P.IsPrimary] (F : TerminalFilter P) :
    (filterQuotient P F).C = P.C := rfl

/-- Fiber identification for `filterQuotient P F`. -/
theorem filterQuotient_fiber (P : Doctrine.{u, v, w}) [P.IsPrimary] (F : TerminalFilter P)
    (X : P.C) : ((filterQuotient P F).fiber X : Type w) = FilterQuotientFiber P F X := rfl

/-- Canonical quotient map `P(X) → P/∇(X)` sending `α` to its equivalence class `[α]`. -/
def filterQuotientMk (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) (X : P.C) (α : P.fiber X) :
    (filterQuotient P F).fiber X :=
  toAntisymmetrization (· ≤ ·) (⟨α⟩ : FilterQuotientPre P F X)

/-- Order characterization in the quotient fiber `P/∇(X)`:
`[α] ≤ [β] ↔ ∃ θ ∈ F, P(!_X)(θ) ∧ α ≤ β`. -/
@[simp] theorem filterQuotientMk_le_iff (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) {X : P.C} {α β : P.fiber X} :
    filterQuotientMk P F X α ≤ filterQuotientMk P F X β ↔
      ∃ θ ∈ F, P.inf X (P.reindex (terminal.from X) θ) α ≤ β := by
  rfl

/-- Equality characterization in the quotient fiber `P/∇(X)`:
`[α] = [β] ↔ ∃ θ ∈ F, P(!_X)(θ) ∧ α = P(!_X)(θ) ∧ β`. -/
@[simp] theorem filterQuotientMk_eq_iff (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) {X : P.C} {α β : P.fiber X} :
    filterQuotientMk P F X α = filterQuotientMk P F X β ↔
      ∃ θ ∈ F,
        P.inf X (P.reindex (terminal.from X) θ) α =
          P.inf X (P.reindex (terminal.from X) θ) β := by
  rw [le_antisymm_iff, filterQuotientMk_le_iff, filterQuotientMk_le_iff]
  constructor
  · rintro ⟨⟨θ₁, hθ₁, h₁⟩, ⟨θ₂, hθ₂, h₂⟩⟩
    refine ⟨P.inf (⊤_ P.C) θ₁ θ₂, terminalFilter_inf_mem P hθ₁ hθ₂, ?_⟩
    set t := P.reindex (terminal.from X) (P.inf (⊤_ P.C) θ₁ θ₂)
    have ht₁ : t ≤ P.reindex (terminal.from X) θ₁ := P.reindex_mono _ (P.inf_le_left _ _)
    have ht₂ : t ≤ P.reindex (terminal.from X) θ₂ := P.reindex_mono _ (P.inf_le_right _ _)
    exact le_antisymm
      (P.le_inf (P.inf_le_left _ _) ((P.inf_le_inf ht₁ le_rfl).trans h₁))
      (P.le_inf (P.inf_le_left _ _) ((P.inf_le_inf ht₂ le_rfl).trans h₂))
  · rintro ⟨θ, hθ, heq⟩
    exact ⟨⟨θ, hθ, heq.le.trans (P.inf_le_right _ _)⟩,
      ⟨θ, hθ, heq.symm.le.trans (P.inf_le_right _ _)⟩⟩

/-- Monotonicity of the quotient map `filterQuotientMk P F X`. -/
theorem filterQuotientMk_mono (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) (X : P.C) : Monotone (filterQuotientMk P F X) := fun _ _ h ↦
  (filterQuotientMk_le_iff P F).mpr
    ⟨P.top (⊤_ P.C), terminalFilter_top_mem P F, by rwa [P.reindex_top, P.top_inf]⟩

/-- The quotient map `filterQuotientMk P F X : P(X) → P/∇(X)` is surjective. -/
theorem filterQuotientMk_surjective (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) (X : P.C) : Function.Surjective (filterQuotientMk P F X) :=
  fun x ↦ Quotient.inductionOn' x fun a ↦ ⟨a.val, rfl⟩

/-- Induction principle for a single element of `(filterQuotient P F).fiber X`. -/
@[elab_as_elim]
theorem filterQuotient_ind {P : Doctrine.{u, v, w}} [P.IsPrimary] {F : TerminalFilter P}
    {X : P.C} {p : (filterQuotient P F).fiber X → Prop}
    (h : ∀ α : P.fiber X, p (filterQuotientMk P F X α)) :
    ∀ x : (filterQuotient P F).fiber X, p x :=
  fun x ↦ let ⟨α, hα⟩ := filterQuotientMk_surjective P F X x; hα ▸ h α

/-- Induction principle for a pair of elements of `(filterQuotient P F).fiber X`. -/
@[elab_as_elim]
theorem filterQuotient_ind₂ {P : Doctrine.{u, v, w}} [P.IsPrimary] {F : TerminalFilter P}
    {X : P.C} {p : (filterQuotient P F).fiber X → (filterQuotient P F).fiber X → Prop}
    (h : ∀ α β : P.fiber X, p (filterQuotientMk P F X α) (filterQuotientMk P F X β)) :
    ∀ x y : (filterQuotient P F).fiber X, p x y :=
  fun x y ↦ filterQuotient_ind (fun α ↦ filterQuotient_ind (h α) y) x

/-- Reindexing in `filterQuotient P F` acts on equivalence classes by `P.reindex`. -/
@[simp] theorem filterQuotient_reindex_mk (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) {X Y : P.C} (f : X ⟶ Y) (α : P.fiber Y) :
    (filterQuotient P F).reindex f (filterQuotientMk P F Y α) =
      filterQuotientMk P F X (P.reindex f α) := by
  rfl

/-- The canonical quotient doctrine morphism `(id_C, q) : P → P/∇`. -/
@[expose] def filterQuotientHom (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) : Doctrine.Hom P (filterQuotient P F) where
  base := 𝟭 P.C
  preservesFiniteProducts := (Doctrine.Hom.id P).preservesFiniteProducts
  app X := ⟨filterQuotientMk P F X, filterQuotientMk_mono P F X⟩
  naturality _ _ := by rfl

/-- The base functor of `filterQuotientHom P F` is the identity functor on `P.C`. -/
theorem filterQuotientHom_base (P : Doctrine.{u, v, w}) [P.IsPrimary] (F : TerminalFilter P) :
    (filterQuotientHom P F).base = 𝟭 P.C := rfl

/-- Action of `filterQuotientHom P F` on fiber elements. -/
@[simp] theorem filterQuotientHom_app (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) (X : P.C) (α : P.fiber X) :
    (filterQuotientHom P F).app X α = filterQuotientMk P F X α := rfl

private lemma filterQuotient_le_inf_mk_iff (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) {X : P.C} (α β : P.fiber X)
    (x : (filterQuotient P F).fiber X) :
    x ≤ filterQuotientMk P F X (P.inf X α β) ↔
      x ≤ filterQuotientMk P F X α ∧ x ≤ filterQuotientMk P F X β := by
  refine filterQuotient_ind (fun γ ↦ ?_) x
  constructor
  · intro h
    exact ⟨h.trans (filterQuotientMk_mono P F X (P.inf_le_left α β)),
      h.trans (filterQuotientMk_mono P F X (P.inf_le_right α β))⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨θ₁, hθ₁, h₁⟩ := (filterQuotientMk_le_iff P F).mp ha
    obtain ⟨θ₂, hθ₂, h₂⟩ := (filterQuotientMk_le_iff P F).mp hb
    refine (filterQuotientMk_le_iff P F).mpr ⟨P.inf (⊤_ P.C) θ₁ θ₂,
      terminalFilter_inf_mem P hθ₁ hθ₂, ?_⟩
    exact P.le_inf
      ((P.inf_le_inf (P.reindex_mono _ (P.inf_le_left _ _)) le_rfl).trans h₁)
      ((P.inf_le_inf (P.reindex_mono _ (P.inf_le_right _ _)) le_rfl).trans h₂)

/-- The quotient doctrine `P/∇` of a primary doctrine is primary, with `⊤` and `∧` computed on
representatives in `P`. -/
instance filterQuotient_isPrimary (P : Doctrine.{u, v, w}) [P.IsPrimary] (F : TerminalFilter P) :
    (filterQuotient P F).IsPrimary where
  exists_top X := ⟨filterQuotientMk P F X (P.top X),
    filterQuotient_ind fun α ↦ filterQuotientMk_mono P F X (P.le_top α)⟩
  exists_inf X a b := filterQuotient_ind₂ (fun α β ↦
    ⟨filterQuotientMk P F X (P.inf X α β), filterQuotient_le_inf_mk_iff P F α β⟩) a b
  reindex_top {X Y} f tY htY a := by
    have htop : filterQuotientMk P F X (P.top X) ≤ (filterQuotient P F).reindex f tY := by
      have h1 := (filterQuotient P F).reindex_mono f (htY (filterQuotientMk P F Y (P.top Y)))
      rwa [filterQuotient_reindex_mk, P.reindex_top] at h1
    have hle : a ≤ filterQuotientMk P F X (P.top X) :=
      filterQuotient_ind (fun α ↦ filterQuotientMk_mono P F X (P.le_top α)) a
    exact hle.trans htop
  reindex_inf {X Y} f a b m hm x := by
    revert m hm
    refine filterQuotient_ind₂ (fun α β m hm ↦ ?_) a b
    have hmeq : m = filterQuotientMk P F Y (P.inf Y α β) :=
      le_antisymm
        ((filterQuotient_le_inf_mk_iff P F α β m).mpr ((hm m).mp le_rfl))
        ((hm _).mpr ((filterQuotient_le_inf_mk_iff P F α β _).mp le_rfl))
    rw [hmeq, filterQuotient_reindex_mk, filterQuotient_reindex_mk,
      filterQuotient_reindex_mk, P.reindex_inf]
    exact filterQuotient_le_inf_mk_iff P F (P.reindex f α) (P.reindex f β) x

/-- Top elements in `filterQuotient P F` are computed on representatives in `P`. -/
@[simp] theorem filterQuotient_top (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) (X : P.C) :
    (filterQuotient P F).top X = filterQuotientMk P F X (P.top X) :=
  ((filterQuotient P F).eq_top_of_forall_le
    (filterQuotient_ind fun α ↦ filterQuotientMk_mono P F X (P.le_top α))).symm

/-- Binary meets in `filterQuotient P F` are computed on representatives in `P`. -/
@[simp] theorem filterQuotient_inf (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) (X : P.C) (α β : P.fiber X) :
    (filterQuotient P F).inf X (filterQuotientMk P F X α) (filterQuotientMk P F X β) =
      filterQuotientMk P F X (P.inf X α β) :=
  ((filterQuotient P F).eq_inf_of_iff (filterQuotient_le_inf_mk_iff P F α β)).symm

/-- The quotient doctrine morphism `filterQuotientHom P F : P → P/∇` is primary. -/
theorem filterQuotientHom_isPrimary (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) : (filterQuotientHom P F).IsPrimary where
  map_top X := (filterQuotient_top P F X).symm
  map_inf X α β := (filterQuotient_inf P F X α β).symm

/-- Over the terminal object, `[⊤] ≤ [α]` in `P/∇(⊤)` holds iff `α ∈ F`. -/
theorem top_le_filterQuotientMk_terminal_iff (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) {α : P.fiber (⊤_ P.C)} :
    (filterQuotient P F).top (⊤_ P.C) ≤ filterQuotientMk P F (⊤_ P.C) α ↔ α ∈ F := by
  rw [filterQuotient_top, filterQuotientMk_le_iff]
  constructor
  · rintro ⟨θ, hθ, hle⟩
    rw [reindex_terminal_from_terminal', P.inf_top] at hle
    exact terminalFilter_mem_of_le hθ hle
  · intro hα
    exact ⟨α, hα, by rw [reindex_terminal_from_terminal', P.inf_top]⟩

/-- Over the terminal object, `[α] = ⊤` in `P/∇(⊤)` holds iff `α ∈ F`. -/
theorem filterQuotientMk_terminal_eq_top_iff (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) {α : P.fiber (⊤_ P.C)} :
    filterQuotientMk P F (⊤_ P.C) α = (filterQuotient P F).top (⊤_ P.C) ↔ α ∈ F := by
  rw [← (filterQuotient P F).top_le_iff, top_le_filterQuotientMk_terminal_iff]

/-! ### Part 3: Universal property of `P/∇` and principal-filter isomorphism -/

/-- Every formula `θ ∈ F` becomes true in `P/∇(⊤)`: `⊤ ≤ q_⊤(θ)`. -/
theorem top_le_filterQuotientHom_of_mem (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) {θ : P.fiber (⊤_ P.C)} (hθ : θ ∈ F) :
    (filterQuotient P F).top (⊤_ P.C) ≤ (filterQuotientHom P F).app (⊤_ P.C) θ :=
  (top_le_filterQuotientMk_terminal_iff P F).mpr hθ

/-- The mediating doctrine morphism `P/∇ → R` induced by a primary morphism `φ : P → R` that
validates every `θ ∈ F`. -/
@[expose] def filterQuotientDesc (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) {R : Doctrine.{u', v', w'}} [R.IsPrimary]
    (φ : Doctrine.Hom P R) (hφ : φ.IsPrimary)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ) :
    Doctrine.Hom (filterQuotient P F) R where
  base := φ.base
  preservesFiniteProducts := φ.preservesFiniteProducts
  app X :=
    { toFun := Quotient.lift (fun a : FilterQuotientPre P F X ↦ φ.app X a.val) fun a b h ↦ by
        have hstep : ∀ {u v : FilterQuotientPre P F X}, u ≤ v → φ.app X u.val ≤ φ.app X v.val :=
          fun ⟨θ, hθ, hle⟩ ↦ by
            have h1 := φ.app_mono X hle
            rw [hφ.map_inf, app_reindex_terminal_eq_top φ (hF θ hθ) X, R.top_inf] at h1
            exact h1
        exact le_antisymm (hstep h.1) (hstep h.2)
      monotone' := fun x y hxy ↦
        Quotient.inductionOn₂' x y (fun a b ⟨θ, hθ, hle⟩ ↦ by
          have h1 := φ.app_mono X hle
          rw [hφ.map_inf, app_reindex_terminal_eq_top φ (hF θ hθ) X, R.top_inf] at h1
          exact h1) hxy }
  naturality f x := by
    refine filterQuotient_ind (fun α ↦ ?_) x
    exact φ.naturality f α

/-- The base functor of `filterQuotientDesc` is `φ.base`. -/
theorem filterQuotientDesc_base (P : Doctrine.{u, v, w}) [P.IsPrimary] (F : TerminalFilter P)
    {R : Doctrine.{u', v', w'}} [R.IsPrimary] (φ : Doctrine.Hom P R) (hφ : φ.IsPrimary)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ) :
    (filterQuotientDesc P F φ hφ hF).base = φ.base := rfl

/-- Evaluation of `filterQuotientDesc` on quotient equivalence classes. -/
@[simp] theorem filterQuotientDesc_app_mk (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) {R : Doctrine.{u', v', w'}} [R.IsPrimary]
    (φ : Doctrine.Hom P R) (hφ : φ.IsPrimary)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ)
    (X : P.C) (α : P.fiber X) :
    (filterQuotientDesc P F φ hφ hF).app X (filterQuotientMk P F X α) = φ.app X α := by
  rfl

/-- The mediating morphism `filterQuotientDesc` is primary. -/
theorem filterQuotientDesc_isPrimary (P : Doctrine.{u, v, w}) [P.IsPrimary] (F : TerminalFilter P)
    {R : Doctrine.{u', v', w'}} [R.IsPrimary] (φ : Doctrine.Hom P R) (hφ : φ.IsPrimary)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ) :
    (filterQuotientDesc P F φ hφ hF).IsPrimary where
  map_top X := by rw [filterQuotient_top, filterQuotientDesc_app_mk, hφ.map_top]; rfl
  map_inf X a b := filterQuotient_ind₂ (fun α β ↦ by
    rw [filterQuotient_inf, filterQuotientDesc_app_mk, filterQuotientDesc_app_mk,
      filterQuotientDesc_app_mk, hφ.map_inf]
    rfl) a b

/-- Factorization identity:
`(filterQuotientHom P F).comp (filterQuotientDesc P F φ hφ hF) = φ`. -/
theorem filterQuotientHom_comp_desc (P : Doctrine.{u, v, w}) [P.IsPrimary] (F : TerminalFilter P)
    {R : Doctrine.{u', v', w'}} [R.IsPrimary] (φ : Doctrine.Hom P R) (hφ : φ.IsPrimary)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ) :
    (filterQuotientHom P F).comp (filterQuotientDesc P F φ hφ hF) = φ := by
  cases φ with
  | mk base app nat =>
    cases base with
    | mk obj map map_id map_comp =>
      refine Doctrine.Hom.ext rfl (heq_of_eq ?_)
      funext X; apply OrderHom.ext; funext α; rfl

/-- `filterQuotientHom P F` is an epimorphism of doctrine morphisms: two morphisms out of
`filterQuotient P F` with the same precomposition along `filterQuotientHom P F` are equal. -/
theorem filterQuotientHom_comp_injective (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) {R : Doctrine.{u', v', w'}}
    {χ₁ χ₂ : Doctrine.Hom (filterQuotient P F) R}
    (h : (filterQuotientHom P F).comp χ₁ = (filterQuotientHom P F).comp χ₂) :
    χ₁ = χ₂ := by
  cases χ₁ with
  | mk b₁ a₁ n₁ =>
    cases χ₂ with
    | mk b₂ a₂ n₂ =>
      have hb : b₁ = b₂ := by
        have h' := congrArg Doctrine.Hom.base h
        change 𝟭 P.C ⋙ b₁ = 𝟭 P.C ⋙ b₂ at h'
        simpa only [Functor.id_comp] using h'
      subst hb
      have happ :
          (fun X : P.C ↦ (a₁ X).comp ((filterQuotientHom P F).app X)) =
            (fun X : P.C ↦ (a₂ X).comp ((filterQuotientHom P F).app X)) :=
        eq_of_heq ((Doctrine.Hom.ext_iff.mp h).2)
      refine Doctrine.Hom.ext rfl (heq_of_eq ?_)
      funext X; apply OrderHom.ext; funext x
      refine filterQuotient_ind (fun α ↦ ?_) x
      exact congrArg (fun f : ∀ Y : P.C, P.fiber Y →o R.fiber (b₁.obj Y) ↦ f X α) happ

/-- Strict uniqueness of the mediating morphism out of `filterQuotient P F`. -/
theorem filterQuotientDesc_eq (P : Doctrine.{u, v, w}) [P.IsPrimary] (F : TerminalFilter P)
    {R : Doctrine.{u', v', w'}} [R.IsPrimary] (φ : Doctrine.Hom P R) (hφ : φ.IsPrimary)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ)
    (χ : Doctrine.Hom (filterQuotient P F) R) (hχ : (filterQuotientHom P F).comp χ = φ) :
    χ = filterQuotientDesc P F φ hφ hF :=
  filterQuotientHom_comp_injective P F
    (hχ.trans (filterQuotientHom_comp_desc P F φ hφ hF).symm)

/-- Left whiskering of 2-cells along `filterQuotientHom P F` is a bijection on 2-cells. -/
noncomputable def filterQuotientHom_whiskerLeft_equiv (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) {R : Doctrine.{u', v', w'}}
    (χ₁ χ₂ : Doctrine.Hom (filterQuotient P F) R) :
    Doctrine.TwoCell χ₁ χ₂ ≃
      Doctrine.TwoCell ((filterQuotientHom P F).comp χ₁) ((filterQuotientHom P F).comp χ₂) where
  toFun := Doctrine.TwoCell.whiskerLeft (filterQuotientHom P F)
  invFun θ :=
    { natTrans :=
        { app := fun X ↦ θ.natTrans.app X
          naturality := fun _ _ f ↦ θ.natTrans.naturality f }
      le_reindex := fun X x ↦ filterQuotient_ind (fun α ↦ θ.le_reindex X α) x }
  left_inv θ := by apply Doctrine.TwoCell.ext; ext X; rfl
  right_inv θ := by apply Doctrine.TwoCell.ext; ext X; rfl

/-- Universal property of the quotient doctrine `P/∇`: every primary morphism `φ : P → R`
validating all `θ ∈ F` factors uniquely through `filterQuotientHom P F` via a primary morphism. -/
theorem filterQuotient_universal (P : Doctrine.{u, v, w}) [P.IsPrimary] (F : TerminalFilter P)
    {R : Doctrine.{u', v', w'}} [R.IsPrimary] (φ : Doctrine.Hom P R) (hφ : φ.IsPrimary)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ) :
    ∃! χ : Doctrine.Hom (filterQuotient P F) R,
      χ.IsPrimary ∧ (filterQuotientHom P F).comp χ = φ :=
  ⟨filterQuotientDesc P F φ hφ hF,
    ⟨filterQuotientDesc_isPrimary P F φ hφ hF, filterQuotientHom_comp_desc P F φ hφ hF⟩,
    fun χ ⟨_, hχ⟩ ↦ filterQuotientDesc_eq P F φ hφ hF χ hχ⟩

/-- Two-categorical uniqueness up to unique compatible 2-cell isomorphism for factorizations
through `filterQuotientHom P F`. -/
theorem filterQuotient_universal_twoCellIso (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (F : TerminalFilter P) {R : Doctrine.{u', v', w'}}
    {φ : Doctrine.Hom P R} {χ₁ χ₂ : Doctrine.Hom (filterQuotient P F) R}
    (h₁ : (filterQuotientHom P F).comp χ₁ = φ) (h₂ : (filterQuotientHom P F).comp χ₂ = φ) :
    ∃! e : χ₁ ≅ χ₂,
      Doctrine.TwoCell.whiskerLeft (filterQuotientHom P F) e.hom =
        eqToHom (h₁.trans h₂.symm) := by
  have heq : χ₁ = χ₂ := filterQuotientHom_comp_injective P F (h₁.trans h₂.symm)
  subst heq
  refine ⟨Iso.refl χ₁, by apply Doctrine.TwoCell.ext; ext X; rfl, fun e he ↦ ?_⟩
  apply Iso.ext
  exact (filterQuotientHom_whiskerLeft_equiv P F χ₁ χ₁).injective
    (he.trans (by apply Doctrine.TwoCell.ext; ext X; rfl))

private lemma addAxiomHom_valid_principal (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (φ : P.fiber (⊤_ P.C)) :
    ∀ θ ∈ Order.PFilter.principal φ,
      (addAxiom P φ).top ((addAxiomHom P φ).base.obj (⊤_ P.C)) ≤
        (addAxiomHom P φ).app (⊤_ P.C) θ :=
  fun _ hθ ↦ (top_le_addAxiomHom_self P φ).trans
    ((addAxiomHom P φ).app_mono (⊤_ P.C) (Order.PFilter.mem_principal.mp hθ))

/-- Canonical isomorphism `P/(↑φ) ≅ P_φ` between the quotient by a principal filter and the
doctrine obtained by adding the axiom `φ`. -/
noncomputable def filterQuotientPrincipalIso (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (φ : P.fiber (⊤_ P.C)) :
    filterQuotient P (Order.PFilter.principal φ) ≅ addAxiom P φ where
  hom := filterQuotientDesc P (Order.PFilter.principal φ) (addAxiomHom P φ)
    (addAxiomHom_isPrimary P φ) (addAxiomHom_valid_principal P φ)
  inv := addAxiomDesc P φ (filterQuotientHom P (Order.PFilter.principal φ))
  hom_inv_id := by
    let F := Order.PFilter.principal φ
    refine filterQuotientHom_comp_injective P F ?_
    change (filterQuotientHom P F).comp
        ((filterQuotientDesc P F (addAxiomHom P φ) (addAxiomHom_isPrimary P φ)
            (addAxiomHom_valid_principal P φ)).comp
          (addAxiomDesc P φ (filterQuotientHom P F))) =
      (filterQuotientHom P F).comp (Doctrine.Hom.id _)
    rw [← Doctrine.Hom.comp_assoc, filterQuotientHom_comp_desc, Doctrine.Hom.comp_id]
    exact addAxiomHom_comp_addAxiomDesc P φ (filterQuotientHom P F)
      (filterQuotientHom_isPrimary P F)
      (top_le_filterQuotientHom_of_mem P F (Order.PFilter.mem_principal.mpr le_rfl))
  inv_hom_id := by
    let F := Order.PFilter.principal φ
    have hcomp :
        (addAxiomHom P φ).comp
            ((addAxiomDesc P φ (filterQuotientHom P F)).comp
              (filterQuotientDesc P F (addAxiomHom P φ) (addAxiomHom_isPrimary P φ)
                (addAxiomHom_valid_principal P φ))) =
          addAxiomHom P φ := by
      rw [← Doctrine.Hom.comp_assoc,
        addAxiomHom_comp_addAxiomDesc P φ (filterQuotientHom P F)
          (filterQuotientHom_isPrimary P F)
          (top_le_filterQuotientHom_of_mem P F (Order.PFilter.mem_principal.mpr le_rfl)),
        filterQuotientHom_comp_desc]
    exact (addAxiomDesc_unique P φ (addAxiomHom P φ) _ hcomp).trans
      (addAxiomDesc_unique P φ (addAxiomHom P φ)
        (Doctrine.Hom.id _) (Doctrine.Hom.comp_id _)).symm

/-- The forward morphism of `filterQuotientPrincipalIso P φ` is primary. -/
theorem filterQuotientPrincipalIso_hom_isPrimary (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (φ : P.fiber (⊤_ P.C)) : (filterQuotientPrincipalIso P φ).hom.IsPrimary :=
  filterQuotientDesc_isPrimary P (Order.PFilter.principal φ) (addAxiomHom P φ)
    (addAxiomHom_isPrimary P φ) (addAxiomHom_valid_principal P φ)

/-- The inverse morphism of `filterQuotientPrincipalIso P φ` is primary. -/
theorem filterQuotientPrincipalIso_inv_isPrimary (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (φ : P.fiber (⊤_ P.C)) : (filterQuotientPrincipalIso P φ).inv.IsPrimary :=
  addAxiomDesc_isPrimary P φ (filterQuotientHom P (Order.PFilter.principal φ))
    (filterQuotientHom_isPrimary P (Order.PFilter.principal φ))
    (top_le_filterQuotientHom_of_mem P (Order.PFilter.principal φ)
      (Order.PFilter.mem_principal.mpr le_rfl))

/-- Compatibility of `(filterQuotientPrincipalIso P φ).hom` with `filterQuotientHom` and
`addAxiomHom`. -/
theorem filterQuotientHom_comp_principalIso_hom (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (φ : P.fiber (⊤_ P.C)) :
    filterQuotientHom P (Order.PFilter.principal φ) ≫ (filterQuotientPrincipalIso P φ).hom =
      addAxiomHom P φ :=
  filterQuotientHom_comp_desc P (Order.PFilter.principal φ) (addAxiomHom P φ)
    (addAxiomHom_isPrimary P φ) (addAxiomHom_valid_principal P φ)

/-- Compatibility of `(filterQuotientPrincipalIso P φ).inv` with `addAxiomHom` and
`filterQuotientHom`. -/
theorem addAxiomHom_comp_principalIso_inv (P : Doctrine.{u, v, w}) [P.IsPrimary]
    (φ : P.fiber (⊤_ P.C)) :
    addAxiomHom P φ ≫ (filterQuotientPrincipalIso P φ).inv =
      filterQuotientHom P (Order.PFilter.principal φ) :=
  addAxiomHom_comp_addAxiomDesc P φ (filterQuotientHom P (Order.PFilter.principal φ))
    (filterQuotientHom_isPrimary P (Order.PFilter.principal φ))
    (top_le_filterQuotientHom_of_mem P (Order.PFilter.principal φ)
      (Order.PFilter.mem_principal.mpr le_rfl))

/-! ### Part 4: Preservation of additional logical structures -/

/-- If a primary doctrine `P` has bottom elements, then `P/∇` has bottom elements. -/
instance filterQuotient_hasBot (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.HasBot]
    (F : TerminalFilter P) : (filterQuotient P F).HasBot where
  exists_bot X := ⟨filterQuotientMk P F X (P.bot X),
    filterQuotient_ind fun α ↦ filterQuotientMk_mono P F X (P.bot_le α)⟩
  reindex_bot {X Y} f bY hbY a := by
    have hbot : (filterQuotient P F).reindex f bY ≤ filterQuotientMk P F X (P.bot X) := by
      have h1 := (filterQuotient P F).reindex_mono f (hbY (filterQuotientMk P F Y (P.bot Y)))
      rwa [filterQuotient_reindex_mk, P.reindex_bot] at h1
    exact hbot.trans (filterQuotient_ind (fun α ↦ filterQuotientMk_mono P F X (P.bot_le α)) a)

/-- Bottom elements in `filterQuotient P F` are computed on representatives in `P`. -/
@[simp] theorem filterQuotient_bot (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.HasBot]
    (F : TerminalFilter P) (X : P.C) :
    (filterQuotient P F).bot X = filterQuotientMk P F X (P.bot X) :=
  ((filterQuotient P F).eq_bot_of_forall_le
    (filterQuotient_ind fun α ↦ filterQuotientMk_mono P F X (P.bot_le α))).symm

/-- The quotient `P/∇` is consistent (`⊥ ≠ ⊤` in `P/∇(⊤)`) iff the filter `F` is proper. -/
theorem filterQuotient_bot_ne_top_iff (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.HasBot]
    (F : TerminalFilter P) :
    (filterQuotient P F).bot (⊤_ P.C) ≠ (filterQuotient P F).top (⊤_ P.C) ↔ F.IsProper := by
  rw [filterQuotient_bot, ne_eq, filterQuotientMk_terminal_eq_top_iff,
    terminalFilter_isProper_iff_bot_not_mem]

/-- `filterQuotientHom P F` preserves bottom elements. -/
theorem filterQuotientHom_hasBot (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.HasBot]
    (F : TerminalFilter P) : (filterQuotientHom P F).HasBot where
  map_bot X := (filterQuotient_bot P F X).symm

/-- `filterQuotientHom P F` is a bounded doctrine morphism when `P` is primary and has bottom. -/
theorem filterQuotientHom_isBounded (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.HasBot]
    (F : TerminalFilter P) : (filterQuotientHom P F).IsBounded :=
  Doctrine.Hom.IsBounded.of_isPrimary_hasBot
    (filterQuotientHom_isPrimary P F) (filterQuotientHom_hasBot P F)

/-- `filterQuotientDesc` preserves bottom elements whenever `φ` does. -/
theorem filterQuotientDesc_hasBot (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.HasBot]
    (F : TerminalFilter P) {R : Doctrine.{u', v', w'}} [R.IsPrimary] [R.HasBot]
    (φ : Doctrine.Hom P R) (hφ : φ.IsPrimary) (hφb : φ.HasBot)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ) :
    (filterQuotientDesc P F φ hφ hF).HasBot where
  map_bot X := by rw [filterQuotient_bot, filterQuotientDesc_app_mk, hφb.map_bot]; rfl

/-- `filterQuotientDesc` is bounded whenever `φ` is primary, bounded, and validates `F`. -/
theorem filterQuotientDesc_isBounded (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.HasBot]
    (F : TerminalFilter P) {R : Doctrine.{u', v', w'}} [R.IsPrimary] [R.HasBot]
    (φ : Doctrine.Hom P R) (hφ : φ.IsPrimary) (hφb : φ.IsBounded)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ) :
    (filterQuotientDesc P F φ hφ hF).IsBounded :=
  Doctrine.Hom.IsBounded.of_isPrimary_hasBot
    (filterQuotientDesc_isPrimary P F φ hφ hF)
    (filterQuotientDesc_hasBot P F φ hφ hφb.toHasBot hF)

private lemma filterQuotient_le_imp_mk_iff (P : Doctrine.{u, v, w}) [P.IsImplicative]
    (F : TerminalFilter P) {X : P.C} (β γ : P.fiber X)
    (x : (filterQuotient P F).fiber X) :
    x ≤ filterQuotientMk P F X (P.imp X β γ) ↔
      (filterQuotient P F).inf X x (filterQuotientMk P F X β) ≤ filterQuotientMk P F X γ := by
  refine filterQuotient_ind (fun α ↦ ?_) x
  rw [filterQuotient_inf, filterQuotientMk_le_iff, filterQuotientMk_le_iff]
  refine exists_congr fun θ ↦ and_congr_right fun _ ↦ ?_
  rw [P.le_imp_iff, P.inf_assoc]

/-- The quotient `P/∇` of an implicational doctrine is implicational, with implication computed on
representatives in `P`. -/
instance filterQuotient_isImplicative (P : Doctrine.{u, v, w}) [P.IsImplicative]
    (F : TerminalFilter P) : (filterQuotient P F).IsImplicative where
  exists_imp X a b := filterQuotient_ind₂ (fun β γ ↦
    ⟨filterQuotientMk P F X (P.imp X β γ), filterQuotient_le_imp_mk_iff P F β γ⟩) a b
  reindex_imp {X Y} f a b c hc x := by
    revert c hc
    refine filterQuotient_ind₂ (fun β γ c hc ↦ ?_) a b
    have hceq : c = filterQuotientMk P F Y (P.imp Y β γ) :=
      le_antisymm
        ((filterQuotient_le_imp_mk_iff P F β γ c).mpr ((hc c).mp le_rfl))
        ((hc _).mpr ((filterQuotient_le_imp_mk_iff P F β γ _).mp le_rfl))
    rw [hceq, filterQuotient_reindex_mk, filterQuotient_reindex_mk,
      filterQuotient_reindex_mk, P.reindex_imp]
    exact filterQuotient_le_imp_mk_iff P F (P.reindex f β) (P.reindex f γ) x

/-- Implication in `filterQuotient P F` is computed on representatives in `P`. -/
@[simp] theorem filterQuotient_imp (P : Doctrine.{u, v, w}) [P.IsImplicative]
    (F : TerminalFilter P) (X : P.C) (α β : P.fiber X) :
    (filterQuotient P F).imp X (filterQuotientMk P F X α) (filterQuotientMk P F X β) =
      filterQuotientMk P F X (P.imp X α β) :=
  ((filterQuotient P F).eq_imp_of_iff (filterQuotient_le_imp_mk_iff P F α β)).symm

/-- Negation (pseudocomplement) in `filterQuotient P F` is computed on representatives in `P`. -/
@[simp] theorem filterQuotient_neg (P : Doctrine.{u, v, w}) [P.IsImplicative] [P.HasBot]
    (F : TerminalFilter P) (X : P.C) (α : P.fiber X) :
    (filterQuotient P F).neg X (filterQuotientMk P F X α) =
      filterQuotientMk P F X (P.neg X α) := by
  rw [Doctrine.neg_def, filterQuotient_bot, filterQuotient_imp, P.neg_def]

/-- Over the terminal object of a bounded implicational doctrine, `[α] = ⊥` in `P/∇(⊤)` holds
iff `¬α ∈ F`. -/
theorem filterQuotientMk_terminal_eq_bot_iff (P : Doctrine.{u, v, w}) [P.IsImplicative]
    [P.HasBot] (F : TerminalFilter P) {α : P.fiber (⊤_ P.C)} :
    filterQuotientMk P F (⊤_ P.C) α = (filterQuotient P F).bot (⊤_ P.C) ↔
      P.neg (⊤_ P.C) α ∈ F := by
  rw [← (filterQuotient P F).le_bot_iff, filterQuotient_bot, filterQuotientMk_le_iff]
  constructor
  · rintro ⟨θ, hθ, hle⟩
    rw [reindex_terminal_from_terminal'] at hle
    exact terminalFilter_mem_of_le hθ (P.le_imp_iff.mpr hle)
  · intro hα
    exact ⟨P.neg (⊤_ P.C) α, hα, by
      rw [reindex_terminal_from_terminal', P.neg_def]
      exact P.inf_imp_le α (P.bot (⊤_ P.C))⟩

/-- `filterQuotientHom P F` is an implicational doctrine morphism. -/
theorem filterQuotientHom_isImplicative (P : Doctrine.{u, v, w}) [P.IsImplicative]
    (F : TerminalFilter P) : (filterQuotientHom P F).IsImplicative where
  toIsPrimary := filterQuotientHom_isPrimary P F
  map_imp X α β := (filterQuotient_imp P F X α β).symm

/-- `filterQuotientDesc` is implicational whenever `φ` is implicational and validates `F`. -/
theorem filterQuotientDesc_isImplicative (P : Doctrine.{u, v, w}) [P.IsImplicative]
    (F : TerminalFilter P) {R : Doctrine.{u', v', w'}} [R.IsImplicative]
    (φ : Doctrine.Hom P R) (hφ : φ.IsImplicative)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ) :
    (filterQuotientDesc P F φ hφ.toIsPrimary hF).IsImplicative where
  toIsPrimary := filterQuotientDesc_isPrimary P F φ hφ.toIsPrimary hF
  map_imp X a b := filterQuotient_ind₂ (fun α β ↦ by
    rw [filterQuotient_imp, filterQuotientDesc_app_mk, filterQuotientDesc_app_mk,
      filterQuotientDesc_app_mk, hφ.map_imp]
    rfl) a b

private lemma filterQuotient_sup_mk_le_iff (P : Doctrine.{u, v, w}) [P.IsHeyting]
    (F : TerminalFilter P) {X : P.C} (α β : P.fiber X) (x : (filterQuotient P F).fiber X) :
    filterQuotientMk P F X (P.sup X α β) ≤ x ↔
      filterQuotientMk P F X α ≤ x ∧ filterQuotientMk P F X β ≤ x := by
  refine filterQuotient_ind (fun γ ↦ ?_) x
  constructor
  · intro h
    exact ⟨(filterQuotientMk_mono P F X (P.le_sup_left α β)).trans h,
      (filterQuotientMk_mono P F X (P.le_sup_right α β)).trans h⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨θ₁, hθ₁, h₁⟩ := (filterQuotientMk_le_iff P F).mp ha
    obtain ⟨θ₂, hθ₂, h₂⟩ := (filterQuotientMk_le_iff P F).mp hb
    refine (filterQuotientMk_le_iff P F).mpr ⟨P.inf (⊤_ P.C) θ₁ θ₂,
      terminalFilter_inf_mem P hθ₁ hθ₂, ?_⟩
    set t := P.reindex (terminal.from X) (P.inf (⊤_ P.C) θ₁ θ₂)
    rw [P.inf_comm, ← P.le_imp_iff, P.sup_le_iff, P.le_imp_iff, P.le_imp_iff,
      P.inf_comm α t, P.inf_comm β t]
    exact ⟨(P.inf_le_inf (P.reindex_mono _ (P.inf_le_left _ _)) le_rfl).trans h₁,
      (P.inf_le_inf (P.reindex_mono _ (P.inf_le_right _ _)) le_rfl).trans h₂⟩

/-- The quotient `P/∇` of a Heyting doctrine has finite joins computed on representatives in
`P`. -/
instance filterQuotient_hasFiniteJoins (P : Doctrine.{u, v, w}) [P.IsHeyting]
    (F : TerminalFilter P) : (filterQuotient P F).HasFiniteJoins where
  exists_sup X a b := filterQuotient_ind₂ (fun α β ↦
    ⟨filterQuotientMk P F X (P.sup X α β), filterQuotient_sup_mk_le_iff P F α β⟩) a b
  reindex_sup {X Y} f a b j hj x := by
    revert j hj
    refine filterQuotient_ind₂ (fun α β j hj ↦ ?_) a b
    have hjeq : j = filterQuotientMk P F Y (P.sup Y α β) :=
      le_antisymm
        ((hj _).mpr ((filterQuotient_sup_mk_le_iff P F α β _).mp le_rfl))
        ((filterQuotient_sup_mk_le_iff P F α β j).mpr ((hj j).mp le_rfl))
    rw [hjeq, filterQuotient_reindex_mk, filterQuotient_reindex_mk,
      filterQuotient_reindex_mk, P.reindex_sup]
    exact filterQuotient_sup_mk_le_iff P F (P.reindex f α) (P.reindex f β) x

/-- Binary joins in the quotient `P/∇` of a Heyting doctrine are computed in `P`. -/
@[simp] theorem filterQuotient_sup (P : Doctrine.{u, v, w}) [P.IsHeyting]
    (F : TerminalFilter P) (X : P.C) (α β : P.fiber X) :
    (filterQuotient P F).sup X (filterQuotientMk P F X α) (filterQuotientMk P F X β) =
      filterQuotientMk P F X (P.sup X α β) :=
  ((filterQuotient P F).eq_sup_of_iff (filterQuotient_sup_mk_le_iff P F α β)).symm

/-- The quotient `P/∇` of a Heyting doctrine is Heyting. -/
instance filterQuotient_isHeyting (P : Doctrine.{u, v, w}) [P.IsHeyting]
    (F : TerminalFilter P) : (filterQuotient P F).IsHeyting where

/-- `filterQuotientHom P F` preserves finite joins on any Heyting doctrine. -/
theorem filterQuotientHom_hasFiniteJoins (P : Doctrine.{u, v, w}) [P.IsHeyting]
    (F : TerminalFilter P) : (filterQuotientHom P F).HasFiniteJoins where
  toHasBot := filterQuotientHom_hasBot P F
  map_sup X α β := (filterQuotient_sup P F X α β).symm

/-- `filterQuotientHom P F` is a Heyting doctrine morphism. -/
theorem filterQuotientHom_isHeyting (P : Doctrine.{u, v, w}) [P.IsHeyting]
    (F : TerminalFilter P) : (filterQuotientHom P F).IsHeyting :=
  ⟨filterQuotientHom_isImplicative P F, filterQuotientHom_hasFiniteJoins P F⟩

/-- `filterQuotientDesc` preserves finite joins whenever `φ` is Heyting and validates `F`. -/
theorem filterQuotientDesc_hasFiniteJoins (P : Doctrine.{u, v, w}) [P.IsHeyting]
    (F : TerminalFilter P) {R : Doctrine.{u', v', w'}} [R.IsPrimary] [R.HasFiniteJoins]
    (φ : Doctrine.Hom P R) (hφ : φ.IsPrimary) (hφj : φ.HasFiniteJoins)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ) :
    (filterQuotientDesc P F φ hφ hF).HasFiniteJoins where
  toHasBot := filterQuotientDesc_hasBot P F φ hφ hφj.toHasBot hF
  map_sup X a b := filterQuotient_ind₂ (fun α β ↦ by
    rw [filterQuotient_sup, filterQuotientDesc_app_mk, filterQuotientDesc_app_mk,
      filterQuotientDesc_app_mk, hφj.map_sup]
    rfl) a b

/-- `filterQuotientDesc` is Heyting whenever `φ` is Heyting and validates `F`. -/
theorem filterQuotientDesc_isHeyting (P : Doctrine.{u, v, w}) [P.IsHeyting]
    (F : TerminalFilter P) {R : Doctrine.{u', v', w'}} [R.IsHeyting]
    (φ : Doctrine.Hom P R) (hφ : φ.IsHeyting)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ) :
    (filterQuotientDesc P F φ hφ.toIsPrimary hF).IsHeyting :=
  ⟨filterQuotientDesc_isImplicative P F φ hφ.toIsImplicative hF,
    filterQuotientDesc_hasFiniteJoins P F φ hφ.toIsPrimary hφ.toHasFiniteJoins hF⟩

/-- The quotient `P/∇` of a Boolean doctrine is Boolean. -/
instance filterQuotient_isBoolean (P : Doctrine.{u, v, w}) [P.IsBoolean]
    (F : TerminalFilter P) : (filterQuotient P F).IsBoolean where
  neg_neg X := filterQuotient_ind fun α ↦ by
    rw [filterQuotient_neg, filterQuotient_neg, P.neg_neg]

/-- `filterQuotientHom P F` is a Boolean doctrine morphism. -/
theorem filterQuotientHom_isBoolean (P : Doctrine.{u, v, w}) [P.IsBoolean]
    (F : TerminalFilter P) : (filterQuotientHom P F).IsBoolean :=
  filterQuotientHom_isHeyting P F

/-- `filterQuotientDesc` is Boolean whenever `φ` is Boolean and validates `F`. -/
theorem filterQuotientDesc_isBoolean (P : Doctrine.{u, v, w}) [P.IsBoolean]
    (F : TerminalFilter P) {R : Doctrine.{u', v', w'}} [R.IsBoolean]
    (φ : Doctrine.Hom P R) (hφ : φ.IsBoolean)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ) :
    (filterQuotientDesc P F φ hφ.toIsPrimary hF).IsBoolean :=
  filterQuotientDesc_isHeyting P F φ hφ hF

private noncomputable def filterQuotientEq (P : Doctrine.{u, v, w}) [P.IsElementary]
    (F : TerminalFilter P) (A : P.C) : (filterQuotient P F).fiber (A ⨯ A) :=
  filterQuotientMk P F (A ⨯ A) (Doctrine.IsElementary.eq P A)

private lemma filterQuotientEq_refl (P : Doctrine.{u, v, w}) [P.IsElementary]
    (F : TerminalFilter P) (A : P.C) :
    (filterQuotient P F).top A ≤
      (filterQuotient P F).reindex (prod.lift (𝟙 A) (𝟙 A)) (filterQuotientEq P F A) := by
  rw [filterQuotient_top, filterQuotientEq, filterQuotient_reindex_mk]
  exact filterQuotientMk_mono P F A (Doctrine.IsElementary.top_le_reindex_diag_eq P A)

private lemma filterQuotientEq_subst (P : Doctrine.{u, v, w}) [P.IsElementary]
    (F : TerminalFilter P) (A : P.C) (a : (filterQuotient P F).fiber A) :
    (filterQuotient P F).inf (A ⨯ A) ((filterQuotient P F).reindex prod.fst a)
        (filterQuotientEq P F A) ≤
      (filterQuotient P F).reindex prod.snd a :=
  filterQuotient_ind (fun α ↦ by
    rw [filterQuotientEq, filterQuotient_reindex_mk, filterQuotient_reindex_mk,
      filterQuotient_inf]
    exact filterQuotientMk_mono P F (A ⨯ A)
      (Doctrine.IsElementary.reindex_fst_inf_eq_le P A α)) a

private lemma filterQuotientEq_prod (P : Doctrine.{u, v, w}) [P.IsElementary]
    (F : TerminalFilter P) (A B : P.C) :
    (filterQuotient P F).inf ((A ⨯ B) ⨯ (A ⨯ B))
        ((filterQuotient P F).reindex (prod.map prod.fst prod.fst) (filterQuotientEq P F A))
        ((filterQuotient P F).reindex (prod.map prod.snd prod.snd) (filterQuotientEq P F B)) ≤
      filterQuotientEq P F (A ⨯ B) := by
  rw [filterQuotientEq, filterQuotientEq, filterQuotientEq, filterQuotient_reindex_mk,
    filterQuotient_reindex_mk, filterQuotient_inf]
  exact filterQuotientMk_mono P F ((A ⨯ B) ⨯ (A ⨯ B))
    (Doctrine.IsElementary.eq_box_le_eq_prod P A B)

/-- The quotient `P/∇` of an elementary doctrine is elementary, with fibered equality
`[δ_A] ∈ P/∇(A ⨯ A)`. -/
instance filterQuotient_isElementary (P : Doctrine.{u, v, w}) [P.IsElementary]
    (F : TerminalFilter P) : (filterQuotient P F).IsElementary where
  exists_eq := ⟨filterQuotientEq P F, filterQuotientEq_refl P F,
    filterQuotientEq_subst P F, filterQuotientEq_prod P F⟩

/-- Fibered equality in `filterQuotient P F` is represented by `Doctrine.IsElementary.eq P A`. -/
@[simp] theorem filterQuotient_eq (P : Doctrine.{u, v, w}) [P.IsElementary]
    (F : TerminalFilter P) (A : P.C) :
    Doctrine.IsElementary.eq (filterQuotient P F) A =
      filterQuotientMk P F (A ⨯ A) (Doctrine.IsElementary.eq P A) :=
  (Doctrine.IsElementary.eq_unique (filterQuotient P F) (filterQuotientEq P F)
    (filterQuotientEq_refl P F) (filterQuotientEq_subst P F) (filterQuotientEq_prod P F) A).symm

/-- `filterQuotientHom P F` is an elementary doctrine morphism. -/
theorem filterQuotientHom_isElementary (P : Doctrine.{u, v, w}) [P.IsElementary]
    (F : TerminalFilter P) : (filterQuotientHom P F).IsElementary where
  toIsPrimary := filterQuotientHom_isPrimary P F
  map_eq A := by
    rw [filterQuotientHom_app, filterQuotient_eq]
    change filterQuotientMk P F (A ⨯ A) (Doctrine.IsElementary.eq P A) =
      (filterQuotient P F).reindex (prodComparison (𝟭 P.C) A A)
        (filterQuotientMk P F (A ⨯ A) (Doctrine.IsElementary.eq P A))
    rw [prodComparison_id']
    exact ((filterQuotient P F).reindex_id (A ⨯ A) _).symm

/-- `filterQuotientDesc` is elementary whenever `φ` is elementary and validates `F`. -/
theorem filterQuotientDesc_isElementary (P : Doctrine.{u, v, w}) [P.IsElementary]
    (F : TerminalFilter P) {R : Doctrine.{u', v', w'}} [R.IsElementary]
    (φ : Doctrine.Hom P R) (hφ : φ.IsElementary)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ) :
    (filterQuotientDesc P F φ hφ.toIsPrimary hF).IsElementary where
  toIsPrimary := filterQuotientDesc_isPrimary P F φ hφ.toIsPrimary hF
  map_eq A := by rw [filterQuotient_eq, filterQuotientDesc_app_mk, hφ.map_eq]; rfl

private noncomputable def filterQuotientPreExists (P : Doctrine.{u, v, w}) [P.IsExistential]
    (F : TerminalFilter P) (C B : P.C) :
    FilterQuotientPre P F (C ⨯ B) →o FilterQuotientPre P F C where
  toFun a := ⟨P.existsQuant C B a.val⟩
  monotone' a b := by
    rintro ⟨θ, hθ, hle⟩
    refine ⟨θ, hθ, ?_⟩
    change P.inf C (P.reindex (terminal.from C) θ) (P.existsQuant C B a.val) ≤
      P.existsQuant C B b.val
    rw [P.inf_comm, ← P.existsQuant_inf_reindex_fst,
      reindex_terminal_from_comp' P θ (prod.fst : C ⨯ B ⟶ C), P.inf_comm]
    exact (P.existsQuant C B).monotone hle

private noncomputable def filterQuotientExists (P : Doctrine.{u, v, w}) [P.IsExistential]
    (F : TerminalFilter P) (C B : P.C) :
    (filterQuotient P F).fiber (C ⨯ B) →o (filterQuotient P F).fiber C :=
  OrderHom.antisymmetrization (filterQuotientPreExists P F C B)

private lemma filterQuotientExists_mk (P : Doctrine.{u, v, w}) [P.IsExistential]
    (F : TerminalFilter P) (C B : P.C) (α : P.fiber (C ⨯ B)) :
    filterQuotientExists P F C B (filterQuotientMk P F (C ⨯ B) α) =
      filterQuotientMk P F C (P.existsQuant C B α) := by
  rfl

private lemma filterQuotientExists_le_iff (P : Doctrine.{u, v, w}) [P.IsExistential]
    (F : TerminalFilter P) (C B : P.C)
    (a : (filterQuotient P F).fiber (C ⨯ B)) (b : (filterQuotient P F).fiber C) :
    filterQuotientExists P F C B a ≤ b ↔ a ≤ (filterQuotient P F).reindex prod.fst b := by
  refine filterQuotient_ind (fun α ↦ filterQuotient_ind (fun γ ↦ ?_) b) a
  rw [filterQuotientExists_mk, filterQuotient_reindex_mk,
    filterQuotientMk_le_iff, filterQuotientMk_le_iff]
  refine exists_congr fun θ ↦ and_congr_right fun _ ↦ ?_
  rw [P.inf_comm, ← P.existsQuant_inf_reindex_fst,
    reindex_terminal_from_comp' P θ (prod.fst : C ⨯ B ⟶ C), P.inf_comm, P.existsQuant_le_iff]

/-- The quotient `P/∇` of an existential doctrine is existential, with existential quantification
computed on representatives in `P`. -/
instance filterQuotient_isExistential (P : Doctrine.{u, v, w}) [P.IsExistential]
    (F : TerminalFilter P) : (filterQuotient P F).IsExistential where
  exists_quant := by
    refine ⟨filterQuotientExists P F, filterQuotientExists_le_iff P F, ?_, ?_⟩
    · intro C C' B f a
      exact filterQuotient_ind (fun α ↦ by
        rw [filterQuotient_reindex_mk, filterQuotientExists_mk, filterQuotientExists_mk,
          filterQuotient_reindex_mk, P.existsQuant_reindex_map_id]) a
    · intro C B a b
      exact filterQuotient_ind (fun α ↦ filterQuotient_ind (fun β ↦ by
        rw [filterQuotient_reindex_mk, filterQuotient_inf, filterQuotientExists_mk,
          filterQuotientExists_mk, filterQuotient_inf, P.existsQuant_inf_reindex_fst]) b) a

/-- Existential quantification in `filterQuotient P F` is computed on representatives in `P`. -/
@[simp] theorem filterQuotient_existsQuant (P : Doctrine.{u, v, w}) [P.IsExistential]
    (F : TerminalFilter P) (C B : P.C) (α : P.fiber (C ⨯ B)) :
    (filterQuotient P F).existsQuant C B (filterQuotientMk P F (C ⨯ B) α) =
      filterQuotientMk P F C (P.existsQuant C B α) :=
  ((filterQuotient P F).eq_existsQuant_of_adj
    (filterQuotientExists_le_iff P F C B (filterQuotientMk P F (C ⨯ B) α))).symm

/-- `filterQuotientHom P F` is an existential doctrine morphism. -/
theorem filterQuotientHom_isExistential (P : Doctrine.{u, v, w}) [P.IsExistential]
    (F : TerminalFilter P) : (filterQuotientHom P F).IsExistential where
  toIsPrimary := filterQuotientHom_isPrimary P F
  map_exists C B α := by
    rw [filterQuotientHom_app, filterQuotientHom_app]
    change filterQuotientMk P F C (P.existsQuant C B α) =
      (filterQuotient P F).existsQuant C B
        ((filterQuotient P F).reindex (inv (prodComparison (𝟭 P.C) C B))
          (filterQuotientMk P F (C ⨯ B) α))
    rw [inv_prodComparison_id']
    change filterQuotientMk P F C (P.existsQuant C B α) =
      (filterQuotient P F).existsQuant C B
        ((filterQuotient P F).reindex (𝟙 (C ⨯ B)) (filterQuotientMk P F (C ⨯ B) α))
    rw [(filterQuotient P F).reindex_id, filterQuotient_existsQuant]

/-- `filterQuotientDesc` is existential whenever `φ` is existential and validates `F`. -/
theorem filterQuotientDesc_isExistential (P : Doctrine.{u, v, w}) [P.IsExistential]
    (F : TerminalFilter P) {R : Doctrine.{u', v', w'}} [R.IsExistential]
    (φ : Doctrine.Hom P R) (hφ : φ.IsExistential)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ) :
    (filterQuotientDesc P F φ hφ.toIsPrimary hF).IsExistential where
  toIsPrimary := filterQuotientDesc_isPrimary P F φ hφ.toIsPrimary hF
  map_exists C B a := filterQuotient_ind (fun α ↦ by
    rw [filterQuotient_existsQuant, filterQuotientDesc_app_mk, filterQuotientDesc_app_mk,
      hφ.map_exists]
    rfl) a

private noncomputable def filterQuotientPreForall (P : Doctrine.{u, v, w}) [P.IsPrimary]
    [P.IsUniversal] (F : TerminalFilter P) (C B : P.C) :
    FilterQuotientPre P F (C ⨯ B) →o FilterQuotientPre P F C where
  toFun a := ⟨P.forallQuant C B a.val⟩
  monotone' a b := by
    rintro ⟨θ, hθ, hle⟩
    refine ⟨θ, hθ, ?_⟩
    change P.inf C (P.reindex (terminal.from C) θ) (P.forallQuant C B a.val) ≤
      P.forallQuant C B b.val
    rw [P.le_forallQuant_iff, P.reindex_inf,
      reindex_terminal_from_comp' P θ (prod.fst : C ⨯ B ⟶ C)]
    exact (P.inf_le_inf le_rfl (P.le_forallQuant_iff.mp le_rfl)).trans hle

private noncomputable def filterQuotientForall (P : Doctrine.{u, v, w}) [P.IsPrimary]
    [P.IsUniversal] (F : TerminalFilter P) (C B : P.C) :
    (filterQuotient P F).fiber (C ⨯ B) →o (filterQuotient P F).fiber C :=
  OrderHom.antisymmetrization (filterQuotientPreForall P F C B)

private lemma filterQuotientForall_mk (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.IsUniversal]
    (F : TerminalFilter P) (C B : P.C) (α : P.fiber (C ⨯ B)) :
    filterQuotientForall P F C B (filterQuotientMk P F (C ⨯ B) α) =
      filterQuotientMk P F C (P.forallQuant C B α) := by
  rfl

private lemma le_filterQuotientForall_iff (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.IsUniversal]
    (F : TerminalFilter P) (C B : P.C)
    (b : (filterQuotient P F).fiber C) (a : (filterQuotient P F).fiber (C ⨯ B)) :
    b ≤ filterQuotientForall P F C B a ↔ (filterQuotient P F).reindex prod.fst b ≤ a := by
  refine filterQuotient_ind (fun γ ↦ filterQuotient_ind (fun α ↦ ?_) a) b
  rw [filterQuotientForall_mk, filterQuotient_reindex_mk,
    filterQuotientMk_le_iff, filterQuotientMk_le_iff]
  refine exists_congr fun θ ↦ and_congr_right fun _ ↦ ?_
  rw [P.le_forallQuant_iff, P.reindex_inf,
    reindex_terminal_from_comp' P θ (prod.fst : C ⨯ B ⟶ C)]

/-- The quotient `P/∇` of a primary universal doctrine is universal, with universal quantification
computed on representatives in `P`. -/
instance filterQuotient_isUniversal (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.IsUniversal]
    (F : TerminalFilter P) : (filterQuotient P F).IsUniversal where
  exists_quant := by
    refine ⟨filterQuotientForall P F, le_filterQuotientForall_iff P F, ?_⟩
    intro C C' B f a
    exact filterQuotient_ind (fun α ↦ by
      rw [filterQuotient_reindex_mk, filterQuotientForall_mk, filterQuotientForall_mk,
        filterQuotient_reindex_mk, P.forallQuant_reindex_map_id]) a

/-- Universal quantification in `filterQuotient P F` is computed on representatives in `P`. -/
@[simp] theorem filterQuotient_forallQuant (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.IsUniversal]
    (F : TerminalFilter P) (C B : P.C) (α : P.fiber (C ⨯ B)) :
    (filterQuotient P F).forallQuant C B (filterQuotientMk P F (C ⨯ B) α) =
      filterQuotientMk P F C (P.forallQuant C B α) :=
  ((filterQuotient P F).eq_forallQuant_of_adj
    (fun β ↦ le_filterQuotientForall_iff P F C B β (filterQuotientMk P F (C ⨯ B) α))).symm

/-- `filterQuotientHom P F` is a universal doctrine morphism. -/
theorem filterQuotientHom_isUniversal (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.IsUniversal]
    (F : TerminalFilter P) : (filterQuotientHom P F).IsUniversal where
  map_forall C B α := by
    rw [filterQuotientHom_app, filterQuotientHom_app]
    change filterQuotientMk P F C (P.forallQuant C B α) =
      (filterQuotient P F).forallQuant C B
        ((filterQuotient P F).reindex (inv (prodComparison (𝟭 P.C) C B))
          (filterQuotientMk P F (C ⨯ B) α))
    rw [inv_prodComparison_id']
    change filterQuotientMk P F C (P.forallQuant C B α) =
      (filterQuotient P F).forallQuant C B
        ((filterQuotient P F).reindex (𝟙 (C ⨯ B)) (filterQuotientMk P F (C ⨯ B) α))
    rw [(filterQuotient P F).reindex_id, filterQuotient_forallQuant]

/-- `filterQuotientDesc` is universal whenever `φ` is primary, universal, and validates `F`. -/
theorem filterQuotientDesc_isUniversal (P : Doctrine.{u, v, w}) [P.IsPrimary] [P.IsUniversal]
    (F : TerminalFilter P) {R : Doctrine.{u', v', w'}} [R.IsPrimary] [R.IsUniversal]
    (φ : Doctrine.Hom P R) (hφ : φ.IsPrimary) (hφu : φ.IsUniversal)
    (hF : ∀ θ ∈ F, R.top (φ.base.obj (⊤_ P.C)) ≤ φ.app (⊤_ P.C) θ) :
    (filterQuotientDesc P F φ hφ hF).IsUniversal where
  map_forall C B a := filterQuotient_ind (fun α ↦ by
    rw [filterQuotient_forallQuant, filterQuotientDesc_app_mk, filterQuotientDesc_app_mk,
      hφu.map_forall]
    rfl) a

end Papers.arxiv_2310_08374
