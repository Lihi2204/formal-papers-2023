module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Lewitzka, Vinícius Pinto, "Belief,
   knowledge and evidence", arXiv:2304.01283, https://arxiv.org/abs/2304.01283. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.Order.PFilter
public import Papers.arxiv_2304_01283.Syntax

import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.PrimeIdeal

/-!
# Algebraic Semantics and Soundness of `S5BKE`

Formalization of the algebraic semantics, Boolean ultrafilter facts, Soundness theorem, and
propositional-identity semantics from Section 3 of Steffen Lewitzka and Vinícius Pinto,
*"Belief, knowledge and evidence"* (`arXiv:2304.01283`).

## Main definitions

* `Papers.arxiv_2304_01283.BoolUltrafilter`: ultrafilters (maximal proper `Order.PFilter`s) of a
  Boolean algebra.
* `Papers.arxiv_2304_01283.Model`: algebraic models `(M, TRUE, ∨, ∧, ¬, 0, 1, □, B, K)` of
  `S5BKE` (Definition 3.1).
* `Papers.arxiv_2304_01283.Model.eval`, `Papers.arxiv_2304_01283.Model.Satisfies`, and
  `Papers.arxiv_2304_01283.SemConseq`: valuation extension, satisfaction, and algebraic logical
  consequence `Φ ⊩ φ` (Definitions 3.1–3.2).

## Main results

* `Papers.arxiv_2304_01283.filter_eq_sInter_ultrafilters` and
  `Papers.arxiv_2304_01283.le_iff_forall_ultrafilter`: Boolean algebra ultrafilter properties
  (Fact 3.3).
* `Papers.arxiv_2304_01283.soundness`: algebraic soundness `Φ ⊢ φ → Φ ⊩ φ`
  (Theorem 3.4).
* `Papers.arxiv_2304_01283.satisfies_equiv_iff`: `(M, γ) ⊨ φ ≡ ψ ↔ γ(φ) = γ(ψ)`
  (Lemma 3.5).
-/

public section

namespace Papers.arxiv_2304_01283

universe u v

/-- An ultrafilter of a Boolean algebra `α`, defined as an `Order.PFilter α` whose dual ideal in
`αᵒᵈ` is maximal. -/
@[ext]
structure BoolUltrafilter (α : Type u) [BooleanAlgebra α] where
  /-- The underlying order filter. -/
  toPFilter : Order.PFilter α
  /-- Maximality of the dual ideal (equivalently, maximality among proper filters). -/
  isMaximal_dual : toPFilter.dual.IsMaximal

namespace BoolUltrafilter

variable {α : Type u} [BooleanAlgebra α]

instance : SetLike (BoolUltrafilter α) α where
  coe U := (U.toPFilter : Set α)
  coe_injective U V h := by
    cases U; cases V
    congr 1
    exact SetLike.coe_injective h

@[simp]
theorem mem_toPFilter {U : BoolUltrafilter α} {a : α} : a ∈ U.toPFilter ↔ a ∈ U :=
  Iff.rfl

/-- Top belongs to every ultrafilter. -/
@[simp]
theorem top_mem (U : BoolUltrafilter α) : (⊤ : α) ∈ U :=
  U.toPFilter.top_mem

/-- Bottom does not belong to any ultrafilter. -/
@[simp]
theorem bot_notMem (U : BoolUltrafilter α) : (⊥ : α) ∉ U := by
  have hprop : U.toPFilter.dual.IsProper := U.isMaximal_dual.toIsProper
  exact hprop.top_notMem

/-- Ultrafilters are upward closed. -/
theorem mem_of_le (U : BoolUltrafilter α) {a b : α} (hab : a ≤ b) (ha : a ∈ U) : b ∈ U :=
  U.toPFilter.mem_of_le hab ha

/-- An element and its meet belong to an ultrafilter iff both belong. -/
@[simp]
theorem inf_mem_iff (U : BoolUltrafilter α) {a b : α} : a ⊓ b ∈ U ↔ a ∈ U ∧ b ∈ U :=
  Order.PFilter.inf_mem_iff

/-- Every element or its complement belongs to an ultrafilter. -/
theorem mem_or_compl_mem (U : BoolUltrafilter α) (a : α) : a ∈ U ∨ aᶜ ∈ U := by
  have hprime : U.toPFilter.dual.IsPrime :=
    @Order.Ideal.IsMaximal.isPrime αᵒᵈ _ U.toPFilter.dual U.isMaximal_dual
  have hinf : OrderDual.toDual a ⊓ OrderDual.toDual aᶜ ∈ U.toPFilter.dual := by
    have : OrderDual.toDual a ⊓ OrderDual.toDual aᶜ = (⊥ : αᵒᵈ) := by
      change OrderDual.toDual (a ⊔ aᶜ) = OrderDual.toDual (⊤ : α)
      rw [sup_compl_eq_top]
    rw [this]
    exact U.toPFilter.dual.bot_mem
  exact hprime.mem_or_mem hinf

/-- Complement membership in an ultrafilter is negation of membership. -/
@[simp]
theorem compl_mem_iff (U : BoolUltrafilter α) {a : α} : aᶜ ∈ U ↔ a ∉ U := by
  constructor
  · intro hca ha
    have hinf : a ⊓ aᶜ ∈ U := U.inf_mem_iff.mpr ⟨ha, hca⟩
    rw [inf_compl_eq_bot] at hinf
    exact U.bot_notMem hinf
  · intro ha
    exact (U.mem_or_compl_mem a).resolve_left ha

/-- Join membership in an ultrafilter is disjunction of membership. -/
@[simp]
theorem sup_mem_iff (U : BoolUltrafilter α) {a b : α} : a ⊔ b ∈ U ↔ a ∈ U ∨ b ∈ U := by
  constructor
  · intro hab
    by_contra h
    push Not at h
    have hca : aᶜ ∈ U := U.compl_mem_iff.mpr h.1
    have hcb : bᶜ ∈ U := U.compl_mem_iff.mpr h.2
    have hcab : (a ⊔ b)ᶜ ∈ U := by
      rw [compl_sup]
      exact U.inf_mem_iff.mpr ⟨hca, hcb⟩
    exact U.compl_mem_iff.mp hcab hab
  · rintro (ha | hb)
    · exact U.mem_of_le le_sup_left ha
    · exact U.mem_of_le le_sup_right hb

/-- Heyting implication `a ⇨ b` (`aᶜ ⊔ b`) belongs to an ultrafilter iff `a ∈ U → b ∈ U`. -/
@[simp]
theorem himp_mem_iff (U : BoolUltrafilter α) {a b : α} : a ⇨ b ∈ U ↔ (a ∈ U → b ∈ U) := by
  rw [himp_eq, sup_comm, U.sup_mem_iff, U.compl_mem_iff]
  tauto

/-- Construct an ultrafilter from a proper filter containing every element or its complement. -/
def ofMemOrComplMem (F : Order.PFilter α) (hbot : (⊥ : α) ∉ F)
    (hmem : ∀ a : α, a ∈ F ∨ aᶜ ∈ F) : BoolUltrafilter α where
  toPFilter := F
  isMaximal_dual := by
    have hprop : F.dual.IsProper := Order.Ideal.isProper_iff_top_notMem.mpr hbot
    refine ⟨fun J hFJ => ?_⟩
    rcases Set.exists_of_ssubset hFJ with ⟨y, hyJ, hyF⟩
    have hyc : (OrderDual.ofDual y)ᶜ ∈ F := (hmem (OrderDual.ofDual y)).resolve_left hyF
    have hycJ : OrderDual.toDual ((OrderDual.ofDual y)ᶜ) ∈ J := hFJ.le hyc
    have htop : (⊤ : αᵒᵈ) ∈ J := by
      have hsup : y ⊔ OrderDual.toDual ((OrderDual.ofDual y)ᶜ) = (⊤ : αᵒᵈ) := by
        change OrderDual.toDual (OrderDual.ofDual y ⊓ (OrderDual.ofDual y)ᶜ) =
          OrderDual.toDual (⊥ : α)
        rw [inf_compl_eq_bot]
      rw [← hsup]
      exact Order.Ideal.sup_mem hyJ hycJ
    have hJtop : J = ⊤ := Order.Ideal.top_of_top_mem htop
    rw [hJtop]
    exact Order.Ideal.coe_top

@[simp]
theorem mem_ofMemOrComplMem (F : Order.PFilter α) (hbot : (⊥ : α) ∉ F)
    (hmem : ∀ a : α, a ∈ F ∨ aᶜ ∈ F) {a : α} :
    a ∈ ofMemOrComplMem F hbot hmem ↔ a ∈ F :=
  Iff.rfl

/-- Every proper filter of a Boolean algebra extends to an ultrafilter. -/
theorem exists_subset_of_bot_notMem {F : Order.PFilter α} (hbot : (⊥ : α) ∉ F) :
    ∃ U : BoolUltrafilter α, (F : Set α) ⊆ U := by
  have hprop : F.dual.IsProper := Order.Ideal.isProper_iff_top_notMem.mpr hbot
  rcases hprop.exists_le_maximal with ⟨J, hFJ, hJmax⟩
  exact ⟨⟨⟨J⟩, hJmax⟩, fun _ hx => hFJ hx⟩

end BoolUltrafilter

/-- **Fact 3.3(i)**: In any Boolean algebra, every filter (in particular every
proper filter, where the indexing family of ultrafilters is nonempty by
`BoolUltrafilter.exists_subset_of_bot_notMem`) is the intersection of all ultrafilters
containing it. -/
theorem filter_eq_sInter_ultrafilters {α : Type u} [BooleanAlgebra α]
    (F : Order.PFilter α) :
    (F : Set α) = ⋂ (U : BoolUltrafilter α) (_ : (F : Set α) ⊆ U), (U : Set α) := by
  apply Set.Subset.antisymm
  · exact Set.subset_iInter₂ fun _ hFU => hFU
  · intro x hx
    by_contra hxF
    let S : Set α := {y : α | ∃ a ∈ F, a ⊓ xᶜ ≤ y}
    have hS : Order.IsPFilter S := by
      refine Order.IsPFilter.of_def ?_ ?_ ?_
      · exact ⟨xᶜ, ⊤, F.top_mem, inf_le_right⟩
      · rintro y₁ ⟨a₁, ha₁, hy₁⟩ y₂ ⟨a₂, ha₂, hy₂⟩
        refine ⟨(a₁ ⊓ a₂) ⊓ xᶜ, ⟨a₁ ⊓ a₂, F.inf_mem ha₁ ha₂, le_rfl⟩, ?_, ?_⟩
        · exact (inf_le_inf_right xᶜ inf_le_left).trans hy₁
        · exact (inf_le_inf_right xᶜ inf_le_right).trans hy₂
      · rintro y z hyz ⟨a, ha, hya⟩
        exact ⟨a, ha, hya.trans hyz⟩
    let F' : Order.PFilter α := hS.toPFilter
    have hbot' : (⊥ : α) ∉ F' := by
      rintro ⟨a, ha, hle⟩
      have hax : a ≤ x := by
        calc a = a ⊓ (x ⊔ xᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
          _ = (a ⊓ x) ⊔ (a ⊓ xᶜ) := inf_sup_left a x xᶜ
          _ ≤ x ⊔ ⊥ := sup_le_sup inf_le_right hle
          _ = x := sup_bot_eq x
      exact hxF (F.mem_of_le hax ha)
    rcases BoolUltrafilter.exists_subset_of_bot_notMem hbot' with ⟨U, hF'U⟩
    have hFU : (F : Set α) ⊆ U := fun a ha => hF'U ⟨a, ha, inf_le_left⟩
    have hxcU : xᶜ ∈ U := hF'U ⟨⊤, F.top_mem, inf_le_right⟩
    have hxU : x ∈ U := (Set.mem_iInter₂.mp hx) U hFU
    exact U.compl_mem_iff.mp hxcU hxU

/-- **Fact 3.3(ii)**: In any Boolean algebra, `a ≤ b` iff every ultrafilter
containing `a` also contains `b`. -/
theorem le_iff_forall_ultrafilter {α : Type u} [BooleanAlgebra α] {a b : α} :
    a ≤ b ↔ ∀ U : BoolUltrafilter α, a ∈ U → b ∈ U := by
  constructor
  · intro hab U ha
    exact U.mem_of_le hab ha
  · intro h
    by_contra hle
    have hne : a ⊓ bᶜ ≠ ⊥ := by
      intro heq
      apply hle
      calc a = a ⊓ (b ⊔ bᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
        _ = (a ⊓ b) ⊔ (a ⊓ bᶜ) := inf_sup_left a b bᶜ
        _ = a ⊓ b := by rw [heq, sup_bot_eq]
        _ ≤ b := inf_le_right
    have hbot : (⊥ : α) ∉ Order.PFilter.principal (a ⊓ bᶜ) := by
      rw [Order.PFilter.mem_principal, le_bot_iff]
      exact hne
    rcases BoolUltrafilter.exists_subset_of_bot_notMem hbot with ⟨U, hU⟩
    have habU : a ⊓ bᶜ ∈ U := hU (Order.PFilter.mem_principal.mpr le_rfl)
    have haU : a ∈ U := (U.inf_mem_iff.mp habU).1
    have hbcU : bᶜ ∈ U := (U.inf_mem_iff.mp habU).2
    exact U.compl_mem_iff.mp hbcU (h U haU)

/-- In any Boolean algebra, an element equals `⊤` iff it belongs to every ultrafilter. -/
theorem eq_top_iff_forall_ultrafilter {α : Type u} [BooleanAlgebra α] {a : α} :
    a = ⊤ ↔ ∀ U : BoolUltrafilter α, a ∈ U := by
  rw [← top_le_iff, le_iff_forall_ultrafilter]
  simp

/-- **Definition 3.1**: An algebraic model `M = (M, TRUE, ∨, ∧, ¬, 0, 1, □, B, K)`
for `S5BKE`. -/
structure Model : Type (u + 1) where
  /-- Underlying universe of propositions. -/
  Carrier : Type u
  /-- Boolean algebra structure on propositions. -/
  [boolAlg : BooleanAlgebra Carrier]
  /-- Designated ultrafilter `TRUE` of true propositions. -/
  trueFilter : BoolUltrafilter Carrier
  /-- Evidence operator `□`. -/
  boxOp : Carrier → Carrier
  /-- Belief operator `B`. -/
  belOp : Carrier → Carrier
  /-- Knowledge operator `K`. -/
  knowOp : Carrier → Carrier
  /-- Condition (i): `□ 1 = 1`. -/
  boxOp_top : boxOp ⊤ = ⊤
  /-- Condition (i): `□ a = 0` for `a ≠ 1`. -/
  boxOp_eq_bot_of_ne_top : ∀ {a : Carrier}, a ≠ ⊤ → boxOp a = ⊥
  /-- Condition (ii): `KNOW(U)` is a filter for every ultrafilter `U`. -/
  knowSet_isPFilter : ∀ U : BoolUltrafilter Carrier,
    Order.IsPFilter {a : Carrier | knowOp a ∈ U}
  /-- Condition (ii): `BEL(U)` is a filter for every ultrafilter `U`. -/
  belSet_isPFilter : ∀ U : BoolUltrafilter Carrier,
    Order.IsPFilter {a : Carrier | belOp a ∈ U}
  /-- Condition (ii): `BEL(U)` is a proper filter for every ultrafilter `U`. -/
  belSet_proper : ∀ U : BoolUltrafilter Carrier, (⊥ : Carrier) ∉ {a : Carrier | belOp a ∈ U}
  /-- Condition (ii): `KNOW(U) ⊆ U` for every ultrafilter `U` (factivity). -/
  knowSet_subset_self : ∀ U : BoolUltrafilter Carrier,
    {a : Carrier | knowOp a ∈ U} ⊆ (U : Set Carrier)
  /-- Condition (ii): `KNOW(U) ⊆ BEL(U)` for every ultrafilter `U`. -/
  knowSet_subset_belSet : ∀ U : BoolUltrafilter Carrier,
    {a : Carrier | knowOp a ∈ U} ⊆ {a : Carrier | belOp a ∈ U}

/-- Expose the Boolean algebra structure on `M.Carrier` for typeclass resolution. -/
instance instBooleanAlgebraModelCarrier (M : Model.{u}) : BooleanAlgebra M.Carrier :=
  M.boolAlg

namespace Model

/-- Knowledge at an ultrafilter `U`: `KNOW(U) := {a ∈ M | K a ∈ U}` (Definition 3.1). -/
def knowSet (M : Model.{u}) (U : BoolUltrafilter M.Carrier) : Set M.Carrier :=
  {a : M.Carrier | M.knowOp a ∈ U}

/-- Belief at an ultrafilter `U`: `BEL(U) := {a ∈ M | B a ∈ U}` (Definition 3.1). -/
def belSet (M : Model.{u}) (U : BoolUltrafilter M.Carrier) : Set M.Carrier :=
  {a : M.Carrier | M.belOp a ∈ U}

/-- The set `KNOW := KNOW(TRUE)` of known propositions (Definition 3.1). -/
def know (M : Model.{u}) : Set M.Carrier :=
  M.knowSet M.trueFilter

/-- The set `BEL := BEL(TRUE)` of believed propositions (Definition 3.1). -/
def bel (M : Model.{u}) : Set M.Carrier :=
  M.belSet M.trueFilter

/-- `KNOW(U)` as an `Order.PFilter`. -/
def knowFilter (M : Model.{u}) (U : BoolUltrafilter M.Carrier) : Order.PFilter M.Carrier :=
  (M.knowSet_isPFilter U).toPFilter

/-- `BEL(U)` as an `Order.PFilter`. -/
def belFilter (M : Model.{u}) (U : BoolUltrafilter M.Carrier) : Order.PFilter M.Carrier :=
  (M.belSet_isPFilter U).toPFilter

@[simp]
theorem mem_knowSet {M : Model.{u}} {U : BoolUltrafilter M.Carrier} {a : M.Carrier} :
    a ∈ M.knowSet U ↔ M.knowOp a ∈ U :=
  Iff.rfl

@[simp]
theorem mem_belSet {M : Model.{u}} {U : BoolUltrafilter M.Carrier} {a : M.Carrier} :
    a ∈ M.belSet U ↔ M.belOp a ∈ U :=
  Iff.rfl

@[simp]
theorem mem_knowFilter {M : Model.{u}} {U : BoolUltrafilter M.Carrier} {a : M.Carrier} :
    a ∈ M.knowFilter U ↔ M.knowOp a ∈ U :=
  Iff.rfl

@[simp]
theorem mem_belFilter {M : Model.{u}} {U : BoolUltrafilter M.Carrier} {a : M.Carrier} :
    a ∈ M.belFilter U ↔ M.belOp a ∈ U :=
  Iff.rfl

/-- `KNOW(U)` is automatically proper because `KNOW(U) ⊆ U` (Footnote 5 in `main.tex:176`). -/
theorem knowSet_proper (M : Model.{u}) (U : BoolUltrafilter M.Carrier) :
    (⊥ : M.Carrier) ∉ M.knowSet U :=
  fun h => U.bot_notMem (M.knowSet_subset_self U h)

/-- Canonical extension of an assignment `γ : ℕ → M.Carrier` to all formulas (Definition 3.1). -/
@[expose] def eval (M : Model.{u}) (γ : ℕ → M.Carrier) : Formula → M.Carrier
  | .var n => γ n
  | .neg φ => (M.eval γ φ)ᶜ
  | .imp φ ψ => M.eval γ φ ⇨ M.eval γ ψ
  | .box φ => M.boxOp (M.eval γ φ)
  | .know φ => M.knowOp (M.eval γ φ)
  | .bel φ => M.belOp (M.eval γ φ)

@[simp]
theorem eval_var (M : Model.{u}) (γ : ℕ → M.Carrier) (n : ℕ) :
    M.eval γ (.var n) = γ n :=
  rfl

@[simp]
theorem eval_neg (M : Model.{u}) (γ : ℕ → M.Carrier) (φ : Formula) :
    M.eval γ (.neg φ) = (M.eval γ φ)ᶜ :=
  rfl

@[simp]
theorem eval_imp (M : Model.{u}) (γ : ℕ → M.Carrier) (φ ψ : Formula) :
    M.eval γ (.imp φ ψ) = (M.eval γ φ ⇨ M.eval γ ψ) :=
  rfl

@[simp]
theorem eval_box (M : Model.{u}) (γ : ℕ → M.Carrier) (φ : Formula) :
    M.eval γ (.box φ) = M.boxOp (M.eval γ φ) :=
  rfl

@[simp]
theorem eval_know (M : Model.{u}) (γ : ℕ → M.Carrier) (φ : Formula) :
    M.eval γ (.know φ) = M.knowOp (M.eval γ φ) :=
  rfl

@[simp]
theorem eval_bel (M : Model.{u}) (γ : ℕ → M.Carrier) (φ : Formula) :
    M.eval γ (.bel φ) = M.belOp (M.eval γ φ) :=
  rfl

@[simp]
theorem eval_top (M : Model.{u}) (γ : ℕ → M.Carrier) :
    M.eval γ .top = ⊤ := by
  rw [Formula.top_eq_imp, eval_imp, eval_var, himp_self]

@[simp]
theorem eval_bot (M : Model.{u}) (γ : ℕ → M.Carrier) :
    M.eval γ .bot = ⊥ := by
  rw [Formula.bot_eq_neg, eval_neg, eval_top, compl_top]

@[simp]
theorem eval_or (M : Model.{u}) (γ : ℕ → M.Carrier) (φ ψ : Formula) :
    M.eval γ (φ.or ψ) = M.eval γ φ ⊔ M.eval γ ψ := by
  rw [Formula.or_eq_imp, eval_imp, eval_neg, himp_eq, compl_compl, sup_comm]

@[simp]
theorem eval_and (M : Model.{u}) (γ : ℕ → M.Carrier) (φ ψ : Formula) :
    M.eval γ (φ.and ψ) = M.eval γ φ ⊓ M.eval γ ψ := by
  rw [Formula.and_eq_neg, eval_neg, eval_imp, eval_neg, himp_eq, compl_sup, compl_compl,
    compl_compl, inf_comm]

@[simp]
theorem eval_iff (M : Model.{u}) (γ : ℕ → M.Carrier) (φ ψ : Formula) :
    M.eval γ (φ.iff ψ) = (M.eval γ φ ⇨ M.eval γ ψ) ⊓ (M.eval γ ψ ⇨ M.eval γ φ) := by
  rw [Formula.iff_eq_and, eval_and, eval_imp, eval_imp]

/-- Satisfaction `(M, γ) ⊨ φ :⇔ γ(φ) ∈ TRUE` (Definition 3.1). -/
def Satisfies (M : Model.{u}) (γ : ℕ → M.Carrier) (φ : Formula) : Prop :=
  M.eval γ φ ∈ M.trueFilter

/-- Characterization of algebraic satisfaction. -/
theorem satisfies_iff (M : Model.{u}) (γ : ℕ → M.Carrier) (φ : Formula) :
    M.Satisfies γ φ ↔ M.eval γ φ ∈ M.trueFilter :=
  Iff.rfl

/-- Negation commutes with algebraic satisfaction because `TRUE` is an ultrafilter. -/
theorem satisfies_neg_iff (M : Model.{u}) (γ : ℕ → M.Carrier) (φ : Formula) :
    M.Satisfies γ (.neg φ) ↔ ¬ M.Satisfies γ φ :=
  M.trueFilter.compl_mem_iff

/-- Satisfaction of a set of formulas `(M, γ) ⊨ Φ` (Definition 3.1). -/
def SatisfiesSet (M : Model.{u}) (γ : ℕ → M.Carrier) (Φ : Set Formula) : Prop :=
  ∀ φ ∈ Φ, M.Satisfies γ φ

/-- Characterization of satisfaction of a set of formulas. -/
theorem satisfiesSet_iff (M : Model.{u}) (γ : ℕ → M.Carrier) (Φ : Set Formula) :
    M.SatisfiesSet γ Φ ↔ ∀ φ ∈ Φ, M.Satisfies γ φ :=
  Iff.rfl

/-- Every classical tautology evaluates to `⊤` in every algebraic model. -/
theorem eval_eq_top_of_isClassicalTautology (M : Model.{u}) (γ : ℕ → M.Carrier)
    {φ : Formula} (h : φ.IsClassicalTautology) : M.eval γ φ = ⊤ := by
  classical
  rw [eq_top_iff_forall_ultrafilter]
  intro U
  let a : Formula → Bool := fun ψ => decide (M.eval γ ψ ∈ U)
  have heval : ∀ ψ : Formula, ψ.evalBool a = true ↔ M.eval γ ψ ∈ U := by
    intro ψ
    induction ψ with
    | var n => exact decide_eq_true_iff
    | neg ψ ih =>
      simp only [Formula.evalBool_neg, Bool.not_eq_true', eval_neg, U.compl_mem_iff]
      rw [← ih]
      cases ψ.evalBool a <;> simp
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [Formula.evalBool_imp, Bool.or_eq_true, Bool.not_eq_true', eval_imp,
        U.himp_mem_iff]
      rw [← ih₁, ← ih₂]
      cases ψ₁.evalBool a <;> cases ψ₂.evalBool a <;> simp
    | box ψ => exact decide_eq_true_iff
    | know ψ => exact decide_eq_true_iff
    | bel ψ => exact decide_eq_true_iff
  exact (heval φ).mp (h.evalBool_eq_true a)

/-- Every axiom of `S5BKE` evaluates to `⊤` in every algebraic model under every assignment. -/
theorem eval_eq_top_of_isAxiom (M : Model.{u}) (γ : ℕ → M.Carrier)
    {φ : Formula} (h : IsAxiom φ) : M.eval γ φ = ⊤ := by
  cases h with
  | taut ht => exact M.eval_eq_top_of_isClassicalTautology γ ht
  | factivity ψ =>
    rw [eval_imp, himp_eq_top_iff, le_iff_forall_ultrafilter]
    intro U hKU
    exact M.knowSet_subset_self U hKU
  | knowImpBel ψ =>
    rw [eval_imp, himp_eq_top_iff, le_iff_forall_ultrafilter]
    intro U hKU
    exact M.knowSet_subset_belSet U hKU
  | boxFour ψ =>
    simp only [eval_imp, eval_box, himp_eq_top_iff]
    by_cases htop : M.eval γ ψ = ⊤
    · rw [htop, M.boxOp_top, M.boxOp_top]
    · rw [M.boxOp_eq_bot_of_ne_top htop]
      exact bot_le
  | boxFive ψ =>
    simp only [eval_imp, eval_neg, eval_box, himp_eq_top_iff]
    by_cases htop : M.eval γ ψ = ⊤
    · rw [htop, M.boxOp_top, compl_top]
      exact bot_le
    · rw [M.boxOp_eq_bot_of_ne_top htop, compl_bot, M.boxOp_top]
  | boxImpKnow ψ =>
    rw [eval_imp, eval_box, eval_know, himp_eq_top_iff]
    by_cases htop : M.eval γ ψ = ⊤
    · rw [htop, M.boxOp_top, top_le_iff, eq_top_iff_forall_ultrafilter]
      intro U
      exact (M.knowFilter U).top_mem
    · rw [M.boxOp_eq_bot_of_ne_top htop]
      exact bot_le
  | knowDist ψ χ =>
    simp only [eval_imp, eval_know, himp_eq_top_iff]
    rw [le_iff_forall_ultrafilter]
    intro U hKimp
    rw [U.himp_mem_iff]
    intro hKψ
    have hinf : (M.eval γ ψ ⇨ M.eval γ χ) ⊓ M.eval γ ψ ∈ M.knowFilter U :=
      Order.PFilter.inf_mem hKimp hKψ
    exact (M.knowFilter U).mem_of_le (himp_inf_le (a := M.eval γ ψ) (b := M.eval γ χ)) hinf
  | belDist ψ χ =>
    simp only [eval_imp, eval_bel, himp_eq_top_iff]
    rw [le_iff_forall_ultrafilter]
    intro U hBimp
    rw [U.himp_mem_iff]
    intro hBψ
    have hinf : (M.eval γ ψ ⇨ M.eval γ χ) ⊓ M.eval γ ψ ∈ M.belFilter U :=
      Order.PFilter.inf_mem hBimp hBψ
    exact (M.belFilter U).mem_of_le (himp_inf_le (a := M.eval γ ψ) (b := M.eval γ χ)) hinf
  | boxDist ψ χ =>
    simp only [eval_imp, eval_box, himp_eq_top_iff]
    by_cases hle : M.eval γ ψ ⇨ M.eval γ χ = ⊤
    · rw [hle, M.boxOp_top, top_le_iff, himp_eq_top_iff]
      by_cases hψ : M.eval γ ψ = ⊤
      · have hχ : M.eval γ χ = ⊤ := by
          rw [himp_eq_top_iff, hψ, top_le_iff] at hle
          exact hle
        rw [hψ, hχ, M.boxOp_top]
      · rw [M.boxOp_eq_bot_of_ne_top hψ]
        exact bot_le
    · rw [M.boxOp_eq_bot_of_ne_top hle]
      exact bot_le
  | belCons =>
    rw [eval_neg, eval_bel, eval_bot, eq_top_iff_forall_ultrafilter]
    intro U
    rw [U.compl_mem_iff]
    exact M.belSet_proper U

end Model

/-- **Definition 3.2**: Algebraic logical consequence `Φ ⊩ φ` across models in
universe `u`. -/
def SemConseq (Φ : Set Formula) (φ : Formula) : Prop :=
  ∀ (M : Model.{u}) (γ : ℕ → M.Carrier), M.SatisfiesSet γ Φ → M.Satisfies γ φ

/-- Characterization of algebraic logical consequence. -/
theorem semConseq_iff {Φ : Set Formula} {φ : Formula} :
    SemConseq.{u} Φ φ ↔
      ∀ (M : Model.{u}) (γ : ℕ → M.Carrier), M.SatisfiesSet γ Φ → M.Satisfies γ φ :=
  Iff.rfl

/-- **Theorem 3.4 (`\label{600}`, Soundness)**: `Φ ⊢ φ` implies `Φ ⊩ φ`. -/
theorem soundness {Φ : Set Formula} {φ : Formula} (h : Derivable Φ φ) :
    SemConseq.{u} Φ φ := by
  intro M γ hΦ
  rw [derivable_iff_indDerivable] at h
  induction h with
  | hyp hmem => exact hΦ _ hmem
  | ax hax =>
    change M.eval γ _ ∈ M.trueFilter
    rw [M.eval_eq_top_of_isAxiom γ hax]
    exact M.trueFilter.top_mem
  | an hax =>
    change M.eval γ (.box _) ∈ M.trueFilter
    rw [M.eval_box, M.eval_eq_top_of_isAxiom γ hax, M.boxOp_top]
    exact M.trueFilter.top_mem
  | mp _ _ ih₁ ih₂ =>
    exact M.trueFilter.himp_mem_iff.mp ih₁ ih₂

/-- **Lemma 3.5**: `(M, γ) ⊨ φ ≡ ψ` iff `γ(φ) = γ(ψ)`. -/
theorem satisfies_equiv_iff (M : Model.{u}) (γ : ℕ → M.Carrier) (φ ψ : Formula) :
    M.Satisfies γ (φ.equiv ψ) ↔ M.eval γ φ = M.eval γ ψ := by
  rw [Model.Satisfies, Formula.equiv_eq_box, Model.eval_box, Model.eval_iff]
  have hiff_top :
      ((M.eval γ φ ⇨ M.eval γ ψ) ⊓ (M.eval γ ψ ⇨ M.eval γ φ) = ⊤) ↔
        M.eval γ φ = M.eval γ ψ := by
    rw [inf_eq_top_iff, himp_eq_top_iff, himp_eq_top_iff]
    exact le_antisymm_iff.symm
  by_cases heq : M.eval γ φ = M.eval γ ψ
  · have htop : (M.eval γ φ ⇨ M.eval γ ψ) ⊓ (M.eval γ ψ ⇨ M.eval γ φ) = ⊤ :=
      hiff_top.mpr heq
    rw [htop, M.boxOp_top]
    exact iff_of_true M.trueFilter.top_mem heq
  · have hne : (M.eval γ φ ⇨ M.eval γ ψ) ⊓ (M.eval γ ψ ⇨ M.eval γ φ) ≠ ⊤ :=
      fun h => heq (hiff_top.mp h)
    rw [M.boxOp_eq_bot_of_ne_top hne]
    exact iff_of_false M.trueFilter.bot_notMem heq

/-- Every algebraic interpretation `(M, γ)` in universe `v` lifts to an equivalent algebraic
interpretation in universe `max v u`. -/
theorem Model.exists_ulift (M : Model.{v}) (γ : ℕ → M.Carrier) :
    ∃ (M' : Model.{max v u}) (γ' : ℕ → M'.Carrier),
      ∀ φ : Formula, M'.Satisfies γ' φ ↔ M.Satisfies γ φ := by
  let _ : BooleanAlgebra (ULift.{u} M.Carrier) := Equiv.booleanAlgebra Equiv.ulift
  let liftFilter (F : Order.PFilter M.Carrier) : Order.PFilter (ULift.{u} M.Carrier) :=
    (Order.IsPFilter.of_def
      (F := {x : ULift.{u} M.Carrier | x.down ∈ F})
      (let ⟨a, ha⟩ := F.nonempty; ⟨ULift.up a, ha⟩)
      (fun x hx y hy =>
        let ⟨z, hz, hzx, hzy⟩ := F.directed x.down hx y.down hy
        ⟨ULift.up z, hz, hzx, hzy⟩)
      (fun hxy hx => F.mem_of_le hxy hx)).toPFilter
  let downFilter (U : BoolUltrafilter (ULift.{u} M.Carrier)) : BoolUltrafilter M.Carrier :=
    BoolUltrafilter.ofMemOrComplMem
      (Order.IsPFilter.of_def
        (F := {a : M.Carrier | ULift.up a ∈ U})
        ⟨⊤, U.top_mem⟩
        (fun a ha b hb =>
          let ⟨z, hz, hza, hzb⟩ := U.toPFilter.directed (ULift.up a) ha (ULift.up b) hb
          ⟨z.down, hz, hza, hzb⟩)
        (fun hab ha => U.mem_of_le hab ha)).toPFilter
      (fun h => U.bot_notMem h)
      (fun a => U.mem_or_compl_mem (ULift.up a))
  let M' : Model.{max v u} :=
    { Carrier := ULift.{u} M.Carrier
      boolAlg := Equiv.booleanAlgebra Equiv.ulift
      trueFilter := BoolUltrafilter.ofMemOrComplMem (liftFilter M.trueFilter.toPFilter)
        M.trueFilter.bot_notMem (fun x => M.trueFilter.mem_or_compl_mem x.down)
      boxOp := fun x => ULift.up (M.boxOp x.down)
      belOp := fun x => ULift.up (M.belOp x.down)
      knowOp := fun x => ULift.up (M.knowOp x.down)
      boxOp_top := congrArg ULift.up M.boxOp_top
      boxOp_eq_bot_of_ne_top := fun {a} h =>
        congrArg ULift.up (M.boxOp_eq_bot_of_ne_top fun hd => h (by cases a; congr))
      knowSet_isPFilter := fun U =>
        let hF := M.knowSet_isPFilter (downFilter U)
        Order.IsPFilter.of_def
          (let ⟨a, ha⟩ := hF.toPFilter.nonempty; ⟨ULift.up a, ha⟩)
          (fun x hx y hy =>
            let ⟨z, hz, hzx, hzy⟩ := hF.toPFilter.directed x.down hx y.down hy
            ⟨ULift.up z, hz, hzx, hzy⟩)
          (fun hxy hx => hF.toPFilter.mem_of_le hxy hx)
      belSet_isPFilter := fun U =>
        let hF := M.belSet_isPFilter (downFilter U)
        Order.IsPFilter.of_def
          (let ⟨a, ha⟩ := hF.toPFilter.nonempty; ⟨ULift.up a, ha⟩)
          (fun x hx y hy =>
            let ⟨z, hz, hzx, hzy⟩ := hF.toPFilter.directed x.down hx y.down hy
            ⟨ULift.up z, hz, hzx, hzy⟩)
          (fun hxy hx => hF.toPFilter.mem_of_le hxy hx)
      belSet_proper := fun U => M.belSet_proper (downFilter U)
      knowSet_subset_self := fun U x hx => M.knowSet_subset_self (downFilter U) hx
      knowSet_subset_belSet := fun U x hx => M.knowSet_subset_belSet (downFilter U) hx }
  refine ⟨M', fun n => ULift.up (γ n), fun φ => ?_⟩
  have heval : M'.eval (fun n => ULift.up (γ n)) φ = ULift.up (M.eval γ φ) := by
    induction φ with
    | var n => rfl
    | neg ψ ih =>
      change (M'.eval (fun n => ULift.up (γ n)) ψ)ᶜ = ULift.up (M.eval γ ψ)ᶜ
      rw [ih]
      rfl
    | imp ψ χ ih₁ ih₂ =>
      change (M'.eval (fun n => ULift.up (γ n)) ψ ⇨ M'.eval (fun n => ULift.up (γ n)) χ) =
        ULift.up (M.eval γ ψ ⇨ M.eval γ χ)
      rw [ih₁, ih₂]
      rfl
    | box ψ ih =>
      change ULift.up (M.boxOp (M'.eval (fun n => ULift.up (γ n)) ψ).down) =
        ULift.up (M.boxOp (M.eval γ ψ))
      rw [ih]
    | know ψ ih =>
      change ULift.up (M.knowOp (M'.eval (fun n => ULift.up (γ n)) ψ).down) =
        ULift.up (M.knowOp (M.eval γ ψ))
      rw [ih]
    | bel ψ ih =>
      change ULift.up (M.belOp (M'.eval (fun n => ULift.up (γ n)) ψ).down) =
        ULift.up (M.belOp (M.eval γ ψ))
      rw [ih]
  change (M'.eval (fun n => ULift.up (γ n)) φ).down ∈ M.trueFilter ↔ M.eval γ φ ∈ M.trueFilter
  rw [heval]

end Papers.arxiv_2304_01283
