module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Agata Ciabattoni, Didier
   Galmiche, Marianna Girlando, Dominique Larchey-Wendling, Daniel Méry, Nicola Olivetti,
   Revantha Ramanayake, "Internal and External Calculi: Ordering the Jungle without Being Lost
   in Translations", arXiv:2312.03426, https://arxiv.org/abs/2312.03426, DOI:
   https://doi.org/10.18778/0138-0680.2025.02. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.Data.Multiset.AddSub

/-!
# Tense Logic Kt: Semantics, Nested Sequents, and Calculus N(Kt)

This module formalizes the minimal tense logic $\mathsf{Kt}$, its unordered nested sequent
representation, and Kashima's deep-inference nested sequent calculus $\mathsf{N(Kt)}$ from
Lyon et al. (`arXiv:2312.03426`, published DOI `10.18778/0138-0680.2025.02`):

- Section 1.2: the negation-normal-form tense language $\mathcal{L}_T$ (`KtFormula`), De Morgan
  negation duality (`KtFormula.neg`, `KtFormula.neg_neg`, `KtFormula.satisfies_neg`), material
  implication (`KtFormula.imp`), and Kripke semantics on canonical `SetRel W W` frames
  (`KtFormula.Satisfies`, `KtFormula.ValidInModel`, `KtFormula.IsKtValid`).
- Section 2.5: finite unordered nested sequents (`KtNestedSeq`, constructed as a quotient of raw
  trees `KtRawSeq` modulo recursive child permutation), deep-inference contexts (`KtContext`),
  Kashima's nested sequent calculus $\mathsf{N(Kt)}$ (`NKtDeriv`), soundness (`NKtDeriv.sound`,
  `NKtDeriv.sound_formula`), and the worked derivation of modal axiom $\mathsf{K}$ in negation
  normal form (`NKtDeriv.modalAxiomK`).

## Main declarations

- `Papers.arxiv_2312_03426.KtFormula`, `Papers.arxiv_2312_03426.KtFormula.neg`,
  `Papers.arxiv_2312_03426.KtFormula.imp`, `Papers.arxiv_2312_03426.KtFormula.Satisfies`,
  `Papers.arxiv_2312_03426.KtFormula.ValidInModel`,
  `Papers.arxiv_2312_03426.KtFormula.IsKtValid`.
- `Papers.arxiv_2312_03426.KtRawSeq`, `Papers.arxiv_2312_03426.KtNestedSeq`,
  `Papers.arxiv_2312_03426.KtNestedSeq.node`, `Papers.arxiv_2312_03426.KtNestedSeq.Satisfies`,
  `Papers.arxiv_2312_03426.KtNestedSeq.ValidInModel`.
- `Papers.arxiv_2312_03426.KtContext`, `Papers.arxiv_2312_03426.NKtDeriv`,
  `Papers.arxiv_2312_03426.NKtDeriv.sound`, `Papers.arxiv_2312_03426.NKtDeriv.sound_formula`,
  `Papers.arxiv_2312_03426.NKtDeriv.modalAxiomK`.

## Source correspondence

- `main_BSL.tex` (§1.2, lines 315–348):
  `KtFormula`, `KtFormula.Satisfies`, `KtFormula.ValidInModel`, `KtFormula.IsKtValid`.
- `main_BSL.tex` (§2.5, Fig. `N(Kt)`, lines 1496–1568, example derivation of axiom `K`):
  `KtNestedSeq`, `KtContext`, `NKtDeriv`, `NKtDeriv.modalAxiomK`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_03426

universe u v w

/-! ### Section 1.2: Tense Logic Language $\mathcal{L}_T$ and Kripke Semantics -/

section TenseFormula

/-- Formulas of the tense language $\mathcal{L}_T$ in negation normal form over propositional
atoms `P`: positive/negated atoms, disjunction, conjunction, future/past diamond, and
future/past box. -/
inductive KtFormula (P : Type u) : Type u where
  /-- Positive propositional atom $p$. -/
  | posAtom (p : P)
  /-- Negated propositional atom $\neg p$. -/
  | negAtom (p : P)
  /-- Disjunction $A \lor B$. -/
  | or (A B : KtFormula P)
  /-- Conjunction $A \land B$. -/
  | and (A B : KtFormula P)
  /-- Future possibility $\Diamond A$. -/
  | dia (A : KtFormula P)
  /-- Past possibility $\blacklozenge A$. -/
  | pastDia (A : KtFormula P)
  /-- Future necessity $\Box A$. -/
  | box (A : KtFormula P)
  /-- Past necessity $\blacksquare A$. -/
  | pastBox (A : KtFormula P)
  deriving DecidableEq

namespace KtFormula

/-- Defined negation on negation-normal-form $\mathcal{L}_T$ formulas via De Morgan and modal
duality. -/
def neg {P : Type u} : KtFormula P → KtFormula P
  | posAtom p => negAtom p
  | negAtom p => posAtom p
  | or A B => and A.neg B.neg
  | and A B => or A.neg B.neg
  | dia A => box A.neg
  | pastDia A => pastBox A.neg
  | box A => dia A.neg
  | pastBox A => pastDia A.neg

@[simp] lemma neg_posAtom {P : Type u} (p : P) : (posAtom p).neg = negAtom p := by rfl
@[simp] lemma neg_negAtom {P : Type u} (p : P) : (negAtom p).neg = posAtom p := by rfl
@[simp] lemma neg_or {P : Type u} (A B : KtFormula P) : (or A B).neg = and A.neg B.neg := by rfl
@[simp] lemma neg_and {P : Type u} (A B : KtFormula P) : (and A B).neg = or A.neg B.neg := by rfl
@[simp] lemma neg_dia {P : Type u} (A : KtFormula P) : (dia A).neg = box A.neg := by rfl
@[simp] lemma neg_pastDia {P : Type u} (A : KtFormula P) :
    (pastDia A).neg = pastBox A.neg := by rfl
@[simp] lemma neg_box {P : Type u} (A : KtFormula P) : (box A).neg = dia A.neg := by rfl
@[simp] lemma neg_pastBox {P : Type u} (A : KtFormula P) :
    (pastBox A).neg = pastDia A.neg := by rfl

/-- Negation on $\mathcal{L}_T$ is an involution. -/
@[simp]
theorem neg_neg {P : Type u} (A : KtFormula P) : A.neg.neg = A := by
  induction A with
  | posAtom _ | negAtom _ => rfl
  | or _ _ ihA ihB | and _ _ ihA ihB => simp [ihA, ihB]
  | dia _ ih | pastDia _ ih | box _ ih | pastBox _ ih => simp [ih]

/-- Defined material implication $A \to B := \neg A \lor B$ in $\mathcal{L}_T$. -/
def imp {P : Type u} (A B : KtFormula P) : KtFormula P := or A.neg B

/-- Definitional expansion of `KtFormula.imp`. -/
lemma imp_def {P : Type u} (A B : KtFormula P) : imp A B = or A.neg B := by rfl

/-- Modal axiom $\mathsf{K}$ in negation normal form:
$\Diamond (p \land \neg q) \lor (\Diamond \neg p \lor \Box q)$. -/
def modalAxiomK {P : Type u} (p q : P) : KtFormula P :=
  or (dia (and (posAtom p) (negAtom q))) (or (dia (negAtom p)) (box (posAtom q)))

/-- Definitional expansion of `KtFormula.modalAxiomK`. -/
lemma modalAxiomK_def {P : Type u} (p q : P) :
    modalAxiomK p q =
      or (dia (and (posAtom p) (negAtom q))) (or (dia (negAtom p)) (box (posAtom q))) := by rfl

/-- Kripke forcing relation $M, w \models A$ for a modal Kripke model $(W, R, V)$ with
accessibility relation `R : SetRel W W` and valuation `V : P → Set W`. -/
@[expose] def Satisfies {P : Type u} {W : Type w} (R : SetRel W W) (V : P → Set W) (w : W) :
    KtFormula P → Prop
  | posAtom p => w ∈ V p
  | negAtom p => w ∉ V p
  | or A B => Satisfies R V w A ∨ Satisfies R V w B
  | and A B => Satisfies R V w A ∧ Satisfies R V w B
  | dia A => ∃ u : W, (w, u) ∈ R ∧ Satisfies R V u A
  | pastDia A => ∃ u : W, (u, w) ∈ R ∧ Satisfies R V u A
  | box A => ∀ u : W, (w, u) ∈ R → Satisfies R V u A
  | pastBox A => ∀ u : W, (u, w) ∈ R → Satisfies R V u A

@[simp] lemma satisfies_posAtom {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {w : W} {p : P} : Satisfies R V w (posAtom p) ↔ w ∈ V p := Iff.rfl

@[simp] lemma satisfies_negAtom {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {w : W} {p : P} : Satisfies R V w (negAtom p) ↔ w ∉ V p := Iff.rfl

@[simp] lemma satisfies_or {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {w : W} {A B : KtFormula P} :
    Satisfies R V w (or A B) ↔ Satisfies R V w A ∨ Satisfies R V w B := Iff.rfl

@[simp] lemma satisfies_and {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {w : W} {A B : KtFormula P} :
    Satisfies R V w (and A B) ↔ Satisfies R V w A ∧ Satisfies R V w B := Iff.rfl

@[simp] lemma satisfies_dia {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {w : W} {A : KtFormula P} :
    Satisfies R V w (dia A) ↔ ∃ u : W, (w, u) ∈ R ∧ Satisfies R V u A := Iff.rfl

@[simp] lemma satisfies_pastDia {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {w : W} {A : KtFormula P} :
    Satisfies R V w (pastDia A) ↔ ∃ u : W, (u, w) ∈ R ∧ Satisfies R V u A := Iff.rfl

@[simp] lemma satisfies_box {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {w : W} {A : KtFormula P} :
    Satisfies R V w (box A) ↔ ∀ u : W, (w, u) ∈ R → Satisfies R V u A := Iff.rfl

@[simp] lemma satisfies_pastBox {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {w : W} {A : KtFormula P} :
    Satisfies R V w (pastBox A) ↔ ∀ u : W, (u, w) ∈ R → Satisfies R V u A := Iff.rfl

/-- Semantic soundness of defined negation on $\mathcal{L}_T$. -/
@[simp]
theorem satisfies_neg {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {w : W} (A : KtFormula P) :
    Satisfies R V w A.neg ↔ ¬ Satisfies R V w A := by
  induction A generalizing w with
  | posAtom p => simp
  | negAtom p => simp
  | or A B ihA ihB => simp [ihA, ihB, not_or]
  | and A B ihA ihB =>
    simp only [neg_and, satisfies_or, ihA, ihB, satisfies_and, not_and_or]
  | dia A ih =>
    simp only [neg_dia, satisfies_box, satisfies_dia, ih, not_exists, not_and]
  | pastDia A ih =>
    simp only [neg_pastDia, satisfies_pastBox, satisfies_pastDia, ih, not_exists, not_and]
  | box A ih =>
    simp only [neg_box, satisfies_dia, satisfies_box, ih]
    push Not
    rfl
  | pastBox A ih =>
    simp only [neg_pastBox, satisfies_pastDia, satisfies_pastBox, ih]
    push Not
    rfl

/-- Semantic clause for defined implication $A \to B$. -/
@[simp]
theorem satisfies_imp {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {w : W} (A B : KtFormula P) :
    Satisfies R V w (imp A B) ↔ (Satisfies R V w A → Satisfies R V w B) := by
  simp [imp, or_iff_not_imp_left]

/-- A formula $A$ is valid in a Kripke model $(W, R, V)$ iff $M, w \models A$ for every world
$w \in W$. -/
@[expose] def ValidInModel {P : Type u} {W : Type w} (R : SetRel W W) (V : P → Set W)
    (A : KtFormula P) : Prop :=
  ∀ w : W, Satisfies R V w A

/-- Characterization of model validity. -/
lemma validInModel_iff {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {A : KtFormula P} :
    ValidInModel R V A ↔ ∀ w : W, Satisfies R V w A := Iff.rfl

/-- An $\mathcal{L}_T$ formula is $\mathsf{Kt}$-valid (in universe `w`) iff it holds in every
nonempty modal Kripke model $(W, R, V)$ with `W : Type w`. -/
@[expose] def IsKtValid {P : Type u} (A : KtFormula P) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R : SetRel W W) (V : P → Set W), ValidInModel R V A

/-- Characterization of $\mathsf{Kt}$-validity. -/
lemma isKtValid_iff {P : Type u} {A : KtFormula P} :
    IsKtValid.{u, w} A ↔
      ∀ (W : Type w) [Nonempty W] (R : SetRel W W) (V : P → Set W), ValidInModel R V A := Iff.rfl

end KtFormula

end TenseFormula

/-! ### Sections 2.5 & 2.6: Unordered Nested / Display Sequents -/

section NestedSeq

/-- Ordered raw nested-sequent trees prior to quotienting by recursive child permutation. -/
inductive KtRawSeq (P : Type u) : Type u where
  /-- A node with local formula multiset `forms`, forward `○`-children `fwd`, and backward
  `●`-children `bwd`. -/
  | mk (forms : Multiset (KtFormula P)) (fwd : List (KtRawSeq P)) (bwd : List (KtRawSeq P))

mutual
  /-- Recursive structural equivalence of raw nested-sequent trees modulo permuting forward
  and backward child lists at every node. -/
  inductive KtRawSeq.Equiv {P : Type u} : KtRawSeq P → KtRawSeq P → Prop where
    /-- Two nodes are equivalent when they have equal local formulas and equivalent child lists. -/
    | mk {Γ : Multiset (KtFormula P)} {f₁ f₂ b₁ b₂ : List (KtRawSeq P)} :
        KtRawSeq.ListPermEquiv f₁ f₂ → KtRawSeq.ListPermEquiv b₁ b₂ →
        KtRawSeq.Equiv (.mk Γ f₁ b₁) (.mk Γ f₂ b₂)

  /-- Permutation equivalence on lists of raw nested-sequent trees lifted from `KtRawSeq.Equiv`. -/
  inductive KtRawSeq.ListPermEquiv {P : Type u} :
      List (KtRawSeq P) → List (KtRawSeq P) → Prop where
    /-- Empty lists are equivalent. -/
    | nil : KtRawSeq.ListPermEquiv [] []
    /-- Equivalent heads and equivalent tails yield equivalent cons-lists. -/
    | cons {x y : KtRawSeq P} {xs ys : List (KtRawSeq P)} :
        KtRawSeq.Equiv x y → KtRawSeq.ListPermEquiv xs ys →
        KtRawSeq.ListPermEquiv (x :: xs) (y :: ys)
    /-- Swapping two adjacent elements preserves equivalence. -/
    | swap (x y : KtRawSeq P) (xs : List (KtRawSeq P)) :
        KtRawSeq.ListPermEquiv (x :: y :: xs) (y :: x :: xs)
    /-- Transitivity of list permutation equivalence. -/
    | trans {xs ys zs : List (KtRawSeq P)} :
        KtRawSeq.ListPermEquiv xs ys → KtRawSeq.ListPermEquiv ys zs →
        KtRawSeq.ListPermEquiv xs zs
end

namespace KtRawSeq

private lemma listPermEquiv_refl_of_forall {P : Type u} {l : List (KtRawSeq P)}
    (h : ∀ x ∈ l, Equiv x x) : ListPermEquiv l l := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (h x List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

/-- Reflexivity of `KtRawSeq.Equiv`. -/
lemma Equiv.refl {P : Type u} (t : KtRawSeq P) : Equiv t t := by
  suffices ∀ n (t : KtRawSeq P), sizeOf t ≤ n → Equiv t t from this (sizeOf t) t le_rfl
  intro n
  induction n with
  | zero =>
    intro t ht
    cases t
    simp at ht
  | succ n ih =>
    intro t ht
    cases t with
    | mk Γ f b =>
      refine .mk (listPermEquiv_refl_of_forall fun x hx ↦ ih x ?_)
        (listPermEquiv_refl_of_forall fun x hx ↦ ih x ?_)
      · have := List.sizeOf_lt_of_mem hx
        simp only [KtRawSeq.mk.sizeOf_spec] at ht
        omega
      · have := List.sizeOf_lt_of_mem hx
        simp only [KtRawSeq.mk.sizeOf_spec] at ht
        omega

/-- Reflexivity of `KtRawSeq.ListPermEquiv`. -/
lemma ListPermEquiv.refl {P : Type u} (l : List (KtRawSeq P)) : ListPermEquiv l l :=
  listPermEquiv_refl_of_forall fun x _ ↦ Equiv.refl x

/-- Symmetry of `KtRawSeq.Equiv`. -/
lemma Equiv.symm {P : Type u} {t₁ t₂ : KtRawSeq P} (h : Equiv t₁ t₂) : Equiv t₂ t₁ :=
  @Equiv.rec P (fun a b _ ↦ Equiv b a) (fun a b _ ↦ ListPermEquiv b a)
    (fun _ _ ihf ihb ↦ .mk ihf ihb) .nil (fun _ _ ihx ihxs ↦ .cons ihx ihxs)
    (fun x y xs ↦ .swap y x xs) (fun _ _ ih₁ ih₂ ↦ .trans ih₂ ih₁) t₁ t₂ h

/-- Symmetry of `KtRawSeq.ListPermEquiv`. -/
lemma ListPermEquiv.symm {P : Type u} {l₁ l₂ : List (KtRawSeq P)} (h : ListPermEquiv l₁ l₂) :
    ListPermEquiv l₂ l₁ :=
  @ListPermEquiv.rec P (fun a b _ ↦ Equiv b a) (fun a b _ ↦ ListPermEquiv b a)
    (fun _ _ ihf ihb ↦ .mk ihf ihb) .nil (fun _ _ ihx ihxs ↦ .cons ihx ihxs)
    (fun x y xs ↦ .swap y x xs) (fun _ _ ih₁ ih₂ ↦ .trans ih₂ ih₁) l₁ l₂ h

/-- Transitivity of `KtRawSeq.Equiv`. -/
lemma Equiv.trans {P : Type u} {t₁ t₂ t₃ : KtRawSeq P} (h₁ : Equiv t₁ t₂) (h₂ : Equiv t₂ t₃) :
    Equiv t₁ t₃ := by
  cases h₁ with
  | mk hf₁ hb₁ =>
    cases h₂ with
    | mk hf₂ hb₂ => exact .mk (.trans hf₁ hf₂) (.trans hb₁ hb₂)

/-- Every `List.Perm` induces `KtRawSeq.ListPermEquiv`. -/
lemma ListPermEquiv.of_perm {P : Type u} {l₁ l₂ : List (KtRawSeq P)} (h : l₁.Perm l₂) :
    ListPermEquiv l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons (Equiv.refl x) ih
  | swap x y xs => exact .swap y x xs
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Canonical setoid on `KtRawSeq P` given by recursive child permutation equivalence. -/
def setoid (P : Type u) : Setoid (KtRawSeq P) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- Kripke forcing relation for raw nested-sequent trees at world `w`. -/
def Satisfies {P : Type u} {W : Type w} (R : SetRel W W) (V : P → Set W) (w : W) :
    KtRawSeq P → Prop
  | .mk Γ f b =>
    (∃ A ∈ Γ, KtFormula.Satisfies R V w A) ∨
    (∃ Δ : {x // x ∈ f}, ∀ u : W, (w, u) ∈ R → Satisfies R V u Δ.1) ∨
    (∃ Δ : {x // x ∈ b}, ∀ u : W, (u, w) ∈ R → Satisfies R V u Δ.1)
termination_by t => sizeOf t
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem Δ.2
    simp_wf
    omega

@[simp]
lemma satisfies_mk {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W} {w : W}
    (Γ : Multiset (KtFormula P)) (f b : List (KtRawSeq P)) :
    Satisfies R V w (.mk Γ f b) ↔
      (∃ A ∈ Γ, KtFormula.Satisfies R V w A) ∨
      (∃ Δ ∈ f, ∀ u : W, (w, u) ∈ R → Satisfies R V u Δ) ∨
      (∃ Δ ∈ b, ∀ u : W, (u, w) ∈ R → Satisfies R V u Δ) := by
  rw [Satisfies]
  simp only [Subtype.exists, exists_prop]

/-- Equivalent raw nested-sequent trees satisfy the same Kripke forcing relation at every world. -/
lemma Equiv.satisfies_iff {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {t₁ t₂ : KtRawSeq P} (h : Equiv t₁ t₂) (w : W) :
    Satisfies R V w t₁ ↔ Satisfies R V w t₂ := by
  revert w
  exact @Equiv.rec P
    (fun a b _ ↦ ∀ w : W, Satisfies R V w a ↔ Satisfies R V w b)
    (fun l₁ l₂ _ ↦
      (∀ w : W, (∃ Δ ∈ l₁, ∀ u : W, (w, u) ∈ R → Satisfies R V u Δ) ↔
        (∃ Δ ∈ l₂, ∀ u : W, (w, u) ∈ R → Satisfies R V u Δ)) ∧
      (∀ w : W, (∃ Δ ∈ l₁, ∀ u : W, (u, w) ∈ R → Satisfies R V u Δ) ↔
        (∃ Δ ∈ l₂, ∀ u : W, (u, w) ∈ R → Satisfies R V u Δ)))
    (fun _ _ ihf ihb w ↦ by simp only [satisfies_mk, ihf.1 w, ihb.2 w])
    ⟨fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
    (fun _ _ ihx ihxs ↦ ⟨fun w ↦ by
      simp only [List.mem_cons, exists_eq_or_imp, ihxs.1 w]
      exact or_congr_left (forall₂_congr fun u _ ↦ ihx u),
    fun w ↦ by
      simp only [List.mem_cons, exists_eq_or_imp, ihxs.2 w]
      exact or_congr_left (forall₂_congr fun u _ ↦ ihx u)⟩)
    (fun x y xs ↦ ⟨fun w ↦ by simp only [List.mem_cons, exists_eq_or_imp]; tauto,
      fun w ↦ by simp only [List.mem_cons, exists_eq_or_imp]; tauto⟩)
    (fun _ _ ih₁ ih₂ ↦
      ⟨fun w ↦ (ih₁.1 w).trans (ih₂.1 w), fun w ↦ (ih₁.2 w).trans (ih₂.2 w)⟩)
    t₁ t₂ h

end KtRawSeq

/-- Unordered one-sided nested / display sequents for $\mathsf{Kt}$, defined as finite trees
labeled by multisets of $\mathcal{L}_T$ formulas with multisets of forward (`○`) and backward
(`●`) children (quotient of `KtRawSeq` by recursive child permutation). -/
def KtNestedSeq (P : Type u) : Type u := Quotient (KtRawSeq.setoid P)

namespace KtNestedSeq

/-- Quotient projection from a raw tree to a `KtNestedSeq`. -/
def ofRaw {P : Type u} (t : KtRawSeq P) : KtNestedSeq P :=
  Quotient.mk (KtRawSeq.setoid P) t

/-- Chosen raw tree representative of a `KtNestedSeq`. -/
noncomputable def rep {P : Type u} : KtNestedSeq P → KtRawSeq P :=
  Quotient.out

@[simp]
lemma ofRaw_rep {P : Type u} (S : KtNestedSeq P) : ofRaw (rep S) = S :=
  Quotient.out_eq S

private lemma listPermEquiv_map_ofRaw {P : Type u} {l₁ l₂ : List (KtRawSeq P)}
    (h : KtRawSeq.ListPermEquiv l₁ l₂) :
    (l₁.map ofRaw : Multiset (KtNestedSeq P)) = (l₂.map ofRaw : Multiset (KtNestedSeq P)) :=
  @KtRawSeq.ListPermEquiv.rec P
    (fun a b _ ↦ ofRaw a = ofRaw b)
    (fun a b _ ↦
      (a.map ofRaw : Multiset (KtNestedSeq P)) = (b.map ofRaw : Multiset (KtNestedSeq P)))
    (fun hf hb _ _ ↦ Quotient.sound (.mk hf hb))
    rfl
    (fun _ _ ihx ihxs ↦ by
      simp only [List.map_cons, Multiset.coe_eq_coe] at ihxs ⊢
      rw [ihx]
      exact List.Perm.cons _ ihxs)
    (fun x y xs ↦ by
      simp only [List.map_cons, Multiset.coe_eq_coe]
      exact List.Perm.swap _ _ _)
    (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
    l₁ l₂ h

private lemma listPermEquiv_of_map_ofRaw_eq {P : Type u} :
    ∀ {l₁ l₂ : List (KtRawSeq P)},
      (l₁.map ofRaw : Multiset (KtNestedSeq P)) = (l₂.map ofRaw : Multiset (KtNestedSeq P)) →
      KtRawSeq.ListPermEquiv l₁ l₂
  | [], l₂, h => by
    cases l₂ with
    | nil => exact .nil
    | cons y ys =>
      have hc := congrArg Multiset.card h
      simp at hc
  | x :: xs, l₂, h => by
    have hmem : ofRaw x ∈ (l₂.map ofRaw : Multiset (KtNestedSeq P)) := by
      rw [← h]; simp
    rw [Multiset.mem_coe, List.mem_map] at hmem
    obtain ⟨y, hy, hxy⟩ := hmem
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hy
    have hperm : (a ++ y :: b).Perm (y :: (a ++ b)) := List.perm_middle
    have heq : KtRawSeq.Equiv x y := Quotient.exact (s := KtRawSeq.setoid P) hxy.symm
    have htail :
        (xs.map ofRaw : Multiset (KtNestedSeq P)) =
          ((a ++ b).map ofRaw : Multiset (KtNestedSeq P)) := by
      have h' : ((x :: xs).map ofRaw : Multiset (KtNestedSeq P)) =
          ((y :: (a ++ b)).map ofRaw : Multiset (KtNestedSeq P)) := by
        rw [h]
        exact Multiset.coe_eq_coe.mpr (hperm.map ofRaw)
      simp only [List.map_cons, hxy, ← Multiset.cons_coe, Multiset.cons_inj_right] at h'
      exact h'
    exact .trans (.cons heq (listPermEquiv_of_map_ofRaw_eq htail)) (.of_perm hperm.symm)

/-- Multiset of local formulas at the root of a nested sequent. -/
def forms {P : Type u} : KtNestedSeq P → Multiset (KtFormula P) :=
  Quotient.lift (fun t ↦ match t with | .mk Γ _ _ => Γ) (by
    intro a b h
    cases h
    rfl)

/-- Multiset of forward (`○`) children of a nested sequent. -/
def fwd {P : Type u} : KtNestedSeq P → Multiset (KtNestedSeq P) :=
  Quotient.lift (fun t ↦ match t with | .mk _ f _ => (f.map ofRaw : Multiset (KtNestedSeq P))) (by
    intro a b h
    cases h with
    | mk hf _ => exact listPermEquiv_map_ofRaw hf)

/-- Multiset of backward (`●`) children of a nested sequent. -/
def bwd {P : Type u} : KtNestedSeq P → Multiset (KtNestedSeq P) :=
  Quotient.lift (fun t ↦ match t with | .mk _ _ b => (b.map ofRaw : Multiset (KtNestedSeq P))) (by
    intro a b h
    cases h with
    | mk _ hb => exact listPermEquiv_map_ofRaw hb)

/-- Construct a nested sequent node from its root formula multiset `Γ`, forward `○`-children `F`,
and backward `●`-children `B`. -/
noncomputable def node {P : Type u} (Γ : Multiset (KtFormula P))
    (F B : Multiset (KtNestedSeq P)) : KtNestedSeq P :=
  Quot.liftOn₂ F B
    (fun f b ↦ ofRaw (.mk Γ (f.map rep) (b.map rep)))
    (fun _ _ _ hb ↦ Quotient.sound <| .mk (.refl _) (.of_perm (hb.map rep)))
    (fun _ _ _ hf ↦ Quotient.sound <| .mk (.of_perm (hf.map rep)) (.refl _))

@[simp]
lemma forms_node {P : Type u} (Γ : Multiset (KtFormula P)) (F B : Multiset (KtNestedSeq P)) :
    (node Γ F B).forms = Γ :=
  Quot.induction_on₂ F B (fun _ _ ↦ rfl)

@[simp]
lemma fwd_node {P : Type u} (Γ : Multiset (KtFormula P)) (F B : Multiset (KtNestedSeq P)) :
    (node Γ F B).fwd = F := by
  refine Quot.induction_on₂ F B (fun f b ↦ ?_)
  change ((f.map rep).map ofRaw : Multiset (KtNestedSeq P)) = (f : Multiset _)
  rw [List.map_map]
  have hcomp : ofRaw ∘ rep = (id : KtNestedSeq P → KtNestedSeq P) := by
    funext x
    exact ofRaw_rep x
  rw [hcomp, List.map_id]

@[simp]
lemma bwd_node {P : Type u} (Γ : Multiset (KtFormula P)) (F B : Multiset (KtNestedSeq P)) :
    (node Γ F B).bwd = B := by
  refine Quot.induction_on₂ F B (fun f b ↦ ?_)
  change ((b.map rep).map ofRaw : Multiset (KtNestedSeq P)) = (b : Multiset _)
  rw [List.map_map]
  have hcomp : ofRaw ∘ rep = (id : KtNestedSeq P → KtNestedSeq P) := by
    funext x
    exact ofRaw_rep x
  rw [hcomp, List.map_id]

/-- Extensionality for `KtNestedSeq`: two nested sequents with equal root formulas and equal
multisets of forward and backward children are equal. -/
@[ext]
theorem ext {P : Type u} {S₁ S₂ : KtNestedSeq P}
    (hf : S₁.forms = S₂.forms) (hfw : S₁.fwd = S₂.fwd) (hbw : S₁.bwd = S₂.bwd) :
    S₁ = S₂ := by
  refine Quotient.inductionOn₂ S₁ S₂ (fun t₁ t₂ hf hfw hbw ↦ ?_) hf hfw hbw
  cases t₁ with
  | mk Γ₁ f₁ b₁ =>
    cases t₂ with
    | mk Γ₂ f₂ b₂ =>
      change Γ₁ = Γ₂ at hf
      subst hf
      exact Quotient.sound (.mk
        (listPermEquiv_of_map_ofRaw_eq hfw)
        (listPermEquiv_of_map_ofRaw_eq hbw))

/-- Eta expansion of any nested sequent as `node S.forms S.fwd S.bwd`. -/
@[simp]
theorem node_eta {P : Type u} (S : KtNestedSeq P) :
    node S.forms S.fwd S.bwd = S := by
  ext <;> simp

/-- Injectivity of `KtNestedSeq.node`. -/
@[simp]
theorem node_inj {P : Type u} {Γ₁ Γ₂ : Multiset (KtFormula P)}
    {F₁ F₂ B₁ B₂ : Multiset (KtNestedSeq P)} :
    node Γ₁ F₁ B₁ = node Γ₂ F₂ B₂ ↔ Γ₁ = Γ₂ ∧ F₁ = F₂ ∧ B₁ = B₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrArg forms h
    · simpa using congrArg fwd h
    · simpa using congrArg bwd h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- Structural induction principle for `KtNestedSeq`. -/
theorem ind {P : Type u} {motive : KtNestedSeq P → Prop}
    (hnode : ∀ (Γ : Multiset (KtFormula P)) (F B : Multiset (KtNestedSeq P)),
      (∀ Δ ∈ F, motive Δ) → (∀ Δ ∈ B, motive Δ) → motive (node Γ F B))
    (S : KtNestedSeq P) : motive S := by
  refine Quotient.inductionOn S (fun t ↦ ?_)
  suffices ∀ n (t : KtRawSeq P), sizeOf t ≤ n → motive (ofRaw t) from this (sizeOf t) t le_rfl
  intro n
  induction n with
  | zero =>
    intro t ht
    cases t
    simp at ht
  | succ n ih =>
    intro t ht
    cases t with
    | mk Γ f b =>
      have heq : ofRaw (.mk Γ f b) = node Γ (f.map ofRaw) (b.map ofRaw) := by
        ext
        · rfl
        · exact (fwd_node _ _ _).symm
        · exact (bwd_node _ _ _).symm
      rw [heq]
      refine hnode Γ (f.map ofRaw) (b.map ofRaw) ?_ ?_
      · intro Δ hΔ
        rw [Multiset.mem_coe, List.mem_map] at hΔ
        obtain ⟨x, hx, rfl⟩ := hΔ
        have := List.sizeOf_lt_of_mem hx
        simp only [KtRawSeq.mk.sizeOf_spec] at ht
        exact ih x (by omega)
      · intro Δ hΔ
        rw [Multiset.mem_coe, List.mem_map] at hΔ
        obtain ⟨x, hx, rfl⟩ := hΔ
        have := List.sizeOf_lt_of_mem hx
        simp only [KtRawSeq.mk.sizeOf_spec] at ht
        exact ih x (by omega)

/-- Empty nested sequent $\emptyset$. -/
noncomputable def empty {P : Type u} : KtNestedSeq P := node 0 0 0

/-- Singleton nested sequent containing a single formula $A$. -/
noncomputable def ofFormula {P : Type u} (A : KtFormula P) : KtNestedSeq P := node {A} 0 0

/-- Add a formula $A$ to the root of a nested sequent ($S, A$). -/
noncomputable def addForm {P : Type u} (S : KtNestedSeq P) (A : KtFormula P) : KtNestedSeq P :=
  node (A ::ₘ S.forms) S.fwd S.bwd

/-- Add a forward nesting $\circ[\Delta]$ at the root ($S, \circ[\Delta]$). -/
noncomputable def addFwd {P : Type u} (S Δ : KtNestedSeq P) : KtNestedSeq P :=
  node S.forms (Δ ::ₘ S.fwd) S.bwd

/-- Add a backward nesting $\bullet[\Delta]$ at the root ($S, \bullet[\Delta]$). -/
noncomputable def addBwd {P : Type u} (S Δ : KtNestedSeq P) : KtNestedSeq P :=
  node S.forms S.fwd (Δ ::ₘ S.bwd)

/-- Merge two nested sequents at their roots ($S_1, S_2$). -/
noncomputable def merge {P : Type u} (S₁ S₂ : KtNestedSeq P) : KtNestedSeq P :=
  node (S₁.forms + S₂.forms) (S₁.fwd + S₂.fwd) (S₁.bwd + S₂.bwd)

/-- Definitional expansion of `KtNestedSeq.empty`. -/
lemma empty_def {P : Type u} : (empty : KtNestedSeq P) = node 0 0 0 := by rfl

/-- Definitional expansion of `KtNestedSeq.ofFormula`. -/
lemma ofFormula_def {P : Type u} (A : KtFormula P) : ofFormula A = node {A} 0 0 := by rfl

/-- Definitional expansion of `KtNestedSeq.addForm`. -/
lemma addForm_def {P : Type u} (S : KtNestedSeq P) (A : KtFormula P) :
    S.addForm A = node (A ::ₘ S.forms) S.fwd S.bwd := by rfl

/-- Definitional expansion of `KtNestedSeq.addFwd`. -/
lemma addFwd_def {P : Type u} (S Δ : KtNestedSeq P) :
    S.addFwd Δ = node S.forms (Δ ::ₘ S.fwd) S.bwd := by rfl

/-- Definitional expansion of `KtNestedSeq.addBwd`. -/
lemma addBwd_def {P : Type u} (S Δ : KtNestedSeq P) :
    S.addBwd Δ = node S.forms S.fwd (Δ ::ₘ S.bwd) := by rfl

/-- Definitional expansion of `KtNestedSeq.merge`. -/
lemma merge_def {P : Type u} (S₁ S₂ : KtNestedSeq P) :
    S₁.merge S₂ = node (S₁.forms + S₂.forms) (S₁.fwd + S₂.fwd) (S₁.bwd + S₂.bwd) := by rfl

@[simp] lemma forms_empty {P : Type u} : (empty : KtNestedSeq P).forms = 0 := by simp [empty]
@[simp] lemma fwd_empty {P : Type u} : (empty : KtNestedSeq P).fwd = 0 := by simp [empty]
@[simp] lemma bwd_empty {P : Type u} : (empty : KtNestedSeq P).bwd = 0 := by simp [empty]

@[simp] lemma forms_ofFormula {P : Type u} (A : KtFormula P) : (ofFormula A).forms = {A} := by
  simp [ofFormula]
@[simp] lemma fwd_ofFormula {P : Type u} (A : KtFormula P) : (ofFormula A).fwd = 0 := by
  simp [ofFormula]
@[simp] lemma bwd_ofFormula {P : Type u} (A : KtFormula P) : (ofFormula A).bwd = 0 := by
  simp [ofFormula]

@[simp] lemma forms_addForm {P : Type u} (S : KtNestedSeq P) (A : KtFormula P) :
    (S.addForm A).forms = A ::ₘ S.forms := by simp [addForm]
@[simp] lemma fwd_addForm {P : Type u} (S : KtNestedSeq P) (A : KtFormula P) :
    (S.addForm A).fwd = S.fwd := by simp [addForm]
@[simp] lemma bwd_addForm {P : Type u} (S : KtNestedSeq P) (A : KtFormula P) :
    (S.addForm A).bwd = S.bwd := by simp [addForm]

@[simp] lemma forms_addFwd {P : Type u} (S Δ : KtNestedSeq P) :
    (S.addFwd Δ).forms = S.forms := by simp [addFwd]
@[simp] lemma fwd_addFwd {P : Type u} (S Δ : KtNestedSeq P) :
    (S.addFwd Δ).fwd = Δ ::ₘ S.fwd := by simp [addFwd]
@[simp] lemma bwd_addFwd {P : Type u} (S Δ : KtNestedSeq P) :
    (S.addFwd Δ).bwd = S.bwd := by simp [addFwd]

@[simp] lemma forms_addBwd {P : Type u} (S Δ : KtNestedSeq P) :
    (S.addBwd Δ).forms = S.forms := by simp [addBwd]
@[simp] lemma fwd_addBwd {P : Type u} (S Δ : KtNestedSeq P) :
    (S.addBwd Δ).fwd = S.fwd := by simp [addBwd]
@[simp] lemma bwd_addBwd {P : Type u} (S Δ : KtNestedSeq P) :
    (S.addBwd Δ).bwd = Δ ::ₘ S.bwd := by simp [addBwd]

@[simp] lemma forms_merge {P : Type u} (S₁ S₂ : KtNestedSeq P) :
    (S₁.merge S₂).forms = S₁.forms + S₂.forms := by simp [merge]
@[simp] lemma fwd_merge {P : Type u} (S₁ S₂ : KtNestedSeq P) :
    (S₁.merge S₂).fwd = S₁.fwd + S₂.fwd := by simp [merge]
@[simp] lemma bwd_merge {P : Type u} (S₁ S₂ : KtNestedSeq P) :
    (S₁.merge S₂).bwd = S₁.bwd + S₂.bwd := by simp [merge]

@[simp] lemma addForm_node {P : Type u} (Γ : Multiset (KtFormula P))
    (F B : Multiset (KtNestedSeq P)) (A : KtFormula P) :
    (node Γ F B).addForm A = node (A ::ₘ Γ) F B := by ext <;> simp

@[simp] lemma addFwd_node {P : Type u} (Γ : Multiset (KtFormula P))
    (F B : Multiset (KtNestedSeq P)) (Δ : KtNestedSeq P) :
    (node Γ F B).addFwd Δ = node Γ (Δ ::ₘ F) B := by ext <;> simp

@[simp] lemma addBwd_node {P : Type u} (Γ : Multiset (KtFormula P))
    (F B : Multiset (KtNestedSeq P)) (Δ : KtNestedSeq P) :
    (node Γ F B).addBwd Δ = node Γ F (Δ ::ₘ B) := by ext <;> simp

/-- Adding two formulas at the root commutes. -/
lemma addForm_comm {P : Type u} (S : KtNestedSeq P) (A B : KtFormula P) :
    (S.addForm A).addForm B = (S.addForm B).addForm A := by
  ext <;> simp [Multiset.cons_swap]

/-- Adding a formula and adding a forward child commute. -/
lemma addForm_addFwd {P : Type u} (S Δ : KtNestedSeq P) (A : KtFormula P) :
    (S.addForm A).addFwd Δ = (S.addFwd Δ).addForm A := by ext <;> simp

/-- Adding a formula and adding a backward child commute. -/
lemma addForm_addBwd {P : Type u} (S Δ : KtNestedSeq P) (A : KtFormula P) :
    (S.addForm A).addBwd Δ = (S.addBwd Δ).addForm A := by ext <;> simp

/-- Adding a forward child and adding a backward child commute. -/
lemma addFwd_addBwd {P : Type u} (S Δ₁ Δ₂ : KtNestedSeq P) :
    (S.addFwd Δ₁).addBwd Δ₂ = (S.addBwd Δ₂).addFwd Δ₁ := by ext <;> simp

/-- Adding two forward children commutes. -/
lemma addFwd_comm {P : Type u} (S Δ₁ Δ₂ : KtNestedSeq P) :
    (S.addFwd Δ₁).addFwd Δ₂ = (S.addFwd Δ₂).addFwd Δ₁ := by
  ext <;> simp [Multiset.cons_swap]

/-- Adding two backward children commutes. -/
lemma addBwd_comm {P : Type u} (S Δ₁ Δ₂ : KtNestedSeq P) :
    (S.addBwd Δ₁).addBwd Δ₂ = (S.addBwd Δ₂).addBwd Δ₁ := by
  ext <;> simp [Multiset.cons_swap]

/-- Adding a formula to the empty nested sequent produces the singleton formula sequent. -/
lemma addForm_empty {P : Type u} (A : KtFormula P) :
    (empty : KtNestedSeq P).addForm A = ofFormula A := by ext <;> simp

/-- Kripke satisfaction of a nested/display sequent at a world `w`: either some local formula
holds at `w`, some forward child holds at every future successor, or some backward child holds
at every past predecessor. -/
def Satisfies {P : Type u} {W : Type w} (R : SetRel W W) (V : P → Set W) (w : W) :
    KtNestedSeq P → Prop :=
  Quotient.lift (KtRawSeq.Satisfies R V w) (fun _ _ h ↦ propext (h.satisfies_iff w))

@[simp]
theorem satisfies_node {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W} {w : W}
    (Γ : Multiset (KtFormula P)) (F B : Multiset (KtNestedSeq P)) :
    (node Γ F B).Satisfies R V w ↔
      (∃ A ∈ Γ, KtFormula.Satisfies R V w A) ∨
      (∃ Δ ∈ F, ∀ u : W, (w, u) ∈ R → Δ.Satisfies R V u) ∨
      (∃ Δ ∈ B, ∀ u : W, (u, w) ∈ R → Δ.Satisfies R V u) := by
  refine Quot.induction_on₂ F B (fun f b ↦ ?_)
  change KtRawSeq.Satisfies R V w (.mk Γ (f.map rep) (b.map rep)) ↔
    (∃ A ∈ Γ, KtFormula.Satisfies R V w A) ∨
    (∃ Δ ∈ (f : Multiset (KtNestedSeq P)), ∀ u : W, (w, u) ∈ R → Δ.Satisfies R V u) ∨
    (∃ Δ ∈ (b : Multiset (KtNestedSeq P)), ∀ u : W, (u, w) ∈ R → Δ.Satisfies R V u)
  rw [KtRawSeq.satisfies_mk]
  have hout : ∀ (x : KtNestedSeq P) (u : W),
      KtRawSeq.Satisfies R V u (rep x) ↔ x.Satisfies R V u := by
    intro x u
    have hq : ofRaw (rep x) = x := ofRaw_rep x
    conv_rhs => rw [← hq]
    rfl
  simp only [List.mem_map, exists_exists_and_eq_and, Multiset.mem_coe, hout]

@[simp]
theorem satisfies_empty {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W} {w : W} :
    (empty : KtNestedSeq P).Satisfies R V w ↔ False := by
  simp [empty]

@[simp]
theorem satisfies_ofFormula {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W} {w : W}
    (A : KtFormula P) :
    (ofFormula A).Satisfies R V w ↔ KtFormula.Satisfies R V w A := by
  simp [ofFormula]

@[simp]
theorem satisfies_addForm {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W} {w : W}
    (S : KtNestedSeq P) (A : KtFormula P) :
    (S.addForm A).Satisfies R V w ↔ KtFormula.Satisfies R V w A ∨ S.Satisfies R V w := by
  conv_rhs => rw [← node_eta S]
  simp only [addForm, satisfies_node, Multiset.mem_cons, exists_eq_or_imp, or_assoc]

@[simp]
theorem satisfies_addFwd {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W} {w : W}
    (S Δ : KtNestedSeq P) :
    (S.addFwd Δ).Satisfies R V w ↔
      (∀ u : W, (w, u) ∈ R → Δ.Satisfies R V u) ∨ S.Satisfies R V w := by
  conv_rhs => rw [← node_eta S]
  simp only [addFwd, satisfies_node, Multiset.mem_cons, exists_eq_or_imp]
  grind

@[simp]
theorem satisfies_addBwd {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W} {w : W}
    (S Δ : KtNestedSeq P) :
    (S.addBwd Δ).Satisfies R V w ↔
      (∀ u : W, (u, w) ∈ R → Δ.Satisfies R V u) ∨ S.Satisfies R V w := by
  conv_rhs => rw [← node_eta S]
  simp only [addBwd, satisfies_node, Multiset.mem_cons, exists_eq_or_imp]
  grind

/-- A nested sequent $S$ is valid in a Kripke model $(W, R, V)$ iff it holds at every
world $w \in W$. -/
@[expose] def ValidInModel {P : Type u} {W : Type w} (R : SetRel W W) (V : P → Set W)
    (S : KtNestedSeq P) : Prop :=
  ∀ w : W, S.Satisfies R V w

/-- Characterization of model validity for nested sequents. -/
lemma validInModel_iff {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {S : KtNestedSeq P} :
    ValidInModel R V S ↔ ∀ w : W, S.Satisfies R V w := Iff.rfl

@[simp]
lemma validInModel_ofFormula_iff {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {A : KtFormula P} :
    ValidInModel R V (ofFormula A) ↔ KtFormula.ValidInModel R V A := by
  simp [ValidInModel, KtFormula.ValidInModel]

end KtNestedSeq

end NestedSeq

/-! ### Section 2.5: Nested Sequent Calculus $\mathsf{N(Kt)}$ -/

section NestedCalculus

/-- One-hole deep-inference context locating an arbitrary node inside a nested sequent tree. -/
inductive KtContext (P : Type u) : Type u where
  /-- The hole at the root. -/
  | hole
  /-- Descend into a forward (`○`) child, keeping sibling data in `outer`. -/
  | fwd (outer : KtNestedSeq P) (ctx : KtContext P)
  /-- Descend into a backward (`●`) child, keeping sibling data in `outer`. -/
  | bwd (outer : KtNestedSeq P) (ctx : KtContext P)

namespace KtContext

/-- Plug a nested sequent `Δ` into the hole of a deep-inference context `ctx`. -/
noncomputable def plug {P : Type u} : KtContext P → KtNestedSeq P → KtNestedSeq P
  | hole, Δ => Δ
  | fwd outer ctx, Δ => outer.addFwd (ctx.plug Δ)
  | bwd outer ctx, Δ => outer.addBwd (ctx.plug Δ)

@[simp] lemma plug_hole {P : Type u} (Δ : KtNestedSeq P) : hole.plug Δ = Δ := by rfl
@[simp] lemma plug_fwd {P : Type u} (outer Δ : KtNestedSeq P) (ctx : KtContext P) :
    (fwd outer ctx).plug Δ = outer.addFwd (ctx.plug Δ) := by rfl
@[simp] lemma plug_bwd {P : Type u} (outer Δ : KtNestedSeq P) (ctx : KtContext P) :
    (bwd outer ctx).plug Δ = outer.addBwd (ctx.plug Δ) := by rfl

/-- Pointwise validity propagates through any deep-inference context. -/
lemma valid_plug {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    (ctx : KtContext P) {Δ : KtNestedSeq P} (h : ∀ w : W, Δ.Satisfies R V w) :
    ∀ w : W, (ctx.plug Δ).Satisfies R V w := by
  induction ctx with
  | hole => exact h
  | fwd outer ctx ih =>
    intro w
    simp only [plug_fwd, KtNestedSeq.satisfies_addFwd]
    exact Or.inl fun u _ ↦ ih u
  | bwd outer ctx ih =>
    intro w
    simp only [plug_bwd, KtNestedSeq.satisfies_addBwd]
    exact Or.inl fun u _ ↦ ih u

/-- Pointwise implication is monotone under any deep-inference context. -/
lemma plug_mono {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    (ctx : KtContext P) {Δ₁ Δ₂ : KtNestedSeq P}
    (h : ∀ w : W, Δ₁.Satisfies R V w → Δ₂.Satisfies R V w) :
    ∀ w : W, (ctx.plug Δ₁).Satisfies R V w → (ctx.plug Δ₂).Satisfies R V w := by
  induction ctx with
  | hole => exact h
  | fwd outer ctx ih =>
    intro w hw
    simp only [plug_fwd, KtNestedSeq.satisfies_addFwd] at hw ⊢
    exact hw.imp (fun h' u hru ↦ ih u (h' u hru)) id
  | bwd outer ctx ih =>
    intro w hw
    simp only [plug_bwd, KtNestedSeq.satisfies_addBwd] at hw ⊢
    exact hw.imp (fun h' u hru ↦ ih u (h' u hru)) id

/-- Pointwise binary implication distributes through any deep-inference context. -/
lemma plug_mono₂ {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    (ctx : KtContext P) {Δ₁ Δ₂ Δ₃ : KtNestedSeq P}
    (h : ∀ w : W, Δ₁.Satisfies R V w → Δ₂.Satisfies R V w → Δ₃.Satisfies R V w) :
    ∀ w : W, (ctx.plug Δ₁).Satisfies R V w → (ctx.plug Δ₂).Satisfies R V w →
      (ctx.plug Δ₃).Satisfies R V w := by
  induction ctx with
  | hole => exact h
  | fwd outer ctx ih =>
    intro w h1 h2
    simp only [plug_fwd, KtNestedSeq.satisfies_addFwd] at h1 h2 ⊢
    rcases h1 with h1 | ho
    · rcases h2 with h2 | ho
      · exact Or.inl fun u hru ↦ ih u (h1 u hru) (h2 u hru)
      · exact Or.inr ho
    · exact Or.inr ho
  | bwd outer ctx ih =>
    intro w h1 h2
    simp only [plug_bwd, KtNestedSeq.satisfies_addBwd] at h1 h2 ⊢
    rcases h1 with h1 | ho
    · rcases h2 with h2 | ho
      · exact Or.inl fun u hru ↦ ih u (h1 u hru) (h2 u hru)
      · exact Or.inr ho
    · exact Or.inr ho

end KtContext

/-- Derivations in Kashima's deep-inference nested sequent calculus $\mathsf{N(Kt)}$. -/
inductive NKtDeriv {P : Type u} : KtNestedSeq P → Type u where
  /-- Axiom `(id)`: $\Sigma\{\Gamma, p, \neg p\}$. -/
  | id (ctx : KtContext P) (Γ : KtNestedSeq P) (p : P) :
      NKtDeriv (ctx.plug ((Γ.addForm (.posAtom p)).addForm (.negAtom p)))
  /-- Disjunction rule `(∨)`. -/
  | or (ctx : KtContext P) (Γ : KtNestedSeq P) (A B : KtFormula P) :
      NKtDeriv (ctx.plug ((Γ.addForm A).addForm B)) →
      NKtDeriv (ctx.plug (Γ.addForm (.or A B)))
  /-- Conjunction rule `(∧)`. -/
  | and (ctx : KtContext P) (Γ : KtNestedSeq P) (A B : KtFormula P) :
      NKtDeriv (ctx.plug (Γ.addForm A)) →
      NKtDeriv (ctx.plug (Γ.addForm B)) →
      NKtDeriv (ctx.plug (Γ.addForm (.and A B)))
  /-- Future box rule `(□)`. -/
  | box (ctx : KtContext P) (Γ : KtNestedSeq P) (A : KtFormula P) :
      NKtDeriv (ctx.plug (Γ.addFwd (.ofFormula A))) →
      NKtDeriv (ctx.plug (Γ.addForm (.box A)))
  /-- Past box rule `(■)`. -/
  | pastBox (ctx : KtContext P) (Γ : KtNestedSeq P) (A : KtFormula P) :
      NKtDeriv (ctx.plug (Γ.addBwd (.ofFormula A))) →
      NKtDeriv (ctx.plug (Γ.addForm (.pastBox A)))
  /-- Forward diamond propagation `(◇₁)`: from $\Sigma\{\Gamma, \Diamond A, \circ[\Delta, A]\}$
  infer $\Sigma\{\Gamma, \Diamond A, \circ[\Delta]\}$. -/
  | dia₁ (ctx : KtContext P) (Γ Δ : KtNestedSeq P) (A : KtFormula P) :
      NKtDeriv (ctx.plug ((Γ.addForm (.dia A)).addFwd (Δ.addForm A))) →
      NKtDeriv (ctx.plug ((Γ.addForm (.dia A)).addFwd Δ))
  /-- Backward-crossing diamond propagation `(◇₂)`: from
  $\Sigma\{\Gamma, A, \bullet[\Delta, \Diamond A]\}$ infer
  $\Sigma\{\Gamma, \bullet[\Delta, \Diamond A]\}$. -/
  | dia₂ (ctx : KtContext P) (Γ Δ : KtNestedSeq P) (A : KtFormula P) :
      NKtDeriv (ctx.plug ((Γ.addForm A).addBwd (Δ.addForm (.dia A)))) →
      NKtDeriv (ctx.plug (Γ.addBwd (Δ.addForm (.dia A))))
  /-- Backward diamond propagation `(◆₁)`: from
  $\Sigma\{\Gamma, \blacklozenge A, \bullet[\Delta, A]\}$ infer
  $\Sigma\{\Gamma, \blacklozenge A, \bullet[\Delta]\}$. -/
  | pastDia₁ (ctx : KtContext P) (Γ Δ : KtNestedSeq P) (A : KtFormula P) :
      NKtDeriv (ctx.plug ((Γ.addForm (.pastDia A)).addBwd (Δ.addForm A))) →
      NKtDeriv (ctx.plug ((Γ.addForm (.pastDia A)).addBwd Δ))
  /-- Forward-crossing past-diamond propagation `(◆₂)`: from
  $\Sigma\{\Gamma, A, \circ[\Delta, \blacklozenge A]\}$ infer
  $\Sigma\{\Gamma, \circ[\Delta, \blacklozenge A]\}$. -/
  | pastDia₂ (ctx : KtContext P) (Γ Δ : KtNestedSeq P) (A : KtFormula P) :
      NKtDeriv (ctx.plug ((Γ.addForm A).addFwd (Δ.addForm (.pastDia A)))) →
      NKtDeriv (ctx.plug (Γ.addFwd (Δ.addForm (.pastDia A))))

namespace NKtDeriv

/-- Soundness of $\mathsf{N(Kt)}$ with respect to Kripke models. -/
theorem sound {P : Type u} {W : Type w} {R : SetRel W W} {V : P → Set W}
    {S : KtNestedSeq P} (d : NKtDeriv S) : S.ValidInModel R V := by
  induction d with
  | id ctx Γ p =>
    refine ctx.valid_plug fun w ↦ ?_
    simp only [KtNestedSeq.satisfies_addForm, KtFormula.satisfies_negAtom,
      KtFormula.satisfies_posAtom]
    by_cases hp : w ∈ V p
    · exact Or.inr (Or.inl hp)
    · exact Or.inl hp
  | or ctx Γ A B _ ih =>
    exact fun w ↦ ctx.plug_mono (fun u hu ↦ by
      simp only [KtNestedSeq.satisfies_addForm, KtFormula.satisfies_or] at hu ⊢
      tauto) w (ih w)
  | and ctx Γ A B _ _ ih₁ ih₂ =>
    exact fun w ↦ ctx.plug_mono₂ (fun u h1 h2 ↦ by
      simp only [KtNestedSeq.satisfies_addForm, KtFormula.satisfies_and] at h1 h2 ⊢
      tauto) w (ih₁ w) (ih₂ w)
  | box ctx Γ A _ ih =>
    exact fun w ↦ ctx.plug_mono (fun u hu ↦ by
      simpa only [KtNestedSeq.satisfies_addFwd, KtNestedSeq.satisfies_ofFormula,
        KtNestedSeq.satisfies_addForm, KtFormula.satisfies_box] using hu) w (ih w)
  | pastBox ctx Γ A _ ih =>
    exact fun w ↦ ctx.plug_mono (fun u hu ↦ by
      simpa only [KtNestedSeq.satisfies_addBwd, KtNestedSeq.satisfies_ofFormula,
        KtNestedSeq.satisfies_addForm, KtFormula.satisfies_pastBox] using hu) w (ih w)
  | dia₁ ctx Γ Δ A _ ih =>
    refine fun w ↦ ctx.plug_mono (fun u hu ↦ ?_) w (ih w)
    simp only [KtNestedSeq.satisfies_addFwd, KtNestedSeq.satisfies_addForm,
      KtFormula.satisfies_dia] at hu ⊢
    rcases hu with hfwd | hdia | hΓ
    · by_cases hex : ∃ v : W, (u, v) ∈ R ∧ KtFormula.Satisfies R V v A
      · exact Or.inr (Or.inl hex)
      · refine Or.inl fun v huv ↦ ?_
        rcases hfwd v huv with hA | hΔ
        · exact absurd ⟨v, huv, hA⟩ hex
        · exact hΔ
    · exact Or.inr (Or.inl hdia)
    · exact Or.inr (Or.inr hΓ)
  | dia₂ ctx Γ Δ A _ ih =>
    refine fun w ↦ ctx.plug_mono (fun u hu ↦ ?_) w (ih w)
    simp only [KtNestedSeq.satisfies_addBwd, KtNestedSeq.satisfies_addForm,
      KtFormula.satisfies_dia] at hu ⊢
    rcases hu with hbwd | hA | hΓ
    · exact Or.inl hbwd
    · exact Or.inl fun v hvu ↦ Or.inl ⟨u, hvu, hA⟩
    · exact Or.inr hΓ
  | pastDia₁ ctx Γ Δ A _ ih =>
    refine fun w ↦ ctx.plug_mono (fun u hu ↦ ?_) w (ih w)
    simp only [KtNestedSeq.satisfies_addBwd, KtNestedSeq.satisfies_addForm,
      KtFormula.satisfies_pastDia] at hu ⊢
    rcases hu with hbwd | hdia | hΓ
    · by_cases hex : ∃ v : W, (v, u) ∈ R ∧ KtFormula.Satisfies R V v A
      · exact Or.inr (Or.inl hex)
      · refine Or.inl fun v hvu ↦ ?_
        rcases hbwd v hvu with hA | hΔ
        · exact absurd ⟨v, hvu, hA⟩ hex
        · exact hΔ
    · exact Or.inr (Or.inl hdia)
    · exact Or.inr (Or.inr hΓ)
  | pastDia₂ ctx Γ Δ A _ ih =>
    refine fun w ↦ ctx.plug_mono (fun u hu ↦ ?_) w (ih w)
    simp only [KtNestedSeq.satisfies_addFwd, KtNestedSeq.satisfies_addForm,
      KtFormula.satisfies_pastDia] at hu ⊢
    rcases hu with hfwd | hA | hΓ
    · exact Or.inl hfwd
    · exact Or.inl fun v huv ↦ Or.inl ⟨u, huv, hA⟩
    · exact Or.inr hΓ

/-- Every formula derivable in $\mathsf{N(Kt)}$ is $\mathsf{Kt}$-valid. -/
theorem sound_formula {P : Type u} {A : KtFormula P} (d : NKtDeriv (.ofFormula A)) :
    KtFormula.IsKtValid.{u, w} A :=
  fun _ _ R V ↦ (KtNestedSeq.validInModel_ofFormula_iff).mp (d.sound (R := R) (V := V))

/-- Worked derivation of modal axiom $\mathsf{K}$ in negation normal form in $\mathsf{N(Kt)}$,
following Section 2.5 of Lyon et al. -/
noncomputable def modalAxiomK {P : Type u} (p q : P) :
    NKtDeriv (KtNestedSeq.ofFormula (.modalAxiomK p q)) := by
  let A₁ : KtFormula P := .dia (.and (.posAtom p) (.negAtom q))
  let A₂ : KtFormula P := .dia (.negAtom p)
  let A₃ : KtFormula P := .box (.posAtom q)
  let outer : KtNestedSeq P := (KtNestedSeq.empty.addForm A₁).addForm A₂
  let ctx : KtContext P := .fwd outer .hole
  have h1 : NKtDeriv (ctx.plug (((KtNestedSeq.ofFormula (.posAtom q)).addForm (.negAtom p)).addForm
      (.posAtom p))) := by
    have h := NKtDeriv.id ctx (KtNestedSeq.ofFormula (.posAtom q)) p
    rwa [KtNestedSeq.addForm_comm] at h
  have h2 : NKtDeriv (ctx.plug (((KtNestedSeq.ofFormula (.posAtom q)).addForm (.negAtom p)).addForm
      (.negAtom q))) := by
    have h := NKtDeriv.id ctx (KtNestedSeq.ofFormula (.negAtom p)) q
    have heq :
        (((KtNestedSeq.ofFormula (.negAtom p)).addForm (.posAtom q)).addForm (.negAtom q)) =
        (((KtNestedSeq.ofFormula (.posAtom q)).addForm (.negAtom p)).addForm (.negAtom q)) := by
      ext <;> simp only [KtNestedSeq.forms_addForm, KtNestedSeq.fwd_addForm,
        KtNestedSeq.bwd_addForm, KtNestedSeq.forms_ofFormula, KtNestedSeq.fwd_ofFormula,
        KtNestedSeq.bwd_ofFormula]
      exact congrArg (KtFormula.negAtom q ::ₘ ·) (Multiset.cons_swap _ _ 0)
    rwa [heq] at h
  have h3 : NKtDeriv (ctx.plug (((KtNestedSeq.ofFormula (.posAtom q)).addForm (.negAtom p)).addForm
      (.and (.posAtom p) (.negAtom q)))) :=
    NKtDeriv.and ctx ((KtNestedSeq.ofFormula (.posAtom q)).addForm (.negAtom p))
      (.posAtom p) (.negAtom q) h1 h2
  have h4 : NKtDeriv ((((KtNestedSeq.empty.addForm A₂).addForm A₁).addFwd
      ((KtNestedSeq.ofFormula (.posAtom q)).addForm (.negAtom p)))) := by
    refine NKtDeriv.dia₁ .hole (KtNestedSeq.empty.addForm A₂)
      ((KtNestedSeq.ofFormula (.posAtom q)).addForm (.negAtom p))
      (.and (.posAtom p) (.negAtom q)) ?_
    have heq :
        ((((KtNestedSeq.empty.addForm A₂).addForm A₁).addFwd
          (((KtNestedSeq.ofFormula (.posAtom q)).addForm (.negAtom p)).addForm
            (.and (.posAtom p) (.negAtom q))))) =
        ctx.plug (((KtNestedSeq.ofFormula (.posAtom q)).addForm (.negAtom p)).addForm
          (.and (.posAtom p) (.negAtom q))) := by
      ext <;> simp only [ctx, outer, KtContext.plug_fwd, KtContext.plug_hole,
        KtNestedSeq.forms_addFwd, KtNestedSeq.fwd_addFwd, KtNestedSeq.bwd_addFwd,
        KtNestedSeq.forms_addForm, KtNestedSeq.fwd_addForm, KtNestedSeq.bwd_addForm,
        KtNestedSeq.forms_empty, Multiset.cons_zero]
      exact Multiset.cons_swap A₁ A₂ 0
    rw [heq]
    exact h3
  have h5 : NKtDeriv (((KtNestedSeq.empty.addForm A₁).addForm A₂).addFwd
      (KtNestedSeq.ofFormula (.posAtom q))) := by
    refine NKtDeriv.dia₁ .hole (KtNestedSeq.empty.addForm A₁)
      (KtNestedSeq.ofFormula (.posAtom q)) (.negAtom p) ?_
    have heq :
        (((KtNestedSeq.empty.addForm A₁).addForm A₂).addFwd
          ((KtNestedSeq.ofFormula (.posAtom q)).addForm (.negAtom p))) =
        ((((KtNestedSeq.empty.addForm A₂).addForm A₁).addFwd
          ((KtNestedSeq.ofFormula (.posAtom q)).addForm (.negAtom p)))) := by
      ext <;> simp only [KtNestedSeq.forms_addFwd, KtNestedSeq.fwd_addFwd,
        KtNestedSeq.bwd_addFwd, KtNestedSeq.forms_addForm, KtNestedSeq.fwd_addForm,
        KtNestedSeq.bwd_addForm, KtNestedSeq.forms_empty, Multiset.cons_zero]
      exact Multiset.cons_swap A₂ A₁ 0
    rw [heq]
    exact h4
  have h6 : NKtDeriv (((KtNestedSeq.empty.addForm A₁).addForm A₂).addForm A₃) :=
    NKtDeriv.box .hole ((KtNestedSeq.empty.addForm A₁).addForm A₂) (.posAtom q) h5
  have h7 : NKtDeriv ((KtNestedSeq.empty.addForm A₁).addForm (.or A₂ A₃)) :=
    NKtDeriv.or .hole (KtNestedSeq.empty.addForm A₁) A₂ A₃ h6
  have h8 : NKtDeriv (KtNestedSeq.empty.addForm (.or A₁ (.or A₂ A₃))) :=
    NKtDeriv.or .hole KtNestedSeq.empty A₁ (.or A₂ A₃) h7
  rwa [KtNestedSeq.addForm_empty] at h8

end NKtDeriv

end NestedCalculus

end Papers.arxiv_2312_03426
