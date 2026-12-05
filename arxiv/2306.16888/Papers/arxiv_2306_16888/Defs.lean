module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Estevan Muguerza, "A new approach on
   distributed systems: orderings and representability", arXiv:2306.16888 (v1),
   https://arxiv.org/abs/2306.16888. Original paper copyright (c) 2023 Asier Estevan Muguerza,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Defs.LinearOrder

/-!
# Core Causal Precedence and Process Communications (`arXiv:2306.16888v1`)

This module develops the foundational causal-precedence and inter-process communication structures
of Sections 1 and 3 of Asier Estevan Muguerza, *A new approach on distributed systems: orderings
and representability* (`arXiv:2306.16888v1`), proved under standard Lean axioms:

1. **Indexed causal precedence and concurrency**: single causal steps (`causalStep`), Lamport's
   happened-before transitive closure (`causalPrecedence`) with its universal minimality
   characterization (`causalPrecedence_le_iff`), concurrency (`AreConcurrent`), weak causal order
   (`causalWeakOrder`), the bundled event carrier (`CausalEvent`) equipped with a `Preorder` and
   (under cycle-freeness) a `PartialOrder`, and restriction to linearly ordered processes.
2. **Process communications**: finite injective-partial-map relations (`IsCommunication`) together
   with sender and receiver sets (`commSenders`, `commReceivers`) and their finiteness.
3. **Two-poset causal precedence, causal biorders, and order-extended closure**: two-component
   causal steps and precedence (`twoCausalStep`, `twoCausalPrecedence`), the order-extended
   relation $\overline{\mathcal{P}} = {\precsim_A} \circ \mathcal{P} \circ {\precsim_B}$
   (`commClosure`), causal biorders (`IsCausalBiorder`), and the canonical equivalence with
   indexed `Fin 2` causal precedence (`twoProcessCarrier`, `twoProcessRel`,
   `sigmaTwoProcessEquivSum`).

## Main declarations

- `Papers.arxiv_2306_16888.causalStep`, `Papers.arxiv_2306_16888.causalPrecedence`,
  `Papers.arxiv_2306_16888.causalPrecedence_le_iff`, `Papers.arxiv_2306_16888.AreConcurrent`,
  `Papers.arxiv_2306_16888.causalWeakOrder`, `Papers.arxiv_2306_16888.CausalEvent`,
  `Papers.arxiv_2306_16888.toCausalEvent`,
  `Papers.arxiv_2306_16888.causalPrecedence_same_iff_lt`,
  `Papers.arxiv_2306_16888.causalWeakOrder_same_iff_le`.
- `Papers.arxiv_2306_16888.IsCommunication`, `Papers.arxiv_2306_16888.commSenders`,
  `Papers.arxiv_2306_16888.commReceivers`.
- `Papers.arxiv_2306_16888.twoCausalStep`, `Papers.arxiv_2306_16888.twoCausalPrecedence`,
  `Papers.arxiv_2306_16888.commClosure`, `Papers.arxiv_2306_16888.IsCausalBiorder`,
  `Papers.arxiv_2306_16888.twoProcessCarrier`, `Papers.arxiv_2306_16888.twoProcessRel`,
  `Papers.arxiv_2306_16888.sigmaTwoProcessEquivSum`.

## Source correspondence

Makes explicit the foundational definitions and structural remarks of
`arxiv.tex` (`arXiv:2306.16888v1`):
- Definition 1 & Definition 2, Section 1, and Section 3
  (`\label{sdefds}`, lines 717--768): `causalStep`, `causalPrecedence`, `causalPrecedence_le_iff`,
  `AreConcurrent`, `isStrictOrder_causalPrecedence_iff_irrefl`, `causalWeakOrder`,
  `isPartialOrder_causalWeakOrder`, `CausalEvent`, `toCausalEvent`, `causalPrecedence_same_iff_lt`,
  `causalWeakOrder_same_iff_le`.
- Definition 11 (`\label{Dcomm}`, lines 773--779): `IsCommunication`, `commSenders`,
  `commReceivers`, `IsCommunication.finite_commSenders`, `IsCommunication.finite_commReceivers`.
- Section 3 Causal Biorders & Closure (lines 787--851): `twoCausalStep`, `twoCausalPrecedence`,
  `commClosure`, `twoCausalPrecedence_inl_inr_iff_commClosure`, `IsCausalBiorder`,
  `twoProcessCarrier`, `twoProcessRel`, `sigmaTwoProcessEquivSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16888

section IndexedCausalPrecedence

variable {ι : Type*}

/-- One-step causal generator on the disjoint union $\Sigma i,\, X_i$ of indexed preorders $X_i$
with inter-process relations $P_{ij}$: either an intra-process strict step $x < y$ within the same
process $i$, or an inter-process message step $P_{ij}(x, y)$ between distinct processes $i \neq j$.
-/
def causalStep (X : ι → Type*) [∀ i, Preorder (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    (p q : Σ i, X i) : Prop :=
  (∃ h : p.1 = q.1, h ▸ p.2 < q.2) ∨ (p.1 ≠ q.1 ∧ P p.1 q.1 p.2 q.2)

theorem causalStep_def (X : ι → Type*) [∀ i, Preorder (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    (p q : Σ i, X i) :
    causalStep X P p q = ((∃ h : p.1 = q.1, h ▸ p.2 < q.2) ∨ (p.1 ≠ q.1 ∧ P p.1 q.1 p.2 q.2)) := by
  rfl

@[grind =] theorem causalStep_iff {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {p q : Σ i, X i} :
    causalStep X P p q ↔
      (∃ h : p.1 = q.1, h ▸ p.2 < q.2) ∨ (p.1 ≠ q.1 ∧ P p.1 q.1 p.2 q.2) := Iff.rfl

/-- On events in the same process $i$, `causalStep` reduces to the local strict order $x < y$. -/
@[simp, grind =] theorem causalStep_same_iff {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {i : ι} {x y : X i} :
    causalStep X P ⟨i, x⟩ ⟨i, y⟩ ↔ x < y := by
  refine ⟨?_, fun h ↦ Or.inl ⟨rfl, h⟩⟩
  rintro (⟨h, hlt⟩ | ⟨hne, _⟩)
  · cases h; exact hlt
  · exact False.elim (hne rfl)

/-- On events in distinct processes $i \neq j$, `causalStep` reduces to $P_{ij}(x, y)$. -/
@[simp, grind =] theorem causalStep_ne_iff {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {i j : ι} (hij : i ≠ j) {x : X i} {y : X j} :
    causalStep X P ⟨i, x⟩ ⟨j, y⟩ ↔ P i j x y :=
  ⟨fun h ↦ h.elim (fun ⟨heq, _⟩ ↦ False.elim (hij heq)) And.right, fun hP ↦ Or.inr ⟨hij, hP⟩⟩

/-- Lamport's happened-before *causal precedence* relation $\rightarrow$ on $\Sigma i,\, X_i$,
defined as the transitive closure of `causalStep X P`. -/
def causalPrecedence (X : ι → Type*) [∀ i, Preorder (X i)] (P : ∀ i j : ι, X i → X j → Prop) :
    (Σ i, X i) → (Σ i, X i) → Prop :=
  Relation.TransGen (causalStep X P)

theorem causalPrecedence_def (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) :
    causalPrecedence X P = Relation.TransGen (causalStep X P) := by rfl

@[grind =] theorem causalPrecedence_iff_transGen {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {p q : Σ i, X i} :
    causalPrecedence X P p q ↔ Relation.TransGen (causalStep X P) p q := Iff.rfl

/-- Every single causal step induces causal precedence. -/
theorem causalPrecedence_of_step {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {p q : Σ i, X i} (h : causalStep X P p q) :
    causalPrecedence X P p q := .single h

/-- Intra-process strict inequality $x < y$ in $X_i$ implies causal precedence. -/
theorem causalPrecedence_of_lt {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {i : ι} {x y : X i} (h : x < y) :
    causalPrecedence X P ⟨i, x⟩ ⟨i, y⟩ := .single (Or.inl ⟨rfl, h⟩)

/-- An inter-process communication $P_{ij}(x, y)$ with $i \neq j$ implies causal precedence. -/
theorem causalPrecedence_of_comm {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {i j : ι} (hij : i ≠ j) {x : X i} {y : X j}
    (hP : P i j x y) : causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩ := .single (Or.inr ⟨hij, hP⟩)

/-- Transitivity of `causalPrecedence`. -/
theorem causalPrecedence_trans {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {p q r : Σ i, X i}
    (hpq : causalPrecedence X P p q) (hqr : causalPrecedence X P q r) :
    causalPrecedence X P p r := hpq.trans hqr

instance instIsTransCausalPrecedence (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) : IsTrans (Σ i, X i) (causalPrecedence X P) :=
  ⟨fun _ _ _ ↦ causalPrecedence_trans⟩

/-- Tail-step unfolding of `causalPrecedence`. -/
theorem causalPrecedence_iff_step_or_exists {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {p q : Σ i, X i} :
    causalPrecedence X P p q ↔
      causalStep X P p q ∨ ∃ r : Σ i, X i, causalPrecedence X P p r ∧ causalStep X P r q :=
  ⟨fun h ↦ by cases h with
    | single hs => exact Or.inl hs
    | tail hpr hrq => exact Or.inr ⟨_, hpr, hrq⟩,
    fun h ↦ h.elim .single fun ⟨_, hpr, hrq⟩ ↦ hpr.tail hrq⟩

/-- **Lamport minimality characterization**: for any transitive relation $R$ on $\Sigma i,\, X_i$,
`causalPrecedence X P` is contained in $R$ if and only if $R$ contains every intra-process strict
inequality and every inter-process communication pair $(i \neq j)$. -/
theorem causalPrecedence_le_iff {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {R : (Σ i, X i) → (Σ i, X i) → Prop}
    [IsTrans (Σ i, X i) R] :
    (∀ p q, causalPrecedence X P p q → R p q) ↔
      (∀ (i : ι) ⦃x y : X i⦄, x < y → R ⟨i, x⟩ ⟨i, y⟩) ∧
      (∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃x : X i⦄ ⦃y : X j⦄, P i j x y → R ⟨i, x⟩ ⟨j, y⟩) := by
  refine ⟨fun h ↦ ⟨fun i _ _ hlt ↦ h _ _ (causalPrecedence_of_lt hlt),
    fun _ _ hij _ _ hP ↦ h _ _ (causalPrecedence_of_comm hij hP)⟩, ?_⟩
  rintro ⟨hintra, hinter⟩ p q hpq
  have hstep : ∀ {u v : Σ i, X i}, causalStep X P u v → R u v := by
    rintro ⟨i, x⟩ ⟨j, y⟩ (⟨heq, hlt⟩ | ⟨hij, hP⟩)
    · cases heq; exact hintra i hlt
    · exact hinter hij hP
  induction hpq with
  | single hs => exact hstep hs
  | tail _ hs ih => exact IsTrans.trans _ _ _ ih (hstep hs)

/-- Two events $p, q \in \Sigma i,\, X_i$ are *concurrent* if $p \neq q$,
$\neg (p \rightarrow q)$, and $\neg (q \rightarrow p)$. -/
def AreConcurrent (X : ι → Type*) [∀ i, Preorder (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    (p q : Σ i, X i) : Prop :=
  p ≠ q ∧ ¬ causalPrecedence X P p q ∧ ¬ causalPrecedence X P q p

theorem areConcurrent_def (X : ι → Type*) [∀ i, Preorder (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    (p q : Σ i, X i) :
    AreConcurrent X P p q = (p ≠ q ∧ ¬ causalPrecedence X P p q ∧ ¬ causalPrecedence X P q p) := by
  rfl

@[grind =] theorem areConcurrent_iff {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {p q : Σ i, X i} :
    AreConcurrent X P p q ↔
      p ≠ q ∧ ¬ causalPrecedence X P p q ∧ ¬ causalPrecedence X P q p := Iff.rfl

@[simp] theorem not_areConcurrent_self {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} (p : Σ i, X i) : ¬ AreConcurrent X P p p := fun h ↦ h.1 rfl

@[symm] theorem AreConcurrent.symm {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {p q : Σ i, X i} (h : AreConcurrent X P p q) :
    AreConcurrent X P q p := ⟨h.1.symm, h.2.2, h.2.1⟩

theorem areConcurrent_comm {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {p q : Σ i, X i} :
    AreConcurrent X P p q ↔ AreConcurrent X P q p := ⟨AreConcurrent.symm, AreConcurrent.symm⟩

/-- `causalPrecedence X P` is a strict partial order (`IsStrictOrder`) if and only if it has no
causal cycles (`Std.Irrefl`). -/
theorem isStrictOrder_causalPrecedence_iff_irrefl {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} :
    IsStrictOrder (Σ i, X i) (causalPrecedence X P) ↔ Std.Irrefl (causalPrecedence X P) :=
  ⟨fun h ↦ h.toIrrefl, fun h ↦ { toIrrefl := h, toIsTrans := inferInstance }⟩

/-- The reflexive causal relation $p = q \vee (p \rightarrow q)$ associated to
`causalPrecedence X P`. -/
def causalWeakOrder (X : ι → Type*) [∀ i, Preorder (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    (p q : Σ i, X i) : Prop :=
  p = q ∨ causalPrecedence X P p q

theorem causalWeakOrder_def (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (p q : Σ i, X i) :
    causalWeakOrder X P p q = (p = q ∨ causalPrecedence X P p q) := by rfl

@[grind =] theorem causalWeakOrder_iff {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {p q : Σ i, X i} :
    causalWeakOrder X P p q ↔ p = q ∨ causalPrecedence X P p q := Iff.rfl

@[simp] theorem causalWeakOrder_refl {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} (p : Σ i, X i) : causalWeakOrder X P p p := Or.inl rfl

/-- Transitivity of `causalWeakOrder`. -/
theorem causalWeakOrder_trans {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {p q r : Σ i, X i}
    (hpq : causalWeakOrder X P p q) (hqr : causalWeakOrder X P q r) :
    causalWeakOrder X P p r := by
  rcases hpq with rfl | hpq
  · exact hqr
  · rcases hqr with rfl | hqr
    · exact Or.inr hpq
    · exact Or.inr (causalPrecedence_trans hpq hqr)

/-- `causalWeakOrder X P` is unconditionally a preorder on $\Sigma i,\, X_i$. -/
theorem isPreorder_causalWeakOrder (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) : IsPreorder (Σ i, X i) (causalWeakOrder X P) where
  refl := causalWeakOrder_refl
  trans _ _ _ := causalWeakOrder_trans

instance instIsPreorderCausalWeakOrder (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) : IsPreorder (Σ i, X i) (causalWeakOrder X P) :=
  isPreorder_causalWeakOrder X P

/-- Under cycle-freeness (`Std.Irrefl`), `causalWeakOrder X P` is antisymmetric. -/
theorem causalWeakOrder_antisymm {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} [hirr : Std.Irrefl (causalPrecedence X P)] {p q : Σ i, X i}
    (hpq : causalWeakOrder X P p q) (hqp : causalWeakOrder X P q p) : p = q := by
  rcases hpq with rfl | hpq
  · rfl
  · rcases hqp with rfl | hqp
    · rfl
    · exact False.elim (hirr.irrefl p (causalPrecedence_trans hpq hqp))

/-- Under cycle-freeness (`Std.Irrefl`), `causalWeakOrder X P` is a partial order on
$\Sigma i,\, X_i$. -/
theorem isPartialOrder_causalWeakOrder (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) [Std.Irrefl (causalPrecedence X P)] :
    IsPartialOrder (Σ i, X i) (causalWeakOrder X P) where
  toIsPreorder := isPreorder_causalWeakOrder X P
  antisymm _ _ := causalWeakOrder_antisymm

/-- Bundled carrier for $\Sigma i,\, X_i$ equipped with the causal `Preorder` (and `PartialOrder`
when `causalPrecedence X P` is irreflexive) induced by $(X, P)$. -/
structure CausalEvent (X : ι → Type*) (_P : ∀ i j : ι, X i → X j → Prop) where
  /-- Wraps an indexed event `p : Σ i, X i` as a `CausalEvent X P`. -/
  ofSigma ::
  /-- Extracts the underlying indexed event in `Σ i, X i`. -/
  toSigma : Σ i, X i

/-- Canonical equivalence identifying $\Sigma i,\, X_i$ with `CausalEvent X P`. -/
def toCausalEvent (X : ι → Type*) (P : ∀ i j : ι, X i → X j → Prop) :
    (Σ i, X i) ≃ CausalEvent X P where
  toFun := CausalEvent.ofSigma
  invFun := CausalEvent.toSigma
  left_inv _ := rfl
  right_inv _ := rfl

instance instPreorderCausalEvent (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) : Preorder (CausalEvent X P) where
  le p q := causalWeakOrder X P p.toSigma q.toSigma
  le_refl _ := causalWeakOrder_refl _
  le_trans _ _ _ := causalWeakOrder_trans

instance instPartialOrderCausalEvent (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) [Std.Irrefl (causalPrecedence X P)] :
    PartialOrder (CausalEvent X P) where
  toPreorder := instPreorderCausalEvent X P
  le_antisymm
    | ⟨_⟩, ⟨_⟩, hpq, hqp => congrArg CausalEvent.ofSigma (causalWeakOrder_antisymm hpq hqp)

@[simp, grind =] theorem toCausalEvent_le_iff {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {p q : Σ i, X i} :
    toCausalEvent X P p ≤ toCausalEvent X P q ↔ causalWeakOrder X P p q := Iff.rfl

theorem causalEvent_le_iff {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {p q : CausalEvent X P} :
    p ≤ q ↔ causalWeakOrder X P ((toCausalEvent X P).symm p) ((toCausalEvent X P).symm q) := Iff.rfl

/-- Under cycle-freeness, strict inequality on `CausalEvent X P` coincides with
`causalPrecedence X P`. -/
@[simp, grind =] theorem toCausalEvent_lt_iff {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} [hirr : Std.Irrefl (causalPrecedence X P)]
    {p q : Σ i, X i} :
    toCausalEvent X P p < toCausalEvent X P q ↔ causalPrecedence X P p q := by
  rw [lt_iff_le_not_ge, toCausalEvent_le_iff, toCausalEvent_le_iff, causalWeakOrder_iff,
    causalWeakOrder_iff]
  refine ⟨fun ⟨hpq, hnqp⟩ ↦ hpq.resolve_left fun heq ↦ hnqp (Or.inl heq.symm), fun hpq ↦
    ⟨Or.inr hpq, ?_⟩⟩
  rintro (rfl | hqp)
  · exact hirr.irrefl _ hpq
  · exact hirr.irrefl p (causalPrecedence_trans hpq hqp)

theorem causalEvent_lt_iff {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} [Std.Irrefl (causalPrecedence X P)]
    {p q : CausalEvent X P} :
    p < q ↔ causalPrecedence X P ((toCausalEvent X P).symm p) ((toCausalEvent X P).symm q) := by
  conv_lhs => rw [← (toCausalEvent X P).apply_symm_apply p,
    ← (toCausalEvent X P).apply_symm_apply q]
  exact toCausalEvent_lt_iff

end IndexedCausalPrecedence

section SameProcessChain

variable {ι : Type*} {X : ι → Type*} [∀ i, LinearOrder (X i)] {P : ∀ i j : ι, X i → X j → Prop}

/-- When each process $X_i$ is linearly ordered and `causalPrecedence X P` is irreflexive, causal
precedence between events of the same process coincides with the local strict order. -/
@[simp, grind =] theorem causalPrecedence_same_iff_lt [hirr : Std.Irrefl (causalPrecedence X P)]
    {i : ι} {x y : X i} : causalPrecedence X P ⟨i, x⟩ ⟨i, y⟩ ↔ x < y := by
  refine ⟨fun h ↦ lt_of_not_ge fun hyx ↦ ?_, causalPrecedence_of_lt⟩
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · exact hirr.irrefl _ h
  · exact hirr.irrefl _ (causalPrecedence_trans h (causalPrecedence_of_lt hlt))

/-- When each process $X_i$ is linearly ordered and `causalPrecedence X P` is irreflexive, the weak
causal order between events of the same process coincides with the local weak order. -/
@[simp, grind =] theorem causalWeakOrder_same_iff_le [Std.Irrefl (causalPrecedence X P)]
    {i : ι} {x y : X i} : causalWeakOrder X P ⟨i, x⟩ ⟨i, y⟩ ↔ x ≤ y := by
  rw [causalWeakOrder_iff, causalPrecedence_same_iff_lt, le_iff_eq_or_lt]
  exact or_congr ⟨fun h ↦ Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq, congrArg _⟩ Iff.rfl

end SameProcessChain

section Communications

variable {A B : Type*}

/-- A *communication* from $A$ to $B$ is a finite binary relation $P : A \to B \to \mathrm{Prop}$
that is both left-unique (injective in the sender) and right-unique (functional in the receiver). -/
def IsCommunication (P : A → B → Prop) : Prop :=
  {p : A × B | P p.1 p.2}.Finite ∧
    (∀ ⦃a a' : A⦄ ⦃b : B⦄, P a b → P a' b → a = a') ∧
    (∀ ⦃a : A⦄ ⦃b b' : B⦄, P a b → P a b' → b = b')

theorem isCommunication_def (P : A → B → Prop) :
    IsCommunication P = ({p : A × B | P p.1 p.2}.Finite ∧
      (∀ ⦃a a' : A⦄ ⦃b : B⦄, P a b → P a' b → a = a') ∧
      (∀ ⦃a : A⦄ ⦃b b' : B⦄, P a b → P a b' → b = b')) := by rfl

@[grind =] theorem isCommunication_iff {P : A → B → Prop} :
    IsCommunication P ↔ {p : A × B | P p.1 p.2}.Finite ∧
      (∀ ⦃a a' : A⦄ ⦃b : B⦄, P a b → P a' b → a = a') ∧
      (∀ ⦃a : A⦄ ⦃b b' : B⦄, P a b → P a b' → b = b') := Iff.rfl

theorem IsCommunication.finite {P : A → B → Prop} (hP : IsCommunication P) :
    {p : A × B | P p.1 p.2}.Finite := hP.1

theorem IsCommunication.left_unique {P : A → B → Prop} (hP : IsCommunication P)
    {a a' : A} {b : B} (h₁ : P a b) (h₂ : P a' b) : a = a' := hP.2.1 h₁ h₂

theorem IsCommunication.right_unique {P : A → B → Prop} (hP : IsCommunication P)
    {a : A} {b b' : B} (h₁ : P a b) (h₂ : P a b') : b = b' := hP.2.2 h₁ h₂

/-- On a finite domain $A$, any left- and right-unique relation is a communication. -/
theorem IsCommunication.of_finite [Finite A] {P : A → B → Prop}
    (hl : ∀ ⦃a a' : A⦄ ⦃b : B⦄, P a b → P a' b → a = a')
    (hr : ∀ ⦃a : A⦄ ⦃b b' : B⦄, P a b → P a b' → b = b') : IsCommunication P :=
  ⟨Finite.of_injective (fun x : {p : A × B | P p.1 p.2} ↦ x.1.1)
    fun ⟨⟨_, _⟩, h₁⟩ ⟨⟨_, _⟩, h₂⟩ heq ↦ by
      dsimp at heq; exact Subtype.ext (Prod.ext heq (hr h₁ (heq ▸ h₂))), hl, hr⟩

@[simp] theorem isCommunication_empty : IsCommunication (fun (_ : A) (_ : B) ↦ False) :=
  ⟨by simp, fun _ _ _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h⟩

/-- The set of *senders* $\{a \in A \mid \exists b \in B,\, P(a, b)\}$ of a relation $P$. -/
def commSenders (P : A → B → Prop) : Set A := {a : A | ∃ b : B, P a b}

theorem commSenders_def (P : A → B → Prop) : commSenders P = {a : A | ∃ b : B, P a b} := by rfl

@[simp, grind =] theorem mem_commSenders_iff {P : A → B → Prop} {a : A} :
    a ∈ commSenders P ↔ ∃ b : B, P a b := Iff.rfl

/-- Every communication has finitely many senders. -/
theorem IsCommunication.finite_commSenders {P : A → B → Prop} (hP : IsCommunication P) :
    (commSenders P).Finite :=
  (hP.finite.image Prod.fst).subset fun a ⟨b, hab⟩ ↦ ⟨(a, b), hab, rfl⟩

/-- The set of *receivers* $\{b \in B \mid \exists a \in A,\, P(a, b)\}$ of a relation $P$. -/
def commReceivers (P : A → B → Prop) : Set B := {b : B | ∃ a : A, P a b}

theorem commReceivers_def (P : A → B → Prop) : commReceivers P = {b : B | ∃ a : A, P a b} := by rfl

@[simp, grind =] theorem mem_commReceivers_iff {P : A → B → Prop} {b : B} :
    b ∈ commReceivers P ↔ ∃ a : A, P a b := Iff.rfl

/-- Every communication has finitely many receivers. -/
theorem IsCommunication.finite_commReceivers {P : A → B → Prop} (hP : IsCommunication P) :
    (commReceivers P).Finite :=
  (hP.finite.image Prod.snd).subset fun b ⟨a, hab⟩ ↦ ⟨(a, b), hab, rfl⟩

end Communications

section TwoPosetCausalAndClosure

universe u

/-- Single causal step on $A \oplus B$ for a one-way relation $P : A \to B \to \mathrm{Prop}$:
strict steps within $A$, strict steps within $B$, and cross-steps $\mathrm{inl}\,a \to
\mathrm{inr}\,b$ when $P(a, b)$. -/
def twoCausalStep {A B : Type*} [Preorder A] [Preorder B] (P : A → B → Prop) :
    (A ⊕ B) → (A ⊕ B) → Prop
  | .inl a, .inl a' => a < a'
  | .inr b, .inr b' => b < b'
  | .inl a, .inr b => P a b
  | .inr _, .inl _ => False

theorem twoCausalStep_def {A B : Type*} [Preorder A] [Preorder B] (P : A → B → Prop) (x y : A ⊕ B) :
    twoCausalStep P x y = match x, y with
      | .inl a, .inl a' => a < a'
      | .inr b, .inr b' => b < b'
      | .inl a, .inr b => P a b
      | .inr _, .inl _ => False := by rfl

@[simp, grind =] theorem twoCausalStep_inl_inl {A B : Type*} [Preorder A] [Preorder B]
    {P : A → B → Prop} {a a' : A} : twoCausalStep P (.inl a) (.inl a') ↔ a < a' := Iff.rfl

@[simp, grind =] theorem twoCausalStep_inr_inr {A B : Type*} [Preorder A] [Preorder B]
    {P : A → B → Prop} {b b' : B} : twoCausalStep P (.inr b) (.inr b') ↔ b < b' := Iff.rfl

@[simp, grind =] theorem twoCausalStep_inl_inr {A B : Type*} [Preorder A] [Preorder B]
    {P : A → B → Prop} {a : A} {b : B} : twoCausalStep P (.inl a) (.inr b) ↔ P a b := Iff.rfl

@[simp] theorem not_twoCausalStep_inr_inl {A B : Type*} [Preorder A] [Preorder B]
    {P : A → B → Prop} {b : B} {a : A} : ¬ twoCausalStep P (.inr b) (.inl a) := id

/-- Two-component causal precedence $\rightarrow$ on $A \oplus B$, defined as the transitive
closure of `twoCausalStep P`. -/
def twoCausalPrecedence {A B : Type*} [Preorder A] [Preorder B] (P : A → B → Prop) :
    (A ⊕ B) → (A ⊕ B) → Prop :=
  Relation.TransGen (twoCausalStep P)

theorem twoCausalPrecedence_def {A B : Type*} [Preorder A] [Preorder B] (P : A → B → Prop) :
    twoCausalPrecedence P = Relation.TransGen (twoCausalStep P) := by rfl

@[grind =] theorem twoCausalPrecedence_iff_transGen {A B : Type*} [Preorder A] [Preorder B]
    {P : A → B → Prop} {x y : A ⊕ B} :
    twoCausalPrecedence P x y ↔ Relation.TransGen (twoCausalStep P) x y := Iff.rfl

/-- The order-extended closure $\overline{P} = {\le_A} \circ P \circ {\le_B}$ from $A$ to $B$,
holding at $(a, b)$ when $a \le a'$, $P(a', b')$, and $b' \le b$ for some $a' \in A$, $b' \in B$. -/
def commClosure {A B : Type*} [Preorder A] [Preorder B] (P : A → B → Prop) (a : A) (b : B) :
    Prop :=
  ∃ a' : A, ∃ b' : B, a ≤ a' ∧ P a' b' ∧ b' ≤ b

theorem commClosure_def {A B : Type*} [Preorder A] [Preorder B] (P : A → B → Prop) (a : A) (b : B) :
    commClosure P a b = (∃ a' : A, ∃ b' : B, a ≤ a' ∧ P a' b' ∧ b' ≤ b) := by rfl

@[grind =] theorem commClosure_iff {A B : Type*} [Preorder A] [Preorder B] {P : A → B → Prop}
    {a : A} {b : B} : commClosure P a b ↔ ∃ a' : A, ∃ b' : B, a ≤ a' ∧ P a' b' ∧ b' ≤ b := Iff.rfl

theorem commClosure_of_rel {A B : Type*} [Preorder A] [Preorder B] {P : A → B → Prop}
    {a : A} {b : B} (h : P a b) : commClosure P a b := ⟨a, b, le_rfl, h, le_rfl⟩

theorem commClosure_of_le_left {A B : Type*} [Preorder A] [Preorder B] {P : A → B → Prop}
    {a₁ a₂ : A} {b : B} (ha : a₁ ≤ a₂) (h : commClosure P a₂ b) : commClosure P a₁ b := by
  obtain ⟨a', b', ha', hP, hb'⟩ := h; exact ⟨a', b', ha.trans ha', hP, hb'⟩

theorem commClosure_of_le_right {A B : Type*} [Preorder A] [Preorder B] {P : A → B → Prop}
    {a : A} {b₁ b₂ : B} (h : commClosure P a b₁) (hb : b₁ ≤ b₂) : commClosure P a b₂ := by
  obtain ⟨a', b', ha', hP, hb'⟩ := h; exact ⟨a', b', ha', hP, hb'.trans hb⟩

@[simp] theorem commClosure_empty {A B : Type*} [Preorder A] [Preorder B] {a : A} {b : B} :
    ¬ commClosure (fun (_ : A) (_ : B) ↦ False) a b := fun ⟨_, _, _, h, _⟩ ↦ h

/-- `twoCausalPrecedence P` never relates `.inr b` to `.inl a`. -/
@[simp] theorem not_twoCausalPrecedence_inr_inl {A B : Type*} [Preorder A] [Preorder B]
    {P : A → B → Prop} {b : B} {a : A} : ¬ twoCausalPrecedence P (.inr b) (.inl a) := by
  intro h
  have haux {u v : A ⊕ B} (huv : twoCausalPrecedence P u v) :
      ∀ b₀ : B, u = .inr b₀ → ∃ b₁ : B, v = .inr b₁ := by
    induction huv with
    | @single z hs =>
      rintro b₀ rfl
      rcases z with a₁ | b₁
      · exact False.elim hs
      · exact ⟨b₁, rfl⟩
    | @tail w z _ hs ih =>
      intro b₀ hu
      obtain ⟨b₁, rfl⟩ := ih b₀ hu
      rcases z with a₂ | b₂
      · exact False.elim hs
      · exact ⟨b₂, rfl⟩
  obtain ⟨_, hcontra⟩ := haux h b rfl
  cases hcontra

/-- On `.inl A`, `twoCausalPrecedence P` coincides with the local strict order on $A$. -/
@[simp, grind =] theorem twoCausalPrecedence_inl_inl {A B : Type*} [Preorder A] [Preorder B]
    {P : A → B → Prop} {a a' : A} : twoCausalPrecedence P (.inl a) (.inl a') ↔ a < a' := by
  refine ⟨fun h ↦ ?_, fun h ↦ .single h⟩
  have haux {u v : A ⊕ B} (huv : twoCausalPrecedence P u v) :
      ∀ x y : A, u = .inl x → v = .inl y → x < y := by
    induction huv with
    | single hs => rintro x y rfl rfl; exact hs
    | @tail w _ _ hs ih =>
      rintro x y rfl rfl
      rcases w with a₁ | b₁
      · exact (ih x a₁ rfl rfl).trans hs
      · exact False.elim hs
  exact haux h a a' rfl rfl

/-- On `.inr B`, `twoCausalPrecedence P` coincides with the local strict order on $B$. -/
@[simp, grind =] theorem twoCausalPrecedence_inr_inr {A B : Type*} [Preorder A] [Preorder B]
    {P : A → B → Prop} {b b' : B} : twoCausalPrecedence P (.inr b) (.inr b') ↔ b < b' := by
  refine ⟨fun h ↦ ?_, fun h ↦ .single h⟩
  have haux {u v : A ⊕ B} (huv : twoCausalPrecedence P u v) :
      ∀ x y : B, u = .inr x → v = .inr y → x < y := by
    induction huv with
    | single hs => rintro x y rfl rfl; exact hs
    | @tail w _ hwz hs ih =>
      rintro x y rfl rfl
      rcases w with a₁ | b₁
      · exact False.elim (not_twoCausalPrecedence_inr_inl hwz)
      · exact (ih x b₁ rfl rfl).trans hs
  exact haux h b b' rfl rfl

/-- Cross-component `twoCausalPrecedence P (.inl a) (.inr b)` implies `commClosure P a b`. -/
theorem commClosure_of_twoCausalPrecedence {A B : Type*} [Preorder A] [Preorder B]
    {P : A → B → Prop} {a : A} {b : B} (h : twoCausalPrecedence P (.inl a) (.inr b)) :
    commClosure P a b := by
  have haux {u v : A ⊕ B} (huv : twoCausalPrecedence P u v) :
      ∀ (x : A) (y : B), u = .inl x → v = .inr y → commClosure P x y := by
    induction huv with
    | single hs => rintro x y rfl rfl; exact commClosure_of_rel hs
    | @tail w _ hwz hs ih =>
      rintro x y rfl rfl
      rcases w with a₁ | b₁
      · exact commClosure_of_le_left (le_of_lt (twoCausalPrecedence_inl_inl.mp hwz))
          (commClosure_of_rel hs)
      · exact commClosure_of_le_right (ih x b₁ rfl rfl) (le_of_lt hs)
  exact haux h a b rfl rfl

/-- On partial orders $A$ and $B$, cross-component causal precedence
`twoCausalPrecedence P (.inl a) (.inr b)` coincides with `commClosure P a b`. -/
@[simp, grind =] theorem twoCausalPrecedence_inl_inr_iff_commClosure {A B : Type*}
    [PartialOrder A] [PartialOrder B] {P : A → B → Prop} {a : A} {b : B} :
    twoCausalPrecedence P (.inl a) (.inr b) ↔ commClosure P a b := by
  refine ⟨commClosure_of_twoCausalPrecedence, ?_⟩
  rintro ⟨a', b', ha, hP, hb⟩
  have h₁ : twoCausalPrecedence P (.inl a) (.inr b') := by
    rcases eq_or_lt_of_le ha with rfl | hlt
    · exact .single hP
    · exact (Relation.TransGen.single (twoCausalStep_inl_inl.mpr hlt)).tail hP
  rcases eq_or_lt_of_le hb with rfl | hlt
  · exact h₁
  · exact h₁.tail (twoCausalStep_inr_inr.mpr hlt)

instance instStdIrreflTwoCausalPrecedence {A B : Type*} [Preorder A] [Preorder B]
    (P : A → B → Prop) : Std.Irrefl (twoCausalPrecedence P) where
  irrefl
    | .inl a, hx => lt_irrefl a (twoCausalPrecedence_inl_inl.mp hx)
    | .inr b, hx => lt_irrefl b (twoCausalPrecedence_inr_inr.mp hx)

/-- A relation $P : A \to B \to \mathrm{Prop}$ between preorders $A$ and $B$ is a *causal biorder*
if $P(a, b)$ and $P(c, d)$ imply $\mathrm{inl}\,a \rightarrow \mathrm{inr}\,d$ or
$\mathrm{inl}\,c \rightarrow \mathrm{inr}\,b$ under `twoCausalPrecedence P`. -/
def IsCausalBiorder {A B : Type*} [Preorder A] [Preorder B] (P : A → B → Prop) : Prop :=
  ∀ ⦃a c : A⦄ ⦃b d : B⦄, P a b → P c d →
    twoCausalPrecedence P (.inl a) (.inr d) ∨ twoCausalPrecedence P (.inl c) (.inr b)

theorem isCausalBiorder_def {A B : Type*} [Preorder A] [Preorder B] (P : A → B → Prop) :
    IsCausalBiorder P = ∀ ⦃a c : A⦄ ⦃b d : B⦄, P a b → P c d →
      twoCausalPrecedence P (.inl a) (.inr d) ∨ twoCausalPrecedence P (.inl c) (.inr b) := by rfl

@[grind =] theorem isCausalBiorder_iff {A B : Type*} [Preorder A] [Preorder B] {P : A → B → Prop} :
    IsCausalBiorder P ↔ ∀ ⦃a c : A⦄ ⦃b d : B⦄, P a b → P c d →
      twoCausalPrecedence P (.inl a) (.inr d) ∨ twoCausalPrecedence P (.inl c) (.inr b) := Iff.rfl

/-- On partial orders $A$ and $B$, `IsCausalBiorder P` is equivalent to the four-point
`commClosure` condition $P(a, b) \wedge P(c, d) \implies \overline{P}(a, d) \vee
\overline{P}(c, b)$. -/
theorem isCausalBiorder_iff_commClosure {A B : Type*} [PartialOrder A] [PartialOrder B]
    {P : A → B → Prop} :
    IsCausalBiorder P ↔
      ∀ ⦃a c : A⦄ ⦃b d : B⦄, P a b → P c d → commClosure P a d ∨ commClosure P c b := by
  simp only [isCausalBiorder_iff, twoCausalPrecedence_inl_inr_iff_commClosure]

/-- Two-process `Fin 2`-indexed carrier sending $0 \mapsto A$ and $1 \mapsto B$. -/
@[expose] def twoProcessCarrier (A B : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => A
  | ⟨_ + 1, _⟩ => B

instance instPreorderTwoProcessCarrier (A B : Type u) [Preorder A] [Preorder B] :
    ∀ i : Fin 2, Preorder (twoProcessCarrier A B i)
  | ⟨0, _⟩ => inferInstanceAs (Preorder A)
  | ⟨_ + 1, _⟩ => inferInstanceAs (Preorder B)

instance instPartialOrderTwoProcessCarrier (A B : Type u) [PartialOrder A] [PartialOrder B] :
    ∀ i : Fin 2, PartialOrder (twoProcessCarrier A B i)
  | ⟨0, _⟩ => inferInstanceAs (PartialOrder A)
  | ⟨_ + 1, _⟩ => inferInstanceAs (PartialOrder B)

instance instLinearOrderTwoProcessCarrier (A B : Type u) [LinearOrder A] [LinearOrder B] :
    ∀ i : Fin 2, LinearOrder (twoProcessCarrier A B i)
  | ⟨0, _⟩ => inferInstanceAs (LinearOrder A)
  | ⟨_ + 1, _⟩ => inferInstanceAs (LinearOrder B)

/-- One-way `Fin 2`-indexed communication family placing $P$ on $(0, 1)$ and `False` elsewhere. -/
def twoProcessRel {A B : Type u} (P : A → B → Prop) :
    ∀ i j : Fin 2, twoProcessCarrier A B i → twoProcessCarrier A B j → Prop
  | ⟨0, _⟩, ⟨0, _⟩ => fun _ _ ↦ False
  | ⟨0, _⟩, ⟨_ + 1, _⟩ => P
  | ⟨_ + 1, _⟩, _ => fun _ _ ↦ False

theorem twoProcessRel_zero_zero_eq {A B : Type u} (P : A → B → Prop) :
    twoProcessRel P 0 0 = fun _ _ ↦ False := by rfl

theorem twoProcessRel_zero_one_eq {A B : Type u} (P : A → B → Prop) :
    twoProcessRel P 0 1 = P := by rfl

theorem twoProcessRel_one_zero_eq {A B : Type u} (P : A → B → Prop) :
    twoProcessRel P 1 0 = fun _ _ ↦ False := by rfl

theorem twoProcessRel_one_one_eq {A B : Type u} (P : A → B → Prop) :
    twoProcessRel P 1 1 = fun _ _ ↦ False := by rfl

@[simp, grind =] theorem twoProcessRel_zero_one {A B : Type u} {P : A → B → Prop}
    {a : A} {b : B} : twoProcessRel P 0 1 a b ↔ P a b := Iff.rfl

@[simp] theorem not_twoProcessRel_zero_zero {A B : Type u} {P : A → B → Prop} {a a' : A} :
    ¬ twoProcessRel P 0 0 a a' := id

@[simp] theorem not_twoProcessRel_one_zero {A B : Type u} {P : A → B → Prop} {b : B} {a : A} :
    ¬ twoProcessRel P 1 0 b a := id

@[simp] theorem not_twoProcessRel_one_one {A B : Type u} {P : A → B → Prop} {b b' : B} :
    ¬ twoProcessRel P 1 1 b b' := id

/-- Any related pair under `twoProcessRel P` has indices $i = 0$ and $j = 1$. -/
theorem eq_zero_and_eq_one_of_twoProcessRel {A B : Type u} {P : A → B → Prop}
    {i j : Fin 2} {x : twoProcessCarrier A B i} {y : twoProcessCarrier A B j}
    (h : twoProcessRel P i j x y) : i = 0 ∧ j = 1 := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, hi, j, hj, x, y, h with
  | 0, _, 1, _, _, _, _ => exact ⟨rfl, rfl⟩

/-- Equivalence identifying $\Sigma i : \mathrm{Fin}\,2,\, \mathrm{twoProcessCarrier}\,A\,B\,i$
with $A \oplus B$. -/
def sigmaTwoProcessEquivSum (A B : Type u) :
    (Σ i : Fin 2, twoProcessCarrier A B i) ≃ A ⊕ B where
  toFun
    | ⟨⟨0, _⟩, a⟩ => .inl a
    | ⟨⟨_ + 1, _⟩, b⟩ => .inr b
  invFun
    | .inl a => ⟨0, a⟩
    | .inr b => ⟨1, b⟩
  left_inv
    | ⟨⟨0, _⟩, _⟩ => rfl
    | ⟨⟨0 + 1, _⟩, _⟩ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

@[simp] theorem sigmaTwoProcessEquivSum_mk_zero (A B : Type u) (a : A) :
    sigmaTwoProcessEquivSum A B ⟨0, a⟩ = .inl a := by rfl

@[simp] theorem sigmaTwoProcessEquivSum_mk_one (A B : Type u) (b : B) :
    sigmaTwoProcessEquivSum A B ⟨1, b⟩ = .inr b := by rfl

@[simp] theorem sigmaTwoProcessEquivSum_symm_inl (A B : Type u) (a : A) :
    (sigmaTwoProcessEquivSum A B).symm (.inl a) = ⟨0, a⟩ := by rfl

@[simp] theorem sigmaTwoProcessEquivSum_symm_inr (A B : Type u) (b : B) :
    (sigmaTwoProcessEquivSum A B).symm (.inr b) = ⟨1, b⟩ := by rfl

/-- `causalStep` for `(twoProcessCarrier A B, twoProcessRel P)` corresponds under
`sigmaTwoProcessEquivSum` to `twoCausalStep P`. -/
@[simp] theorem causalStep_twoProcessRel_iff {A B : Type u} [Preorder A] [Preorder B]
    {P : A → B → Prop} {p q : Σ i : Fin 2, twoProcessCarrier A B i} :
    causalStep (twoProcessCarrier A B) (twoProcessRel P) p q ↔
      twoCausalStep P (sigmaTwoProcessEquivSum A B p) (sigmaTwoProcessEquivSum A B q) := by
  rcases p with ⟨⟨i, hi⟩, x⟩; rcases q with ⟨⟨j, hj⟩, y⟩
  match i, hi, x, j, hj, y with
  | 0, _, _, 0, _, _ => exact causalStep_same_iff
  | 0, _, _, 1, _, _ => exact causalStep_ne_iff fun h ↦ by cases h
  | 1, _, _, 0, _, _ => rw [causalStep_ne_iff fun h ↦ by cases h]; exact Iff.rfl
  | 1, _, _, 1, _, _ => exact causalStep_same_iff

/-- `causalPrecedence` for `(twoProcessCarrier A B, twoProcessRel P)` corresponds under
`sigmaTwoProcessEquivSum` to `twoCausalPrecedence P`. -/
@[simp] theorem causalPrecedence_twoProcessRel_iff {A B : Type u} [Preorder A] [Preorder B]
    {P : A → B → Prop} {p q : Σ i : Fin 2, twoProcessCarrier A B i} :
    causalPrecedence (twoProcessCarrier A B) (twoProcessRel P) p q ↔
      twoCausalPrecedence P (sigmaTwoProcessEquivSum A B p) (sigmaTwoProcessEquivSum A B q) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | single hs => exact .single (causalStep_twoProcessRel_iff.mp hs)
    | tail _ hs ih => exact ih.tail (causalStep_twoProcessRel_iff.mp hs)
  · generalize hu : sigmaTwoProcessEquivSum A B p = u at h
    generalize hv : sigmaTwoProcessEquivSum A B q = v at h
    induction h generalizing p q with
    | single hs => subst hu hv; exact .single (causalStep_twoProcessRel_iff.mpr hs)
    | @tail y z _ hs ih =>
      subst hu hv
      let r := (sigmaTwoProcessEquivSum A B).symm y
      have hr : sigmaTwoProcessEquivSum A B r = y :=
        (sigmaTwoProcessEquivSum A B).apply_symm_apply y
      exact (ih rfl hr).tail (causalStep_twoProcessRel_iff.mpr (hr.symm ▸ hs))

end TwoPosetCausalAndClosure

end Papers.arxiv_2306_16888
