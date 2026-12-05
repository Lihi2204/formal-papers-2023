module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Estevan Muguerza, "A new approach on
   distributed systems: orderings and representability", arXiv:2306.16888 (v1),
   https://arxiv.org/abs/2306.16888. Original paper copyright (c) 2023 Asier Estevan Muguerza,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Order.Interval.Biorder
public import PaperLib.Order.Monotone.DebreuRepresentation
public import Papers.arxiv_2306_16888.Defs

/-!
# Multi-Process Communications, Line Topologies, and Process Representations (`arXiv:2306.16888v1`)

This module develops multi-process communication families, sequential line communications,
concrete finite benchmark posets, and numerical process-representation predicates for Sections 3
and 4 of Asier Estevan Muguerza, *A new approach on distributed systems: orderings and
representability* (`arXiv:2306.16888v1`), proved under standard Lean axioms:

1. **Distributed process families, trace refinement, and causal message ordering**: inter-process
   communication families (`IsProcessComm`), refinement of biorder traces by local process orders
   (`weakLeftTrace_commClosure_of_le`, `weakRightTrace_commClosure_of_le`), and causal ordering of
   messages (`IsCausalMessageOrder`, `IsCausalMessageFamily`).
2. **Line communications**: sequential channel topologies (`IsLineComm`) with automatic cycle
   freedom (`IsLineComm.irrefl_causalPrecedence`) and exact one-step and two-step causal
   characterizations (`IsLineComm.causalPrecedence_succ_iff`,
   `IsLineComm.causalPrecedence_add_two_iff`).
3. **Concrete finite benchmark posets**: the three-element poset `VeePoset` and the four-element
   poset `YPoset`.
4. **Distributed-system representation predicates**: glued process maps (`glueProcessMap`),
   Lamport clocks (`IsLamportClock`), weak and continuous weak process representations
   (`IsWeakProcessRep`, `IsContWeakProcessRep`), literal one-hop, strict, causal, and continuous
   causal representations (`IsLiteralOneHopProcessRep`, `IsStrictCausalProcessRep`,
   `IsCausalProcessRep`, `IsContCausalProcessRep`), and weak-inequality and vector clock
   representations (`IsWeakProcessRepLe`, `IsVectorProcessRep`, `IsContVectorProcessRep`).

## Main declarations

- `Papers.arxiv_2306_16888.IsProcessComm`,
  `Papers.arxiv_2306_16888.commClosure_imp_causalPrecedence`,
  `Papers.arxiv_2306_16888.weakLeftTrace_commClosure_of_le`,
  `Papers.arxiv_2306_16888.weakRightTrace_commClosure_of_le`,
  `Papers.arxiv_2306_16888.IsCausalMessageOrder`,
  `Papers.arxiv_2306_16888.IsCausalMessageFamily`, `Papers.arxiv_2306_16888.IsLineComm`,
  `Papers.arxiv_2306_16888.IsLineComm.irrefl_causalPrecedence`,
  `Papers.arxiv_2306_16888.IsLineComm.causalPrecedence_succ_iff`,
  `Papers.arxiv_2306_16888.IsLineComm.causalPrecedence_add_two_iff`.
- `Papers.arxiv_2306_16888.VeePoset`, `Papers.arxiv_2306_16888.YPoset`.
- `Papers.arxiv_2306_16888.glueProcessMap`, `Papers.arxiv_2306_16888.IsLamportClock`,
  `Papers.arxiv_2306_16888.IsWeakProcessRep`, `Papers.arxiv_2306_16888.IsContWeakProcessRep`,
  `Papers.arxiv_2306_16888.IsLiteralOneHopProcessRep`,
  `Papers.arxiv_2306_16888.IsStrictCausalProcessRep`,
  `Papers.arxiv_2306_16888.IsCausalProcessRep`,
  `Papers.arxiv_2306_16888.IsContCausalProcessRep`,
  `Papers.arxiv_2306_16888.IsWeakProcessRepLe`,
  `Papers.arxiv_2306_16888.IsVectorProcessRep`,
  `Papers.arxiv_2306_16888.IsContVectorProcessRep`.

## Source correspondence

Makes explicit the multi-process definitions and structural remarks of Sections 3 and 4 of
`arxiv.tex` (`arXiv:2306.16888v1`):
- Section 3 (`\label{Fcausalbi}`, lines 797--1167):
  `IsProcessComm`, `commClosure_imp_causalPrecedence`, `weakLeftTrace_commClosure_of_le`,
  `weakRightTrace_commClosure_of_le`, `IsCausalMessageOrder`, `IsCausalMessageFamily`,
  `IsLineComm`, `IsLineComm.le_index_of_causalPrecedence`, `IsLineComm.irrefl_causalPrecedence`,
  `IsLineComm.causalPrecedence_succ_iff`, `IsLineComm.causalPrecedence_add_two_iff`, `VeePoset`,
  `YPoset`.
- Section 4 (`\label{weakly}`, lines
  1194--1262): `glueProcessMap`, `IsLamportClock`, `IsWeakProcessRep`, `IsContWeakProcessRep`,
  `IsLiteralOneHopProcessRep`, `IsStrictCausalProcessRep`, `IsCausalProcessRep`,
  `IsContCausalProcessRep`, `IsWeakProcessRepLe`, `IsVectorProcessRep`, `IsContVectorProcessRep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16888

open Order

section ProcessFamiliesAndLineComm

universe u

/-- A family of relations $P_{ij} : X_i \to X_j \to \mathrm{Prop}$ is an *inter-process
communication family* (modeling the communications of a distributed system when each $X_i$ is
linearly ordered) if $P_{ii}$ is empty for all $i$ and $P_{ij}$ is a communication for all
$i \neq j$. -/
def IsProcessComm {ι : Type*} {X : ι → Type*} (P : ∀ i j : ι, X i → X j → Prop) : Prop :=
  (∀ i x y, ¬ P i i x y) ∧ ∀ i j, i ≠ j → IsCommunication (P i j)

theorem isProcessComm_def {ι : Type*} {X : ι → Type*} (P : ∀ i j : ι, X i → X j → Prop) :
    IsProcessComm P = ((∀ i x y, ¬ P i i x y) ∧ ∀ i j, i ≠ j → IsCommunication (P i j)) := by
  rfl

@[grind =] theorem isProcessComm_iff {ι : Type*} {X : ι → Type*}
    {P : ∀ i j : ι, X i → X j → Prop} :
    IsProcessComm P ↔ (∀ i x y, ¬ P i i x y) ∧ ∀ i j, i ≠ j → IsCommunication (P i j) := Iff.rfl

/-- Absence of self-process messages in an `IsProcessComm` family. -/
theorem IsProcessComm.irrefl_diag {ι : Type*} {X : ι → Type*} {P : ∀ i j : ι, X i → X j → Prop}
    (hP : IsProcessComm P) (i : ι) (x y : X i) : ¬ P i i x y := hP.1 i x y

/-- Extraction of `IsCommunication (P i j)` for $i \neq j$. -/
theorem IsProcessComm.isCommunication {ι : Type*} {X : ι → Type*}
    {P : ∀ i j : ι, X i → X j → Prop} (hP : IsProcessComm P) {i j : ι} (hij : i ≠ j) :
    IsCommunication (P i j) := hP.2 i j hij

/-- On partially ordered processes, `commClosure (P i j) x y` with $i \neq j$ implies causal
precedence $\langle i, x \rangle \rightarrow \langle j, y \rangle$. -/
theorem commClosure_imp_causalPrecedence {ι : Type*} {X : ι → Type*} [∀ i, PartialOrder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {i j : ι} (hij : i ≠ j) {x : X i} {y : X j}
    (h : commClosure (P i j) x y) : causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩ := by
  obtain ⟨x', y', hx, hP, hy⟩ := commClosure_iff.mp h
  have h₁ : causalPrecedence X P ⟨i, x⟩ ⟨j, y'⟩ := by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact causalPrecedence_of_comm hij hP
    · exact causalPrecedence_trans (causalPrecedence_of_lt hlt) (causalPrecedence_of_comm hij hP)
  rcases eq_or_lt_of_le hy with rfl | hlt
  · exact h₁
  · exact causalPrecedence_trans h₁ (causalPrecedence_of_lt hlt)

/-- The preorder on $A$ refines the weak left trace of `commClosure Q` for any relation
$Q : A \to B \to \mathrm{Prop}$. -/
theorem weakLeftTrace_commClosure_of_le {A B : Type*} [Preorder A] [Preorder B]
    (Q : A → B → Prop) {x y : A} (hxy : x ≤ y) : weakLeftTrace (commClosure Q) x y :=
  weakLeftTrace_iff_forall.mpr fun _ hb ↦ commClosure_of_le_left hxy hb

/-- The preorder on $B$ refines the weak right trace of `commClosure Q` for any relation
$Q : A \to B \to \mathrm{Prop}$. -/
theorem weakRightTrace_commClosure_of_le {A B : Type*} [Preorder A] [Preorder B]
    (Q : A → B → Prop) {x y : B} (hxy : x ≤ y) : weakRightTrace (commClosure Q) x y :=
  weakRightTrace_iff_forall.mpr fun _ ha ↦ commClosure_of_le_right ha hxy

/-- *Causal ordering of messages* for a relation $P : A \to B \to \mathrm{Prop}$: if $P(a_1, b_1)$,
$P(a_2, b_2)$, and $a_1 < a_2$, then $b_1 < b_2$. -/
def IsCausalMessageOrder {A B : Type*} [Preorder A] [Preorder B] (P : A → B → Prop) : Prop :=
  ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄, P a₁ b₁ → P a₂ b₂ → a₁ < a₂ → b₁ < b₂

theorem isCausalMessageOrder_def {A B : Type*} [Preorder A] [Preorder B] (P : A → B → Prop) :
    IsCausalMessageOrder P = ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄, P a₁ b₁ → P a₂ b₂ → a₁ < a₂ → b₁ < b₂ :=
  by rfl

@[grind =] theorem isCausalMessageOrder_iff {A B : Type*} [Preorder A] [Preorder B]
    {P : A → B → Prop} :
    IsCausalMessageOrder P ↔ ∀ ⦃a₁ a₂ : A⦄ ⦃b₁ b₂ : B⦄, P a₁ b₁ → P a₂ b₂ → a₁ < a₂ → b₁ < b₂ :=
  Iff.rfl

/-- The empty relation trivially satisfies causal ordering of messages. -/
@[simp] theorem isCausalMessageOrder_empty {A B : Type*} [Preorder A] [Preorder B] :
    IsCausalMessageOrder (fun (_ : A) (_ : B) ↦ False) :=
  fun _ _ _ _ h ↦ False.elim h

/-- Family-level causal ordering of messages across all distinct pairs of processes $i \neq j$. -/
def IsCausalMessageFamily {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) : Prop :=
  ∀ i j, i ≠ j → IsCausalMessageOrder (P i j)

theorem isCausalMessageFamily_def {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) :
    IsCausalMessageFamily P = ∀ i j, i ≠ j → IsCausalMessageOrder (P i j) := by rfl

@[grind =] theorem isCausalMessageFamily_iff {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} :
    IsCausalMessageFamily P ↔ ∀ i j, i ≠ j → IsCausalMessageOrder (P i j) := Iff.rfl

/-- A `Fin n`-indexed family $P$ is a *line communication* if $P_{ij}$ is empty whenever
$(i : \mathbb{N}) + 1 \neq (j : \mathbb{N})$, so messages pass only from process $i$ to process
$i + 1$. -/
def IsLineComm {n : ℕ} {X : Fin n → Type*} (P : ∀ i j : Fin n, X i → X j → Prop) : Prop :=
  (∀ i x y, ¬ P i i x y) ∧ ∀ i j : Fin n, i ≠ j → (i : ℕ) + 1 ≠ (j : ℕ) → ∀ x y, ¬ P i j x y

theorem isLineComm_def {n : ℕ} {X : Fin n → Type*} (P : ∀ i j : Fin n, X i → X j → Prop) :
    IsLineComm P = ((∀ i x y, ¬ P i i x y) ∧
      ∀ i j : Fin n, i ≠ j → (i : ℕ) + 1 ≠ (j : ℕ) → ∀ x y, ¬ P i j x y) := by rfl

@[grind =] theorem isLineComm_iff {n : ℕ} {X : Fin n → Type*}
    {P : ∀ i j : Fin n, X i → X j → Prop} :
    IsLineComm P ↔ (∀ i x y, ¬ P i i x y) ∧
      ∀ i j : Fin n, i ≠ j → (i : ℕ) + 1 ≠ (j : ℕ) → ∀ x y, ¬ P i j x y := Iff.rfl

/-- `IsLineComm P` holds if and only if every message pair $P_{ij}(x, y)$ satisfies
$(i : \mathbb{N}) + 1 = (j : \mathbb{N})$. -/
theorem isLineComm_iff_forall_imp_succ {n : ℕ} {X : Fin n → Type*}
    {P : ∀ i j : Fin n, X i → X j → Prop} :
    IsLineComm P ↔ ∀ (i j : Fin n) (x : X i) (y : X j), P i j x y → (i : ℕ) + 1 = (j : ℕ) := by
  refine ⟨fun ⟨hd, hne⟩ i j x y hP ↦ ?_, fun h ↦ ⟨fun i x y hP ↦ ?_, fun i j _ hsucc x y hP ↦
    hsucc (h i j x y hP)⟩⟩
  · by_cases hij : i = j
    · subst hij; exact False.elim (hd i x y hP)
    · exact Classical.byContradiction fun hsucc ↦ hne i j hij hsucc x y hP
  · have := h i i x y hP; omega

/-- Under `IsLineComm P`, every single causal step is either within the same process or advances
the process index by $1$. -/
theorem IsLineComm.index_eq_or_succ_of_causalStep {n : ℕ} {X : Fin n → Type*}
    [∀ i, Preorder (X i)] {P : ∀ i j : Fin n, X i → X j → Prop} (hL : IsLineComm P)
    {p q : Σ i, X i} (h : causalStep X P p q) :
    p.1 = q.1 ∨ (p.1 : ℕ) + 1 = (q.1 : ℕ) :=
  (causalStep_iff.mp h).elim (fun ⟨heq, _⟩ ↦ Or.inl heq)
    (fun ⟨_, hP⟩ ↦ Or.inr (isLineComm_iff_forall_imp_succ.mp hL p.1 q.1 p.2 q.2 hP))

/-- Under `IsLineComm P`, causal precedence is nondecreasing in the process index. -/
theorem IsLineComm.le_index_of_causalPrecedence {n : ℕ} {X : Fin n → Type*}
    [∀ i, Preorder (X i)] {P : ∀ i j : Fin n, X i → X j → Prop} (hL : IsLineComm P)
    {p q : Σ i, X i} (h : causalPrecedence X P p q) : p.1 ≤ q.1 := by
  rw [causalPrecedence_iff_transGen] at h
  induction h with
  | single hs =>
    rcases hL.index_eq_or_succ_of_causalStep hs with heq | hsucc
    · exact le_of_eq heq
    · exact Fin.le_def.mpr (by omega)
  | tail _ hs ih =>
    rcases hL.index_eq_or_succ_of_causalStep hs with heq | hsucc
    · exact ih.trans (le_of_eq heq)
    · exact ih.trans (Fin.le_def.mpr (by omega))

/-- Under `IsLineComm P`, causal precedence within a single process $X_i$ coincides with the local
strict order $x < y$. -/
theorem IsLineComm.causalPrecedence_same_iff {n : ℕ} {X : Fin n → Type*}
    [∀ i, Preorder (X i)] {P : ∀ i j : Fin n, X i → X j → Prop} (hL : IsLineComm P)
    {i : Fin n} {x y : X i} : causalPrecedence X P ⟨i, x⟩ ⟨i, y⟩ ↔ x < y := by
  refine ⟨fun h ↦ ?_, causalPrecedence_of_lt⟩
  rw [causalPrecedence_iff_transGen] at h
  have haux {u v : Σ k, X k} (huv : Relation.TransGen (causalStep X P) u v) :
      ∀ (k : Fin n) (a b : X k), u = ⟨k, a⟩ → v = ⟨k, b⟩ → a < b := by
    induction huv with
    | single hs => intro k a b hu hv; subst hu hv; exact causalStep_same_iff.mp hs
    | @tail w _ hwz hs ih =>
      intro k a b hu hz; subst hu hz
      have hkw : k ≤ w.1 :=
        hL.le_index_of_causalPrecedence (causalPrecedence_iff_transGen.mpr hwz)
      rcases w with ⟨j, w₂⟩
      rcases hL.index_eq_or_succ_of_causalStep hs with hjk | hsucc
      · dsimp at hjk; cases hjk
        exact (ih k a w₂ rfl rfl).trans (causalStep_same_iff.mp hs)
      · have hle : (k : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hkw
        dsimp at hsucc; omega
  exact haux h i x y rfl rfl

/-- Every line communication `IsLineComm P` has irreflexive (deadlock-free) causal precedence. -/
theorem IsLineComm.irrefl_causalPrecedence {n : ℕ} {X : Fin n → Type*}
    [∀ i, Preorder (X i)] {P : ∀ i j : Fin n, X i → X j → Prop} (hL : IsLineComm P) :
    Std.Irrefl (causalPrecedence X P) where
  irrefl | ⟨_, x⟩, hx => lt_irrefl x (hL.causalPrecedence_same_iff.mp hx)

/-- **Adjacent-process restriction for line communications**: for $(i : \mathbb{N}) + 1 =
(j : \mathbb{N})$, causal precedence $\langle i, x \rangle \rightarrow \langle j, y \rangle$ holds
if and only if `commClosure (P i j) x y` holds. -/
theorem IsLineComm.causalPrecedence_succ_iff {n : ℕ} {X : Fin n → Type*}
    [∀ i, PartialOrder (X i)] {P : ∀ i j : Fin n, X i → X j → Prop} (hL : IsLineComm P)
    {i j : Fin n} (hij : (i : ℕ) + 1 = (j : ℕ)) {x : X i} {y : X j} :
    causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩ ↔ commClosure (P i j) x y := by
  have hne : i ≠ j := fun h ↦ by subst h; omega
  refine ⟨fun h ↦ ?_, commClosure_imp_causalPrecedence hne⟩
  rw [causalPrecedence_iff_transGen] at h
  have haux {u v : Σ k, X k} (huv : Relation.TransGen (causalStep X P) u v) :
      ∀ (a b : Fin n) (_ : (a : ℕ) + 1 = (b : ℕ)) (xa : X a) (yb : X b),
        u = ⟨a, xa⟩ → v = ⟨b, yb⟩ → commClosure (P a b) xa yb := by
    induction huv with
    | single hs =>
      intro a b hab xa yb hu hv; subst hu hv
      have hab_ne : a ≠ b := fun h ↦ by subst h; omega
      exact commClosure_of_rel ((causalStep_ne_iff hab_ne).mp hs)
    | @tail w _ hwz hs ih =>
      intro a b hab xa yb hu hz; subst hu hz
      have haw : (a : ℕ) ≤ (w.1 : ℕ) := Fin.le_def.mp
        (hL.le_index_of_causalPrecedence (causalPrecedence_iff_transGen.mpr hwz))
      rcases w with ⟨m, wm⟩
      rcases hL.index_eq_or_succ_of_causalStep hs with hmb | hsucc
      · dsimp at hmb; cases hmb
        exact commClosure_of_le_right (ih a _ hab xa wm rfl rfl)
          (le_of_lt (causalStep_same_iff.mp hs))
      · dsimp at haw hsucc
        have ham : m = a := Fin.ext (by omega)
        cases ham
        have hab_ne : a ≠ b := fun h ↦ by subst h; omega
        exact commClosure_of_le_left
          (le_of_lt (hL.causalPrecedence_same_iff.mp (causalPrecedence_iff_transGen.mpr hwz)))
          (commClosure_of_rel ((causalStep_ne_iff hab_ne).mp hs))
  exact haux h i j hij x y rfl rfl

/-- **Two-step restriction for line communications**: when $(i : \mathbb{N}) + 1 = (j : \mathbb{N})$
and $(j : \mathbb{N}) + 1 = (k : \mathbb{N})$, causal precedence
$\langle i, x \rangle \rightarrow \langle k, z \rangle$ holds if and only if there exists
$y \in X_j$ with `commClosure (P i j) x y` and `commClosure (P j k) y z`. -/
theorem IsLineComm.causalPrecedence_add_two_iff {n : ℕ} {X : Fin n → Type*}
    [∀ i, PartialOrder (X i)] {P : ∀ i j : Fin n, X i → X j → Prop} (hL : IsLineComm P)
    {i j k : Fin n} (hij : (i : ℕ) + 1 = (j : ℕ)) (hjk : (j : ℕ) + 1 = (k : ℕ))
    {x : X i} {z : X k} :
    causalPrecedence X P ⟨i, x⟩ ⟨k, z⟩ ↔
      ∃ y : X j, commClosure (P i j) x y ∧ commClosure (P j k) y z := by
  refine ⟨fun h ↦ ?_, fun ⟨y, hxy, hyz⟩ ↦ causalPrecedence_trans
    ((hL.causalPrecedence_succ_iff hij).mpr hxy) ((hL.causalPrecedence_succ_iff hjk).mpr hyz)⟩
  rw [causalPrecedence_iff_transGen] at h
  have haux {u v : Σ m, X m} (huv : Relation.TransGen (causalStep X P) u v) :
      ∀ (xa : X i) (zc : X k), u = ⟨i, xa⟩ → v = ⟨k, zc⟩ →
        ∃ y : X j, commClosure (P i j) xa y ∧ commClosure (P j k) y zc := by
    induction huv with
    | single hs =>
      intro xa zc hu hv; subst hu hv
      rcases hL.index_eq_or_succ_of_causalStep hs with heq | hsucc
      · have := congrArg Fin.val heq; dsimp at this; omega
      · dsimp at hsucc; omega
    | @tail w _ hwz hs ih =>
      intro xa zc hu hz; subst hu hz
      have hiw : (i : ℕ) ≤ (w.1 : ℕ) := Fin.le_def.mp
        (hL.le_index_of_causalPrecedence (causalPrecedence_iff_transGen.mpr hwz))
      rcases w with ⟨m, wm⟩
      rcases hL.index_eq_or_succ_of_causalStep hs with hmk | hsucc
      · dsimp at hmk; cases hmk
        obtain ⟨y, hxy, hyw⟩ := ih xa wm rfl rfl
        exact ⟨y, hxy, commClosure_of_le_right hyw (le_of_lt (causalStep_same_iff.mp hs))⟩
      · dsimp at hiw hsucc
        have hmj : m = j := Fin.ext (by omega)
        cases hmj
        have hjk_ne : j ≠ k := fun h ↦ by subst h; omega
        exact ⟨wm, (hL.causalPrecedence_succ_iff hij).mp (causalPrecedence_iff_transGen.mpr hwz),
          commClosure_of_rel ((causalStep_ne_iff hjk_ne).mp hs)⟩
  exact haux h x z rfl rfl

/-- `twoProcessRel P` is a line communication on `Fin 2`. -/
theorem isLineComm_twoProcessRel {A B : Type u} (P : A → B → Prop) :
    IsLineComm (twoProcessRel P) := by
  rw [isLineComm_iff_forall_imp_succ]
  intro i j x y hP
  obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_one_of_twoProcessRel hP
  rfl

private lemma finTwo_cases_idx (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

/-- `twoProcessRel P` is a process communication family if and only if $P$ is a communication. -/
@[simp, grind =] theorem isProcessComm_twoProcessRel_iff {A B : Type u} {P : A → B → Prop} :
    IsProcessComm (twoProcessRel P) ↔ IsCommunication P := by
  refine ⟨fun h ↦ twoProcessRel_zero_one_eq P ▸ h.isCommunication (i := 0) (j := 1) (by decide),
    fun hP ↦ ⟨?_, ?_⟩⟩
  · intro i x y
    rcases finTwo_cases_idx i with rfl | rfl
    · exact not_twoProcessRel_zero_zero
    · exact not_twoProcessRel_one_one
  · intro i j hij
    rcases finTwo_cases_idx i with rfl | rfl <;> rcases finTwo_cases_idx j with rfl | rfl
    · exact False.elim (hij rfl)
    · rwa [twoProcessRel_zero_one_eq]
    · rw [twoProcessRel_one_zero_eq]; exact isCommunication_empty
    · exact False.elim (hij rfl)

/-- `twoProcessRel P` satisfies family-level causal message ordering if and only if $P$ satisfies
`IsCausalMessageOrder`. -/
@[simp, grind =] theorem isCausalMessageFamily_twoProcessRel_iff {A B : Type u}
    [Preorder A] [Preorder B] {P : A → B → Prop} :
    IsCausalMessageFamily (twoProcessRel P) ↔ IsCausalMessageOrder P := by
  refine ⟨fun h ↦ twoProcessRel_zero_one_eq P ▸ h 0 1 (by decide), fun hP ↦ ?_⟩
  intro i j hij
  rcases finTwo_cases_idx i with rfl | rfl <;> rcases finTwo_cases_idx j with rfl | rfl
  · exact False.elim (hij rfl)
  · rwa [twoProcessRel_zero_one_eq]
  · rw [twoProcessRel_one_zero_eq]; exact isCausalMessageOrder_empty
  · exact False.elim (hij rfl)

end ProcessFamiliesAndLineComm

section BenchmarkPosets

/-- Three-element V-shaped poset $\{a_1, a_2, a_3\}$ with maximal element `top` ($a_1$) above two
incomparable minimal elements `left` ($a_2$) and `right` ($a_3$). -/
inductive VeePoset : Type
  /-- Unique maximal element $a_1$. -/
  | top
  /-- Left minimal element $a_2$. -/
  | left
  /-- Right minimal element $a_3$. -/
  | right
  deriving DecidableEq

/-- `PartialOrder` on `VeePoset` given by $x \le y \leftrightarrow x = y \vee y = \mathrm{top}$. -/
instance instPartialOrderVeePoset : PartialOrder VeePoset where
  le x y := x = y ∨ y = .top
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hyz with rfl | rfl
    · exact hxy
    · exact Or.inr rfl
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | rfl
    · rfl
    · exact hyx.elim Eq.symm id

/-- Weak order characterization on `VeePoset`. -/
@[simp, grind =] theorem veePoset_le_iff {x y : VeePoset} : x ≤ y ↔ x = y ∨ y = .top := Iff.rfl

/-- Strict order characterization on `VeePoset`. -/
@[simp, grind =] theorem veePoset_lt_iff {x y : VeePoset} : x < y ↔ x ≠ .top ∧ y = .top := by
  rw [lt_iff_le_not_ge, veePoset_le_iff, veePoset_le_iff]
  cases x <;> cases y <;> decide

/-- `DecidableLE` instance for `VeePoset`. -/
instance instDecidableLEVeePoset : DecidableLE VeePoset :=
  fun x y ↦ decidable_of_iff' (x = y ∨ y = .top) veePoset_le_iff

/-- `DecidableLT` instance for `VeePoset`. -/
instance instDecidableLTVeePoset : DecidableLT VeePoset :=
  fun x y ↦ decidable_of_iff' (x ≠ .top ∧ y = .top) veePoset_lt_iff

/-- `Finite` instance for `VeePoset`. -/
instance instFiniteVeePoset : Finite VeePoset :=
  Finite.of_injective (fun | .top => (0 : Fin 3) | .left => 1 | .right => 2)
    (fun x y h ↦ by cases x <;> cases y <;> cases h <;> rfl)

/-- Four-element Y-shaped poset $X = \{a, b, c, d\}$ ordered by $c \le b \le a$ and $b \le d$,
with $a$ and $d$ incomparable. -/
inductive YPoset : Type
  /-- Left maximal element $a$. -/
  | a
  /-- Middle branching element $b$. -/
  | b
  /-- Unique minimum element $c$. -/
  | c
  /-- Right maximal element $d$. -/
  | d
  deriving DecidableEq

/-- `PartialOrder` on `YPoset` implementing $c < b < a$ and $b < d$. -/
instance instPartialOrderYPoset : PartialOrder YPoset where
  le x y := x = y ∨ x = .c ∨ (x = .b ∧ (y = .a ∨ y = .d))
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all

/-- Weak order characterization on `YPoset`. -/
@[simp, grind =] theorem yPoset_le_iff {x y : YPoset} :
    x ≤ y ↔ x = y ∨ x = .c ∨ (x = .b ∧ (y = .a ∨ y = .d)) := Iff.rfl

/-- Strict order characterization on `YPoset`. -/
@[simp, grind =] theorem yPoset_lt_iff {x y : YPoset} :
    x < y ↔ (x = .c ∧ y ≠ .c) ∨ (x = .b ∧ (y = .a ∨ y = .d)) := by
  rw [lt_iff_le_not_ge, yPoset_le_iff, yPoset_le_iff]
  cases x <;> cases y <;> decide

/-- `DecidableLE` instance for `YPoset`. -/
instance instDecidableLEYPoset : DecidableLE YPoset :=
  fun x y ↦ decidable_of_iff' (x = y ∨ x = .c ∨ (x = .b ∧ (y = .a ∨ y = .d))) yPoset_le_iff

/-- `DecidableLT` instance for `YPoset`. -/
instance instDecidableLTYPoset : DecidableLT YPoset :=
  fun x y ↦ decidable_of_iff' ((x = .c ∧ y ≠ .c) ∨ (x = .b ∧ (y = .a ∨ y = .d))) yPoset_lt_iff

/-- `Finite` instance for `YPoset`. -/
instance instFiniteYPoset : Finite YPoset :=
  Finite.of_injective (fun | .a => (0 : Fin 4) | .b => 1 | .c => 2 | .d => 3)
    (fun x y h ↦ by cases x <;> cases y <;> cases h <;> rfl)

end BenchmarkPosets

section ProcessRepresentations

/-- Glues a process-indexed family of real-valued functions $u_i : X_i \to \mathbb{R}$ into a
single function on the disjoint union $\Sigma i,\, X_i$. -/
def glueProcessMap {ι : Type*} {X : ι → Type*} (u : ∀ i : ι, X i → ℝ) (p : Σ i, X i) : ℝ :=
  u p.1 p.2

theorem glueProcessMap_def {ι : Type*} {X : ι → Type*} (u : ∀ i : ι, X i → ℝ) (p : Σ i, X i) :
    glueProcessMap u p = u p.1 p.2 := by rfl

/-- Evaluation of `glueProcessMap` at $\langle i, x \rangle$. -/
@[simp, grind =] theorem glueProcessMap_mk {ι : Type*} {X : ι → Type*}
    (u : ∀ i : ι, X i → ℝ) (i : ι) (x : X i) :
    glueProcessMap u ⟨i, x⟩ = u i x := by rfl

/-- A function $c : (\Sigma i,\, X_i) \to \mathbb{R}$ is a *Lamport clock* for $(X, P)$ if strict
causal precedence $p \rightarrow q$ implies $c(p) < c(q)$. -/
def IsLamportClock {ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (c : (Σ i, X i) → ℝ) : Prop :=
  ∀ ⦃p q : Σ i, X i⦄, causalPrecedence X P p q → c p < c q

theorem isLamportClock_def {ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (c : (Σ i, X i) → ℝ) :
    IsLamportClock X P c = ∀ ⦃p q : Σ i, X i⦄, causalPrecedence X P p q → c p < c q := by rfl

@[grind =] theorem isLamportClock_iff {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {c : (Σ i, X i) → ℝ} :
    IsLamportClock X P c ↔ ∀ ⦃p q : Σ i, X i⦄, causalPrecedence X P p q → c p < c q := Iff.rfl

/-- A process-indexed family $u_i : X_i \to \mathbb{R}$ is a *weak representation* of $(X, P)$ if
each $u_i$ represents the local preorder on $X_i$ and $x_i \mathrel{\overline{P}_{ij}} x_j$
implies $u_i(x_i) < u_j(x_j)$ for all $i \neq j$. -/
def IsWeakProcessRep {ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (u : ∀ i : ι, X i → ℝ) : Prop :=
  (∀ i : ι, RepresentsTotalPreorder (· ≤ · : X i → X i → Prop) (u i)) ∧
    ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃x : X i⦄ ⦃y : X j⦄, commClosure (P i j) x y → u i x < u j y

theorem isWeakProcessRep_def {ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (u : ∀ i : ι, X i → ℝ) :
    IsWeakProcessRep X P u =
      ((∀ i : ι, RepresentsTotalPreorder (· ≤ · : X i → X i → Prop) (u i)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃x : X i⦄ ⦃y : X j⦄, commClosure (P i j) x y → u i x < u j y) :=
  by rfl

@[grind =] theorem isWeakProcessRep_iff {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {u : ∀ i : ι, X i → ℝ} :
    IsWeakProcessRep X P u ↔
      (∀ i : ι, RepresentsTotalPreorder (· ≤ · : X i → X i → Prop) (u i)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃x : X i⦄ ⦃y : X j⦄, commClosure (P i j) x y → u i x < u j y :=
  Iff.rfl

/-- A *continuous weak representation* of $(X, P)$ is a weak representation $u_i : X_i \to
\mathbb{R}$ in which every component $u_i$ is continuous. -/
def IsContWeakProcessRep {ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    [∀ i, TopologicalSpace (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    (u : ∀ i : ι, X i → ℝ) : Prop :=
  IsWeakProcessRep X P u ∧ ∀ i : ι, Continuous (u i)

theorem isContWeakProcessRep_def {ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    [∀ i, TopologicalSpace (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    (u : ∀ i : ι, X i → ℝ) :
    IsContWeakProcessRep X P u = (IsWeakProcessRep X P u ∧ ∀ i : ι, Continuous (u i)) := by rfl

@[grind =] theorem isContWeakProcessRep_iff {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    [∀ i, TopologicalSpace (X i)] {P : ∀ i j : ι, X i → X j → Prop} {u : ∀ i : ι, X i → ℝ} :
    IsContWeakProcessRep X P u ↔ IsWeakProcessRep X P u ∧ ∀ i : ι, Continuous (u i) := Iff.rfl

/-- Literal one-hop representation condition testing single-step closures
$x_i \mathrel{\overline{P}_{ij}} x_j \leftrightarrow \forall k,\, u_i^k(x_i) < u_j^k(x_j)$
across distinct processes $i \neq j$. -/
def IsLiteralOneHopProcessRep {κ ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (u : κ → ∀ i : ι, X i → ℝ) : Prop :=
  (∀ k : κ, IsWeakProcessRep X P (u k)) ∧
    ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x : X i) (y : X j),
      commClosure (P i j) x y ↔ ∀ k : κ, u k i x < u k j y

theorem isLiteralOneHopProcessRep_def {κ ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (u : κ → ∀ i : ι, X i → ℝ) :
    IsLiteralOneHopProcessRep X P u =
      ((∀ k : κ, IsWeakProcessRep X P (u k)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x : X i) (y : X j),
          commClosure (P i j) x y ↔ ∀ k : κ, u k i x < u k j y) := by rfl

@[grind =] theorem isLiteralOneHopProcessRep_iff {κ ι : Type*} {X : ι → Type*}
    [∀ i, Preorder (X i)] {P : ∀ i j : ι, X i → X j → Prop} {u : κ → ∀ i : ι, X i → ℝ} :
    IsLiteralOneHopProcessRep X P u ↔
      (∀ k : κ, IsWeakProcessRep X P (u k)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x : X i) (y : X j),
          commClosure (P i j) x y ↔ ∀ k : κ, u k i x < u k j y := Iff.rfl

/-- Strict-inequality inter-process causal representation: a family of weak representations $u^k$
satisfying $\langle i, x \rangle \rightarrow \langle j, y \rangle \leftrightarrow
\forall k,\, u_i^k(x) < u_j^k(y)$ for all $i \neq j$. -/
def IsStrictCausalProcessRep {κ ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (u : κ → ∀ i : ι, X i → ℝ) : Prop :=
  (∀ k : κ, IsWeakProcessRep X P (u k)) ∧
    ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x : X i) (y : X j),
      causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩ ↔ ∀ k : κ, u k i x < u k j y

theorem isStrictCausalProcessRep_def {κ ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (u : κ → ∀ i : ι, X i → ℝ) :
    IsStrictCausalProcessRep X P u =
      ((∀ k : κ, IsWeakProcessRep X P (u k)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x : X i) (y : X j),
          causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩ ↔ ∀ k : κ, u k i x < u k j y) := by rfl

@[grind =] theorem isStrictCausalProcessRep_iff {κ ι : Type*} {X : ι → Type*}
    [∀ i, Preorder (X i)] {P : ∀ i j : ι, X i → X j → Prop} {u : κ → ∀ i : ι, X i → ℝ} :
    IsStrictCausalProcessRep X P u ↔
      (∀ k : κ, IsWeakProcessRep X P (u k)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x : X i) (y : X j),
          causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩ ↔ ∀ k : κ, u k i x < u k j y := Iff.rfl

/-- Richter--Peleg-compatible causal representation of $(X, P)$: a nonempty family of weak
representations $u^k$ satisfying $\langle i, x \rangle \rightarrow \langle j, y \rangle
\leftrightarrow \forall k,\, u_i^k(x) \le u_j^k(y)$ for all $i \neq j$. -/
def IsCausalProcessRep {κ ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (u : κ → ∀ i : ι, X i → ℝ) : Prop :=
  Nonempty κ ∧ (∀ k : κ, IsWeakProcessRep X P (u k)) ∧
    ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x : X i) (y : X j),
      causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩ ↔ ∀ k : κ, u k i x ≤ u k j y

theorem isCausalProcessRep_def {κ ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (u : κ → ∀ i : ι, X i → ℝ) :
    IsCausalProcessRep X P u =
      (Nonempty κ ∧ (∀ k : κ, IsWeakProcessRep X P (u k)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x : X i) (y : X j),
          causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩ ↔ ∀ k : κ, u k i x ≤ u k j y) := by rfl

@[grind =] theorem isCausalProcessRep_iff {κ ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {u : κ → ∀ i : ι, X i → ℝ} :
    IsCausalProcessRep X P u ↔
      Nonempty κ ∧ (∀ k : κ, IsWeakProcessRep X P (u k)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x : X i) (y : X j),
          causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩ ↔ ∀ k : κ, u k i x ≤ u k j y := Iff.rfl

/-- Continuous causal representation of $(X, P)$: an `IsCausalProcessRep` family in which every
component function $u_i^k : X_i \to \mathbb{R}$ is continuous. -/
def IsContCausalProcessRep {κ ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    [∀ i, TopologicalSpace (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    (u : κ → ∀ i : ι, X i → ℝ) : Prop :=
  IsCausalProcessRep X P u ∧ ∀ (k : κ) (i : ι), Continuous (u k i)

theorem isContCausalProcessRep_def {κ ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    [∀ i, TopologicalSpace (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    (u : κ → ∀ i : ι, X i → ℝ) :
    IsContCausalProcessRep X P u =
      (IsCausalProcessRep X P u ∧ ∀ (k : κ) (i : ι), Continuous (u k i)) := by rfl

@[grind =] theorem isContCausalProcessRep_iff {κ ι : Type*} {X : ι → Type*}
    [∀ i, Preorder (X i)] [∀ i, TopologicalSpace (X i)] {P : ∀ i j : ι, X i → X j → Prop}
    {u : κ → ∀ i : ι, X i → ℝ} :
    IsContCausalProcessRep X P u ↔
      IsCausalProcessRep X P u ∧ ∀ (k : κ) (i : ι), Continuous (u k i) := Iff.rfl

/-- Weak representation with respect to $\le$: each $u_i$ represents the local preorder on $X_i$
and $x_i \mathrel{\overline{P}_{ij}} x_j$ implies $u_i(x_i) \le u_j(x_j)$ for all $i \neq j$. -/
def IsWeakProcessRepLe {ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (u : ∀ i : ι, X i → ℝ) : Prop :=
  (∀ i : ι, RepresentsTotalPreorder (· ≤ · : X i → X i → Prop) (u i)) ∧
    ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃x : X i⦄ ⦃y : X j⦄, commClosure (P i j) x y → u i x ≤ u j y

theorem isWeakProcessRepLe_def {ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (u : ∀ i : ι, X i → ℝ) :
    IsWeakProcessRepLe X P u =
      ((∀ i : ι, RepresentsTotalPreorder (· ≤ · : X i → X i → Prop) (u i)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃x : X i⦄ ⦃y : X j⦄, commClosure (P i j) x y → u i x ≤ u j y) :=
  by rfl

@[grind =] theorem isWeakProcessRepLe_iff {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {u : ∀ i : ι, X i → ℝ} :
    IsWeakProcessRepLe X P u ↔
      (∀ i : ι, RepresentsTotalPreorder (· ≤ · : X i → X i → Prop) (u i)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃x : X i⦄ ⦃y : X j⦄, commClosure (P i j) x y → u i x ≤ u j y :=
  Iff.rfl

/-- Vector clock representation of $(X, P)$: a nonempty family of $\le$-weak representations $u^k$
such that for all $i \neq j$, $\langle i, x \rangle \rightarrow \langle j, y \rangle$ holds if and
only if $u_i^k(x) \le u_j^k(y)$ for all $k$ and $u_i^l(x) < u_j^l(y)$ for some $l$. -/
def IsVectorProcessRep {κ ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (u : κ → ∀ i : ι, X i → ℝ) : Prop :=
  Nonempty κ ∧ (∀ k : κ, IsWeakProcessRepLe X P (u k)) ∧
    ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x : X i) (y : X j),
      causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩ ↔
        (∀ k : κ, u k i x ≤ u k j y) ∧ ∃ l : κ, u l i x < u l j y

theorem isVectorProcessRep_def {κ ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : ι, X i → X j → Prop) (u : κ → ∀ i : ι, X i → ℝ) :
    IsVectorProcessRep X P u =
      (Nonempty κ ∧ (∀ k : κ, IsWeakProcessRepLe X P (u k)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x : X i) (y : X j),
          causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩ ↔
            (∀ k : κ, u k i x ≤ u k j y) ∧ ∃ l : κ, u l i x < u l j y) := by rfl

@[grind =] theorem isVectorProcessRep_iff {κ ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)]
    {P : ∀ i j : ι, X i → X j → Prop} {u : κ → ∀ i : ι, X i → ℝ} :
    IsVectorProcessRep X P u ↔
      Nonempty κ ∧ (∀ k : κ, IsWeakProcessRepLe X P (u k)) ∧
        ∀ ⦃i j : ι⦄, i ≠ j → ∀ (x : X i) (y : X j),
          causalPrecedence X P ⟨i, x⟩ ⟨j, y⟩ ↔
            (∀ k : κ, u k i x ≤ u k j y) ∧ ∃ l : κ, u l i x < u l j y := Iff.rfl

/-- Continuous vector clock representation of $(X, P)$: an `IsVectorProcessRep` family in which
every component function $u_i^k : X_i \to \mathbb{R}$ is continuous. -/
def IsContVectorProcessRep {κ ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    [∀ i, TopologicalSpace (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    (u : κ → ∀ i : ι, X i → ℝ) : Prop :=
  IsVectorProcessRep X P u ∧ ∀ (k : κ) (i : ι), Continuous (u k i)

theorem isContVectorProcessRep_def {κ ι : Type*} (X : ι → Type*) [∀ i, Preorder (X i)]
    [∀ i, TopologicalSpace (X i)] (P : ∀ i j : ι, X i → X j → Prop)
    (u : κ → ∀ i : ι, X i → ℝ) :
    IsContVectorProcessRep X P u =
      (IsVectorProcessRep X P u ∧ ∀ (k : κ) (i : ι), Continuous (u k i)) := by rfl

@[grind =] theorem isContVectorProcessRep_iff {κ ι : Type*} {X : ι → Type*}
    [∀ i, Preorder (X i)] [∀ i, TopologicalSpace (X i)] {P : ∀ i j : ι, X i → X j → Prop}
    {u : κ → ∀ i : ι, X i → ℝ} :
    IsContVectorProcessRep X P u ↔
      IsVectorProcessRep X P u ∧ ∀ (k : κ) (i : ι), Continuous (u k i) := Iff.rfl

end ProcessRepresentations

end Papers.arxiv_2306_16888
