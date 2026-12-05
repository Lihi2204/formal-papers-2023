module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Estevan Muguerza, "A new approach on
   distributed systems: orderings and representability", arXiv:2306.16888 (v1),
   https://arxiv.org/abs/2306.16888. Original paper copyright (c) 2023 Asier Estevan Muguerza,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_16888.ProcessDefs

/-!
# Causal Biorders, Communication Uniqueness, and Concrete Examples (`arXiv:2306.16888v1`)

This module proves the structural theorems, propositions, and concrete examples of Section 1
(crossing messages) and Section 3 of Asier Estevan Muguerza, *A new approach on
distributed systems: orderings and representability* (`arXiv:2306.16888v1`), proved under standard
Lean axioms:

1. **Out-of-order messages and deadlock cycles**: explicit finite communications exhibiting
   violation of causal message ordering (`crossingMessageComm`) and a causal deadlock cycle even
   under causal message ordering (`deadlockComm`).
2. **Causal vs non-causal biorders on posets**: on two copies of `VeePoset`,
   $P = \{(a_2, b_1), (a_3, b_3)\}$ is a causal biorder whereas
   $P' = \{(a_2, b_2), (a_3, b_3)\}$ is not (`isCausalBiorder_veeCausalComm`,
   `not_isCausalBiorder_veeNonCausalComm`).
3. **Chain criterion for causal biorders and closure biorders**: whenever $(A, \le)$ or $(B, \le)$
   is a chain, any relation $P : A \to B \to \mathrm{Prop}$ satisfies `IsCausalBiorder P` and its
   order-extended closure `commClosure P` satisfies `Order.IsBiorder`
   (`isBiorder_commClosure_of_total`, `isCausalBiorder_of_total`).
4. **Two-process communication recovery from causal precedence**: for two linearly ordered
   processes and communications $P_1, P_2$ satisfying causal message ordering,
   `twoCausalPrecedence P₁ = twoCausalPrecedence P₂ ↔ P₁ = P₂` (`twoCausalPrecedence_eq_iff_eq`,
   `eq_or_not_isCausalMessageOrder_of_twoCausalPrecedence_eq`).
5. **Line-communication uniqueness**: for $n$ linearly ordered processes with line communications
   satisfying causal message ordering, `causalPrecedence X P = causalPrecedence X P' ↔ P = P'`
   (`causalPrecedence_eq_iff_eq_of_isLineComm`).
6. **Non-uniqueness of distributed decompositions of a poset**: two non-isomorphic two-process
   families (`yMsgOne` with chain lengths $(3, 1)$ and $1$ message, and `yRelTwo` with chain
   lengths $(2, 2)$ and $2$ bidirectional messages) whose canonical causal partial orders are both
   order-isomorphic to `YPoset` (`yOrderIsoOne`, `yOrderIsoTwo`, `yCausalEventOrderIso`).

## Main declarations

- `Papers.arxiv_2306_16888.crossingMessageComm`,
  `Papers.arxiv_2306_16888.isCommunication_crossingMessageComm`,
  `Papers.arxiv_2306_16888.not_isCausalMessageOrder_crossingMessageComm`.
- `Papers.arxiv_2306_16888.deadlockComm`,
  `Papers.arxiv_2306_16888.isProcessComm_deadlockComm`,
  `Papers.arxiv_2306_16888.isCausalMessageFamily_deadlockComm`,
  `Papers.arxiv_2306_16888.causalPrecedence_deadlockComm_cycle`,
  `Papers.arxiv_2306_16888.not_irrefl_causalPrecedence_deadlockComm`.
- `Papers.arxiv_2306_16888.veeCausalComm`,
  `Papers.arxiv_2306_16888.isCausalBiorder_veeCausalComm`,
  `Papers.arxiv_2306_16888.veeNonCausalComm`,
  `Papers.arxiv_2306_16888.not_isCausalBiorder_veeNonCausalComm`.
- `Papers.arxiv_2306_16888.isBiorder_commClosure_of_total`,
  `Papers.arxiv_2306_16888.isCausalBiorder_of_total`,
  `Papers.arxiv_2306_16888.isCausalBiorder_and_isBiorder_commClosure_of_total`,
  `Papers.arxiv_2306_16888.isBiorder_commClosure_of_linearOrder_left`,
  `Papers.arxiv_2306_16888.isBiorder_commClosure_of_linearOrder_right`.
- `Papers.arxiv_2306_16888.eq_of_commClosure_eq`,
  `Papers.arxiv_2306_16888.twoCausalPrecedence_eq_iff_eq`,
  `Papers.arxiv_2306_16888.eq_or_not_isCausalMessageOrder_of_twoCausalPrecedence_eq`,
  `Papers.arxiv_2306_16888.causalPrecedence_twoProcessRel_eq_iff_eq`.
- `Papers.arxiv_2306_16888.causalPrecedence_eq_iff_eq_of_isLineComm`.
- `Papers.arxiv_2306_16888.yMsgOne`, `Papers.arxiv_2306_16888.yOrderIsoOne`,
  `Papers.arxiv_2306_16888.yRelTwo`, `Papers.arxiv_2306_16888.yOrderIsoTwo`,
  `Papers.arxiv_2306_16888.yCausalEventOrderIso`.

## Source correspondence

Makes explicit the theorems, propositions, and examples of
`arxiv.tex` (`arXiv:2306.16888v1`):
- Figure 2 (lines 236--272): `crossingMessageComm`,
  `isCommunication_crossingMessageComm`, `not_isCausalMessageOrder_crossingMessageComm`.
- Figure 3 (lines 725--763): `deadlockComm`, `isProcessComm_deadlockComm`,
  `isCausalMessageFamily_deadlockComm`, `causalPrecedence_deadlockComm_cycle`,
  `not_irrefl_causalPrecedence_deadlockComm`, `not_isStrictOrder_causalPrecedence_deadlockComm`.
- Example 26 & Figure 4 (lines 797--841): `veeCausalComm`,
  `isCommunication_veeCausalComm`, `isCausalBiorder_veeCausalComm`, `veeNonCausalComm`,
  `isCommunication_veeNonCausalComm`, `not_isCausalBiorder_veeNonCausalComm`.
- Proposition 28 (lines 860--889): `isCausalBiorder_of_isBiorder_commClosure`,
  `isBiorder_commClosure_of_total`, `isCausalBiorder_of_total`,
  `isCausalBiorder_and_isBiorder_commClosure_of_total`,
  `isBiorder_commClosure_of_linearOrder_left`, `isCausalBiorder_of_linearOrder_left`,
  `isBiorder_commClosure_of_linearOrder_right`, `isCausalBiorder_of_linearOrder_right`.
- Proposition 32 (lines 951--961): `eq_of_commClosure_eq`,
  `twoCausalPrecedence_eq_iff_eq`, `eq_or_not_isCausalMessageOrder_of_twoCausalPrecedence_eq`,
  `causalPrecedence_twoProcessRel_eq_iff_eq`.
- Proposition 34 (lines 1057--1077):
  `causalPrecedence_eq_iff_eq_of_isLineComm`.
- Example 36 & Figure 5 (lines 1088--1167):
  `yMsgOne`, `isCommunication_yMsgOne`, `isProcessComm_yRelOne`, `isCausalMessageFamily_yRelOne`,
  `yEquivOne`, `yOrderIsoOne`, `yRelTwo`, `isProcessComm_yRelTwo`,
  `isCausalMessageFamily_yRelTwo`, `not_isLineComm_yRelTwo`, `yEquivTwo`,
  `instStdIrreflCausalPrecedenceYRelTwo`, `yOrderIsoTwo`, `yCausalEventOrderIso`.
-/

public section

namespace Papers.arxiv_2306_16888

open Order

section CrossingAndDeadlockWitnesses

/-- Crossing two-message relation on `Fin 2` sending $0 \mapsto 1$ and $1 \mapsto 0$. -/
def crossingMessageComm (a b : Fin 2) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)

/-- Definitional equality expanding `crossingMessageComm`. -/
theorem crossingMessageComm_def (a b : Fin 2) :
    crossingMessageComm a b = ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) := by rfl

/-- Evaluation of `crossingMessageComm`. -/
@[simp, grind =] theorem crossingMessageComm_iff {a b : Fin 2} :
    crossingMessageComm a b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := Iff.rfl

/-- `crossingMessageComm` is a valid communication on `Fin 2`. -/
theorem isCommunication_crossingMessageComm : IsCommunication crossingMessageComm :=
  IsCommunication.of_finite
    (fun a a' b h₁ h₂ ↦ by simp only [crossingMessageComm_iff] at h₁ h₂; omega)
    (fun a b b' h₁ h₂ ↦ by simp only [crossingMessageComm_iff] at h₁ h₂; omega)

/-- `crossingMessageComm` violates causal ordering of messages: $0 < 1$ is sent to $1 > 0$. -/
theorem not_isCausalMessageOrder_crossingMessageComm :
    ¬ IsCausalMessageOrder crossingMessageComm := by
  rw [isCausalMessageOrder_iff]
  intro h
  have hlt : (1 : Fin 2) < 0 := h (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide)
  exact absurd hlt (by decide)

/-- Two-process communication family on `Fin 2`-chains sending the top event $1$ of each process
to the bottom event $0$ of the other process. -/
def deadlockComm (i j : Fin 2) (x y : Fin 2) : Prop :=
  i ≠ j ∧ x = 1 ∧ y = 0

/-- Definitional equality expanding `deadlockComm`. -/
theorem deadlockComm_def (i j : Fin 2) (x y : Fin 2) :
    deadlockComm i j x y = (i ≠ j ∧ x = 1 ∧ y = 0) := by rfl

/-- Evaluation of `deadlockComm`. -/
@[simp, grind =] theorem deadlockComm_iff {i j : Fin 2} {x y : Fin 2} :
    deadlockComm i j x y ↔ i ≠ j ∧ x = 1 ∧ y = 0 := Iff.rfl

/-- `deadlockComm` is an inter-process communication family modeling a two-process distributed
system. -/
theorem isProcessComm_deadlockComm :
    IsProcessComm (X := fun _ : Fin 2 ↦ Fin 2) deadlockComm := by
  rw [isProcessComm_iff]
  refine ⟨fun i x y h ↦ (deadlockComm_iff.mp h).1 rfl, fun i j _ ↦ ?_⟩
  exact IsCommunication.of_finite
    (fun a a' _ h₁ h₂ ↦ (deadlockComm_iff.mp h₁).2.1.trans (deadlockComm_iff.mp h₂).2.1.symm)
    (fun _ b b' h₁ h₂ ↦ (deadlockComm_iff.mp h₁).2.2.trans (deadlockComm_iff.mp h₂).2.2.symm)

/-- `deadlockComm` satisfies causal ordering of messages between every pair of distinct processes
(each directed channel carries a single message). -/
theorem isCausalMessageFamily_deadlockComm :
    IsCausalMessageFamily (X := fun _ : Fin 2 ↦ Fin 2) deadlockComm := by
  rw [isCausalMessageFamily_iff]
  intro i j _
  rw [isCausalMessageOrder_iff]
  intro a₁ a₂ _ _ h₁ h₂ hlt
  have ha : a₁ = a₂ := (deadlockComm_iff.mp h₁).2.1.trans (deadlockComm_iff.mp h₂).2.1.symm
  exact False.elim (lt_irrefl a₁ (ha ▸ hlt))

/-- Explicit four-step causal cycle $\langle 0, 0 \rangle \to \langle 0, 1 \rangle \to
\langle 1, 0 \rangle \to \langle 1, 1 \rangle \to \langle 0, 0 \rangle$ in `deadlockComm`. -/
theorem causalPrecedence_deadlockComm_cycle :
    causalPrecedence (fun _ : Fin 2 ↦ Fin 2) deadlockComm ⟨0, 0⟩ ⟨0, 0⟩ := by
  have h₁ : causalPrecedence (fun _ : Fin 2 ↦ Fin 2) deadlockComm ⟨0, 0⟩ ⟨0, 1⟩ :=
    causalPrecedence_of_lt (by decide)
  have h₂ : causalPrecedence (fun _ : Fin 2 ↦ Fin 2) deadlockComm ⟨0, 1⟩ ⟨1, 0⟩ :=
    causalPrecedence_of_comm (by decide) ⟨by decide, rfl, rfl⟩
  have h₃ : causalPrecedence (fun _ : Fin 2 ↦ Fin 2) deadlockComm ⟨1, 0⟩ ⟨1, 1⟩ :=
    causalPrecedence_of_lt (by decide)
  have h₄ : causalPrecedence (fun _ : Fin 2 ↦ Fin 2) deadlockComm ⟨1, 1⟩ ⟨0, 0⟩ :=
    causalPrecedence_of_comm (by decide) ⟨by decide, rfl, rfl⟩
  exact causalPrecedence_trans (causalPrecedence_trans (causalPrecedence_trans h₁ h₂) h₃) h₄

/-- `deadlockComm` is not irreflexive (exhibits a deadlock cycle). -/
theorem not_irrefl_causalPrecedence_deadlockComm :
    ¬ Std.Irrefl (causalPrecedence (fun _ : Fin 2 ↦ Fin 2) deadlockComm) :=
  fun h ↦ h.irrefl ⟨0, 0⟩ causalPrecedence_deadlockComm_cycle

/-- The causal precedence of `deadlockComm` is not a strict partial order. -/
theorem not_isStrictOrder_causalPrecedence_deadlockComm :
    ¬ IsStrictOrder (Σ _ : Fin 2, Fin 2)
      (causalPrecedence (fun _ : Fin 2 ↦ Fin 2) deadlockComm) :=
  mt isStrictOrder_causalPrecedence_iff_irrefl.mp not_irrefl_causalPrecedence_deadlockComm

end CrossingAndDeadlockWitnesses

section VeePosetCausalBiorders

/-- Communication $\mathcal{P} = \{(a_2, b_1), (a_3, b_3)\}$ on `VeePoset`, where `left` $= a_2$,
`right` $= a_3$, and `top` $= a_1$. -/
def veeCausalComm (a b : VeePoset) : Prop :=
  (a = .left ∧ b = .top) ∨ (a = .right ∧ b = .right)

/-- Definitional equality expanding `veeCausalComm`. -/
theorem veeCausalComm_def (a b : VeePoset) :
    veeCausalComm a b = ((a = .left ∧ b = .top) ∨ (a = .right ∧ b = .right)) := by rfl

/-- Evaluation of `veeCausalComm`. -/
@[simp, grind =] theorem veeCausalComm_iff {a b : VeePoset} :
    veeCausalComm a b ↔ (a = .left ∧ b = .top) ∨ (a = .right ∧ b = .right) := Iff.rfl

/-- `veeCausalComm` is a communication on `VeePoset`. -/
theorem isCommunication_veeCausalComm : IsCommunication veeCausalComm :=
  IsCommunication.of_finite
    (fun a a' b h₁ h₂ ↦ by cases a <;> cases a' <;> cases b <;> simp_all)
    (fun a b b' h₁ h₂ ↦ by cases a <;> cases b <;> cases b' <;> simp_all)

/-- `veeCausalComm` is a causal biorder on `VeePoset`. -/
theorem isCausalBiorder_veeCausalComm : IsCausalBiorder veeCausalComm := by
  rw [isCausalBiorder_iff_commClosure]
  rintro a c b d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact Or.inl (commClosure_of_rel (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (commClosure_of_le_right (commClosure_of_rel (Or.inr ⟨rfl, rfl⟩))
      (veePoset_le_iff.mpr (Or.inr rfl)))
  · exact Or.inl (commClosure_of_le_right (commClosure_of_rel (Or.inr ⟨rfl, rfl⟩))
      (veePoset_le_iff.mpr (Or.inr rfl)))
  · exact Or.inl (commClosure_of_rel (Or.inr ⟨rfl, rfl⟩))

/-- Communication $\mathcal{P}' = \{(a_2, b_2), (a_3, b_3)\}$ on `VeePoset`. -/
def veeNonCausalComm (a b : VeePoset) : Prop :=
  (a = .left ∧ b = .left) ∨ (a = .right ∧ b = .right)

/-- Definitional equality expanding `veeNonCausalComm`. -/
theorem veeNonCausalComm_def (a b : VeePoset) :
    veeNonCausalComm a b = ((a = .left ∧ b = .left) ∨ (a = .right ∧ b = .right)) := by rfl

/-- Evaluation of `veeNonCausalComm`. -/
@[simp, grind =] theorem veeNonCausalComm_iff {a b : VeePoset} :
    veeNonCausalComm a b ↔ (a = .left ∧ b = .left) ∨ (a = .right ∧ b = .right) := Iff.rfl

/-- `veeNonCausalComm` is a communication on `VeePoset`. -/
theorem isCommunication_veeNonCausalComm : IsCommunication veeNonCausalComm :=
  IsCommunication.of_finite
    (fun a a' b h₁ h₂ ↦ by cases a <;> cases a' <;> cases b <;> simp_all)
    (fun a b b' h₁ h₂ ↦ by cases a <;> cases b <;> cases b' <;> simp_all)

/-- `veeNonCausalComm` is not a causal biorder on `VeePoset`. -/
theorem not_isCausalBiorder_veeNonCausalComm : ¬ IsCausalBiorder veeNonCausalComm := by
  rw [isCausalBiorder_iff_commClosure]
  intro h
  rcases h (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) with hlr | hrl
  · obtain ⟨a', b', ha, hP, hb⟩ := commClosure_iff.mp hlr
    cases a' <;> cases b' <;> simp_all
  · obtain ⟨a', b', ha, hP, hb⟩ := commClosure_iff.mp hrl
    cases a' <;> cases b' <;> simp_all

end VeePosetCausalBiorders

section ChainCausalBiorders

/-- Whenever `commClosure P` is a biorder between partial orders $A$ and $B$, $P$ is a causal
biorder. -/
theorem isCausalBiorder_of_isBiorder_commClosure {A B : Type*} [PartialOrder A] [PartialOrder B]
    {P : A → B → Prop} (h : IsBiorder (commClosure P)) : IsCausalBiorder P :=
  isCausalBiorder_iff_commClosure.mpr fun _ _ _ _ hab hcd ↦
    h.ferrers (commClosure_of_rel hab) (commClosure_of_rel hcd)

/-- For preorders $A$ and $B$ and any relation $P : A \to B \to \mathrm{Prop}$, if $(A, \le)$ or
$(B, \le)$ is total, then `commClosure P` is a biorder. -/
theorem isBiorder_commClosure_of_total {A B : Type*} [Preorder A] [Preorder B]
    (P : A → B → Prop)
    (htot : Std.Total (· ≤ · : A → A → Prop) ∨ Std.Total (· ≤ · : B → B → Prop)) :
    IsBiorder (commClosure P) := by
  rw [isBiorder_iff]
  intro a b x y hax hby
  rcases htot with htotA | htotB
  · rcases htotA.total a b with hab | hba
    · exact Or.inl (commClosure_of_le_left hab hby)
    · exact Or.inr (commClosure_of_le_left hba hax)
  · rcases htotB.total x y with hxy | hyx
    · exact Or.inl (commClosure_of_le_right hax hxy)
    · exact Or.inr (commClosure_of_le_right hby hyx)

/-- For partial orders $A$ and $B$ and any relation $P : A \to B \to \mathrm{Prop}$, if $(A, \le)$
or $(B, \le)$ is a chain, then $P$ is a causal biorder. -/
theorem isCausalBiorder_of_total {A B : Type*} [PartialOrder A] [PartialOrder B]
    (P : A → B → Prop)
    (htot : Std.Total (· ≤ · : A → A → Prop) ∨ Std.Total (· ≤ · : B → B → Prop)) :
    IsCausalBiorder P :=
  isCausalBiorder_of_isBiorder_commClosure (isBiorder_commClosure_of_total P htot)

/-- If $(A, \le)$ or $(B, \le)$ is a chain, every relation $P : A \to B \to \mathrm{Prop}$ between
partial orders $A$ and $B$ is a causal biorder and its closure $\overline{P}$ is a biorder. -/
theorem isCausalBiorder_and_isBiorder_commClosure_of_total {A B : Type*}
    [PartialOrder A] [PartialOrder B] (P : A → B → Prop)
    (htot : Std.Total (· ≤ · : A → A → Prop) ∨ Std.Total (· ≤ · : B → B → Prop)) :
    IsCausalBiorder P ∧ IsBiorder (commClosure P) :=
  ⟨isCausalBiorder_of_total P htot, isBiorder_commClosure_of_total P htot⟩

/-- Specialization of `isBiorder_commClosure_of_total` when the domain $A$ is a `LinearOrder`. -/
theorem isBiorder_commClosure_of_linearOrder_left {A B : Type*} [LinearOrder A] [Preorder B]
    (P : A → B → Prop) : IsBiorder (commClosure P) :=
  isBiorder_commClosure_of_total P (Or.inl ⟨le_total⟩)

/-- Specialization of `isCausalBiorder_of_total` when the domain $A$ is a `LinearOrder`. -/
theorem isCausalBiorder_of_linearOrder_left {A B : Type*} [LinearOrder A] [PartialOrder B]
    (P : A → B → Prop) : IsCausalBiorder P :=
  isCausalBiorder_of_total P (Or.inl ⟨le_total⟩)

/-- Specialization of `isBiorder_commClosure_of_total` when the codomain $B$ is a
`LinearOrder`. -/
theorem isBiorder_commClosure_of_linearOrder_right {A B : Type*} [Preorder A] [LinearOrder B]
    (P : A → B → Prop) : IsBiorder (commClosure P) :=
  isBiorder_commClosure_of_total P (Or.inr ⟨le_total⟩)

/-- Specialization of `isCausalBiorder_of_total` when the codomain $B$ is a `LinearOrder`. -/
theorem isCausalBiorder_of_linearOrder_right {A B : Type*} [PartialOrder A] [LinearOrder B]
    (P : A → B → Prop) : IsCausalBiorder P :=
  isCausalBiorder_of_total P (Or.inr ⟨le_total⟩)

end ChainCausalBiorders

section CommunicationUniqueness

private lemma sub_of_commClosure_eq {A B : Type*} [PartialOrder A] [PartialOrder B]
    {P₁ P₂ : A → B → Prop} (hcomm₁ : IsCommunication P₁) (hcausal₁ : IsCausalMessageOrder P₁)
    (hclosure : ∀ a b, commClosure P₁ a b ↔ commClosure P₂ a b) {a : A} {b : B} (hab₁ : P₁ a b) :
    P₂ a b := by
  obtain ⟨a₂, b₂, ha, hP₂, hb⟩ := commClosure_iff.mp ((hclosure a b).mp (commClosure_of_rel hab₁))
  rcases eq_or_lt_of_le ha with rfl | ha_lt
  · rcases eq_or_lt_of_le hb with rfl | hb_lt
    · exact hP₂
    · have hc₂ : commClosure P₂ a b₂ := commClosure_iff.mpr ⟨a, b₂, le_rfl, hP₂, le_rfl⟩
      obtain ⟨a₃, b₃, ha₃, hP₁', hb₃⟩ := commClosure_iff.mp ((hclosure a b₂).mpr hc₂)
      have hb₃_lt : b₃ < b := lt_of_le_of_lt hb₃ hb_lt
      rcases eq_or_lt_of_le ha₃ with rfl | ha₃_lt
      · exact False.elim ((ne_of_lt hb₃_lt) (hcomm₁.right_unique hP₁' hab₁))
      · exact False.elim (lt_asymm hb₃_lt (isCausalMessageOrder_iff.mp hcausal₁ hab₁ hP₁' ha₃_lt))
  · have hc₂ : commClosure P₂ a₂ b := commClosure_iff.mpr ⟨a₂, b₂, le_rfl, hP₂, hb⟩
    obtain ⟨a₃, b₃, ha₃, hP₁', hb₃⟩ := commClosure_iff.mp ((hclosure a₂ b).mpr hc₂)
    have ha₃_lt : a < a₃ := lt_of_lt_of_le ha_lt ha₃
    rcases eq_or_lt_of_le hb₃ with rfl | hb₃_lt
    · exact False.elim ((ne_of_lt ha₃_lt) (hcomm₁.left_unique hab₁ hP₁'))
    · exact False.elim (lt_asymm hb₃_lt (isCausalMessageOrder_iff.mp hcausal₁ hab₁ hP₁' ha₃_lt))

/-- For partial orders $A$ and $B$, two communications $P_1, P_2 : A \to B \to \mathrm{Prop}$
satisfying causal ordering of messages have equal closures `commClosure P₁ = commClosure P₂` if
and only if $P_1 = P_2$. -/
theorem eq_of_commClosure_eq {A B : Type*} [PartialOrder A] [PartialOrder B]
    {P₁ P₂ : A → B → Prop} (h₁ : IsCommunication P₁) (h₂ : IsCommunication P₂)
    (hc₁ : IsCausalMessageOrder P₁) (hc₂ : IsCausalMessageOrder P₂)
    (heq : commClosure P₁ = commClosure P₂) : P₁ = P₂ := by
  have hiff : ∀ a b, commClosure P₁ a b ↔ commClosure P₂ a b := fun a b ↦ by rw [heq]
  ext a b
  exact ⟨sub_of_commClosure_eq h₁ hc₁ hiff,
    sub_of_commClosure_eq h₂ hc₂ (fun x y ↦ (hiff x y).symm)⟩

/-- For linearly ordered processes $A$ and $B$ and communications $P_1, P_2 : A \to B \to
\mathrm{Prop}$ satisfying causal ordering of messages, the causal precedences
`twoCausalPrecedence P₁` and `twoCausalPrecedence P₂` coincide if and only if $P_1 = P_2$. -/
theorem twoCausalPrecedence_eq_iff_eq {A B : Type*} [LinearOrder A] [LinearOrder B]
    {P₁ P₂ : A → B → Prop} (h₁ : IsCommunication P₁) (h₂ : IsCommunication P₂)
    (hc₁ : IsCausalMessageOrder P₁) (hc₂ : IsCausalMessageOrder P₂) :
    twoCausalPrecedence P₁ = twoCausalPrecedence P₂ ↔ P₁ = P₂ := by
  refine ⟨fun heq ↦ eq_of_commClosure_eq h₁ h₂ hc₁ hc₂ ?_, fun h ↦ h ▸ rfl⟩
  ext a b
  rw [← twoCausalPrecedence_inl_inr_iff_commClosure,
    ← twoCausalPrecedence_inl_inr_iff_commClosure, heq]

/-- If two communications $P_1, P_2$ between linearly ordered sets $A$ and $B$ induce the same
causal precedence `twoCausalPrecedence P₁ = twoCausalPrecedence P₂`, then either $P_1 = P_2$ or
causal ordering of messages fails for $P_1$ or $P_2$. -/
theorem eq_or_not_isCausalMessageOrder_of_twoCausalPrecedence_eq {A B : Type*}
    [LinearOrder A] [LinearOrder B] {P₁ P₂ : A → B → Prop}
    (h₁ : IsCommunication P₁) (h₂ : IsCommunication P₂)
    (heq : twoCausalPrecedence P₁ = twoCausalPrecedence P₂) :
    P₁ = P₂ ∨ ¬ (IsCausalMessageOrder P₁ ∧ IsCausalMessageOrder P₂) := by
  by_cases hc : IsCausalMessageOrder P₁ ∧ IsCausalMessageOrder P₂
  · exact Or.inl ((twoCausalPrecedence_eq_iff_eq h₁ h₂ hc.1 hc.2).mp heq)
  · exact Or.inr hc

/-- Indexed `Fin 2` characterization via `twoProcessRel`. -/
theorem causalPrecedence_twoProcessRel_eq_iff_eq.{u} {A B : Type u}
    [LinearOrder A] [LinearOrder B] {P₁ P₂ : A → B → Prop}
    (h₁ : IsCommunication P₁) (h₂ : IsCommunication P₂)
    (hc₁ : IsCausalMessageOrder P₁) (hc₂ : IsCausalMessageOrder P₂) :
    causalPrecedence (twoProcessCarrier A B) (twoProcessRel P₁) =
      causalPrecedence (twoProcessCarrier A B) (twoProcessRel P₂) ↔ P₁ = P₂ := by
  refine ⟨fun heq ↦ (twoCausalPrecedence_eq_iff_eq h₁ h₂ hc₁ hc₂).mp ?_, fun h ↦ h ▸ rfl⟩
  ext u v
  have hpoint := congrFun (congrFun heq ((sigmaTwoProcessEquivSum A B).symm u))
    ((sigmaTwoProcessEquivSum A B).symm v)
  simp only [causalPrecedence_twoProcessRel_iff, Equiv.apply_symm_apply] at hpoint
  exact of_eq hpoint

end CommunicationUniqueness

section LineCommunicationUniqueness

/-- **Line-communication uniqueness**: for two distributed process-communication families $P, P'$
over linearly ordered processes $\{X_i\}_{i < n}$ that both satisfy `IsLineComm` and
`IsCausalMessageFamily`, the induced causal precedences coincide if and only if $P = P'$. -/
theorem causalPrecedence_eq_iff_eq_of_isLineComm {n : ℕ} {X : Fin n → Type*}
    [∀ i, LinearOrder (X i)] {P P' : ∀ i j : Fin n, X i → X j → Prop}
    (hP : IsProcessComm P) (hP' : IsProcessComm P')
    (hL : IsLineComm P) (hL' : IsLineComm P')
    (hC : IsCausalMessageFamily P) (hC' : IsCausalMessageFamily P') :
    causalPrecedence X P = causalPrecedence X P' ↔ P = P' := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext i j x y
  by_cases hij : i = j
  · subst hij
    exact ⟨fun h ↦ False.elim (hP.irrefl_diag i x y h),
      fun h ↦ False.elim (hP'.irrefl_diag i x y h)⟩
  · by_cases hsucc : (i : ℕ) + 1 = (j : ℕ)
    · have hcl : commClosure (P i j) = commClosure (P' i j) := by
        ext a b
        rw [← hL.causalPrecedence_succ_iff hsucc, ← hL'.causalPrecedence_succ_iff hsucc, heq]
      have hPij : P i j = P' i j := eq_of_commClosure_eq
        (hP.isCommunication hij) (hP'.isCommunication hij)
        (isCausalMessageFamily_iff.mp hC i j hij) (isCausalMessageFamily_iff.mp hC' i j hij) hcl
      rw [hPij]
    · rw [isLineComm_iff] at hL hL'
      exact ⟨fun h ↦ False.elim (hL.2 i j hij hsucc x y h),
        fun h ↦ False.elim (hL'.2 i j hij hsucc x y h)⟩

end LineCommunicationUniqueness

section NonUniqueRealizations

/-- Single-message communication $\mathcal{P}_{12} = \{(b, d)\}$ (`(1, 0)`) from `Fin 3`
($0 = c < 1 = b < 2 = a$) to `Fin 1` ($0 = d$) realizing `YPoset`. -/
def yMsgOne (x : Fin 3) (y : Fin 1) : Prop :=
  x = 1 ∧ y = 0

/-- Definitional equality expanding `yMsgOne`. -/
theorem yMsgOne_def (x : Fin 3) (y : Fin 1) : yMsgOne x y = (x = 1 ∧ y = 0) := by rfl

/-- Evaluation of `yMsgOne`. -/
@[simp, grind =] theorem yMsgOne_iff {x : Fin 3} {y : Fin 1} :
    yMsgOne x y ↔ x = 1 ∧ y = 0 := Iff.rfl

/-- `yMsgOne` is a communication from `Fin 3` to `Fin 1`. -/
theorem isCommunication_yMsgOne : IsCommunication yMsgOne :=
  IsCommunication.of_finite
    (fun _ _ _ h₁ h₂ ↦ (yMsgOne_iff.mp h₁).1.trans (yMsgOne_iff.mp h₂).1.symm)
    (fun _ _ _ h₁ h₂ ↦ (yMsgOne_iff.mp h₁).2.trans (yMsgOne_iff.mp h₂).2.symm)

/-- The one-message realization satisfies `IsProcessComm`. -/
theorem isProcessComm_yRelOne : IsProcessComm (twoProcessRel yMsgOne) :=
  isProcessComm_twoProcessRel_iff.mpr isCommunication_yMsgOne

/-- The one-message realization satisfies `IsCausalMessageFamily`. -/
theorem isCausalMessageFamily_yRelOne : IsCausalMessageFamily (twoProcessRel yMsgOne) := by
  rw [isCausalMessageFamily_twoProcessRel_iff, isCausalMessageOrder_iff]
  intro a₁ a₂ _ _ h₁ h₂ hlt
  have ha : a₁ = a₂ := (yMsgOne_iff.mp h₁).1.trans (yMsgOne_iff.mp h₂).1.symm
  exact False.elim (lt_irrefl a₁ (ha ▸ hlt))

/-- Acyclicity (`Std.Irrefl`) instance for the causal precedence of `yMsgOne`. -/
instance instStdIrreflCausalPrecedenceYRelOne :
    Std.Irrefl (causalPrecedence (twoProcessCarrier (Fin 3) (Fin 1)) (twoProcessRel yMsgOne)) :=
  (isLineComm_twoProcessRel yMsgOne).irrefl_causalPrecedence

/-- Bijection identifying `Fin 3 ⊕ Fin 1` with `YPoset`
($\mathrm{inl}\,0 \mapsto c$, $\mathrm{inl}\,1 \mapsto b$, $\mathrm{inl}\,2 \mapsto a$,
$\mathrm{inr}\,0 \mapsto d$). -/
def yEquivOne : Fin 3 ⊕ Fin 1 ≃ YPoset where
  toFun
    | .inl ⟨0, _⟩ => .c
    | .inl ⟨1, _⟩ => .b
    | .inl ⟨_ + 2, _⟩ => .a
    | .inr _ => .d
  invFun
    | .c => .inl 0
    | .b => .inl 1
    | .a => .inl 2
    | .d => .inr 0
  left_inv
    | .inl ⟨0, _⟩ => rfl
    | .inl ⟨1, _⟩ => rfl
    | .inl ⟨2, _⟩ => rfl
    | .inr ⟨0, _⟩ => rfl
  right_inv
    | .a => rfl
    | .b => rfl
    | .c => rfl
    | .d => rfl

private lemma finTwo_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma finThree_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

/-- Explicit order isomorphism from the causal partial order (chain lengths $3$ and $1$, one
message) onto `YPoset`. -/
def yOrderIsoOne :
    CausalEvent (twoProcessCarrier (Fin 3) (Fin 1)) (twoProcessRel yMsgOne) ≃o YPoset where
  toEquiv :=
    (toCausalEvent _ _).symm.trans ((sigmaTwoProcessEquivSum (Fin 3) (Fin 1)).trans yEquivOne)
  map_rel_iff' := by
    intro p q
    dsimp only [Equiv.trans_apply]
    rw [causalEvent_le_iff, causalWeakOrder_iff, causalPrecedence_twoProcessRel_iff,
      ← (sigmaTwoProcessEquivSum (Fin 3) (Fin 1)).injective.eq_iff]
    generalize sigmaTwoProcessEquivSum (Fin 3) (Fin 1) ((toCausalEvent _ _).symm p) = u
    generalize sigmaTwoProcessEquivSum (Fin 3) (Fin 1) ((toCausalEvent _ _).symm q) = v
    rcases u with a | b <;> rcases v with a' | b'
    · rcases finThree_cases a with rfl | rfl | rfl <;>
        rcases finThree_cases a' with rfl | rfl | rfl <;>
        simp [yEquivOne]
    · rw [Subsingleton.elim b' (0 : Fin 1)]
      rcases finThree_cases a with rfl | rfl | rfl
      · exact ⟨fun _ ↦ Or.inr (twoCausalPrecedence_inl_inr_iff_commClosure.mpr
          (commClosure_iff.mpr ⟨1, 0, by decide, ⟨rfl, rfl⟩, le_rfl⟩)),
          fun _ ↦ by simp [yEquivOne]⟩
      · exact ⟨fun _ ↦ Or.inr (twoCausalPrecedence_inl_inr_iff_commClosure.mpr
          (commClosure_iff.mpr ⟨1, 0, le_rfl, ⟨rfl, rfl⟩, le_rfl⟩)),
          fun _ ↦ by simp [yEquivOne]⟩
      · refine ⟨fun h ↦ by simp [yEquivOne] at h, fun h ↦ ?_⟩
        rcases h with h | h
        · cases h
        · obtain ⟨x', _, hx, hP, _⟩ :=
            commClosure_iff.mp (twoCausalPrecedence_inl_inr_iff_commClosure.mp h)
          have hx' : x' = 1 := (yMsgOne_iff.mp hP).1
          subst hx'; exact absurd hx (by decide)
    · rw [Subsingleton.elim b (0 : Fin 1)]
      rcases finThree_cases a' with rfl | rfl | rfl <;>
        simp [yEquivOne]
    · rw [Subsingleton.elim b (0 : Fin 1), Subsingleton.elim b' (0 : Fin 1)]
      simp [yEquivOne]

/-- Bidirectional two-message communication family on two `Fin 2` processes realizing `YPoset`:
$\langle 0, 0 \rangle = c \to \langle 1, 0 \rangle = b$ and
$\langle 1, 0 \rangle = b \to \langle 0, 1 \rangle = a$. -/
def yRelTwo (i j : Fin 2) (x y : Fin 2) : Prop :=
  (i = 0 ∧ j = 1 ∧ x = 0 ∧ y = 0) ∨ (i = 1 ∧ j = 0 ∧ x = 0 ∧ y = 1)

/-- Definitional equality expanding `yRelTwo`. -/
theorem yRelTwo_def (i j : Fin 2) (x y : Fin 2) :
    yRelTwo i j x y = ((i = 0 ∧ j = 1 ∧ x = 0 ∧ y = 0) ∨ (i = 1 ∧ j = 0 ∧ x = 0 ∧ y = 1)) := by
  rfl

/-- Evaluation of `yRelTwo`. -/
@[simp, grind =] theorem yRelTwo_iff {i j : Fin 2} {x y : Fin 2} :
    yRelTwo i j x y ↔ (i = 0 ∧ j = 1 ∧ x = 0 ∧ y = 0) ∨ (i = 1 ∧ j = 0 ∧ x = 0 ∧ y = 1) := Iff.rfl

/-- The bidirectional realization satisfies `IsProcessComm`. -/
theorem isProcessComm_yRelTwo : IsProcessComm (X := fun _ : Fin 2 ↦ Fin 2) yRelTwo := by
  rw [isProcessComm_iff]
  refine ⟨fun i x y h ↦ by simp only [yRelTwo_iff] at h; omega, fun i j _ ↦ ?_⟩
  exact IsCommunication.of_finite
    (fun a a' b h₁ h₂ ↦ by simp only [yRelTwo_iff] at h₁ h₂; omega)
    (fun a b b' h₁ h₂ ↦ by simp only [yRelTwo_iff] at h₁ h₂; omega)

/-- The bidirectional realization satisfies `IsCausalMessageFamily`. -/
theorem isCausalMessageFamily_yRelTwo :
    IsCausalMessageFamily (X := fun _ : Fin 2 ↦ Fin 2) yRelTwo := by
  rw [isCausalMessageFamily_iff]
  intro i j _
  rw [isCausalMessageOrder_iff]
  intro a₁ a₂ _ _ h₁ h₂ hlt
  have ha₁ : a₁ = 0 := by rcases yRelTwo_iff.mp h₁ with h | h <;> exact h.2.2.1
  have ha₂ : a₂ = 0 := by rcases yRelTwo_iff.mp h₂ with h | h <;> exact h.2.2.1
  exact False.elim (lt_irrefl a₁ ((ha₁.trans ha₂.symm) ▸ hlt))

/-- The bidirectional realization is not a line communication (messages travel in both directions
$0 \to 1$ and $1 \to 0$). -/
theorem not_isLineComm_yRelTwo : ¬ IsLineComm (X := fun _ : Fin 2 ↦ Fin 2) yRelTwo := by
  rw [isLineComm_iff_forall_imp_succ]
  intro h
  have := h 1 0 0 1 (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
  omega

/-- Bijection identifying $\Sigma \_ : \mathrm{Fin}\,2,\, \mathrm{Fin}\,2$ with `YPoset`
($\langle 0, 0 \rangle \mapsto c$, $\langle 0, 1 \rangle \mapsto a$,
$\langle 1, 0 \rangle \mapsto b$, $\langle 1, 1 \rangle \mapsto d$). -/
def yEquivTwo : (Σ _ : Fin 2, Fin 2) ≃ YPoset where
  toFun
    | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => .c
    | ⟨⟨0, _⟩, ⟨_ + 1, _⟩⟩ => .a
    | ⟨⟨_ + 1, _⟩, ⟨0, _⟩⟩ => .b
    | ⟨⟨_ + 1, _⟩, ⟨_ + 1, _⟩⟩ => .d
  invFun
    | .c => ⟨0, 0⟩
    | .a => ⟨0, 1⟩
    | .b => ⟨1, 0⟩
    | .d => ⟨1, 1⟩
  left_inv
    | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => rfl
    | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => rfl
    | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => rfl
    | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => rfl
  right_inv
    | .a => rfl
    | .b => rfl
    | .c => rfl
    | .d => rfl

private lemma causalPrecedence_yRelTwo_iff (p q : Σ _ : Fin 2, Fin 2) :
    causalPrecedence (fun _ : Fin 2 ↦ Fin 2) yRelTwo p q ↔ yEquivTwo p < yEquivTwo q := by
  refine ⟨?_, ?_⟩
  · revert p q
    refine (causalPrecedence_le_iff (R := fun u v ↦ yEquivTwo u < yEquivTwo v)).mpr ⟨?_, ?_⟩
    · intro i x y hlt
      rcases finTwo_cases i with rfl | rfl <;> rcases finTwo_cases x with rfl | rfl <;>
        rcases finTwo_cases y with rfl | rfl <;>
        first | exact absurd hlt (by decide) | simp [yEquivTwo]
    · intro i j _ x y hP
      rcases yRelTwo_iff.mp hP with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
        simp [yEquivTwo]
  · rcases p with ⟨i, x⟩
    rcases q with ⟨j, y⟩
    rcases finTwo_cases i with rfl | rfl <;> rcases finTwo_cases x with rfl | rfl <;>
      rcases finTwo_cases j with rfl | rfl <;> rcases finTwo_cases y with rfl | rfl
    · intro h; simp [yEquivTwo] at h
    · intro _; exact causalPrecedence_of_lt (by decide)
    · intro _; exact causalPrecedence_of_comm (by decide) (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    · intro _
      exact causalPrecedence_trans
        (causalPrecedence_of_comm (by decide) (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
        (causalPrecedence_of_lt (by decide))
    · intro h; simp [yEquivTwo] at h
    · intro h; simp [yEquivTwo] at h
    · intro h; simp [yEquivTwo] at h
    · intro h; simp [yEquivTwo] at h
    · intro h; simp [yEquivTwo] at h
    · intro _; exact causalPrecedence_of_comm (by decide) (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    · intro h; simp [yEquivTwo] at h
    · intro _; exact causalPrecedence_of_lt (by decide)
    · intro h; simp [yEquivTwo] at h
    · intro h; simp [yEquivTwo] at h
    · intro h; simp [yEquivTwo] at h
    · intro h; simp [yEquivTwo] at h

/-- Acyclicity (`Std.Irrefl`) instance for the causal precedence of `yRelTwo`. -/
instance instStdIrreflCausalPrecedenceYRelTwo :
    Std.Irrefl (causalPrecedence (fun _ : Fin 2 ↦ Fin 2) yRelTwo) where
  irrefl p hp := lt_irrefl (yEquivTwo p) ((causalPrecedence_yRelTwo_iff p p).mp hp)

/-- Explicit order isomorphism from the causal partial order (chain lengths $2$ and $2$, two
bidirectional messages) onto `YPoset`. -/
def yOrderIsoTwo :
    CausalEvent (fun _ : Fin 2 ↦ Fin 2) yRelTwo ≃o YPoset where
  toEquiv := (toCausalEvent _ _).symm.trans yEquivTwo
  map_rel_iff' := by
    intro p q
    dsimp only [Equiv.trans_apply]
    rw [causalEvent_le_iff, causalWeakOrder_iff, causalPrecedence_yRelTwo_iff, le_iff_eq_or_lt,
      yEquivTwo.injective.eq_iff]

/-- Order isomorphism between the two distinct distributed realizations of `YPoset`. -/
def yCausalEventOrderIso :
    CausalEvent (twoProcessCarrier (Fin 3) (Fin 1)) (twoProcessRel yMsgOne) ≃o
      CausalEvent (fun _ : Fin 2 ↦ Fin 2) yRelTwo :=
  yOrderIsoOne.trans yOrderIsoTwo.symm

end NonUniqueRealizations

end Papers.arxiv_2306_16888
