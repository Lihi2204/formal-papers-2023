module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Estevan Muguerza, "A new approach on
   distributed systems: orderings and representability", arXiv:2306.16888 (v1),
   https://arxiv.org/abs/2306.16888. Original paper copyright (c) 2023 Asier Estevan Muguerza,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_16888.CommOperators

import Papers.arxiv_2306_16888.MultiUtilityDuality

/-!
# Line-Communication Aggregation of Weak Representations (`arXiv:2306.16888v1`)

This module formalizes the pairwise-gluing counterexample and the $n$-process and $3$-process
line-communication weak-representation aggregation constructions of Section 4 of
Asier Estevan Muguerza, *A new approach on distributed systems: orderings and representability*
(`arXiv:2306.16888v1`), proved under standard Lean axioms:

1. **Failure of naive pairwise gluing and non-invertibility of Lamport clocks**: the three-process
   `Fin 2`-chain line communication `ex20Comm` and scale family `ex20Tuple`, which forms a weak
   process representation (hence a Lamport clock) whose adjacent pairs represent
   $\overline{P}_{01}$ and $\overline{P}_{12}$, yet satisfies `ex20Tuple 0 0 < ex20Tuple 2 0`
   without $\langle 0, 0 \rangle \rightarrow \langle 2, 0 \rangle$
   (`ex20_lt_and_not_causalPrecedence`, `not_isStrictCausalProcessRep_ex20Tuple`,
   `not_isCausalProcessRep_ex20Tuple`).
2. **$n$-process and $3$-process line-communication aggregation**: the $(n - 1) \times n$ operator
   table `lineTableTerm` and column sum `lineWeakRep` producing a weak process representation for
   $n \ge 2$ processes (`isWeakProcessRep_lineWeakRep`, plus arbitrary-$\mathbb{R}$ rescaled
   existence `exists_isWeakProcessRep_of_isLineComm`), and the explicit three-process formula
   `threeProcessWeakRep` (`isWeakProcessRep_threeProcessWeakRep`, arbitrary-$\mathbb{R}$ existence
   `exists_isWeakProcessRep_three_of_isLineComm`, and counterexample
   `not_isWeakProcessRep_threeProcessWeakRep_without_chain_rep` when local chain representability
   is omitted).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2306_16888`:
- `ex20Comm`, `ex20Tuple`, `commClosure_ex20Comm_zero_one_iff`, `representsBiorder_ex20_first`,
  `representsBiorder_ex20_second`, `isWeakProcessRep_ex20Tuple`,
  `isLamportClock_glueProcessMap_ex20Tuple`, `ex20_lt_and_not_causalPrecedence`,
  `not_isStrictCausalProcessRep_ex20Tuple`, `not_isCausalProcessRep_ex20Tuple`.
- `lineSeed`, `lineTableTerm`, `lineWeakRep`, `isWeakProcessRep_lineWeakRep`,
  `exists_isWeakProcessRep_of_isLineComm`.
- `threeProcessWeakRep`, `not_isWeakProcessRep_threeProcessWeakRep_without_chain_rep`,
  `isWeakProcessRep_threeProcessWeakRep`, `exists_isWeakProcessRep_three_of_isLineComm`.

## Source correspondence

Makes explicit the aggregation results and examples of Section 4 of
`arxiv.tex` (`arXiv:2306.16888v1`):
- Definition 16 Remark(2) (`\label{weakly}`, line 1208) and Example 20 & Figure 6
  (`\label{exkontra}`, lines 1276--1361): `ex20Comm`, `ex20Tuple`,
  `isProcessComm_ex20Comm`, `isLineComm_ex20Comm`, `isCausalMessageFamily_ex20Comm`,
  `commClosure_ex20Comm_zero_one_iff`, `representsBiorder_ex20_first`,
  `representsBiorder_ex20_second`, `isWeakProcessRep_ex20Tuple`,
  `isLamportClock_glueProcessMap_ex20Tuple`, `ex20_lt_and_not_causalPrecedence`,
  `not_isStrictCausalProcessRep_ex20Tuple`, `not_isCausalProcessRep_ex20Tuple`.
- Proposition 20 (`\label{proptupleweak2}`, lines 1370--1396): `threeProcessWeakRep`,
  `not_isWeakProcessRep_threeProcessWeakRep_without_chain_rep`,
  `isWeakProcessRep_threeProcessWeakRep`, `exists_isWeakProcessRep_three_of_isLineComm`.
- Theorem 22 (`\label{proptupleweakn}`, lines 1477--1521): `lineSeed`, `lineTableTerm`,
  `lineWeakRep`, `isWeakProcessRep_lineWeakRep`, `exists_isWeakProcessRep_of_isLineComm`.

## Formalization Notes

A statement discrepancy in Proposition 20 (`\label{proptupleweak2}`, lines 1370--1396) of
`arXiv:2306.16888v1` is recorded with a finite counterexample satisfying all standing assumptions
and the sharp repaired theorem:
- Proposition 20 states only that $(u_1, v_1)$ and $(u_2, v_2)$ represent the biorders
  $\overline{\mathcal{P}}_{12}$ and $\overline{\mathcal{P}}_{23}$, whereas its proof (line 1390)
  uses that $u_1, v_1, u_2, v_2$ also represent the local total orders $\precsim_1, \precsim_2,
  \precsim_3$ (an hypothesis explicitly stated in Theorem 22, line 1479).
  Without local chain representability, constant $(0, 1)$-valued pairs representing empty biorders
  (and their indiscrete traces) on `Fin 2` chains make `threeProcessWeakRep` constant on each chain
  (`not_isWeakProcessRep_threeProcessWeakRep_without_chain_rep`); including local chain
  representability yields `isWeakProcessRep_threeProcessWeakRep`.
-/

public section

namespace Papers.arxiv_2306_16888

open Order

private lemma finTwo_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma finThree_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

section PairwiseAggregationCounterexample

/-- Three-process communication family on `Fin 2`-chains with messages $(0, 0)$ and $(1, 1)$ from
process $0$ to process $1$, and message $(0, 1)$ from process $1$ to process $2$. -/
def ex20Comm (i j : Fin 3) (x y : Fin 2) : Prop :=
  (i = 0 ∧ j = 1 ∧ x = y) ∨ (i = 1 ∧ j = 2 ∧ x = 0 ∧ y = 1)

theorem ex20Comm_def (i j : Fin 3) (x y : Fin 2) :
    ex20Comm i j x y = ((i = 0 ∧ j = 1 ∧ x = y) ∨ (i = 1 ∧ j = 2 ∧ x = 0 ∧ y = 1)) := by rfl

/-- Evaluation of `ex20Comm`. -/
@[simp, grind =] theorem ex20Comm_iff {i j : Fin 3} {x y : Fin 2} :
    ex20Comm i j x y ↔ (i = 0 ∧ j = 1 ∧ x = y) ∨ (i = 1 ∧ j = 2 ∧ x = 0 ∧ y = 1) := Iff.rfl

/-- `ex20Comm` is an inter-process communication family. -/
theorem isProcessComm_ex20Comm : IsProcessComm (X := fun _ : Fin 3 ↦ Fin 2) ex20Comm := by
  rw [isProcessComm_iff]
  refine ⟨fun i x y h ↦ by simp only [ex20Comm_iff] at h; omega, fun i j _ ↦ ?_⟩
  exact IsCommunication.of_finite
    (fun a a' b h₁ h₂ ↦ by simp only [ex20Comm_iff] at h₁ h₂; omega)
    (fun a b b' h₁ h₂ ↦ by simp only [ex20Comm_iff] at h₁ h₂; omega)

/-- `ex20Comm` is a line communication on three processes. -/
theorem isLineComm_ex20Comm : IsLineComm (X := fun _ : Fin 3 ↦ Fin 2) ex20Comm := by
  rw [isLineComm_iff_forall_imp_succ]
  intro i j _ _ h
  rcases ex20Comm_iff.mp h with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> rfl

/-- `ex20Comm` satisfies causal ordering of messages. -/
theorem isCausalMessageFamily_ex20Comm :
    IsCausalMessageFamily (X := fun _ : Fin 3 ↦ Fin 2) ex20Comm := by
  rw [isCausalMessageFamily_iff]
  intro i j _
  rw [isCausalMessageOrder_iff]
  intro a₁ a₂ b₁ b₂ h₁ h₂ hlt
  simp only [ex20Comm_iff] at h₁ h₂; omega

/-- Acyclicity (`Std.Irrefl`) instance for `ex20Comm`. -/
instance instStdIrreflEx20Comm :
    Std.Irrefl (causalPrecedence (fun _ : Fin 3 ↦ Fin 2) ex20Comm) :=
  isLineComm_ex20Comm.irrefl_causalPrecedence

/-- Explicit pair characterization of `commClosure (ex20Comm 0 1)` matching the three order-closed
pairs $(0, 0)$, $(0, 1)$, and $(1, 1)$. -/
@[simp] theorem commClosure_ex20Comm_zero_one_iff {x y : Fin 2} :
    commClosure (ex20Comm 0 1) x y ↔
      (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 1) := by
  rcases finTwo_cases x with rfl | rfl <;> rcases finTwo_cases y with rfl | rfl
  · exact ⟨fun _ ↦ Or.inl ⟨rfl, rfl⟩, fun _ ↦ commClosure_of_rel (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl ⟨rfl, rfl⟩),
      fun _ ↦ commClosure_iff.mpr ⟨0, 0, le_rfl, Or.inl ⟨rfl, rfl, rfl⟩, by decide⟩⟩
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ by simp at h⟩
    obtain ⟨_, _, _, hP, _⟩ := commClosure_iff.mp h
    simp only [ex20Comm_iff] at hP; omega
  · exact ⟨fun _ ↦ Or.inr (Or.inr ⟨rfl, rfl⟩),
      fun _ ↦ commClosure_of_rel (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- Three-process scale tuple $(u, v, w)$ on `Fin 2`-chains assigning $u(x) = x$ on process $0$,
$v(y) = y + 1$ on process $1$, and $w(z) = z + 1$ on process $2$. -/
def ex20Tuple : ∀ _ : Fin 3, Fin 2 → ℝ
  | ⟨0, _⟩ => fun x ↦ ((x : ℕ) : ℝ)
  | ⟨1, _⟩ => fun y ↦ ((y : ℕ) : ℝ) + 1
  | ⟨2, _⟩ => fun z ↦ ((z : ℕ) : ℝ) + 1

theorem ex20Tuple_def (i : Fin 3) (x : Fin 2) :
    ex20Tuple i x = match i with
      | ⟨0, _⟩ => ((x : ℕ) : ℝ)
      | ⟨1, _⟩ => ((x : ℕ) : ℝ) + 1
      | ⟨2, _⟩ => ((x : ℕ) : ℝ) + 1 := by
  rcases finThree_cases i with rfl | rfl | rfl <;> rfl

@[simp] theorem ex20Tuple_zero (x : Fin 2) : ex20Tuple 0 x = ((x : ℕ) : ℝ) := by rfl

@[simp] theorem ex20Tuple_one (y : Fin 2) : ex20Tuple 1 y = ((y : ℕ) : ℝ) + 1 := by rfl

@[simp] theorem ex20Tuple_two (z : Fin 2) : ex20Tuple 2 z = ((z : ℕ) : ℝ) + 1 := by rfl

/-- On the first adjacent pair $(0, 1)$ of `ex20Comm`, `(ex20Tuple 0, ex20Tuple 1)` represents
`commClosure (ex20Comm 0 1)`. -/
theorem representsBiorder_ex20_first :
    RepresentsBiorder (commClosure (ex20Comm 0 1)) (ex20Tuple 0) (ex20Tuple 1) := by
  rw [representsBiorder_iff]
  intro x y
  rcases finTwo_cases x with rfl | rfl <;> rcases finTwo_cases y with rfl | rfl <;>
    simp [commClosure_ex20Comm_zero_one_iff]

/-- On the second adjacent pair $(1, 2)$ of `ex20Comm`, `(ex20Tuple 1, ex20Tuple 2)` represents
`commClosure (ex20Comm 1 2)`. -/
theorem representsBiorder_ex20_second :
    RepresentsBiorder (commClosure (ex20Comm 1 2)) (ex20Tuple 1) (ex20Tuple 2) := by
  rw [representsBiorder_iff]
  intro y z
  rcases finTwo_cases y with rfl | rfl <;> rcases finTwo_cases z with rfl | rfl
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ by norm_num at h⟩
    obtain ⟨_, _, _, hP, _⟩ := commClosure_iff.mp h
    simp only [ex20Comm_iff] at hP; omega
  · exact ⟨fun _ ↦ by norm_num, fun _ ↦ commClosure_of_rel (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ by norm_num at h⟩
    obtain ⟨_, _, _, hP, _⟩ := commClosure_iff.mp h
    simp only [ex20Comm_iff] at hP; omega
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ by norm_num at h⟩
    obtain ⟨_, _, _, hP, _⟩ := commClosure_iff.mp h
    simp only [ex20Comm_iff] at hP; omega

/-- `ex20Tuple` is a weak process representation of `ex20Comm`. -/
theorem isWeakProcessRep_ex20Tuple :
    IsWeakProcessRep (fun _ : Fin 3 ↦ Fin 2) ex20Comm ex20Tuple := by
  refine isWeakProcessRep_iff.mpr ⟨fun i ↦ ?_, fun i j hij x y hcl ↦ ?_⟩
  · rw [representsTotalPreorder_le_iff_strictMono]
    rcases finThree_cases i with rfl | rfl | rfl <;>
      exact fun a b hab ↦ by simp [hab]
  · by_cases hsucc : (i : ℕ) + 1 = (j : ℕ)
    · rcases finThree_cases i with rfl | rfl | rfl <;>
        rcases finThree_cases j with rfl | rfl | rfl
      · omega
      · exact (representsBiorder_iff.mp representsBiorder_ex20_first x y).mp hcl
      · omega
      · omega
      · omega
      · exact (representsBiorder_iff.mp representsBiorder_ex20_second x y).mp hcl
      · omega
      · omega
      · omega
    · obtain ⟨_, _, _, hP, _⟩ := commClosure_iff.mp hcl
      exact False.elim ((isLineComm_iff.mp isLineComm_ex20Comm).2 i j hij hsucc _ _ hP)

/-- The glued map `glueProcessMap ex20Tuple` is a Lamport clock for `ex20Comm`. -/
theorem isLamportClock_glueProcessMap_ex20Tuple :
    IsLamportClock (fun _ : Fin 3 ↦ Fin 2) ex20Comm (glueProcessMap ex20Tuple) :=
  isWeakProcessRep_ex20Tuple.isLamportClock_glueProcessMap

/-- Failure of naive pairwise gluing (and non-invertibility of Lamport clocks):
`ex20Tuple 0 0 = 0 < 1 = ex20Tuple 2 0`, yet $\langle 0, 0 \rangle$ does not causally precede
$\langle 2, 0 \rangle$ in `ex20Comm`. -/
theorem ex20_lt_and_not_causalPrecedence :
    ex20Tuple 0 0 < ex20Tuple 2 0 ∧
      ¬ causalPrecedence (fun _ : Fin 3 ↦ Fin 2) ex20Comm ⟨0, 0⟩ ⟨2, 0⟩ := by
  refine ⟨by norm_num, fun h ↦ ?_⟩
  obtain ⟨m, _, hm2⟩ :=
    (isLineComm_ex20Comm.causalPrecedence_add_two_iff (j := 1) rfl rfl).mp h
  obtain ⟨_, _, _, hP, _⟩ := commClosure_iff.mp hm2
  simp only [ex20Comm_iff] at hP; omega

/-- The singleton family `(fun _ : Fin 1 ↦ ex20Tuple)` fails `IsStrictCausalProcessRep` on
`ex20Comm`. -/
theorem not_isStrictCausalProcessRep_ex20Tuple :
    ¬ IsStrictCausalProcessRep (fun _ : Fin 3 ↦ Fin 2) ex20Comm (fun _ : Fin 1 ↦ ex20Tuple) := by
  intro h
  exact ex20_lt_and_not_causalPrecedence.2
    (((isStrictCausalProcessRep_iff.mp h).2 (by decide : (0 : Fin 3) ≠ 2) 0 0).mpr
      fun _ ↦ ex20_lt_and_not_causalPrecedence.1)

/-- The singleton family `(fun _ : Fin 1 ↦ ex20Tuple)` fails `IsCausalProcessRep` on `ex20Comm`. -/
theorem not_isCausalProcessRep_ex20Tuple :
    ¬ IsCausalProcessRep (fun _ : Fin 3 ↦ Fin 2) ex20Comm (fun _ : Fin 1 ↦ ex20Tuple) :=
  fun h ↦ not_isStrictCausalProcessRep_ex20Tuple h.isStrictCausalProcessRep

end PairwiseAggregationCounterexample

section LineCommunicationAggregation

/-- Initial row-$r$ seed family placing `u r` on process $r$, `v r` on process $r + 1$, and
constant $1/2$ elsewhere. -/
noncomputable def lineSeed {n : ℕ} (X : Fin n → Type*)
    (u : ∀ r : Fin (n - 1), X ⟨r.1, by omega⟩ → ℝ)
    (v : ∀ r : Fin (n - 1), X ⟨r.1 + 1, by omega⟩ → ℝ)
    (r : Fin (n - 1)) (j : Fin n) : X j → ℝ :=
  if h0 : j = ⟨r.1, by omega⟩ then h0 ▸ u r
  else if h1 : j = ⟨r.1 + 1, by omega⟩ then h1 ▸ v r
  else fun _ ↦ 1 / 2

theorem lineSeed_def {n : ℕ} (X : Fin n → Type*)
    (u : ∀ r : Fin (n - 1), X ⟨r.1, by omega⟩ → ℝ)
    (v : ∀ r : Fin (n - 1), X ⟨r.1 + 1, by omega⟩ → ℝ)
    (r : Fin (n - 1)) (j : Fin n) :
    lineSeed X u v r j =
      if h0 : j = ⟨r.1, by omega⟩ then h0 ▸ u r
      else if h1 : j = ⟨r.1 + 1, by omega⟩ then h1 ▸ v r
      else fun _ ↦ 1 / 2 := by rfl

/-- Entry $(r, j)$ of the $n$-process aggregation table: `u r` at $j = r$, iterated
`lineLowerStep` for $j < r$, `v r` at $j = r + 1$, and iterated `lineUpperStep` for
$j > r + 1$. -/
noncomputable def lineTableTerm {n : ℕ} (X : Fin n → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop)
    (u : ∀ r : Fin (n - 1), X ⟨r.1, by omega⟩ → ℝ)
    (v : ∀ r : Fin (n - 1), X ⟨r.1 + 1, by omega⟩ → ℝ)
    (r : Fin (n - 1)) (j : Fin n) : X j → ℝ :=
  if j.1 ≤ r.1 then (lineLowerStep X P)^[r.1 - j.1] (lineSeed X u v r) j
  else (lineUpperStep X P)^[j.1 - (r.1 + 1)] (lineSeed X u v r) j

theorem lineTableTerm_def {n : ℕ} (X : Fin n → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop)
    (u : ∀ r : Fin (n - 1), X ⟨r.1, by omega⟩ → ℝ)
    (v : ∀ r : Fin (n - 1), X ⟨r.1 + 1, by omega⟩ → ℝ) (r : Fin (n - 1)) (j : Fin n) :
    lineTableTerm X P u v r j =
      if j.1 ≤ r.1 then (lineLowerStep X P)^[r.1 - j.1] (lineSeed X u v r) j
      else (lineUpperStep X P)^[j.1 - (r.1 + 1)] (lineSeed X u v r) j := by rfl

/-- Evaluation of `lineTableTerm` on the diagonal column $j = r$. -/
@[simp] theorem lineTableTerm_self {n : ℕ} (X : Fin n → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop)
    (u : ∀ r : Fin (n - 1), X ⟨r.1, by omega⟩ → ℝ)
    (v : ∀ r : Fin (n - 1), X ⟨r.1 + 1, by omega⟩ → ℝ) (r : Fin (n - 1)) :
    lineTableTerm X P u v r ⟨r.1, by omega⟩ = u r := by simp [lineTableTerm_def, lineSeed_def]

/-- Evaluation of `lineTableTerm` on the superdiagonal column $j = r + 1$. -/
@[simp] theorem lineTableTerm_succ {n : ℕ} (X : Fin n → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop)
    (u : ∀ r : Fin (n - 1), X ⟨r.1, by omega⟩ → ℝ)
    (v : ∀ r : Fin (n - 1), X ⟨r.1 + 1, by omega⟩ → ℝ) (r : Fin (n - 1)) :
    lineTableTerm X P u v r ⟨r.1 + 1, by omega⟩ = v r := by
  have hne : (⟨r.1 + 1, by omega⟩ : Fin n) ≠ ⟨r.1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [lineTableTerm_def, lineSeed_def, hne]

/-- Downward recurrence of `lineTableTerm` across $i + 1 = j \le r$. -/
theorem lineTableTerm_lower_step {n : ℕ} (X : Fin n → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop)
    (u : ∀ r : Fin (n - 1), X ⟨r.1, by omega⟩ → ℝ)
    (v : ∀ r : Fin (n - 1), X ⟨r.1 + 1, by omega⟩ → ℝ)
    (r : Fin (n - 1)) {i j : Fin n} (hij : i.1 + 1 = j.1) (hjr : j.1 ≤ r.1) :
    lineTableTerm X P u v r i = lowerCommOp (P i j) (lineTableTerm X P u v r j) := by
  have hir : i.1 ≤ r.1 := by omega
  have hsub : r.1 - i.1 = (r.1 - j.1) + 1 := by omega
  have hin : i.1 + 1 < n := by omega
  have hkj : j = ⟨i.1 + 1, hin⟩ := Fin.ext hij.symm
  subst hkj
  simp only [lineTableTerm_def, hir, hjr, ↓reduceIte, hsub, Function.iterate_succ_apply',
    lineLowerStep_def, hin, ↓reduceDIte]

/-- Upward recurrence of `lineTableTerm` across $r + 1 \le i$ and $i + 1 = j$. -/
theorem lineTableTerm_upper_step {n : ℕ} (X : Fin n → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop)
    (u : ∀ r : Fin (n - 1), X ⟨r.1, by omega⟩ → ℝ)
    (v : ∀ r : Fin (n - 1), X ⟨r.1 + 1, by omega⟩ → ℝ)
    (r : Fin (n - 1)) {i j : Fin n} (hij : i.1 + 1 = j.1) (hri : r.1 + 1 ≤ i.1) :
    lineTableTerm X P u v r j = upperCommOp (P i j) (lineTableTerm X P u v r i) := by
  have hni : ¬ i.1 ≤ r.1 := by omega
  have hnj : ¬ j.1 ≤ r.1 := by omega
  have hsub : j.1 - (r.1 + 1) = (i.1 - (r.1 + 1)) + 1 := by omega
  have hj0 : 0 < j.1 := by omega
  have hi_lt : j.1 - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2
  have hij' : i = ⟨j.1 - 1, hi_lt⟩ := Fin.ext (by dsimp; omega)
  subst hij'
  simp only [lineTableTerm_def, hni, hnj, ↓reduceIte, hsub, Function.iterate_succ_apply',
    lineUpperStep_def, hj0, ↓reduceDIte]

private lemma lineTableTerm_mem_Icc_and_monotone {n : ℕ} {X : Fin n → Type*}
    [∀ i, Preorder (X i)] {P : ∀ i j : Fin n, X i → X j → Prop}
    {u : ∀ r : Fin (n - 1), X ⟨r.1, by omega⟩ → ℝ}
    {v : ∀ r : Fin (n - 1), X ⟨r.1 + 1, by omega⟩ → ℝ}
    (hu_mem : ∀ (r : Fin (n - 1)) (x : X ⟨r.1, by omega⟩), u r x ∈ Set.Ioo (0 : ℝ) 1)
    (hv_mem : ∀ (r : Fin (n - 1)) (y : X ⟨r.1 + 1, by omega⟩), v r y ∈ Set.Ioo (0 : ℝ) 1)
    (hu_mono : ∀ r : Fin (n - 1), Monotone (u r)) (hv_mono : ∀ r : Fin (n - 1), Monotone (v r))
    (r : Fin (n - 1)) (j : Fin n) :
    (∀ x : X j, lineTableTerm X P u v r j x ∈ Set.Icc (0 : ℝ) 1) ∧
      Monotone (lineTableTerm X P u v r j) := by
  have hseed_mem : ∀ (k : Fin n) (x : X k), lineSeed X u v r k x ∈ Set.Icc (0 : ℝ) 1 := by
    intro k x
    by_cases h0 : k = ⟨r.1, by omega⟩
    · subst h0; simp only [lineSeed_def, ↓reduceDIte]
      exact ⟨(hu_mem r x).1.le, (hu_mem r x).2.le⟩
    · by_cases h1 : k = ⟨r.1 + 1, by omega⟩
      · subst h1; simp only [lineSeed_def, h0, ↓reduceDIte]
        exact ⟨(hv_mem r x).1.le, (hv_mem r x).2.le⟩
      · simp only [lineSeed_def, h0, h1, ↓reduceDIte]; norm_num
  have hseed_mono : ∀ k : Fin n, Monotone (lineSeed X u v r k) := by
    intro k
    by_cases h0 : k = ⟨r.1, by omega⟩
    · subst h0; simp only [lineSeed_def, ↓reduceDIte]; exact hu_mono r
    · by_cases h1 : k = ⟨r.1 + 1, by omega⟩
      · subst h1; simp only [lineSeed_def, h0, ↓reduceDIte]; exact hv_mono r
      · simp only [lineSeed_def, h0, h1, ↓reduceDIte]; exact monotone_const
  rw [lineTableTerm_def]
  split_ifs
  · exact ⟨iterate_lineLowerStep_mem_Icc P hseed_mem _ j,
      monotone_iterate_lineLowerStep P hseed_mem hseed_mono _ j⟩
  · exact ⟨iterate_lineUpperStep_mem_Icc P hseed_mem _ j,
      monotone_iterate_lineUpperStep P hseed_mem hseed_mono _ j⟩

/-- Column-summed weak representation $w_j(x) = \sum_{r=0}^{n-2} T_{r, j}(x)$ aggregating pairwise
biorder representations along a line communication on $n$ processes. -/
noncomputable def lineWeakRep {n : ℕ} (X : Fin n → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop)
    (u : ∀ r : Fin (n - 1), X ⟨r.1, by omega⟩ → ℝ)
    (v : ∀ r : Fin (n - 1), X ⟨r.1 + 1, by omega⟩ → ℝ) (j : Fin n) (x : X j) : ℝ :=
  ∑ r : Fin (n - 1), lineTableTerm X P u v r j x

theorem lineWeakRep_def {n : ℕ} (X : Fin n → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop)
    (u : ∀ r : Fin (n - 1), X ⟨r.1, by omega⟩ → ℝ)
    (v : ∀ r : Fin (n - 1), X ⟨r.1 + 1, by omega⟩ → ℝ) (j : Fin n) (x : X j) :
    lineWeakRep X P u v j x = ∑ r : Fin (n - 1), lineTableTerm X P u v r j x := by rfl

private lemma fin_pred_lt {n : ℕ} (r : Fin (n - 1)) : r.1 < n := by omega
private lemma fin_succ_lt {n : ℕ} (r : Fin (n - 1)) : r.1 + 1 < n := by omega

/-- **Line-communication aggregation theorem**: for $n \ge 2$ linearly ordered processes $X_i$ with
line communication $P$, if each adjacent biorder $\overline{P}_{r, r+1}$ is represented by a
$(0, 1)$-valued pair $(u_r, v_r)$ whose components also represent $(X_r, \le)$ and $(X_{r+1},
\le)$, then `lineWeakRep X P u v` is a weak process representation of $(X, P)$. -/
theorem isWeakProcessRep_lineWeakRep {n : ℕ} (hn : 2 ≤ n)
    (X : Fin n → Type*) [∀ i, LinearOrder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop) (hL : IsLineComm P)
    (u : ∀ r : Fin (n - 1), X ⟨r.1, by omega⟩ → ℝ)
    (v : ∀ r : Fin (n - 1), X ⟨r.1 + 1, by omega⟩ → ℝ)
    (hu_mem : ∀ (r : Fin (n - 1)) (x : X ⟨r.1, by omega⟩), u r x ∈ Set.Ioo (0 : ℝ) 1)
    (hv_mem : ∀ (r : Fin (n - 1)) (y : X ⟨r.1 + 1, by omega⟩), v r y ∈ Set.Ioo (0 : ℝ) 1)
    (hbi : ∀ r : Fin (n - 1),
      RepresentsBiorder (commClosure (P ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩)) (u r) (v r))
    (hu_rep : ∀ r : Fin (n - 1), RepresentsTotalPreorder (· ≤ ·) (u r))
    (hv_rep : ∀ r : Fin (n - 1), RepresentsTotalPreorder (· ≤ ·) (v r)) :
    IsWeakProcessRep X P (lineWeakRep X P u v) := by
  have hu_sm : ∀ r : Fin (n - 1), StrictMono (u r) :=
    fun r ↦ representsTotalPreorder_le_iff_strictMono.mp (hu_rep r)
  have hv_sm : ∀ r : Fin (n - 1), StrictMono (v r) :=
    fun r ↦ representsTotalPreorder_le_iff_strictMono.mp (hv_rep r)
  have hterm := fun r j ↦ lineTableTerm_mem_Icc_and_monotone (X := X) (P := P)
    hu_mem hv_mem (fun r' ↦ (hu_sm r').monotone) (fun r' ↦ (hv_sm r').monotone) r j
  refine isWeakProcessRep_iff.mpr ⟨fun j ↦ ?_, fun i j hij x y hcl ↦ ?_⟩
  · rw [representsTotalPreorder_le_iff_strictMono]
    intro x y hxy
    rw [lineWeakRep_def, lineWeakRep_def]
    have hex : ∃ r₀ : Fin (n - 1),
        lineTableTerm X P u v r₀ j x < lineTableTerm X P u v r₀ j y := by
      by_cases hj : j.1 < n - 1
      · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin (n - 1), j = ⟨r₀.1, fin_pred_lt r₀⟩ :=
          ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
        subst hr₀; exact ⟨r₀, by rw [lineTableTerm_self]; exact hu_sm r₀ hxy⟩
      · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin (n - 1), j = ⟨r₀.1 + 1, fin_succ_lt r₀⟩ :=
          ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
        subst hr₀; exact ⟨r₀, by rw [lineTableTerm_succ]; exact hv_sm r₀ hxy⟩
    obtain ⟨r₀, hr₀⟩ := hex
    exact Finset.sum_lt_sum (fun r _ ↦ (hterm r j).2 hxy.le) ⟨r₀, Finset.mem_univ r₀, hr₀⟩
  · by_cases hsucc : (i : ℕ) + 1 = (j : ℕ)
    · rw [lineWeakRep_def, lineWeakRep_def]
      obtain ⟨r₀, hi_eq, hj_eq⟩ :
          ∃ r₀ : Fin (n - 1), i = ⟨r₀.1, fin_pred_lt r₀⟩ ∧ j = ⟨r₀.1 + 1, fin_succ_lt r₀⟩ :=
        ⟨⟨i.1, by omega⟩, Fin.ext rfl, Fin.ext hsucc.symm⟩
      subst hi_eq hj_eq
      have hr₀_lt : lineTableTerm X P u v r₀ ⟨r₀.1, fin_pred_lt r₀⟩ x <
          lineTableTerm X P u v r₀ ⟨r₀.1 + 1, fin_succ_lt r₀⟩ y := by
        rw [lineTableTerm_self, lineTableTerm_succ]
        exact (representsBiorder_iff.mp (hbi r₀) x y).mp hcl
      refine Finset.sum_lt_sum (fun r _ ↦ ?_) ⟨r₀, Finset.mem_univ r₀, hr₀_lt⟩
      by_cases hcmp : r.1 = r₀.1
      · have hrr : r = r₀ := Fin.ext hcmp
        subst hrr; exact hr₀_lt.le
      · by_cases hgt : r₀.1 + 1 ≤ r.1
        · rw [lineTableTerm_lower_step X P u v r (j := ⟨r₀.1 + 1, fin_succ_lt r₀⟩) rfl hgt]
          exact lowerCommOp_le_of_commClosure (hterm r _).1 hcl
        · have hlt_r : r.1 + 1 ≤ r₀.1 := by omega
          rw [lineTableTerm_upper_step X P u v r
            (i := ⟨r₀.1, fin_pred_lt r₀⟩) (j := ⟨r₀.1 + 1, fin_succ_lt r₀⟩) rfl hlt_r]
          exact le_upperCommOp_of_commClosure (hterm r _).1 hcl
    · obtain ⟨_, _, _, hP, _⟩ := commClosure_iff.mp hcl
      exact False.elim ((isLineComm_iff.mp hL).2 i j hij hsucc _ _ hP)

/-- Rescaled line-communication aggregation for arbitrary $\mathbb{R}$-valued representations
$(u_r, v_r)$ (without assuming $(0, 1)$-bounded codomains in advance). -/
theorem exists_isWeakProcessRep_of_isLineComm {n : ℕ} (hn : 2 ≤ n)
    (X : Fin n → Type*) [∀ i, LinearOrder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop) (hL : IsLineComm P)
    (u : ∀ r : Fin (n - 1), X ⟨r.1, by omega⟩ → ℝ)
    (v : ∀ r : Fin (n - 1), X ⟨r.1 + 1, by omega⟩ → ℝ)
    (hbi : ∀ r : Fin (n - 1),
      RepresentsBiorder (commClosure (P ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩)) (u r) (v r))
    (hu_rep : ∀ r : Fin (n - 1), RepresentsTotalPreorder (· ≤ ·) (u r))
    (hv_rep : ∀ r : Fin (n - 1), RepresentsTotalPreorder (· ≤ ·) (v r)) :
    ∃ w : ∀ j : Fin n, X j → ℝ, IsWeakProcessRep X P w :=
  ⟨lineWeakRep X P (fun r ↦ unitOpenScale ∘ u r) (fun r ↦ unitOpenScale ∘ v r),
    isWeakProcessRep_lineWeakRep hn X P hL _ _
      (fun r x ↦ unitOpenScale_mem_Ioo (u r x))
      (fun r y ↦ unitOpenScale_mem_Ioo (v r y))
      (fun r ↦ (hbi r).unitOpenScale_comp)
      (fun r ↦ (hu_rep r).unitOpenScale_comp)
      (fun r ↦ (hv_rep r).unitOpenScale_comp)⟩

/-- Explicit three-process weak representation
$(u_1 + \underline{\mathrm{op}}(u_2),\, v_1 + u_2,\, v_2 + \overline{\mathrm{op}}(v_1))$
aggregating two adjacent biorder representations $(u_1, v_1)$ and $(u_2, v_2)$. -/
noncomputable def threeProcessWeakRep (X : Fin 3 → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin 3, X i → X j → Prop)
    (u₁ : X 0 → ℝ) (v₁ u₂ : X 1 → ℝ) (v₂ : X 2 → ℝ) :
    ∀ i : Fin 3, X i → ℝ
  | ⟨0, _⟩ => fun x ↦ u₁ x + lowerCommOp (P 0 1) u₂ x
  | ⟨1, _⟩ => fun y ↦ v₁ y + u₂ y
  | ⟨2, _⟩ => fun z ↦ v₂ z + upperCommOp (P 1 2) v₁ z

theorem threeProcessWeakRep_def (X : Fin 3 → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin 3, X i → X j → Prop)
    (u₁ : X 0 → ℝ) (v₁ u₂ : X 1 → ℝ) (v₂ : X 2 → ℝ) (i : Fin 3) :
    threeProcessWeakRep X P u₁ v₁ u₂ v₂ i = match i with
      | ⟨0, _⟩ => fun x ↦ u₁ x + lowerCommOp (P 0 1) u₂ x
      | ⟨1, _⟩ => fun y ↦ v₁ y + u₂ y
      | ⟨2, _⟩ => fun z ↦ v₂ z + upperCommOp (P 1 2) v₁ z := by rfl

/-- Evaluation of `threeProcessWeakRep` on process $0$. -/
@[simp] theorem threeProcessWeakRep_zero (X : Fin 3 → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin 3, X i → X j → Prop)
    (u₁ : X 0 → ℝ) (v₁ u₂ : X 1 → ℝ) (v₂ : X 2 → ℝ) (x : X 0) :
    threeProcessWeakRep X P u₁ v₁ u₂ v₂ 0 x = u₁ x + lowerCommOp (P 0 1) u₂ x := by rfl

/-- Evaluation of `threeProcessWeakRep` on process $1$. -/
@[simp] theorem threeProcessWeakRep_one (X : Fin 3 → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin 3, X i → X j → Prop)
    (u₁ : X 0 → ℝ) (v₁ u₂ : X 1 → ℝ) (v₂ : X 2 → ℝ) (y : X 1) :
    threeProcessWeakRep X P u₁ v₁ u₂ v₂ 1 y = v₁ y + u₂ y := by rfl

/-- Evaluation of `threeProcessWeakRep` on process $2$. -/
@[simp] theorem threeProcessWeakRep_two (X : Fin 3 → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin 3, X i → X j → Prop)
    (u₁ : X 0 → ℝ) (v₁ u₂ : X 1 → ℝ) (v₂ : X 2 → ℝ) (z : X 2) :
    threeProcessWeakRep X P u₁ v₁ u₂ v₂ 2 z = v₂ z + upperCommOp (P 1 2) v₁ z := by rfl

/-- Counterexample showing that three-process line aggregation requires $u_1, v_1, u_2, v_2$ to
represent the local total orders $\precsim_i$ and not merely the biorders $\overline{P}_{01}$ and
$\overline{P}_{12}$ (or their traces): on three `Fin 2` chains with empty line communication,
$(u_i, v_i) = (1/2, 1/3)$ are $(0, 1)$-valued representations of $\overline{P}_{01},
\overline{P}_{12}$ and their indiscrete traces, yet `threeProcessWeakRep` is constant on each
`Fin 2` chain and fails `IsWeakProcessRep`. -/
theorem not_isWeakProcessRep_threeProcessWeakRep_without_chain_rep :
    let P : ∀ _ _ : Fin 3, Fin 2 → Fin 2 → Prop := fun _ _ _ _ ↦ False
    let u₁ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let v₁ : Fin 2 → ℝ := fun _ ↦ 1 / 3
    let u₂ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let v₂ : Fin 2 → ℝ := fun _ ↦ 1 / 3
    IsProcessComm (X := fun _ : Fin 3 ↦ Fin 2) P ∧
      IsLineComm (X := fun _ : Fin 3 ↦ Fin 2) P ∧
      IsCausalMessageFamily (X := fun _ : Fin 3 ↦ Fin 2) P ∧
      Std.Irrefl (causalPrecedence (fun _ : Fin 3 ↦ Fin 2) P) ∧
      (∀ x, u₁ x ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ y, v₁ y ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ y, u₂ y ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ z, v₂ z ∈ Set.Ioo (0 : ℝ) 1) ∧
      RepresentsBiorder (commClosure (P 0 1)) u₁ v₁ ∧
      RepresentsBiorder (commClosure (P 1 2)) u₂ v₂ ∧
      RepresentsTotalPreorder (weakLeftTrace (commClosure (P 0 1))) u₁ ∧
      RepresentsTotalPreorder (weakRightTrace (commClosure (P 0 1))) v₁ ∧
      RepresentsTotalPreorder (weakLeftTrace (commClosure (P 1 2))) u₂ ∧
      RepresentsTotalPreorder (weakRightTrace (commClosure (P 1 2))) v₂ ∧
      ¬ IsWeakProcessRep (fun _ : Fin 3 ↦ Fin 2) P (threeProcessWeakRep _ P u₁ v₁ u₂ v₂) := by
  dsimp only
  let P : ∀ _ _ : Fin 3, Fin 2 → Fin 2 → Prop := fun _ _ _ _ ↦ False
  let u₁ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let v₁ : Fin 2 → ℝ := fun _ ↦ 1 / 3
  let u₂ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let v₂ : Fin 2 → ℝ := fun _ ↦ 1 / 3
  have hncl : ∀ (i j : Fin 3) (x y : Fin 2), ¬ commClosure (P i j) x y := by
    intro _ _ _ _ h; obtain ⟨_, _, _, hQ, _⟩ := commClosure_iff.mp h; exact hQ
  have hP : IsProcessComm (X := fun _ : Fin 3 ↦ Fin 2) P :=
    isProcessComm_iff.mpr ⟨fun _ _ _ h ↦ h, fun _ _ _ ↦ IsCommunication.of_finite
      (fun _ _ _ h ↦ False.elim h) (fun _ _ _ h ↦ False.elim h)⟩
  have hL : IsLineComm (X := fun _ : Fin 3 ↦ Fin 2) P :=
    isLineComm_iff_forall_imp_succ.mpr fun _ _ _ _ h ↦ False.elim h
  have hC : IsCausalMessageFamily (X := fun _ : Fin 3 ↦ Fin 2) P :=
    isCausalMessageFamily_iff.mpr fun _ _ _ ↦ isCausalMessageOrder_empty
  have hbi01 : RepresentsBiorder (commClosure (P 0 1)) u₁ v₁ :=
    representsBiorder_iff.mpr fun x y ↦ ⟨fun h ↦ False.elim (hncl 0 1 x y h),
      fun h ↦ by norm_num [u₁, v₁] at h⟩
  have hbi12 : RepresentsBiorder (commClosure (P 1 2)) u₂ v₂ :=
    representsBiorder_iff.mpr fun y z ↦ ⟨fun h ↦ False.elim (hncl 1 2 y z h),
      fun h ↦ by norm_num [u₂, v₂] at h⟩
  have htrL (i j : Fin 3) (c : ℝ) :
      RepresentsTotalPreorder (weakLeftTrace (commClosure (P i j))) (fun _ : Fin 2 ↦ c) :=
    representsTotalPreorder_iff.mpr fun a b ↦
      ⟨fun _ ↦ le_rfl,
        fun _ ↦ weakLeftTrace_iff_forall.mpr fun z hz ↦ False.elim (hncl i j b z hz)⟩
  have htrR (i j : Fin 3) (c : ℝ) :
      RepresentsTotalPreorder (weakRightTrace (commClosure (P i j))) (fun _ : Fin 2 ↦ c) :=
    representsTotalPreorder_iff.mpr fun x y ↦
      ⟨fun _ ↦ le_rfl,
        fun _ ↦ weakRightTrace_iff_forall.mpr fun a ha ↦ False.elim (hncl i j a x ha)⟩
  refine ⟨hP, hL, hC, hL.irrefl_causalPrecedence,
    fun _ ↦ by norm_num [u₁], fun _ ↦ by norm_num [v₁],
    fun _ ↦ by norm_num [u₂], fun _ ↦ by norm_num [v₂],
    hbi01, hbi12, htrL 0 1 (1 / 2), htrR 0 1 (1 / 3), htrL 1 2 (1 / 2), htrR 1 2 (1 / 3),
    fun hw ↦ ?_⟩
  have h10 : (1 : Fin 2) ≤ 0 :=
    (representsTotalPreorder_iff.mp ((isWeakProcessRep_iff.mp hw).1 1) 1 0).mpr (by simp)
  exact absurd h10 (by decide)

private lemma sum_fin_two (f : Fin 2 → ℝ) : (∑ r : Fin 2, f r) = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact finTwo_cases r
  rw [huniv, Finset.sum_pair (by decide)]

/-- **Three-process line aggregation**: if $(u_1, v_1)$ and $(u_2, v_2)$ are $(0, 1)$-valued
biorder representations of $\overline{P}_{01}$ and $\overline{P}_{12}$ whose components also
represent the local chains $X_0, X_1, X_2$, then `threeProcessWeakRep` is a weak process
representation of $(X, P)$. -/
theorem isWeakProcessRep_threeProcessWeakRep
    (X : Fin 3 → Type*) [∀ i, LinearOrder (X i)]
    (P : ∀ i j : Fin 3, X i → X j → Prop) (hL : IsLineComm P)
    (u₁ : X 0 → ℝ) (v₁ u₂ : X 1 → ℝ) (v₂ : X 2 → ℝ)
    (hu₁_mem : ∀ x, u₁ x ∈ Set.Ioo (0 : ℝ) 1)
    (hv₁_mem : ∀ y, v₁ y ∈ Set.Ioo (0 : ℝ) 1)
    (hu₂_mem : ∀ y, u₂ y ∈ Set.Ioo (0 : ℝ) 1)
    (hv₂_mem : ∀ z, v₂ z ∈ Set.Ioo (0 : ℝ) 1)
    (hbi₁ : RepresentsBiorder (commClosure (P 0 1)) u₁ v₁)
    (hbi₂ : RepresentsBiorder (commClosure (P 1 2)) u₂ v₂)
    (hu₁_rep : RepresentsTotalPreorder (· ≤ ·) u₁)
    (hv₁_rep : RepresentsTotalPreorder (· ≤ ·) v₁)
    (hu₂_rep : RepresentsTotalPreorder (· ≤ ·) u₂)
    (hv₂_rep : RepresentsTotalPreorder (· ≤ ·) v₂) :
    IsWeakProcessRep X P (threeProcessWeakRep X P u₁ v₁ u₂ v₂) := by
  let u : ∀ r : Fin (3 - 1), X ⟨r.1, by omega⟩ → ℝ
    | ⟨0, _⟩ => u₁
    | ⟨1, _⟩ => u₂
  let v : ∀ r : Fin (3 - 1), X ⟨r.1 + 1, by omega⟩ → ℝ
    | ⟨0, _⟩ => v₁
    | ⟨1, _⟩ => v₂
  have hmain := isWeakProcessRep_lineWeakRep (by decide : 2 ≤ 3) X P hL u v
    (fun | ⟨0, _⟩ => hu₁_mem | ⟨1, _⟩ => hu₂_mem)
    (fun | ⟨0, _⟩ => hv₁_mem | ⟨1, _⟩ => hv₂_mem)
    (fun | ⟨0, _⟩ => hbi₁ | ⟨1, _⟩ => hbi₂)
    (fun | ⟨0, _⟩ => hu₁_rep | ⟨1, _⟩ => hu₂_rep)
    (fun | ⟨0, _⟩ => hv₁_rep | ⟨1, _⟩ => hv₂_rep)
  have heq : threeProcessWeakRep X P u₁ v₁ u₂ v₂ = lineWeakRep X P u v := by
    ext j x
    rcases finThree_cases j with rfl | rfl | rfl
    · rw [threeProcessWeakRep_zero, lineWeakRep_def, sum_fin_two]
      have h0 : lineTableTerm X P u v 0 0 x = u₁ x := congrFun (lineTableTerm_self X P u v 0) x
      have h1 : lineTableTerm X P u v 1 0 x = lowerCommOp (P 0 1) u₂ x := by
        rw [lineTableTerm_lower_step X P u v 1 (j := 1) rfl le_rfl]
        exact congrArg (fun f ↦ lowerCommOp (P 0 1) f x) (lineTableTerm_self X P u v 1)
      rw [h0, h1]
    · rw [threeProcessWeakRep_one, lineWeakRep_def, sum_fin_two]
      have h0 : lineTableTerm X P u v 0 1 x = v₁ x := congrFun (lineTableTerm_succ X P u v 0) x
      have h1 : lineTableTerm X P u v 1 1 x = u₂ x := congrFun (lineTableTerm_self X P u v 1) x
      rw [h0, h1]
    · rw [threeProcessWeakRep_two, lineWeakRep_def, sum_fin_two]
      have h0 : lineTableTerm X P u v 0 2 x = upperCommOp (P 1 2) v₁ x := by
        rw [lineTableTerm_upper_step X P u v 0 (i := 1) rfl le_rfl]
        exact congrArg (fun f ↦ upperCommOp (P 1 2) f x) (lineTableTerm_succ X P u v 0)
      have h1 : lineTableTerm X P u v 1 2 x = v₂ x := congrFun (lineTableTerm_succ X P u v 1) x
      rw [h0, h1, add_comm]
  rwa [heq]

/-- Arbitrary-$\mathbb{R}$ three-process line aggregation obtained by rescaling each real-valued
scale into $(0, 1)$ via `unitOpenScale`. -/
theorem exists_isWeakProcessRep_three_of_isLineComm
    (X : Fin 3 → Type*) [∀ i, LinearOrder (X i)]
    (P : ∀ i j : Fin 3, X i → X j → Prop) (hL : IsLineComm P)
    (u₁ : X 0 → ℝ) (v₁ u₂ : X 1 → ℝ) (v₂ : X 2 → ℝ)
    (hbi₁ : RepresentsBiorder (commClosure (P 0 1)) u₁ v₁)
    (hbi₂ : RepresentsBiorder (commClosure (P 1 2)) u₂ v₂)
    (hu₁_rep : RepresentsTotalPreorder (· ≤ ·) u₁)
    (hv₁_rep : RepresentsTotalPreorder (· ≤ ·) v₁)
    (hu₂_rep : RepresentsTotalPreorder (· ≤ ·) u₂)
    (hv₂_rep : RepresentsTotalPreorder (· ≤ ·) v₂) :
    ∃ w : ∀ i : Fin 3, X i → ℝ, IsWeakProcessRep X P w :=
  ⟨threeProcessWeakRep X P (unitOpenScale ∘ u₁) (unitOpenScale ∘ v₁)
      (unitOpenScale ∘ u₂) (unitOpenScale ∘ v₂),
    isWeakProcessRep_threeProcessWeakRep X P hL _ _ _ _
      (fun x ↦ unitOpenScale_mem_Ioo (u₁ x)) (fun y ↦ unitOpenScale_mem_Ioo (v₁ y))
      (fun y ↦ unitOpenScale_mem_Ioo (u₂ y)) (fun z ↦ unitOpenScale_mem_Ioo (v₂ z))
      hbi₁.unitOpenScale_comp hbi₂.unitOpenScale_comp
      hu₁_rep.unitOpenScale_comp hv₁_rep.unitOpenScale_comp
      hu₂_rep.unitOpenScale_comp hv₂_rep.unitOpenScale_comp⟩

end LineCommunicationAggregation

end Papers.arxiv_2306_16888
