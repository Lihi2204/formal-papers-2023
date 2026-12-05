module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazanin Hasheminejad, Pouria Ramazi,
   "Equilibration of Coordinating Imitation and Best-Response Dynamics", arXiv:2306.03243 (v1),
   https://arxiv.org/abs/2306.03243v1, DOI: https://doi.org/10.1109/LCSYS.2023.3292049. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03243.CoreLemmas
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Basic

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Borders, Sections, and Section-Count Monotonicity on Linear Graphs

This file formalizes left-border agents, right-border agents, border agents, sections, section
counts, admitted linear graphs, and the non-increase of the number of sections in linear graphs
and general networks admitting linear graphs.

## Main declarations

- `IsRightBorder`, `IsLeftBorder`, `IsBorder`, `IsSection`, `numSections`: section structure on
  finite linear strategy profiles, with strategy-swap and reversal symmetries.
- `fig1Profile`: verification of the five-section linear graph example and non-border agent.
- `AdmitsLinearGraph`: embedding of a linear path whose interior vertices have degree two.
- `lem_SectionReduction_in_general_paths`: repaired section-reduction lemma on full admitted
  linear graphs, together with an explicit counterexample showing the literal interior-only
  statement fails when endpoints remain fixed.
- `lem_numberOfSectionsDoesNotIncrease`: monotonicity of `numSections` along
  `SimpleGraph.pathGraph`.

## Source correspondence

Formalizes Section 3.1 border and section definitions, Figure 1, Lemma
`lem_numberOfSectionsDoesNotIncrease` (`main.tex:241-287`), and Appendix Lemma
`lem_SectionReduction_in_general_paths` (`main.tex:716-724`) of `arXiv:2306.03243v1`.

## Formalization Notes

Includes the counterexample to the literal interior-only statement of
`lem_SectionReduction_in_general_paths` (`main.tex:718-721`) and proves the repaired statement for
the full admitted linear graph matching `main.tex:722-724`.
-/

public section

namespace Papers.arxiv_2306_03243

/-! ### Border agents and sections -/

/-- Agent $i$ is a right-border if it is the rightmost agent or plays a different strategy than
agent $i + 1$. -/
def IsRightBorder {n : ℕ} (x : Fin n → Strategy) (i : Fin n) : Prop :=
  i.val + 1 = n ∨ ∃ h : i.val + 1 < n, x ⟨i.val + 1, h⟩ ≠ x i

theorem isRightBorder_def {n : ℕ} (x : Fin n → Strategy) (i : Fin n) :
    IsRightBorder x i =
      (i.val + 1 = n ∨ ∃ h : i.val + 1 < n, x ⟨i.val + 1, h⟩ ≠ x i) :=
  propext Iff.rfl

theorem isRightBorder_iff {n : ℕ} {x : Fin n → Strategy} {i : Fin n} :
    IsRightBorder x i ↔ i.val + 1 = n ∨ ∃ h : i.val + 1 < n, x ⟨i.val + 1, h⟩ ≠ x i :=
  Iff.rfl

theorem isRightBorder_iff_of_lt {n : ℕ} {x : Fin n → Strategy} {i : Fin n}
    (hi : i.val + 1 < n) :
    IsRightBorder x i ↔ x ⟨i.val + 1, hi⟩ ≠ x i := by
  rw [isRightBorder_iff]
  constructor
  · rintro (heq | ⟨_, hne⟩)
    · omega
    · exact hne
  · intro hne
    exact Or.inr ⟨hi, hne⟩

theorem isRightBorder_mk_last {n : ℕ} (x : Fin n → Strategy) (hn : 0 < n) :
    IsRightBorder x ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
  rw [isRightBorder_iff]
  exact Or.inl (by simp [Nat.sub_add_cancel hn])

@[simp] theorem isRightBorder_last {n : ℕ} (x : Fin (n + 1) → Strategy) :
    IsRightBorder x (Fin.last n) := by
  rw [isRightBorder_iff]
  exact Or.inl (by simp)

@[simp] theorem isRightBorder_castSucc {n : ℕ} (x : Fin (n + 1) → Strategy) (i : Fin n) :
    IsRightBorder x i.castSucc ↔ x i.succ ≠ x i.castSucc := by
  have hi : i.castSucc.val + 1 < n + 1 := by simp [i.isLt]
  rw [isRightBorder_iff_of_lt hi]
  rfl

/-- Constructive decidability of `IsRightBorder`. -/
instance instDecidableIsRightBorder {n : ℕ} (x : Fin n → Strategy) (i : Fin n) :
    Decidable (IsRightBorder x i) :=
  if h : i.val + 1 < n then
    decidable_of_iff (x ⟨i.val + 1, h⟩ ≠ x i) (isRightBorder_iff_of_lt h).symm
  else
    isTrue ((isRightBorder_iff).mpr (Or.inl (by omega)))

/-- Agent $i$ is a left-border if it is the leftmost agent or plays a different strategy than
agent $i - 1$. -/
def IsLeftBorder {n : ℕ} (x : Fin n → Strategy) (i : Fin n) : Prop :=
  i.val = 0 ∨ ∃ h : 0 < i.val, x ⟨i.val - 1, by omega⟩ ≠ x i

theorem isLeftBorder_def {n : ℕ} (x : Fin n → Strategy) (i : Fin n) :
    IsLeftBorder x i =
      (i.val = 0 ∨ ∃ h : 0 < i.val, x ⟨i.val - 1, by omega⟩ ≠ x i) :=
  propext Iff.rfl

theorem isLeftBorder_iff {n : ℕ} {x : Fin n → Strategy} {i : Fin n} :
    IsLeftBorder x i ↔ i.val = 0 ∨ ∃ h : 0 < i.val, x ⟨i.val - 1, by omega⟩ ≠ x i :=
  Iff.rfl

theorem isLeftBorder_iff_of_pos {n : ℕ} {x : Fin n → Strategy} {i : Fin n} (hi : 0 < i.val) :
    IsLeftBorder x i ↔ x ⟨i.val - 1, by omega⟩ ≠ x i := by
  rw [isLeftBorder_iff]
  constructor
  · rintro (hz | ⟨_, hne⟩)
    · omega
    · exact hne
  · intro hne
    exact Or.inr ⟨hi, hne⟩

theorem isLeftBorder_mk_zero {n : ℕ} (x : Fin n → Strategy) (hn : 0 < n) :
    IsLeftBorder x ⟨0, hn⟩ := by
  rw [isLeftBorder_iff]
  exact Or.inl rfl

@[simp] theorem isLeftBorder_zero {n : ℕ} (x : Fin (n + 1) → Strategy) :
    IsLeftBorder x 0 := by
  rw [isLeftBorder_iff]
  exact Or.inl rfl

@[simp] theorem isLeftBorder_succ {n : ℕ} (x : Fin (n + 1) → Strategy) (i : Fin n) :
    IsLeftBorder x i.succ ↔ x i.castSucc ≠ x i.succ := by
  have hi : 0 < i.succ.val := by simp
  rw [isLeftBorder_iff_of_pos hi]
  rfl

/-- Constructive decidability of `IsLeftBorder`. -/
instance instDecidableIsLeftBorder {n : ℕ} (x : Fin n → Strategy) (i : Fin n) :
    Decidable (IsLeftBorder x i) :=
  if h : 0 < i.val then
    decidable_of_iff (x ⟨i.val - 1, by omega⟩ ≠ x i) (isLeftBorder_iff_of_pos h).symm
  else
    isTrue ((isLeftBorder_iff).mpr (Or.inl (by omega)))

/-- Agent $i$ is a border agent if it is a left-border or a right-border. -/
def IsBorder {n : ℕ} (x : Fin n → Strategy) (i : Fin n) : Prop :=
  IsLeftBorder x i ∨ IsRightBorder x i

theorem isBorder_def {n : ℕ} (x : Fin n → Strategy) (i : Fin n) :
    IsBorder x i = (IsLeftBorder x i ∨ IsRightBorder x i) :=
  propext Iff.rfl

@[simp] theorem isBorder_iff {n : ℕ} {x : Fin n → Strategy} {i : Fin n} :
    IsBorder x i ↔ IsLeftBorder x i ∨ IsRightBorder x i :=
  Iff.rfl

/-- Constructive decidability of `IsBorder`. -/
instance instDecidableIsBorder {n : ℕ} (x : Fin n → Strategy) (i : Fin n) :
    Decidable (IsBorder x i) :=
  decidable_of_iff (IsLeftBorder x i ∨ IsRightBorder x i) isBorder_iff.symm

/-- Agents $p \le \dots \le q$ form a section if $p$ is a left-border, $q$ is a right-border, and
all agents in $[p, q]$ play the same strategy. -/
def IsSection {n : ℕ} (x : Fin n → Strategy) (p q : Fin n) : Prop :=
  p ≤ q ∧ IsLeftBorder x p ∧ IsRightBorder x q ∧ ∀ k, p ≤ k → k ≤ q → x k = x p

theorem isSection_def {n : ℕ} (x : Fin n → Strategy) (p q : Fin n) :
    IsSection x p q =
      (p ≤ q ∧ IsLeftBorder x p ∧ IsRightBorder x q ∧ ∀ k, p ≤ k → k ≤ q → x k = x p) :=
  propext Iff.rfl

theorem isSection_iff {n : ℕ} {x : Fin n → Strategy} {p q : Fin n} :
    IsSection x p q ↔
      p ≤ q ∧ IsLeftBorder x p ∧ IsRightBorder x q ∧ ∀ k, p ≤ k → k ≤ q → x k = x p :=
  Iff.rfl

/-- Constructive decidability of `IsSection`. -/
instance instDecidableIsSection {n : ℕ} (x : Fin n → Strategy) (p q : Fin n) :
    Decidable (IsSection x p q) :=
  decidable_of_iff
    (p ≤ q ∧ IsLeftBorder x p ∧ IsRightBorder x q ∧ ∀ k : Fin n, p ≤ k → k ≤ q → x k = x p)
    isSection_iff.symm

/-- The number of sections in a linear strategy profile $x$, counted by its left-border agents. -/
@[expose] def numSections {n : ℕ} (x : Fin n → Strategy) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ IsLeftBorder x i).card

theorem numSections_def {n : ℕ} (x : Fin n → Strategy) :
    numSections x = (Finset.univ.filter fun i : Fin n ↦ IsLeftBorder x i).card :=
  rfl

@[simp] theorem numSections_zero (x : Fin 0 → Strategy) : numSections x = 0 := by
  rw [numSections_def, Finset.filter_eq_empty_iff.mpr]
  · simp
  · intro i
    exact i.elim0

@[simp] theorem numSections_one (x : Fin 1 → Strategy) : numSections x = 1 := by
  rw [numSections_def]
  have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ IsLeftBorder x i) = Finset.univ := by
    ext i
    rw [Fin.eq_zero i]
    simp
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-! ### Strategy-swap and reversal symmetries of borders and sections -/

@[simp] theorem isRightBorder_swap {n : ℕ} (x : Fin n → Strategy) (i : Fin n) :
    IsRightBorder (Strategy.other ∘ x) i ↔ IsRightBorder x i := by
  simp only [isRightBorder_iff, Function.comp_apply, ne_eq, Strategy.other_injective.eq_iff]

@[simp] theorem isLeftBorder_swap {n : ℕ} (x : Fin n → Strategy) (i : Fin n) :
    IsLeftBorder (Strategy.other ∘ x) i ↔ IsLeftBorder x i := by
  simp only [isLeftBorder_iff, Function.comp_apply, ne_eq, Strategy.other_injective.eq_iff]

theorem isBorder_swap {n : ℕ} (x : Fin n → Strategy) (i : Fin n) :
    IsBorder (Strategy.other ∘ x) i ↔ IsBorder x i := by
  simp [isBorder_iff]

@[simp] theorem isSection_swap {n : ℕ} (x : Fin n → Strategy) (p q : Fin n) :
    IsSection (Strategy.other ∘ x) p q ↔ IsSection x p q := by
  simp only [isSection_iff, isLeftBorder_swap, isRightBorder_swap, Function.comp_apply,
    Strategy.other_injective.eq_iff]

@[simp] theorem numSections_swap {n : ℕ} (x : Fin n → Strategy) :
    numSections (Strategy.other ∘ x) = numSections x := by
  simp [numSections_def]

theorem isLeftBorder_rev {n : ℕ} (x : Fin n → Strategy) (i : Fin n) :
    IsLeftBorder (x ∘ Fin.rev) i ↔ IsRightBorder x i.rev := by
  by_cases hi : i.val = 0
  · have h1 : IsLeftBorder (x ∘ Fin.rev) i := (isLeftBorder_iff).mpr (Or.inl hi)
    have h2 : IsRightBorder x i.rev :=
      (isRightBorder_iff).mpr (Or.inl (by simp [Fin.val_rev]; have := i.isLt; omega))
    exact iff_of_true h1 h2
  · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi
    have hlt : i.rev.val + 1 < n := by simp [Fin.val_rev]; have := i.isLt; omega
    rw [isLeftBorder_iff_of_pos hi_pos, isRightBorder_iff_of_lt hlt]
    have hidx : (⟨i.val - 1, by omega⟩ : Fin n).rev = ⟨i.rev.val + 1, hlt⟩ := by
      ext; simp [Fin.val_rev]; omega
    simp only [Function.comp_apply, hidx]

theorem isRightBorder_rev {n : ℕ} (x : Fin n → Strategy) (i : Fin n) :
    IsRightBorder (x ∘ Fin.rev) i ↔ IsLeftBorder x i.rev := by
  have h := isLeftBorder_rev (x ∘ Fin.rev) i.rev
  have hcomp : (x ∘ Fin.rev) ∘ Fin.rev = x := by
    funext j; simp [Fin.rev_rev]
  rw [hcomp, Fin.rev_rev] at h
  exact h.symm

theorem isBorder_rev {n : ℕ} (x : Fin n → Strategy) (i : Fin n) :
    IsBorder (x ∘ Fin.rev) i ↔ IsBorder x i.rev := by
  simp [isBorder_iff, isLeftBorder_rev, isRightBorder_rev, or_comm]

theorem isSection_rev {n : ℕ} (x : Fin n → Strategy) (p q : Fin n) :
    IsSection (x ∘ Fin.rev) p q ↔ IsSection x q.rev p.rev := by
  rw [isSection_iff, isSection_iff, isLeftBorder_rev, isRightBorder_rev]
  constructor
  · rintro ⟨hpq, hpr, hqr, hconst⟩
    refine ⟨Fin.rev_le_rev.mpr hpq, hqr, hpr, ?_⟩
    intro k hk1 hk2
    have hkr1 : p ≤ k.rev := Fin.rev_le_rev.mp (by simpa [Fin.rev_rev] using hk2)
    have hkr2 : k.rev ≤ q := Fin.rev_le_rev.mp (by simpa [Fin.rev_rev] using hk1)
    have h1 := hconst k.rev hkr1 hkr2
    have h2 := hconst q hpq le_rfl
    simpa [Function.comp_apply, Fin.rev_rev] using h1.trans h2.symm
  · rintro ⟨hqr, hqr', hpr', hconst⟩
    refine ⟨Fin.rev_le_rev.mp hqr, hpr', hqr', ?_⟩
    intro k hk1 hk2
    have hkr1 : q.rev ≤ k.rev := Fin.rev_le_rev.mpr hk2
    have hkr2 : k.rev ≤ p.rev := Fin.rev_le_rev.mpr hk1
    have h1 := hconst k.rev hkr1 hkr2
    have h2 := hconst p.rev hqr le_rfl
    simpa [Function.comp_apply] using h1.trans h2.symm

/-! ### Transition counting and section-cardinality characterizations -/

private theorem card_rightBorder_eq_one_add {n : ℕ} (hn : 0 < n) (x : Fin n → Strategy) :
    (Finset.univ.filter fun i : Fin n ↦ IsRightBorder x i).card =
      1 + (Finset.univ.filter fun i : Fin n ↦ IsRightBorder x i ∧ i.val + 1 < n).card := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hdisj : (Finset.univ.filter fun i : Fin n ↦ IsRightBorder x i) =
      insert last (Finset.univ.filter fun i : Fin n ↦ IsRightBorder x i ∧ i.val + 1 < n) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      by_cases hlt : i.val + 1 < n
      · exact Or.inr ⟨hi, hlt⟩
      · exact Or.inl (Fin.ext (by change i.val = n - 1; have := i.isLt; omega))
    · rintro (rfl | ⟨hi, _⟩)
      · exact isRightBorder_mk_last x hn
      · exact hi
  have hnot : last ∉ Finset.univ.filter (fun i : Fin n ↦ IsRightBorder x i ∧ i.val + 1 < n) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _
    change ¬ (n - 1 + 1 < n)
    omega
  rw [hdisj, Finset.card_insert_of_notMem hnot, Nat.add_comm]

private theorem card_leftBorder_eq_one_add {n : ℕ} (hn : 0 < n) (x : Fin n → Strategy) :
    (Finset.univ.filter fun i : Fin n ↦ IsLeftBorder x i).card =
      1 + (Finset.univ.filter fun i : Fin n ↦ IsRightBorder x i ∧ i.val + 1 < n).card := by
  let first : Fin n := ⟨0, hn⟩
  have hdisj : (Finset.univ.filter fun i : Fin n ↦ IsLeftBorder x i) =
      insert first (Finset.univ.filter fun i : Fin n ↦ IsLeftBorder x i ∧ 0 < i.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      by_cases hpos : 0 < i.val
      · exact Or.inr ⟨hi, hpos⟩
      · exact Or.inl (Fin.ext (by change i.val = 0; omega))
    · rintro (rfl | ⟨hi, _⟩)
      · exact isLeftBorder_mk_zero x hn
      · exact hi
  have hnot : first ∉ Finset.univ.filter (fun i : Fin n ↦ IsLeftBorder x i ∧ 0 < i.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _
    change ¬ (0 < (0 : ℕ))
    omega
  rw [hdisj, Finset.card_insert_of_notMem hnot, Nat.add_comm]
  congr 1
  refine Finset.card_bij (fun i hi ↦ ⟨i.val - 1, by omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hi_lt : i.val < n := i.isLt
    have hi_pos : 0 < i.val := hi.2
    refine ⟨?_, by omega⟩
    rw [isRightBorder_iff_of_lt (by dsimp only; omega)]
    have hidx : (⟨(⟨i.val - 1, by omega⟩ : Fin n).val + 1, by dsimp only; omega⟩ : Fin n) = i := by
      ext; dsimp only; omega
    rw [hidx]
    exact ((isLeftBorder_iff_of_pos hi_pos).mp hi.1).symm
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj_lt : j.val + 1 < n := hj.2
    refine ⟨⟨j.val + 1, hj_lt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by omega⟩
      rw [isLeftBorder_iff_of_pos (by dsimp only; omega)]
      have hidx : (⟨(⟨j.val + 1, hj_lt⟩ : Fin n).val - 1, by dsimp only; omega⟩ : Fin n) = j := by
        ext; dsimp only; omega
      rw [hidx]
      exact ((isRightBorder_iff_of_lt hj_lt).mp hj.1).symm
    · ext; dsimp only; omega

/-- The number of sections equals the number of right-border agents. -/
theorem numSections_eq_card_rightBorder {n : ℕ} (x : Fin n → Strategy) :
    numSections x = (Finset.univ.filter fun i : Fin n ↦ IsRightBorder x i).card := by
  by_cases hn : 0 < n
  · rw [numSections_def, card_leftBorder_eq_one_add hn x, card_rightBorder_eq_one_add hn x]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [numSections_zero, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i
    exact i.elim0

/-- For $n > 0$, the number of sections equals $1$ plus the number of adjacent strategy
transitions. -/
theorem numSections_eq_one_add_transitions {n : ℕ} (hn : 0 < n) (x : Fin n → Strategy)
    [DecidablePred fun i : Fin n ↦ ∃ h : i.val + 1 < n, x i ≠ x ⟨i.val + 1, h⟩] :
    numSections x = 1 + (Finset.univ.filter
      fun i : Fin n ↦ ∃ h : i.val + 1 < n, x i ≠ x ⟨i.val + 1, h⟩).card := by
  rw [numSections_def, card_leftBorder_eq_one_add hn x]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hi, hlt⟩
    exact ⟨hlt, ((isRightBorder_iff_of_lt hlt).mp hi).symm⟩
  · rintro ⟨hlt, hne⟩
    exact ⟨(isRightBorder_iff_of_lt hlt).mpr hne.symm, hlt⟩

/-- Every nonempty linear strategy profile has at least one section. -/
theorem numSections_pos {n : ℕ} (hn : 0 < n) (x : Fin n → Strategy) : 0 < numSections x := by
  rw [numSections_def, card_leftBorder_eq_one_add hn x]
  omega

@[simp] theorem numSections_rev {n : ℕ} (x : Fin n → Strategy) :
    numSections (x ∘ Fin.rev) = numSections x := by
  rw [numSections_def, numSections_eq_card_rightBorder x]
  refine Finset.card_bij (fun i _ ↦ i.rev) ?_ ?_ ?_
  · intro i hi
    simpa [isLeftBorder_rev] using hi
  · intro i₁ _ i₂ _ h
    exact Fin.rev_injective h
  · intro j hj
    refine ⟨j.rev, ?_, Fin.rev_rev j⟩
    simpa [isLeftBorder_rev, Fin.rev_rev] using hj

/-- Every left-border $p$ is the left endpoint of a unique section $[p, q]$. -/
theorem exists_unique_rightBorder_of_isLeftBorder {n : ℕ} {x : Fin n → Strategy} {p : Fin n}
    (hp : IsLeftBorder x p) :
    ∃! q : Fin n, IsSection x p q := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ p ≤ k ∧ IsRightBorder x k
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hlast : last ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by change p.val ≤ n - 1; omega, isRightBorder_mk_last x hn⟩
  have hne : S.Nonempty := ⟨last, hlast⟩
  let q : Fin n := S.min' hne
  have hq_mem : q ∈ S := Finset.min'_mem S hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq_mem
  have hconst_aux : ∀ d : ℕ, ∀ k : Fin n, k.val = p.val + d → k ≤ q → x k = x p := by
    intro d
    induction d with
    | zero =>
      intro k hk _
      have heq : k = p := Fin.ext (by omega)
      rw [heq]
    | succ d ih =>
      intro k hk hkq
      let kPrev : Fin n := ⟨p.val + d, by omega⟩
      have hkPrev_lt : kPrev < k := by change p.val + d < k.val; omega
      have hkPrev_le_q : kPrev ≤ q := le_trans (le_of_lt hkPrev_lt) hkq
      have hkPrev_not_mem : kPrev ∉ S := by
        intro hmem
        have hle := Finset.min'_le S kPrev hmem
        change q ≤ kPrev at hle
        exact not_lt_of_ge hle (lt_of_lt_of_le hkPrev_lt hkq)
      have hnot_rb : ¬ IsRightBorder x kPrev := by
        intro hrb
        exact hkPrev_not_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨by change p.val ≤ p.val + d; omega, hrb⟩⟩)
      have hlt_n : kPrev.val + 1 < n := by change p.val + d + 1 < n; omega
      have heq_prev : x k = x kPrev := by
        have hidx : (⟨kPrev.val + 1, hlt_n⟩ : Fin n) = k := Fin.ext (by dsimp [kPrev]; omega)
        rw [isRightBorder_iff_of_lt hlt_n, not_not, hidx] at hnot_rb
        exact hnot_rb
      exact heq_prev.trans (ih kPrev rfl hkPrev_le_q)
  have hsec : IsSection x p q := by
    refine ⟨hq_mem.1, hp, hq_mem.2, fun k hk1 hk2 ↦ ?_⟩
    exact hconst_aux (k.val - p.val) k (by omega) hk2
  refine ⟨q, hsec, fun q' hq' ↦ ?_⟩
  by_contra hne_q
  rcases lt_or_gt_of_ne hne_q with hlt | hlt
  · have hlt_n : q'.val + 1 < n := by have := q.isLt; change q'.val < q.val at hlt; omega
    have hne_s := (isRightBorder_iff_of_lt hlt_n).mp hq'.2.2.1
    let q'1 : Fin n := ⟨q'.val + 1, hlt_n⟩
    have h1 : x q'1 = x p :=
      hsec.2.2.2 q'1 (le_trans hq'.1 (by change q'.val ≤ q'.val + 1; omega))
        (by change q'.val + 1 ≤ q.val; exact hlt)
    have h2 : x q' = x p := hsec.2.2.2 q' hq'.1 (le_of_lt hlt)
    exact hne_s (h1.trans h2.symm)
  · have hlt_n : q.val + 1 < n := by have := q'.isLt; change q.val < q'.val at hlt; omega
    have hne_s := (isRightBorder_iff_of_lt hlt_n).mp hsec.2.2.1
    let q1 : Fin n := ⟨q.val + 1, hlt_n⟩
    have h1 : x q1 = x p := hq'.2.2.2 q1
      (le_trans hsec.1 (by change q.val ≤ q.val + 1; omega))
      (by change q.val + 1 ≤ q'.val; exact hlt)
    have h2 : x q = x p := hq'.2.2.2 q hsec.1 (le_of_lt hlt)
    exact hne_s (h1.trans h2.symm)

/-- The number of sections equals the cardinality of the set of pairs $(p, q)$ satisfying
`IsSection x p q`. -/
theorem numSections_eq_card_isSection {n : ℕ} (x : Fin n → Strategy) :
    numSections x = (Finset.univ.filter fun pq : Fin n × Fin n ↦ IsSection x pq.1 pq.2).card := by
  rw [numSections_def, eq_comm]
  refine Finset.card_bij (fun pq _ ↦ pq.1) ?_ ?_ ?_
  · intro pq hpq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
    exact hpq.2.1
  · intro pq₁ hpq₁ pq₂ hpq₂ hfst
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq₁ hpq₂
    rcases pq₁ with ⟨p₁, q₁⟩
    rcases pq₂ with ⟨p₂, q₂⟩
    dsimp only at hfst
    subst hfst
    obtain ⟨_, _, huniq⟩ := exists_unique_rightBorder_of_isLeftBorder hpq₁.2.1
    have hq : q₁ = q₂ := (huniq q₁ hpq₁).trans (huniq q₂ hpq₂).symm
    subst hq
    rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨q, hsec, _⟩ := exists_unique_rightBorder_of_isLeftBorder hp
    exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsec⟩, rfl⟩

/-! ### Figure 1 verification -/

/-- The eight-agent linear strategy profile from Figure 1 (`line1.pdf`):
$[\mathtt{B}, \mathtt{A}, \mathtt{B}, \mathtt{B}, \mathtt{B}, \mathtt{A}, \mathtt{A},
\mathtt{B}]$. -/
@[expose] def fig1Profile : Fin 8 → Strategy :=
  ![.B, .A, .B, .B, .B, .A, .A, .B]

theorem fig1Profile_def :
    fig1Profile =
      ![Strategy.B, Strategy.A, Strategy.B, Strategy.B,
        Strategy.B, Strategy.A, Strategy.A, Strategy.B] :=
  rfl

theorem numSections_fig1Profile : numSections fig1Profile = 5 := by
  decide

theorem not_isBorder_fig1Profile_three : ¬ IsBorder fig1Profile 3 := by
  decide

theorem isSection_fig1Profile_blocks :
    IsSection fig1Profile 0 0 ∧ IsSection fig1Profile 1 1 ∧
    IsSection fig1Profile 2 4 ∧ IsSection fig1Profile 5 6 ∧
    IsSection fig1Profile 7 7 := by
  decide

theorem isBorder_fig1Profile_endpoints :
    IsLeftBorder fig1Profile 0 ∧ IsRightBorder fig1Profile 0 ∧
    IsLeftBorder fig1Profile 1 ∧ IsRightBorder fig1Profile 1 ∧
    IsLeftBorder fig1Profile 2 ∧ ¬ IsRightBorder fig1Profile 2 ∧
    IsRightBorder fig1Profile 4 ∧ ¬ IsLeftBorder fig1Profile 4 ∧
    IsLeftBorder fig1Profile 5 ∧ ¬ IsRightBorder fig1Profile 5 ∧
    IsRightBorder fig1Profile 6 ∧ ¬ IsLeftBorder fig1Profile 6 ∧
    IsLeftBorder fig1Profile 7 ∧ IsRightBorder fig1Profile 7 := by
  decide

/-! ### Admitted linear graphs -/

/-- A network $G$ admits a linear graph $v : \mathrm{Fin}\,m \to V$ if $v$ is injective,
consecutive nodes $v_i, v_{i+1}$ are adjacent, and every interior node $v_i$ ($0 < i < m - 1$) has
degree two in $G$. -/
def AdmitsLinearGraph {V : Type*} (G : SimpleGraph V) {m : ℕ} (v : Fin m → V) : Prop :=
  Function.Injective v ∧
    (∀ i : Fin m, (h : i.val + 1 < m) → G.Adj (v i) (v ⟨i.val + 1, h⟩)) ∧
    (∀ i : Fin m, 0 < i.val → i.val + 1 < m → (G.neighborSet (v i)).ncard = 2)

theorem admitsLinearGraph_def {V : Type*} (G : SimpleGraph V) {m : ℕ} (v : Fin m → V) :
    AdmitsLinearGraph G v =
      (Function.Injective v ∧
        (∀ i : Fin m, (h : i.val + 1 < m) → G.Adj (v i) (v ⟨i.val + 1, h⟩)) ∧
        (∀ i : Fin m, 0 < i.val → i.val + 1 < m → (G.neighborSet (v i)).ncard = 2)) :=
  propext Iff.rfl

theorem admitsLinearGraph_iff {V : Type*} {G : SimpleGraph V} {m : ℕ} {v : Fin m → V} :
    AdmitsLinearGraph G v ↔
      Function.Injective v ∧
        (∀ i : Fin m, (h : i.val + 1 < m) → G.Adj (v i) (v ⟨i.val + 1, h⟩)) ∧
        (∀ i : Fin m, 0 < i.val → i.val + 1 < m → (G.neighborSet (v i)).ncard = 2) :=
  Iff.rfl

theorem AdmitsLinearGraph.injective {V : Type*} {G : SimpleGraph V} {m : ℕ} {v : Fin m → V}
    (hv : AdmitsLinearGraph G v) : Function.Injective v :=
  hv.1

theorem AdmitsLinearGraph.adj_succ {V : Type*} {G : SimpleGraph V} {m : ℕ} {v : Fin m → V}
    (hv : AdmitsLinearGraph G v) {i : Fin m} (hi : i.val + 1 < m) :
    G.Adj (v i) (v ⟨i.val + 1, hi⟩) :=
  hv.2.1 i hi

theorem AdmitsLinearGraph.adj_pred {V : Type*} {G : SimpleGraph V} {m : ℕ} {v : Fin m → V}
    (hv : AdmitsLinearGraph G v) {i : Fin m} (hi : 0 < i.val) :
    G.Adj (v i) (v ⟨i.val - 1, by omega⟩) := by
  have h := hv.2.1 ⟨i.val - 1, by omega⟩ (by simp; omega)
  have heq : (⟨(⟨i.val - 1, by omega⟩ : Fin m).val + 1, by simp; omega⟩ : Fin m) = i := by
    ext; simp; omega
  rw [heq] at h
  exact h.symm

theorem AdmitsLinearGraph.ncard_interior {V : Type*} {G : SimpleGraph V} {m : ℕ} {v : Fin m → V}
    (hv : AdmitsLinearGraph G v) {i : Fin m} (h1 : 0 < i.val) (h2 : i.val + 1 < m) :
    (G.neighborSet (v i)).ncard = 2 :=
  hv.2.2 i h1 h2

theorem AdmitsLinearGraph.neighborFinset_interior {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {v : Fin m → V}
    (hv : AdmitsLinearGraph G v) {i : Fin m} (h1 : 0 < i.val) (h2 : i.val + 1 < m) :
    G.neighborFinset (v i) = {v ⟨i.val - 1, by omega⟩, v ⟨i.val + 1, h2⟩} := by
  have hne : v ⟨i.val - 1, by omega⟩ ≠ v ⟨i.val + 1, h2⟩ := by
    intro hEq
    have := congrArg Fin.val (hv.injective hEq)
    dsimp only at this
    omega
  have hsub : ({v ⟨i.val - 1, by omega⟩, v ⟨i.val + 1, h2⟩} : Finset V) ⊆
      G.neighborFinset (v i) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr (hv.adj_pred h1)
    · exact (G.mem_neighborFinset _ _).mpr (hv.adj_succ h2)
  have hcard : (G.neighborFinset (v i)).card = 2 := by
    rw [← Set.ncard_coe_finset]
    simpa [SimpleGraph.coe_neighborFinset] using hv.ncard_interior h1 h2
  have hpair : ({v ⟨i.val - 1, by omega⟩, v ⟨i.val + 1, h2⟩} : Finset V).card = 2 :=
    Finset.card_pair hne
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

theorem AdmitsLinearGraph.neighborFinset_zero_of_deg_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m) {v : Fin m → V}
    (hv : AdmitsLinearGraph G v) (hdeg : (G.neighborSet (v ⟨0, by omega⟩)).ncard ≤ 1) :
    G.neighborFinset (v ⟨0, by omega⟩) = {v ⟨1, by omega⟩} := by
  have hmem : v ⟨1, by omega⟩ ∈ G.neighborFinset (v ⟨0, by omega⟩) :=
    (G.mem_neighborFinset _ _).mpr (hv.adj_succ (i := ⟨0, by omega⟩) (by simp; omega))
  have hcard : (G.neighborFinset (v ⟨0, by omega⟩)).card ≤ 1 := by
    rw [← Set.ncard_coe_finset]
    simpa [SimpleGraph.coe_neighborFinset] using hdeg
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem) hcard).symm

theorem AdmitsLinearGraph.neighborFinset_last_of_deg_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m) {v : Fin m → V}
    (hv : AdmitsLinearGraph G v)
    (hdeg : (G.neighborSet (v ⟨m - 1, by omega⟩)).ncard ≤ 1) :
    G.neighborFinset (v ⟨m - 1, by omega⟩) = {v ⟨m - 2, by omega⟩} := by
  have hadj : G.Adj (v ⟨m - 1, by omega⟩) (v ⟨m - 2, by omega⟩) := by
    simpa [show m - 1 - 1 = m - 2 by omega] using
      hv.adj_pred (i := ⟨m - 1, by omega⟩) (by change 0 < m - 1; omega)
  have hmem : v ⟨m - 2, by omega⟩ ∈ G.neighborFinset (v ⟨m - 1, by omega⟩) :=
    (G.mem_neighborFinset _ _).mpr hadj
  have hcard : (G.neighborFinset (v ⟨m - 1, by omega⟩)).card ≤ 1 := by
    rw [← Set.ncard_coe_finset]
    simpa [SimpleGraph.coe_neighborFinset] using hdeg
  exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem) hcard).symm

theorem AdmitsLinearGraph.rev {V : Type*} {G : SimpleGraph V} {m : ℕ} {v : Fin m → V}
    (hv : AdmitsLinearGraph G v) : AdmitsLinearGraph G (v ∘ Fin.rev) := by
  refine ⟨hv.injective.comp Fin.rev_injective, fun i hi ↦ ?_, fun i h1 h2 ↦ ?_⟩
  · have hpos : 0 < i.rev.val := by simp [Fin.val_rev]; have := i.isLt; omega
    have hadj := hv.adj_pred hpos
    have hidx : (⟨i.rev.val - 1, by omega⟩ : Fin m) = (⟨i.val + 1, hi⟩ : Fin m).rev := by
      ext; simp [Fin.val_rev]; omega
    rw [hidx] at hadj
    exact hadj
  · exact hv.ncard_interior (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)

theorem pathGraph_ncard_le_two {n : ℕ} (i : Fin n) :
    ((SimpleGraph.pathGraph n).neighborSet i).ncard ≤ 2 := by
  classical
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
  have hsub : (SimpleGraph.pathGraph n).neighborFinset i ⊆
      (Finset.univ.filter fun j : Fin n ↦ j.val + 1 = i.val) ∪
      (Finset.univ.filter fun j : Fin n ↦ i.val + 1 = j.val) := by
    intro j hj
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hj
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hj with h1 | h2
    · exact Or.inr ⟨Finset.mem_univ _, h1⟩
    · exact Or.inl ⟨Finset.mem_univ _, h2⟩
  have hc1 : (Finset.univ.filter fun j : Fin n ↦ j.val + 1 = i.val).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    rw [Finset.mem_filter] at ha hb
    exact Fin.ext (by omega)
  have hc2 : (Finset.univ.filter fun j : Fin n ↦ i.val + 1 = j.val).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    rw [Finset.mem_filter] at ha hb
    exact Fin.ext (by omega)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

theorem admitsLinearGraph_pathGraph (n : ℕ) :
    AdmitsLinearGraph (SimpleGraph.pathGraph n) id := by
  refine ⟨Function.injective_id, fun i hi ↦ ?_, fun i h1 h2 ↦ ?_⟩
  · exact SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  · classical
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
    have heq : (SimpleGraph.pathGraph n).neighborFinset i =
        {⟨i.val - 1, by omega⟩, ⟨i.val + 1, h2⟩} := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ ⟨i.val + 1, h2⟩ := by
      intro hEq
      have := congrArg Fin.val hEq
      dsimp only at this
      omega
    dsimp only [id]
    rw [heq, Finset.card_pair hne]

/-! ### Single-step section-count change on admitted linear graphs -/

private noncomputable def transitionSet {n : ℕ} (x : Fin n → Strategy) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦ IsRightBorder x k ∧ k.val + 1 < n

private theorem numSections_eq_one_add_card_transitionSet {n : ℕ} (hn : 0 < n)
    (x : Fin n → Strategy) :
    numSections x = 1 + (transitionSet x).card := by
  rw [numSections_def, card_leftBorder_eq_one_add hn x]
  rfl

private theorem mem_transitionSet_iff {n : ℕ} {x : Fin n → Strategy} {k : Fin n} :
    k ∈ transitionSet x ↔ ∃ h : k.val + 1 < n, x ⟨k.val + 1, h⟩ ≠ x k := by
  simp only [transitionSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hrb, hlt⟩
    exact ⟨hlt, (isRightBorder_iff_of_lt hlt).mp hrb⟩
  · rintro ⟨hlt, hne⟩
    exact ⟨(isRightBorder_iff_of_lt hlt).mpr hne, hlt⟩

private theorem numSections_update_zero_lt {m : ℕ} (hm : 2 ≤ m) (y : Fin m → Strategy)
    (h1 : y ⟨1, by omega⟩ = (y ⟨0, by omega⟩).other) :
    numSections (Function.update y ⟨0, by omega⟩ (y ⟨0, by omega⟩).other) + 1 =
      numSections y := by
  let z0 : Fin m := ⟨0, by omega⟩
  let y' := Function.update y z0 (y z0).other
  have hins : transitionSet y = insert z0 (transitionSet y') := by
    ext k
    simp only [mem_transitionSet_iff, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, hne⟩
      by_cases hk0 : k = z0
      · exact Or.inl hk0
      · refine Or.inr ⟨hlt, ?_⟩
        have hk_val : k.val ≠ 0 := fun h0 ↦ hk0 (Fin.ext h0)
        have hne1 : (⟨k.val + 1, hlt⟩ : Fin m) ≠ z0 := fun h ↦ by
          have := congrArg Fin.val h; dsimp [z0] at this; omega
        simpa [y', Function.update_of_ne hk0, Function.update_of_ne hne1] using hne
    · rintro (rfl | ⟨hlt, hne⟩)
      · refine ⟨by simp [z0]; omega, ?_⟩
        change y ⟨1, by omega⟩ ≠ y ⟨0, by omega⟩
        rw [h1]
        exact Strategy.other_ne _
      · by_cases hk0 : k = z0
        · subst hk0
          refine ⟨by simp [z0]; omega, ?_⟩
          change y ⟨1, by omega⟩ ≠ y ⟨0, by omega⟩
          rw [h1]
          exact Strategy.other_ne _
        · refine ⟨hlt, ?_⟩
          have hk_val : k.val ≠ 0 := fun h0 ↦ hk0 (Fin.ext h0)
          have hne1 : (⟨k.val + 1, hlt⟩ : Fin m) ≠ z0 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [z0] at this; omega
          simpa [y', Function.update_of_ne hk0, Function.update_of_ne hne1] using hne
  have hnot : z0 ∉ transitionSet y' := by
    rw [mem_transitionSet_iff]
    rintro ⟨hlt, hne⟩
    have hidx : (⟨z0.val + 1, hlt⟩ : Fin m) = ⟨1, by omega⟩ := by ext; simp [z0]
    rw [hidx] at hne
    have hne0 : (⟨1, by omega⟩ : Fin m) ≠ z0 := by
      intro h; have := congrArg Fin.val h; dsimp [z0] at this; omega
    simp only [y', Function.update_self, Function.update_of_ne hne0] at hne
    exact hne h1
  rw [numSections_eq_one_add_card_transitionSet (by omega) y',
    numSections_eq_one_add_card_transitionSet (by omega) y, hins,
    Finset.card_insert_of_notMem hnot]
  omega

private theorem numSections_update_interior {m : ℕ} (y : Fin m → Strategy) {i : Fin m}
    (h1 : 0 < i.val) (h2 : i.val + 1 < m)
    (hadj : y ⟨i.val - 1, by omega⟩ = (y i).other ∨ y ⟨i.val + 1, h2⟩ = (y i).other) :
    (y ⟨i.val - 1, by omega⟩ = (y i).other ∧ y ⟨i.val + 1, h2⟩ = (y i).other ∧
      numSections (Function.update y i (y i).other) + 2 = numSections y) ∨
    (y ⟨i.val - 1, by omega⟩ ≠ y ⟨i.val + 1, h2⟩ ∧
      numSections (Function.update y i (y i).other) = numSections y) := by
  let iPrev : Fin m := ⟨i.val - 1, by omega⟩
  let iNext : Fin m := ⟨i.val + 1, h2⟩
  let y' := Function.update y i (y i).other
  have hne_pi : iPrev ≠ i := by
    intro h; have := congrArg Fin.val h; dsimp [iPrev] at this; omega
  have hne_ni : iNext ≠ i := by
    intro h; have := congrArg Fin.val h; dsimp [iNext] at this; omega
  have hout : ∀ k : Fin m, k ≠ iPrev → k ≠ i → (k ∈ transitionSet y' ↔ k ∈ transitionSet y) := by
    intro k hkp hki
    simp only [mem_transitionSet_iff]
    constructor
    · rintro ⟨hlt, hne⟩
      have hne1 : (⟨k.val + 1, hlt⟩ : Fin m) ≠ i := by
        intro h; have := congrArg Fin.val h; dsimp at this
        exact hkp (Fin.ext (by dsimp [iPrev]; omega))
      refine ⟨hlt, ?_⟩
      simpa [y', Function.update_of_ne hki, Function.update_of_ne hne1] using hne
    · rintro ⟨hlt, hne⟩
      have hne1 : (⟨k.val + 1, hlt⟩ : Fin m) ≠ i := by
        intro h; have := congrArg Fin.val h; dsimp at this
        exact hkp (Fin.ext (by dsimp [iPrev]; omega))
      refine ⟨hlt, ?_⟩
      simpa [y', Function.update_of_ne hki, Function.update_of_ne hne1] using hne
  have hp_y : iPrev ∈ transitionSet y ↔ y i ≠ y iPrev := by
    rw [mem_transitionSet_iff]
    have hlt : iPrev.val + 1 < m := by dsimp [iPrev]; omega
    have hidx : (⟨iPrev.val + 1, hlt⟩ : Fin m) = i := Fin.ext (by dsimp [iPrev]; omega)
    constructor
    · rintro ⟨_, hne⟩; simpa [hidx] using hne
    · intro hne; exact ⟨hlt, by simpa [hidx] using hne⟩
  have hp_y' : iPrev ∈ transitionSet y' ↔ (y i).other ≠ y iPrev := by
    rw [mem_transitionSet_iff]
    have hlt : iPrev.val + 1 < m := by dsimp [iPrev]; omega
    have hidx : (⟨iPrev.val + 1, hlt⟩ : Fin m) = i := Fin.ext (by dsimp [iPrev]; omega)
    constructor
    · rintro ⟨_, hne⟩
      simpa [y', hidx, Function.update_self, Function.update_of_ne hne_pi] using hne
    · intro hne
      exact ⟨hlt, by simpa [y', hidx, Function.update_self, Function.update_of_ne hne_pi] using hne⟩
  have hi_y : i ∈ transitionSet y ↔ y iNext ≠ y i := by
    rw [mem_transitionSet_iff]
    constructor
    · rintro ⟨_, hne⟩; exact hne
    · intro hne; exact ⟨h2, hne⟩
  have hi_y' : i ∈ transitionSet y' ↔ y iNext ≠ (y i).other := by
    rw [mem_transitionSet_iff]
    constructor
    · rintro ⟨_, hne⟩
      simpa [y', iNext, Function.update_self, Function.update_of_ne hne_ni] using hne
    · intro hne
      exact ⟨h2, by simpa [y', iNext, Function.update_self, Function.update_of_ne hne_ni] using hne⟩
  by_cases hboth : y iPrev = (y i).other ∧ y iNext = (y i).other
  · left
    refine ⟨hboth.1, hboth.2, ?_⟩
    have hp_in : iPrev ∈ transitionSet y :=
      hp_y.mpr (by rw [hboth.1]; exact Strategy.ne_other _)
    have hi_in : i ∈ transitionSet y :=
      hi_y.mpr (by rw [hboth.2]; exact Strategy.other_ne _)
    have hp_out : iPrev ∉ transitionSet y' := by simp [hp_y', hboth.1]
    have hi_out : i ∉ transitionSet y' := by simp [hi_y', hboth.2]
    have hins : transitionSet y = insert iPrev (insert i (transitionSet y')) := by
      ext k
      simp only [Finset.mem_insert]
      by_cases hkp : k.val = iPrev.val
      · have hkp' : k = iPrev := Fin.ext hkp
        rw [hkp']; simp [hp_in]
      · by_cases hki : k.val = i.val
        · have hki' : k = i := Fin.ext hki
          rw [hki']; simp [hi_in]
        · have hkp' : k ≠ iPrev := fun h ↦ hkp (congrArg Fin.val h)
          have hki' : k ≠ i := fun h ↦ hki (congrArg Fin.val h)
          simp [hkp', hki', hout k hkp' hki']
    have hnot1 : i ∉ transitionSet y' := hi_out
    have hnot2 : iPrev ∉ insert i (transitionSet y') := by
      simp [hne_pi, hp_out]
    rw [numSections_eq_one_add_card_transitionSet (by omega) y',
      numSections_eq_one_add_card_transitionSet (by omega) y, hins,
      Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1]
    omega
  · right
    have hdiff : y iPrev ≠ y iNext := by
      rcases hadj with hp_eq | hi_eq
      · have hi_ne : y iNext ≠ (y i).other := fun h ↦ hboth ⟨hp_eq, h⟩
        have hi_eq' : y iNext = y i := not_ne_iff.mp (fun h ↦ hi_ne (Strategy.ne_iff_eq_other.mp h))
        rw [hp_eq, hi_eq']
        exact Strategy.other_ne _
      · have hp_ne : y iPrev ≠ (y i).other := fun h ↦ hboth ⟨h, hi_eq⟩
        have hp_eq' : y iPrev = y i := not_ne_iff.mp (fun h ↦ hp_ne (Strategy.ne_iff_eq_other.mp h))
        rw [hp_eq', hi_eq]
        exact Strategy.ne_other _
    refine ⟨hdiff, ?_⟩
    rw [numSections_eq_one_add_card_transitionSet (by omega) y',
      numSections_eq_one_add_card_transitionSet (by omega) y]
    congr 1
    refine Finset.card_bij (fun k _ ↦ Equiv.swap iPrev i k) ?_ ?_ ?_
    · intro k hk
      by_cases hkp : k.val = iPrev.val
      · have hkp' : k = iPrev := Fin.ext hkp
        have hsw_p : Equiv.swap iPrev i k = i := by rw [hkp', Equiv.swap_apply_left]
        rw [hsw_p]
        rcases hadj with hp_eq | hi_eq
        · exfalso
          rw [hkp', hp_y', hp_eq] at hk
          exact hk rfl
        · rw [hi_y, hi_eq]
          exact Strategy.other_ne _
      · by_cases hki : k.val = i.val
        · have hki' : k = i := Fin.ext hki
          have hsw_i : Equiv.swap iPrev i k = iPrev := by rw [hki', Equiv.swap_apply_right]
          rw [hsw_i]
          rcases hadj with hp_eq | hi_eq
          · rw [hp_y, hp_eq]
            exact Strategy.ne_other _
          · exfalso
            rw [hki', hi_y', hi_eq] at hk
            exact hk rfl
        · have hkp' : k ≠ iPrev := fun h ↦ hkp (congrArg Fin.val h)
          have hki' : k ≠ i := fun h ↦ hki (congrArg Fin.val h)
          rw [Equiv.swap_apply_of_ne_of_ne hkp' hki']
          exact (hout k hkp' hki').mp hk
    · intro k₁ _ k₂ _ h
      exact (Equiv.swap iPrev i).injective h
    · intro k hk
      refine ⟨Equiv.swap iPrev i k, ?_, Equiv.swap_apply_self iPrev i k⟩
      by_cases hkp : k.val = iPrev.val
      · have hkp' : k = iPrev := Fin.ext hkp
        have hsw_p : Equiv.swap iPrev i k = i := by rw [hkp', Equiv.swap_apply_left]
        rw [hsw_p]
        rcases hadj with hp_eq | hi_eq
        · rw [hi_y']
          intro heq
          exact hboth ⟨hp_eq, heq⟩
        · exfalso
          rw [hkp', hp_y] at hk
          exact hboth ⟨Strategy.ne_iff_eq_other.mp hk.symm, hi_eq⟩
      · by_cases hki : k.val = i.val
        · have hki' : k = i := Fin.ext hki
          have hsw_i : Equiv.swap iPrev i k = iPrev := by rw [hki', Equiv.swap_apply_right]
          rw [hsw_i]
          rcases hadj with hp_eq | hi_eq
          · exfalso
            rw [hki', hi_y] at hk
            exact hboth ⟨hp_eq, Strategy.ne_iff_eq_other.mp hk⟩
          · rw [hp_y']
            intro heq
            exact hboth ⟨heq.symm, hi_eq⟩
        · have hkp' : k ≠ iPrev := fun h ↦ hkp (congrArg Fin.val h)
          have hki' : k ≠ i := fun h ↦ hki (congrArg Fin.val h)
          rw [Equiv.swap_apply_of_ne_of_ne hkp' hki']
          exact (hout k hkp' hki').mpr hk

/-- One-step classification on an admitted linear graph of length $m \ge 2$ when active agent $u$
does not update a degree-$\ge 2$ endpoint: the number of sections does not increase, and if it
stays equal while $x \circ v$ changes, then $u = v_i$ is an interior vertex whose neighbors
$v_{i-1}$ and $v_{i+1}$ play opposite strategies. -/
theorem step_admitsLinearGraph_cases {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ w, IsCoordinatingPayoff (π w))
    {m : ℕ} (hm : 2 ≤ m) {v : Fin m → V} (hv : AdmitsLinearGraph G v)
    (u : V) (x : V → Strategy)
    (hend0 : u = v ⟨0, by omega⟩ → (G.neighborSet (v ⟨0, by omega⟩)).ncard ≤ 1)
    (hendLast : u = v ⟨m - 1, by omega⟩ → (G.neighborSet (v ⟨m - 1, by omega⟩)).ncard ≤ 1) :
    let x' := step G π rule u x
    numSections (x' ∘ v) ≤ numSections (x ∘ v) ∧
      (numSections (x' ∘ v) = numSections (x ∘ v) →
        x' ∘ v = x ∘ v ∨
        ∃ (i : Fin m) (h1 : 0 < i.val) (h2 : i.val + 1 < m),
          u = v i ∧
          x (v ⟨i.val - 1, by omega⟩) ≠ x (v ⟨i.val + 1, h2⟩) ∧
          x' ∘ v = Function.update (x ∘ v) i ((x (v i)).other)) := by
  classical
  dsimp only
  let x' := step G π rule u x
  by_cases heq_v : x' ∘ v = x ∘ v
  · rw [heq_v]
    exact ⟨le_rfl, fun _ ↦ Or.inl rfl⟩
  · have hx_ne : x' ≠ x := fun h ↦ heq_v (by rw [h])
    have hsw : updateAgent G π rule u x ≠ x u := by
      intro h
      exact hx_ne ((step_eq_self_iff G π rule u x).mpr h)
    have hxu_eq : x' u = (x u).other := by
      dsimp only [x']
      rw [step_self]
      exact (updateAgent_eq_other_iff_ne G π rule u x).mpr hsw
    have hu_mem : u ∈ Set.range v := by
      by_contra hnot
      apply heq_v
      funext j
      have hne : v j ≠ u := fun h ↦ hnot ⟨j, h⟩
      exact step_of_ne G π rule hne x
    obtain ⟨i, rfl⟩ := hu_mem
    have hupd_v : x' ∘ v = Function.update (x ∘ v) i ((x (v i)).other) := by
      funext j
      by_cases hij : j = i
      · subst hij
        simp only [Function.comp_apply, Function.update_self]
        exact hxu_eq
      · have hne : v j ≠ v i := fun h ↦ hij (hv.injective h)
        simp only [Function.comp_apply, Function.update_of_ne hij]
        exact step_of_ne G π rule hne x
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hdeg := hend0 (congrArg v hi_eq)
      obtain ⟨w, hadj, hw⟩ := exists_adj_eq_other_of_updateAgent_ne G (hπ (v i)) hsw
      have hw_mem : w ∈ G.neighborFinset (v ⟨0, by omega⟩) := by
        rw [← hi_eq]
        exact (G.mem_neighborFinset _ _).mpr hadj
      rw [hv.neighborFinset_zero_of_deg_le_one hm hdeg, Finset.mem_singleton] at hw_mem
      have h1 : (x ∘ v) ⟨1, by omega⟩ = ((x ∘ v) ⟨0, by omega⟩).other := by
        simp only [Function.comp_apply, ← hi_eq, ← hw_mem]
        exact hw
      have hdrop := numSections_update_zero_lt hm (x ∘ v) h1
      have hdrop' :
          numSections (Function.update (x ∘ v) i ((x (v i)).other)) + 1 =
            numSections (x ∘ v) := by
        simpa [hi_eq] using hdrop
      rw [hupd_v]
      exact ⟨by omega, fun heq ↦ absurd heq (by omega)⟩
    · by_cases hiLast : i.val + 1 = m
      · have hi_val : i.val = m - 1 := by omega
        have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext hi_val
        have hdeg := hendLast (congrArg v hi_eq)
        obtain ⟨w, hadj, hw⟩ := exists_adj_eq_other_of_updateAgent_ne G (hπ (v i)) hsw
        have hw_mem : w ∈ G.neighborFinset (v ⟨m - 1, by omega⟩) := by
          rw [← hi_eq]
          exact (G.mem_neighborFinset _ _).mpr hadj
        rw [hv.neighborFinset_last_of_deg_le_one hm hdeg, Finset.mem_singleton] at hw_mem
        let yRev := (x ∘ v) ∘ Fin.rev
        have hr0 : (⟨0, by omega⟩ : Fin m).rev = i :=
          Fin.ext (by simp [Fin.val_rev, hi_val])
        have hr1 : (⟨1, by omega⟩ : Fin m).rev = ⟨m - 2, by omega⟩ :=
          Fin.ext (by simp [Fin.val_rev])
        have h1 : yRev ⟨1, by omega⟩ = (yRev ⟨0, by omega⟩).other := by
          simp only [yRev, Function.comp_apply, hr0, hr1, ← hw_mem]
          exact hw
        have hdrop := numSections_update_zero_lt hm yRev h1
        have hupd_rev :
            Function.update yRev ⟨0, by omega⟩ (yRev ⟨0, by omega⟩).other =
              (Function.update (x ∘ v) i ((x (v i)).other)) ∘ Fin.rev := by
          funext j
          by_cases hj : j.val = 0
          · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
            simp only [yRev, Function.comp_apply, hj', Function.update_self]
            rw [hr0, Function.update_self]
          · have hj' : j ≠ ⟨0, by omega⟩ := fun h ↦ hj (congrArg Fin.val h)
            have hjr : j.rev ≠ i := by
              rw [← hr0]
              exact fun h ↦ hj' (Fin.rev_injective h)
            simp only [yRev, Function.comp_apply, Function.update_of_ne hj',
              Function.update_of_ne hjr]
        rw [hupd_rev, numSections_rev, numSections_rev] at hdrop
        rw [hupd_v]
        exact ⟨by omega, fun heq ↦ absurd heq (by omega)⟩
      · have h1 : 0 < i.val := Nat.pos_of_ne_zero hi0
        have h2 : i.val + 1 < m := by omega
        obtain ⟨w, hadj, hw⟩ := exists_adj_eq_other_of_updateAgent_ne G (hπ (v i)) hsw
        have hw_mem : w ∈ G.neighborFinset (v i) := (G.mem_neighborFinset _ _).mpr hadj
        rw [hv.neighborFinset_interior h1 h2, Finset.mem_insert, Finset.mem_singleton] at hw_mem
        have hadj_y : (x ∘ v) ⟨i.val - 1, by omega⟩ = ((x ∘ v) i).other ∨
            (x ∘ v) ⟨i.val + 1, h2⟩ = ((x ∘ v) i).other := by
          rcases hw_mem with rfl | rfl
          · exact Or.inl hw
          · exact Or.inr hw
        rcases numSections_update_interior (x ∘ v) h1 h2 hadj_y with
          ⟨_, _, hdrop⟩ | ⟨hdiff, hstay⟩
        · dsimp only [Function.comp_apply] at hdrop
          rw [hupd_v]
          exact ⟨by omega, fun heq ↦ absurd heq (by omega)⟩
        · rw [hupd_v]
          exact ⟨le_of_eq hstay, fun _ ↦ Or.inr ⟨i, h1, h2, rfl, hdiff, rfl⟩⟩

/-! ### Section-reduction lemmas on admitted linear graphs and path graphs -/

/-- Single-step version of Appendix Lemma `lem_SectionReduction_in_general_paths`
(`main.tex:718-724`): on any admitted linear graph $(v_0, \dots, v_{m-1})$, if each endpoint $v_0$
and $v_{m-1}$ either has degree at most $1$ or does not switch at time $t$, then the number of
sections on the full admitted path does not increase from $t$ to $t + 1$. -/
theorem numSections_trajectory_succ_le_of_admitsLinearGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ w, IsCoordinatingPayoff (π w))
    {m : ℕ} {v : Fin m → V} (hv : AdmitsLinearGraph G v)
    (a : ℕ → V) (x₀ : V → Strategy) (t : ℕ)
    (hend0 : ∀ hm : 0 < m, (G.neighborSet (v ⟨0, hm⟩)).ncard ≤ 1 ∨
      trajectory G π rule a x₀ (t + 1) (v ⟨0, hm⟩) = trajectory G π rule a x₀ t (v ⟨0, hm⟩))
    (hendLast : ∀ hm : 0 < m,
      (G.neighborSet (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)).ncard ≤ 1 ∨
      trajectory G π rule a x₀ (t + 1) (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) =
        trajectory G π rule a x₀ t (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) :
    numSections (trajectory G π rule a x₀ (t + 1) ∘ v) ≤
      numSections (trajectory G π rule a x₀ t ∘ v) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · by_cases hm1 : m = 1
    · subst hm1
      simp
    · have hm2 : 2 ≤ m := by omega
      let x := trajectory G π rule a x₀ t
      by_cases hfix : step G π rule (a t) x = x
      · rw [trajectory_succ]
        change numSections (step G π rule (a t) x ∘ v) ≤ numSections (x ∘ v)
        rw [hfix]
      · have hsw : updateAgent G π rule (a t) x ≠ x (a t) := by
          intro h
          exact hfix ((step_eq_self_iff G π rule (a t) x).mpr h)
        have h0 : a t = v ⟨0, by omega⟩ → (G.neighborSet (v ⟨0, by omega⟩)).ncard ≤ 1 := by
          intro hat
          rcases hend0 (by omega) with hdeg | hsame
          · exact hdeg
          · exfalso
            rw [trajectory_succ] at hsame
            change step G π rule (a t) x (v ⟨0, by omega⟩) = x (v ⟨0, by omega⟩) at hsame
            rw [← hat, step_self] at hsame
            exact hsw hsame
        have hLast : a t = v ⟨m - 1, by omega⟩ →
            (G.neighborSet (v ⟨m - 1, by omega⟩)).ncard ≤ 1 := by
          intro hat
          rcases hendLast (by omega) with hdeg | hsame
          · exact hdeg
          · exfalso
            rw [trajectory_succ] at hsame
            change step G π rule (a t) x (v ⟨m - 1, by omega⟩) =
              x (v ⟨m - 1, by omega⟩) at hsame
            rw [← hat, step_self] at hsame
            exact hsw hsame
        exact (step_admitsLinearGraph_cases G rule hπ hm2 hv (a t) x h0 hLast).1

/-- Interval version of Appendix Lemma `lem_SectionReduction_in_general_paths`
(`main.tex:718-724`): if on $[t_1, t_2)$ each endpoint of an admitted linear graph $(v_0, \dots,
v_{m-1})$ either has degree at most $1$ or does not switch strategies, then the number of sections
on $(v_0, \dots, v_{m-1})$ at time $t_2$ is at most that at time $t_1$. -/
theorem lem_SectionReduction_in_general_paths {V : Type*} [Fintype V]
    (G : SimpleGraph V) {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ w, IsCoordinatingPayoff (π w))
    {m : ℕ} {v : Fin m → V} (hv : AdmitsLinearGraph G v)
    (a : ℕ → V) (x₀ : V → Strategy) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (hend0 : ∀ hm : 0 < m, (G.neighborSet (v ⟨0, hm⟩)).ncard ≤ 1 ∨
      ∀ t, t₁ ≤ t → t < t₂ →
        trajectory G π rule a x₀ (t + 1) (v ⟨0, hm⟩) = trajectory G π rule a x₀ t (v ⟨0, hm⟩))
    (hendLast : ∀ hm : 0 < m,
      (G.neighborSet (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)).ncard ≤ 1 ∨
      ∀ t, t₁ ≤ t → t < t₂ →
        trajectory G π rule a x₀ (t + 1) (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) =
          trajectory G π rule a x₀ t (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩)) :
    numSections (trajectory G π rule a x₀ t₂ ∘ v) ≤
      numSections (trajectory G π rule a x₀ t₁ ∘ v) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : numSections (trajectory G π rule a x₀ (t₁ + k + 1) ∘ v) ≤
        numSections (trajectory G π rule a x₀ (t₁ + k) ∘ v) := by
      refine numSections_trajectory_succ_le_of_admitsLinearGraph G rule hπ hv a x₀ (t₁ + k) ?_ ?_
      · intro hm
        rcases hend0 hm with hdeg | hsame
        · exact Or.inl hdeg
        · exact Or.inr (hsame (t₁ + k) (by omega) (by omega))
      · intro hm
        rcases hendLast hm with hdeg | hsame
        · exact Or.inl hdeg
        · exact Or.inr (hsame (t₁ + k) (by omega) (by omega))
    have hprev := ih (by omega)
      (fun hm ↦ (hend0 hm).imp_right fun h t ht1 ht2 ↦ h t ht1 (by omega))
      (fun hm ↦ (hendLast hm).imp_right fun h t ht1 ht2 ↦ h t ht1 (by omega))
    rw [← Nat.add_assoc]
    exact hstep.trans hprev

theorem pathGraph_ncard_zero_le_one {n : ℕ} (hn : 0 < n) :
    ((SimpleGraph.pathGraph n).neighborSet ⟨0, hn⟩).ncard ≤ 1 := by
  classical
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
  have hsub : (SimpleGraph.pathGraph n).neighborFinset ⟨0, hn⟩ ⊆
      Finset.univ.filter fun j : Fin n ↦ j.val = 1 := by
    intro j hj
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only at hj
    omega
  have hc : (Finset.univ.filter fun j : Fin n ↦ j.val = 1).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    rw [Finset.mem_filter] at ha hb
    exact Fin.ext (by omega)
  exact (Finset.card_le_card hsub).trans hc

theorem pathGraph_ncard_last_le_one {n : ℕ} (hn : 0 < n) :
    ((SimpleGraph.pathGraph n).neighborSet ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).ncard ≤ 1 := by
  classical
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
  have hsub : (SimpleGraph.pathGraph n).neighborFinset ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ⊆
      Finset.univ.filter fun j : Fin n ↦ j.val + 2 = n := by
    intro j hj
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only at hj
    omega
  have hc : (Finset.univ.filter fun j : Fin n ↦ j.val + 2 = n).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    rw [Finset.mem_filter] at ha hb
    exact Fin.ext (by omega)
  exact (Finset.card_le_card hsub).trans hc

/-- Single-step version of Lemma `lem_numberOfSectionsDoesNotIncrease` (`main.tex:269-287`). -/
theorem numSections_trajectory_succ_le_pathGraph {n : ℕ}
    {π : Fin n → Matrix Strategy Strategy ℝ} (rule : Fin n → UpdateRule)
    (hπ : ∀ i, IsCoordinatingPayoff (π i))
    (a : ℕ → Fin n) (x₀ : Fin n → Strategy) (t : ℕ) :
    numSections (trajectory (SimpleGraph.pathGraph n) π rule a x₀ (t + 1)) ≤
      numSections (trajectory (SimpleGraph.pathGraph n) π rule a x₀ t) :=
  numSections_trajectory_succ_le_of_admitsLinearGraph (SimpleGraph.pathGraph n) rule hπ
    (admitsLinearGraph_pathGraph n) a x₀ t
    (fun hn ↦ Or.inl (pathGraph_ncard_zero_le_one hn))
    (fun hn ↦ Or.inl (pathGraph_ncard_last_le_one hn))

/-- Lemma `lem_numberOfSectionsDoesNotIncrease` (`main.tex:269-287`): the number of sections in a
linear graph does not increase under the coordinating best-response and imitation dynamics with an
arbitrary activation sequence. -/
theorem lem_numberOfSectionsDoesNotIncrease {n : ℕ}
    {π : Fin n → Matrix Strategy Strategy ℝ} (rule : Fin n → UpdateRule)
    (hπ : ∀ i, IsCoordinatingPayoff (π i))
    (a : ℕ → Fin n) (x₀ : Fin n → Strategy) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    numSections (trajectory (SimpleGraph.pathGraph n) π rule a x₀ t₂) ≤
      numSections (trajectory (SimpleGraph.pathGraph n) π rule a x₀ t₁) :=
  lem_SectionReduction_in_general_paths (SimpleGraph.pathGraph n) rule hπ
    (admitsLinearGraph_pathGraph n) a x₀ ht
    (fun hn ↦ Or.inl (pathGraph_ncard_zero_le_one hn))
    (fun hn ↦ Or.inl (pathGraph_ncard_last_le_one hn))

/-! ### Counterexample to the literal interior-only statement of
`lem_SectionReduction_in_general_paths` (`main.tex:718-721`) -/

private def cxPayoff : Matrix Strategy Strategy ℝ
  | .A, .A => 2
  | .A, .B => 0
  | .B, .A => 0
  | .B, .B => 10

private def cxEmbed : Fin 4 → Fin 6 := fun i ↦ ⟨i.val + 1, by omega⟩

private def cxInit : Fin 6 → Strategy := ![.B, .B, .A, .A, .B, .B]

private def cxRule : Fin 6 → UpdateRule := fun _ ↦ .bestResponder

private def cxAct : ℕ → Fin 6 := fun t ↦ ⟨(t + 2) % 6, Nat.mod_lt _ (by omega)⟩

private theorem cxPayoff_coord : IsCoordinatingPayoff cxPayoff := by
  rw [isCoordinatingPayoff_iff]
  dsimp only [cxPayoff]
  norm_num

private theorem cxEmbed_admits : AdmitsLinearGraph (SimpleGraph.pathGraph 6) cxEmbed := by
  refine ⟨fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [cxEmbed] at this; omega),
    fun i hi ↦ SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp [cxEmbed])),
    fun i h1 h2 ↦ ?_⟩
  exact (admitsLinearGraph_pathGraph 6).ncard_interior
    (i := cxEmbed i) (by dsimp [cxEmbed]; omega) (by dsimp [cxEmbed]; omega)

private theorem cxAct_persistent : IsPersistent cxAct := by
  rw [isPersistent_iff]
  intro i t
  let r : ℕ := (i.val + 4) % 6
  refine ⟨6 * t + r, by omega, ?_⟩
  ext
  dsimp only [cxAct, r]
  omega

private theorem cx_step1 :
    trajectory (SimpleGraph.pathGraph 6) (fun _ ↦ cxPayoff) cxRule cxAct cxInit 1 =
      ![.B, .B, .B, .A, .B, .B] := by
  rw [trajectory_succ, trajectory_zero]
  have ha0 : cxAct 0 = 2 := by decide
  rw [ha0]
  have hupd : updateAgent (SimpleGraph.pathGraph 6) (fun _ ↦ cxPayoff) cxRule 2 cxInit = .B := by
    have hne : updateAgent (SimpleGraph.pathGraph 6) (fun _ ↦ cxPayoff) cxRule 2 cxInit ≠
        cxInit 2 := by
      rw [updateAgent_bestResponder_ne_iff _ _ _ rfl]
      rw [utility_eq_sum_neighborFinset, utility_eq_sum_neighborFinset]
      have hN : (SimpleGraph.pathGraph 6).neighborFinset 2 = {1, 3} := by decide
      rw [hN, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      have h1 : cxInit 1 = .B := by decide
      have h2 : cxInit 2 = .A := by decide
      have h3 : cxInit 3 = .A := by decide
      rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 6) ≠ 2),
        Function.update_of_ne (by decide : (3 : Fin 6) ≠ 2), h1, h2, h3, Strategy.other_A]
      dsimp only [cxPayoff]
      norm_num
    have hoth := (updateAgent_eq_other_iff_ne _ _ _ 2 cxInit).mpr hne
    have h2 : cxInit 2 = .A := by decide
    rw [hoth, h2, Strategy.other_A]
  funext j
  fin_cases j
  · rw [step_of_ne _ _ _ (by decide)]; decide
  · rw [step_of_ne _ _ _ (by decide)]; decide
  · change step (SimpleGraph.pathGraph 6) (fun _ ↦ cxPayoff) cxRule 2 cxInit 2 = _
    rw [step_self, hupd]; decide
  · rw [step_of_ne _ _ _ (by decide)]; decide
  · rw [step_of_ne _ _ _ (by decide)]; decide
  · rw [step_of_ne _ _ _ (by decide)]; decide

private theorem cx_step2 :
    trajectory (SimpleGraph.pathGraph 6) (fun _ ↦ cxPayoff) cxRule cxAct cxInit 2 =
      fun _ ↦ .B := by
  rw [trajectory_succ, cx_step1]
  have ha1 : cxAct 1 = 3 := by decide
  rw [ha1]
  let x1 : Fin 6 → Strategy := ![.B, .B, .B, .A, .B, .B]
  change step (SimpleGraph.pathGraph 6) (fun _ ↦ cxPayoff) cxRule 3 x1 = fun _ ↦ .B
  have hupd : updateAgent (SimpleGraph.pathGraph 6) (fun _ ↦ cxPayoff) cxRule 3 x1 = .B := by
    have hne : updateAgent (SimpleGraph.pathGraph 6) (fun _ ↦ cxPayoff) cxRule 3 x1 ≠ x1 3 := by
      rw [updateAgent_bestResponder_ne_iff _ _ _ rfl]
      rw [utility_eq_sum_neighborFinset, utility_eq_sum_neighborFinset]
      have hN : (SimpleGraph.pathGraph 6).neighborFinset 3 = {2, 4} := by decide
      rw [hN, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
      have h2 : x1 2 = .B := by decide
      have h3 : x1 3 = .A := by decide
      have h4 : x1 4 = .B := by decide
      rw [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 6) ≠ 3),
        Function.update_of_ne (by decide : (4 : Fin 6) ≠ 3), h2, h3, h4, Strategy.other_A]
      dsimp only [cxPayoff]
      norm_num
    have hoth := (updateAgent_eq_other_iff_ne _ _ _ 3 x1).mpr hne
    have h3 : x1 3 = .A := by decide
    rw [hoth, h3, Strategy.other_A]
  funext j
  fin_cases j
  · rw [step_of_ne _ _ _ (by decide)]; decide
  · rw [step_of_ne _ _ _ (by decide)]; decide
  · rw [step_of_ne _ _ _ (by decide)]; decide
  · change step (SimpleGraph.pathGraph 6) (fun _ ↦ cxPayoff) cxRule 3 x1 3 = _
    rw [step_self, hupd]
  · rw [step_of_ne _ _ _ (by decide)]; decide
  · rw [step_of_ne _ _ _ (by decide)]; decide

/-- Counterexample to the literal compiled statement of `lem_SectionReduction_in_general_paths`
(`main.tex:718-721`): on `pathGraph 6` admitting the linear graph `(1, 2, 3, 4)`, every agent
has coordinating payoffs and the activation sequence is persistent; both endpoints `1` and `4` keep
strategy $\mathtt{B}$ for all $t \ge 0$, yet the number of sections in the interior $(2, 3)$
strictly increases from $1$ at $t = 0$ to $2$ at $t = 1$. -/
theorem exists_counterexample_interior_sectionReduction :
    ∃ (G : SimpleGraph (Fin 6)) (π : Fin 6 → Matrix Strategy Strategy ℝ)
      (rule : Fin 6 → UpdateRule) (v : Fin 4 → Fin 6) (a : ℕ → Fin 6) (x₀ : Fin 6 → Strategy),
      AdmitsLinearGraph G v ∧
      (∀ i, IsCoordinatingPayoff (π i)) ∧
      IsPersistent a ∧
      (∀ t : ℕ, trajectory G π rule a x₀ t (v 0) = .B ∧
        trajectory G π rule a x₀ t (v 3) = .B) ∧
      numSections (trajectory G π rule a x₀ 0 ∘ fun i : Fin 2 ↦ v ⟨i.val + 1, by omega⟩) <
        numSections (trajectory G π rule a x₀ 1 ∘ fun i : Fin 2 ↦ v ⟨i.val + 1, by omega⟩) := by
  refine ⟨SimpleGraph.pathGraph 6, fun _ ↦ cxPayoff, cxRule, cxEmbed, cxAct, cxInit,
    cxEmbed_admits, fun _ ↦ cxPayoff_coord, cxAct_persistent, ?_, ?_⟩
  · intro t
    rcases Nat.eq_zero_or_pos t with rfl | ht1
    · rw [trajectory_zero]
      decide
    · rcases Nat.lt_or_eq_of_le ht1 with ht2 | rfl
      · have heq2 : IsEquilibrium (SimpleGraph.pathGraph 6) (fun _ ↦ cxPayoff) cxRule
            (trajectory (SimpleGraph.pathGraph 6) (fun _ ↦ cxPayoff) cxRule cxAct cxInit 2) := by
          rw [cx_step2]
          exact isEquilibrium_const (SimpleGraph.pathGraph 6) cxRule (fun _ ↦ cxPayoff_coord) .B
        have htraj := heq2.trajectory_eq (by omega : 2 ≤ t)
        rw [htraj, cx_step2]
        exact ⟨rfl, rfl⟩
      · rw [cx_step1]
        decide
  · rw [trajectory_zero, cx_step1]
    decide

end Papers.arxiv_2306_03243
