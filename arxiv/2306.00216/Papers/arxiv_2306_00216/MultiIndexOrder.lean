module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Jordan Kenne, "A new estimate of
   the transfinite diameter of Bernstein sets", arXiv:2306.00216,
   https://arxiv.org/abs/2306.00216v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.MultivariateFaaDiBruno.MultiIndex
public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.RingTheory.MvPolynomial.Finrank

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

/-!
# Graded-Lexicographic Enumeration, Multi-Index Derivatives, and Simplex Counts

This module formalizes the multi-index combinatorics from Section 2 of Dimitri Jordan Kenne,
*A new estimate of the transfinite diameter of Bernstein sets* (`arXiv:2306.00216`):

- The graded-lexicographic enumeration $\alpha : \mathbb{N} \to \mathbb{N}^n$ (`gradedLexIndex`)
  built on `Fin.gradedLexLt` (`PaperLib.Combinatorics.MultivariateFaaDiBruno.MultiIndex`).
- The multi-index coordinate decrement map $\partial_i : \mathbb{N}^n \to \mathbb{N}^n$
  (`multiIndexDeriv`) and its order-preservation property (`gradedLexLt_multiIndexDeriv_or_eq_zero`,
  Lemma 2.1 / `\label{lem2}`).
- The polynomial space dimension $h_d = \binom{n+d}{n}$ (`polySpaceDim`, bridged to
  `Module.finrank` via `TauCeti.finrank_restrictTotalDegree`), the cumulative
  degree $l_d = n \binom{n+d}{n+1}$ (`vandermondeTotalDeg`), the initial-segment characterization
  $|\alpha(j)| \le d \iff j < h_d$, and the multinomial factorial bound
  $|\alpha|! \le n^{|\alpha|} \alpha!$.

## Main declarations

- `Papers.arxiv_2306_00216.gradedLexLe`, `Papers.arxiv_2306_00216.gradedLexBelow`,
  `Papers.arxiv_2306_00216.gradedLexRank`, `Papers.arxiv_2306_00216.gradedLexIndex`.
- `Papers.arxiv_2306_00216.multiIndexDeriv`,
  `Papers.arxiv_2306_00216.gradedLexLt_multiIndexDeriv_or_eq_zero`.
- `Papers.arxiv_2306_00216.polySpaceDim`, `Papers.arxiv_2306_00216.vandermondeTotalDeg`,
  `Papers.arxiv_2306_00216.finrank_restrictTotalDegree_eq_polySpaceDim`,
  `Papers.arxiv_2306_00216.multiDegree_gradedLexIndex_le_iff`,
  `Papers.arxiv_2306_00216.sum_multiDegree_gradedLexIndex_eq`,
  `Papers.arxiv_2306_00216.factorial_multiDegree_le_pow_mul_multiFactorial`.

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00216

open PaperLib

section GradedLexOrder

variable {n : ℕ}

/-- Weak graded-lexicographic order $\beta \preceq \gamma$ on `Fin n → ℕ`. -/
def gradedLexLe (β γ : Fin n → ℕ) : Prop :=
  Fin.gradedLexLt β γ ∨ β = γ

lemma gradedLexLe_def (β γ : Fin n → ℕ) :
    gradedLexLe β γ ↔ Fin.gradedLexLt β γ ∨ β = γ :=
  Iff.rfl

@[simp]
lemma gradedLexLe_iff (β γ : Fin n → ℕ) :
    gradedLexLe β γ ↔
      toLex (Fin.multiDegree β, toLex β) ≤ toLex (Fin.multiDegree γ, toLex γ) := by
  rw [gradedLexLe_def, Fin.gradedLexLt_iff, le_iff_lt_or_eq]
  refine or_congr_right ⟨fun h ↦ by subst h; rfl, fun h ↦ ?_⟩
  exact ofLex_inj.1 (congr_arg Prod.snd (congr_arg ofLex h))

lemma gradedLexLe_refl (β : Fin n → ℕ) : gradedLexLe β β :=
  Or.inr rfl

lemma gradedLexLe_of_lt {β γ : Fin n → ℕ} (h : Fin.gradedLexLt β γ) : gradedLexLe β γ :=
  Or.inl h

lemma gradedLexLe_trans {β γ δ : Fin n → ℕ} (h₁ : gradedLexLe β γ) (h₂ : gradedLexLe γ δ) :
    gradedLexLe β δ := by
  rw [gradedLexLe_iff] at h₁ h₂ ⊢
  exact le_trans h₁ h₂

lemma gradedLexLe_antisymm {β γ : Fin n → ℕ} (h₁ : gradedLexLe β γ) (h₂ : gradedLexLe γ β) :
    β = γ := by
  rw [gradedLexLe_iff] at h₁ h₂
  exact ofLex_inj.1 (congr_arg Prod.snd (congr_arg ofLex (le_antisymm h₁ h₂)))

lemma not_gradedLexLt_iff_le {β γ : Fin n → ℕ} :
    ¬ Fin.gradedLexLt β γ ↔ gradedLexLe γ β := by
  rw [Fin.gradedLexLt_iff, gradedLexLe_iff, not_lt]

lemma gradedLexLt_of_multiDegree_lt {β γ : Fin n → ℕ}
    (h : Fin.multiDegree β < Fin.multiDegree γ) : Fin.gradedLexLt β γ :=
  Or.inl h

lemma multiDegree_le_of_gradedLexLe {β γ : Fin n → ℕ} (h : gradedLexLe β γ) :
    Fin.multiDegree β ≤ Fin.multiDegree γ := by
  rcases h with hlt | rfl
  · rcases hlt with hdeg | ⟨hdeg, _⟩
    · exact le_of_lt hdeg
    · exact le_of_eq hdeg
  · exact le_rfl

lemma multiDegree_le_of_gradedLexLt {β γ : Fin n → ℕ} (h : Fin.gradedLexLt β γ) :
    Fin.multiDegree β ≤ Fin.multiDegree γ :=
  multiDegree_le_of_gradedLexLe (Or.inl h)

/-- Finite box of multi-indices bounded entrywise by `d`. -/
def multiIndexBox (n d : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.Iic d

lemma mem_multiIndexBox_iff {d : ℕ} {β : Fin n → ℕ} :
    β ∈ multiIndexBox n d ↔ ∀ i : Fin n, β i ≤ d := by
  simp [multiIndexBox]

lemma mem_multiIndexBox_of_multiDegree_le {d : ℕ} {β : Fin n → ℕ}
    (h : Fin.multiDegree β ≤ d) : β ∈ multiIndexBox n d := by
  rw [mem_multiIndexBox_iff]
  intro i
  calc
    β i ≤ ∑ j : Fin n, β j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = Fin.multiDegree β := rfl
    _ ≤ d := h

/-- Finite set of all multi-indices strictly preceding `γ` in graded-lexicographic order. -/
noncomputable def gradedLexBelow (γ : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  @Finset.filter _ (fun β ↦ Fin.gradedLexLt β γ) (Classical.decPred _)
    (multiIndexBox n (Fin.multiDegree γ))

lemma mem_gradedLexBelow_iff {β γ : Fin n → ℕ} :
    β ∈ gradedLexBelow γ ↔ Fin.gradedLexLt β γ := by
  simp only [gradedLexBelow, Finset.mem_filter, and_iff_right_iff_imp]
  intro hlt
  exact mem_multiIndexBox_of_multiDegree_le (multiDegree_le_of_gradedLexLt hlt)

/-- Graded-lexicographic rank of `γ : Fin n → ℕ`, counting strictly smaller multi-indices. -/
noncomputable def gradedLexRank (γ : Fin n → ℕ) : ℕ :=
  (gradedLexBelow γ).card

lemma gradedLexRank_def (γ : Fin n → ℕ) :
    gradedLexRank γ = (gradedLexBelow γ).card :=
  rfl

lemma gradedLexRank_zero : gradedLexRank (0 : Fin n → ℕ) = 0 := by
  rw [gradedLexRank, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro β hβ
  rw [mem_gradedLexBelow_iff] at hβ
  have hle := multiDegree_le_of_gradedLexLt hβ
  rw [Fin.multiDegree_zero, Nat.le_zero, Fin.multiDegree_eq_zero_iff] at hle
  subst hle
  exact Fin.gradedLexLt_irrefl 0 hβ

lemma gradedLexRank_lt_of_lt {β γ : Fin n → ℕ} (h : Fin.gradedLexLt β γ) :
    gradedLexRank β < gradedLexRank γ := by
  refine Finset.card_lt_card ⟨fun δ hδ ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_gradedLexBelow_iff] at hδ ⊢
    exact Fin.gradedLexLt_trans hδ h
  · have hmem : β ∈ gradedLexBelow γ := mem_gradedLexBelow_iff.2 h
    have hmem' := hsub hmem
    rw [mem_gradedLexBelow_iff] at hmem'
    exact Fin.gradedLexLt_irrefl β hmem'

lemma gradedLexRank_strictMono {β γ : Fin n → ℕ} (h : Fin.gradedLexLt β γ) :
    gradedLexRank β < gradedLexRank γ :=
  gradedLexRank_lt_of_lt h

lemma gradedLexRank_lt_iff {β γ : Fin n → ℕ} :
    gradedLexRank β < gradedLexRank γ ↔ Fin.gradedLexLt β γ := by
  refine ⟨fun hlt ↦ ?_, gradedLexRank_lt_of_lt⟩
  rcases Fin.gradedLexLt_trichotomy β γ with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (gradedLexRank_lt_of_lt h) (lt_asymm hlt)

lemma gradedLexRank_le_iff {β γ : Fin n → ℕ} :
    gradedLexRank β ≤ gradedLexRank γ ↔ gradedLexLe β γ := by
  rw [← not_lt, gradedLexRank_lt_iff, not_gradedLexLt_iff_le]

lemma gradedLexRank_injective : Function.Injective (@gradedLexRank n) := by
  intro β γ h
  exact gradedLexLe_antisymm (gradedLexRank_le_iff.1 h.le) (gradedLexRank_le_iff.1 h.ge)

/-- Well-foundedness of strict graded-lexicographic order on `Fin n → ℕ`. -/
lemma wellFounded_gradedLexLt (n : ℕ) : WellFounded (@Fin.gradedLexLt n) :=
  Subrelation.wf (r := InvImage (· < ·) gradedLexRank)
    (@gradedLexRank_lt_of_lt n) (InvImage.wf _ wellFounded_lt)

lemma exists_gradedLexRank_eq (hn : 1 ≤ n) (k : ℕ) :
    ∃ γ : Fin n → ℕ, gradedLexRank γ = k := by
  have hex : ∀ m : ℕ, ∃ γ : Fin n → ℕ, m ≤ gradedLexRank γ := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m' ih' =>
      obtain ⟨γ₀, hγ₀⟩ := ih'
      let idx0 : Fin n := ⟨0, hn⟩
      let γ₁ : Fin n → ℕ := Function.update γ₀ idx0 (γ₀ idx0 + 1)
      have hlt : Fin.gradedLexLt γ₀ γ₁ := by
        apply gradedLexLt_of_multiDegree_lt
        simp only [Fin.multiDegree_def, γ₁]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
        have hsum :
            ∑ i ∈ Finset.univ.erase idx0, Function.update γ₀ idx0 (γ₀ idx0 + 1) i =
              ∑ i ∈ Finset.univ.erase idx0, γ₀ i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        rw [Function.update_self, hsum]
        omega
      exact ⟨γ₁, Nat.succ_le_of_lt (lt_of_le_of_lt hγ₀ (gradedLexRank_lt_of_lt hlt))⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let S : Set (Fin n → ℕ) := {γ | k ≤ gradedLexRank γ}
    have hS : S.Nonempty := hex k
    let γ := (wellFounded_gradedLexLt n).min S hS
    have hγ_mem : k ≤ gradedLexRank γ := (wellFounded_gradedLexLt n).min_mem S hS
    refine ⟨γ, le_antisymm ?_ hγ_mem⟩
    by_contra hgt
    push Not at hgt
    cases k with
    | zero =>
      have h0 : ¬ Fin.gradedLexLt 0 γ :=
        (wellFounded_gradedLexLt n).not_lt_min S (show (0 : Fin n → ℕ) ∈ S by simp [S])
      have hγ0 : γ = 0 := by
        by_contra hne
        exact h0 ((Fin.zero_gradedLexLt_iff).2 hne)
      rw [hγ0, gradedLexRank_zero] at hgt
      omega
    | succ k' =>
      obtain ⟨β₀, hβ₀⟩ := ih k' (Nat.lt_succ_self k')
      have hβ₀_lt : Fin.gradedLexLt β₀ γ :=
        gradedLexRank_lt_iff.1 (by omega)
      have hsub : gradedLexBelow β₀ ⊆ gradedLexBelow γ := by
        intro x hx
        rw [mem_gradedLexBelow_iff] at hx ⊢
        exact Fin.gradedLexLt_trans hx hβ₀_lt
      let D : Finset (Fin n → ℕ) := gradedLexBelow γ \ gradedLexBelow β₀
      have hD_card : D.card = gradedLexRank γ - k' := by
        rw [Finset.card_sdiff_of_subset hsub, ← gradedLexRank, ← gradedLexRank, hβ₀]
      have hD_erase : (D.erase β₀ : Set (Fin n → ℕ)).Nonempty := by
        rw [Finset.coe_nonempty, ← Finset.card_pos]
        have h1 : D.card - 1 ≤ (D.erase β₀).card := Finset.pred_card_le_card_erase
        omega
      let δ := (wellFounded_gradedLexLt n).min (D.erase β₀ : Set (Fin n → ℕ)) hD_erase
      have hδ_mem_erase : δ ∈ D.erase β₀ :=
        (wellFounded_gradedLexLt n).min_mem (D.erase β₀ : Set (Fin n → ℕ)) hD_erase
      rw [Finset.mem_erase, Finset.mem_sdiff, mem_gradedLexBelow_iff,
        mem_gradedLexBelow_iff] at hδ_mem_erase
      rcases hδ_mem_erase with ⟨hδ_ne, hδ_lt_γ, hδ_not_lt_β₀⟩
      have hβ₀_lt_δ : Fin.gradedLexLt β₀ δ := by
        rcases Fin.gradedLexLt_trichotomy β₀ δ with h | h | h
        · exact h
        · exact absurd h.symm hδ_ne
        · exact absurd h hδ_not_lt_β₀
      have hδ_rank : k' < gradedLexRank δ := by
        rw [← hβ₀]
        exact gradedLexRank_lt_of_lt hβ₀_lt_δ
      have hδ_in_S : δ ∈ S := by
        simp only [S, Set.mem_ofPred_eq]
        omega
      exact (wellFounded_gradedLexLt n).not_lt_min S hδ_in_S hδ_lt_γ

/-- The graded-lexicographic enumeration $\alpha : \mathbb{N} \to \mathbb{N}^n$ of multi-indices
(Section 2 of `arXiv:2306.00216`). -/
noncomputable def gradedLexIndex (hn : 1 ≤ n) (j : ℕ) : Fin n → ℕ :=
  Classical.choose (exists_gradedLexRank_eq hn j)

@[simp]
lemma gradedLexRank_gradedLexIndex (hn : 1 ≤ n) (j : ℕ) :
    gradedLexRank (gradedLexIndex hn j) = j :=
  Classical.choose_spec (exists_gradedLexRank_eq hn j)

@[simp]
lemma gradedLexIndex_gradedLexRank (hn : 1 ≤ n) (β : Fin n → ℕ) :
    gradedLexIndex hn (gradedLexRank β) = β :=
  gradedLexRank_injective (gradedLexRank_gradedLexIndex hn (gradedLexRank β))

lemma gradedLexIndex_injective (hn : 1 ≤ n) : Function.Injective (gradedLexIndex hn) := by
  intro i j h
  have := congr_arg gradedLexRank h
  simpa using this

lemma gradedLexIndex_lt_iff (hn : 1 ≤ n) {i j : ℕ} :
    i < j ↔ Fin.gradedLexLt (gradedLexIndex hn i) (gradedLexIndex hn j) := by
  rw [← gradedLexRank_lt_iff, gradedLexRank_gradedLexIndex, gradedLexRank_gradedLexIndex]

lemma gradedLexIndex_le_iff (hn : 1 ≤ n) {i j : ℕ} :
    i ≤ j ↔ gradedLexLe (gradedLexIndex hn i) (gradedLexIndex hn j) := by
  rw [← gradedLexRank_le_iff, gradedLexRank_gradedLexIndex, gradedLexRank_gradedLexIndex]

@[simp]
lemma gradedLexIndex_zero (hn : 1 ≤ n) : gradedLexIndex hn 0 = 0 := by
  apply gradedLexRank_injective
  simp [gradedLexRank_zero]

end GradedLexOrder

section MultiIndexDeriv

variable {n : ℕ}

/-- Multi-index coordinate decrement $\partial_i \beta$ (Section 2 of `arXiv:2306.00216`):
returns $0$ when $\beta_i = 0$, and decrements the $i$-th entry by $1$ when $\beta_i \ge 1$. -/
def multiIndexDeriv (i : Fin n) (β : Fin n → ℕ) : Fin n → ℕ :=
  if β i = 0 then 0 else Function.update β i (β i - 1)

lemma multiIndexDeriv_def (i : Fin n) (β : Fin n → ℕ) :
    multiIndexDeriv i β = if β i = 0 then 0 else Function.update β i (β i - 1) :=
  rfl

@[simp]
lemma multiIndexDeriv_of_eq_zero {i : Fin n} {β : Fin n → ℕ} (h : β i = 0) :
    multiIndexDeriv i β = 0 := by
  simp [multiIndexDeriv_def, h]

lemma multiIndexDeriv_of_pos {i : Fin n} {β : Fin n → ℕ} (h : 1 ≤ β i) :
    multiIndexDeriv i β = Function.update β i (β i - 1) := by
  simp [multiIndexDeriv_def, show β i ≠ 0 by omega]

@[simp]
lemma multiIndexDeriv_apply_self {i : Fin n} (β : Fin n → ℕ) :
    multiIndexDeriv i β i = β i - 1 := by
  by_cases h : β i = 0
  · simp [h]
  · simp [multiIndexDeriv_def, h]

@[simp]
lemma multiIndexDeriv_apply_of_ne {i j : Fin n} {β : Fin n → ℕ} (hpos : 1 ≤ β i) (hne : j ≠ i) :
    multiIndexDeriv i β j = β j := by
  rw [multiIndexDeriv_of_pos hpos, Function.update_of_ne hne]

lemma multiDegree_multiIndexDeriv_of_pos {i : Fin n} {β : Fin n → ℕ} (h : 1 ≤ β i) :
    Fin.multiDegree (multiIndexDeriv i β) + 1 = Fin.multiDegree β := by
  rw [multiIndexDeriv_of_pos h]
  simp only [Fin.multiDegree_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  have hsum :
      ∑ j ∈ Finset.univ.erase i, Function.update β i (β i - 1) j =
        ∑ j ∈ Finset.univ.erase i, β j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [hsum]
  omega

lemma multiIndexDeriv_gradedLexLt_of_pos {i : Fin n} {β : Fin n → ℕ} (h : 1 ≤ β i) :
    Fin.gradedLexLt (multiIndexDeriv i β) β := by
  apply gradedLexLt_of_multiDegree_lt
  have hdeg := multiDegree_multiIndexDeriv_of_pos h
  omega

lemma multiFactorial_eq_mul_multiIndexDeriv {i : Fin n} {β : Fin n → ℕ} (h : 1 ≤ β i) :
    Fin.multiFactorial β = β i * Fin.multiFactorial (multiIndexDeriv i β) := by
  rw [multiIndexDeriv_of_pos h]
  simp only [Fin.multiFactorial_def]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  have hprod :
      ∏ j ∈ Finset.univ.erase i, (Function.update β i (β i - 1) j).factorial =
        ∏ j ∈ Finset.univ.erase i, (β j).factorial := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod, ← mul_assoc, Nat.mul_factorial_pred (by omega : β i ≠ 0)]

/-- **Lemma 2.1 (`\label{lem2}` in `arXiv:2306.00216`)**:
If $\beta \prec \gamma$ in graded-lexicographic order and $\gamma_i \ge 1$, then either
$\partial_i \beta \prec \partial_i \gamma$ or $\partial_i \beta = \partial_i \gamma = 0$. -/
theorem gradedLexLt_multiIndexDeriv_or_eq_zero {i : Fin n} {β γ : Fin n → ℕ}
    (hlt : Fin.gradedLexLt β γ) (hγ : 1 ≤ γ i) :
    Fin.gradedLexLt (multiIndexDeriv i β) (multiIndexDeriv i γ) ∨
      (multiIndexDeriv i β = 0 ∧ multiIndexDeriv i γ = 0) := by
  by_cases hβ : β i = 0
  · rw [multiIndexDeriv_of_eq_zero hβ]
    by_cases hγ0 : multiIndexDeriv i γ = 0
    · exact Or.inr ⟨rfl, hγ0⟩
    · exact Or.inl ((Fin.zero_gradedLexLt_iff).2 hγ0)
  · have hβpos : 1 ≤ β i := Nat.pos_of_ne_zero hβ
    left
    have hdegβ := multiDegree_multiIndexDeriv_of_pos hβpos
    have hdegγ := multiDegree_multiIndexDeriv_of_pos hγ
    rcases hlt with hdeg_lt | ⟨hdeg_eq, hlex_lt⟩
    · apply gradedLexLt_of_multiDegree_lt
      omega
    · rw [Fin.gradedLexLt_def]
      right
      refine ⟨by omega, ?_⟩
      obtain ⟨j, hj_eq, hj_lt⟩ := hlex_lt
      refine ⟨j, fun k hk ↦ ?_, ?_⟩
      · change multiIndexDeriv i β k = multiIndexDeriv i γ k
        have heq : β k = γ k := hj_eq k hk
        by_cases hki : k = i
        · subst hki
          simp only [multiIndexDeriv_apply_self, heq]
        · rw [multiIndexDeriv_apply_of_ne hβpos hki,
            multiIndexDeriv_apply_of_ne hγ hki, heq]
      · change multiIndexDeriv i β j < multiIndexDeriv i γ j
        have hltj : β j < γ j := hj_lt
        by_cases hji : j = i
        · subst hji
          simp only [multiIndexDeriv_apply_self]
          omega
        · rw [multiIndexDeriv_apply_of_ne hβpos hji,
            multiIndexDeriv_apply_of_ne hγ hji]
          exact hltj

end MultiIndexDeriv

section SimplexDimensions

/-- Dimension $h_d = \dim(\mathcal{P}_d(\mathbb{C}^n)) = \binom{n+d}{n}$ of the space of
$n$-variate polynomials of total degree at most $d$ (Section 2 of `arXiv:2306.00216`). -/
def polySpaceDim (n d : ℕ) : ℕ :=
  (n + d).choose n

lemma polySpaceDim_def (n d : ℕ) : polySpaceDim n d = (n + d).choose n :=
  rfl

/-- Total degree $l_d = n \binom{n+d}{n+1}$ of the generalized Vandermonde determinant of order
$h_d$ (Section 2 of `arXiv:2306.00216`). -/
def vandermondeTotalDeg (n d : ℕ) : ℕ :=
  n * (n + d).choose (n + 1)

lemma vandermondeTotalDeg_def (n d : ℕ) :
    vandermondeTotalDeg n d = n * (n + d).choose (n + 1) :=
  rfl

@[simp]
lemma polySpaceDim_zero_right (n : ℕ) : polySpaceDim n 0 = 1 := by
  simp [polySpaceDim]

lemma polySpaceDim_succ_right (n d : ℕ) :
    polySpaceDim (n + 1) (d + 1) = polySpaceDim n (d + 1) + polySpaceDim (n + 1) d := by
  simp only [polySpaceDim]
  rw [show n + 1 + (d + 1) = (n + d + 1) + 1 by omega,
    show n + (d + 1) = n + d + 1 by omega,
    show n + 1 + d = n + d + 1 by omega, Nat.choose_succ_succ]

lemma polySpaceDim_strictMono {n d₁ d₂ : ℕ} (hn : 1 ≤ n) (hd : d₁ < d₂) :
    polySpaceDim n d₁ < polySpaceDim n d₂ := by
  have hstep : ∀ d, polySpaceDim n d < polySpaceDim n (d + 1) := by
    intro d
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [polySpaceDim]
    rw [show m + 1 + (d + 1) = (m + d + 1) + 1 by omega,
      show m + 1 + d = m + d + 1 by omega, Nat.choose_succ_succ (m + d + 1) m]
    have hpos : 0 < (m + d + 1).choose m := Nat.choose_pos (by omega)
    omega
  induction hd with
  | refl => exact hstep d₁
  | step _ ih => exact lt_trans ih (hstep _)

lemma vandermondeTotalDeg_pos {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    0 < vandermondeTotalDeg n d := by
  rw [vandermondeTotalDeg]
  exact Nat.mul_pos hn (Nat.choose_pos (by omega))

lemma vandermondeTotalDeg_eq_sum_layer (n d : ℕ) :
    vandermondeTotalDeg n d =
      ∑ i ∈ Finset.Icc 1 d, i * (polySpaceDim n i - polySpaceDim n (i - 1)) := by
  induction d with
  | zero => simp [vandermondeTotalDeg]
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1), ← ih]
    simp only [vandermondeTotalDeg, polySpaceDim, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ m =>
      have hdiff : (m + 1 + (d + 1)).choose (m + 1) - (m + 1 + d).choose (m + 1) =
          (m + 1 + d).choose m := by
        rw [show m + 1 + (d + 1) = (m + 1 + d) + 1 by omega, Nat.choose_succ_succ,
          Nat.succ_eq_add_one]
        omega
      have hchoose : (d + 1) * (m + 1 + d).choose m = (m + 1) * (m + 1 + d).choose (m + 1) := by
        have h1 := Nat.choose_succ_right_eq (m + 1 + d) m
        rw [show m + 1 + d - m = d + 1 by omega] at h1
        linarith
      have hsucc : (m + 1) * (m + 1 + (d + 1)).choose (m + 2) =
          (m + 1) * (m + 1 + d).choose (m + 2) + (m + 1) * (m + 1 + d).choose (m + 1) := by
        rw [show m + 1 + (d + 1) = (m + 1 + d) + 1 by omega, Nat.choose_succ_succ, mul_add]
        ring
      rw [hdiff]
      linarith

/-- Finite set of multi-indices in `Fin n → ℕ` with total degree at most `d`. -/
noncomputable def multiIndicesDegLE (n d : ℕ) : Finset (Fin n → ℕ) :=
  @Finset.filter _ (fun β ↦ Fin.multiDegree β ≤ d) (Classical.decPred _) (multiIndexBox n d)

lemma mem_multiIndicesDegLE_iff {n d : ℕ} {β : Fin n → ℕ} :
    β ∈ multiIndicesDegLE n d ↔ Fin.multiDegree β ≤ d := by
  simp only [multiIndicesDegLE, Finset.mem_filter, and_iff_right_iff_imp]
  exact mem_multiIndexBox_of_multiDegree_le

/-- Finite set of multi-indices in `Fin n → ℕ` with exact total degree `d`. -/
noncomputable def multiIndicesDegEq (n d : ℕ) : Finset (Fin n → ℕ) :=
  @Finset.filter _ (fun β ↦ Fin.multiDegree β = d) (Classical.decPred _) (multiIndexBox n d)

lemma mem_multiIndicesDegEq_iff {n d : ℕ} {β : Fin n → ℕ} :
    β ∈ multiIndicesDegEq n d ↔ Fin.multiDegree β = d := by
  simp only [multiIndicesDegEq, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ mem_multiIndexBox_of_multiDegree_le (le_of_eq h)

lemma card_multiIndicesDegEq_succ (n d : ℕ) :
    (multiIndicesDegEq (n + 1) d).card = polySpaceDim n d := by
  induction n generalizing d with
  | zero =>
    have heq : multiIndicesDegEq 1 d = {fun _ : Fin 1 ↦ d} := by
      ext β
      simp only [mem_multiIndicesDegEq_iff, Finset.mem_singleton, Fin.multiDegree_def,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact ⟨fun h ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h, fun h ↦ by simp [h]⟩
    rw [heq, Finset.card_singleton]
    simp [polySpaceDim]
  | succ n ihn =>
    induction d with
    | zero =>
      have heq : multiIndicesDegEq (n + 2) 0 = {0} := by
        ext β
        simp [mem_multiIndicesDegEq_iff]
      rw [heq, Finset.card_singleton]
      simp [polySpaceDim]
    | succ d ihd =>
      classical
      let S0 := (multiIndicesDegEq (n + 2) (d + 1)).filter (fun β : Fin (n + 2) → ℕ ↦ β 0 = 0)
      let S1 := (multiIndicesDegEq (n + 2) (d + 1)).filter (fun β : Fin (n + 2) → ℕ ↦ ¬ β 0 = 0)
      have hcard_split : (multiIndicesDegEq (n + 2) (d + 1)).card = S0.card + S1.card :=
        (Finset.card_filter_add_card_filter_not (fun β : Fin (n + 2) → ℕ ↦ β 0 = 0)).symm
      have hS0 : S0.card = (multiIndicesDegEq (n + 1) (d + 1)).card := by
        refine Finset.card_bij (fun β _ ↦ Fin.tail β) ?_ ?_ ?_
        · intro β hβ
          simp only [S0, Finset.mem_filter, mem_multiIndicesDegEq_iff] at hβ
          rw [mem_multiIndicesDegEq_iff]
          have hsum := hβ.1
          rw [Fin.multiDegree_def, Fin.sum_univ_succ, hβ.2, zero_add] at hsum
          exact hsum
        · intro β₁ hβ₁ β₂ hβ₂ htail
          simp only [S0, Finset.mem_filter] at hβ₁ hβ₂
          ext i
          cases i using Fin.cases with
          | zero => rw [hβ₁.2, hβ₂.2]
          | succ j => exact congr_fun htail j
        · intro γ hγ
          rw [mem_multiIndicesDegEq_iff] at hγ
          refine ⟨Fin.cons 0 γ, ?_, by simp⟩
          simp only [S0, Finset.mem_filter, mem_multiIndicesDegEq_iff, Fin.cons_zero, and_true]
          rw [Fin.multiDegree_def, Fin.sum_univ_succ, Fin.cons_zero, zero_add]
          exact hγ
      have hS1 : S1.card = (multiIndicesDegEq (n + 2) d).card := by
        refine Finset.card_bij (fun β _ ↦ Function.update β 0 (β 0 - 1)) ?_ ?_ ?_
        · intro β hβ
          simp only [S1, Finset.mem_filter, mem_multiIndicesDegEq_iff] at hβ
          rw [mem_multiIndicesDegEq_iff]
          have hsum := hβ.1
          rw [Fin.multiDegree_def, Fin.sum_univ_succ] at hsum ⊢
          simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
            Function.update_of_ne]
          omega
        · intro β₁ hβ₁ β₂ hβ₂ hupd
          simp only [S1, Finset.mem_filter] at hβ₁ hβ₂
          ext i
          by_cases hi : i = 0
          · subst hi
            have h0 := congr_fun hupd 0
            simp only [Function.update_self] at h0
            omega
          · have h1 := congr_fun hupd i
            simpa [Function.update_of_ne hi] using h1
        · intro γ hγ
          rw [mem_multiIndicesDegEq_iff] at hγ
          refine ⟨Function.update γ 0 (γ 0 + 1), ?_, ?_⟩
          · simp only [S1, Finset.mem_filter, mem_multiIndicesDegEq_iff, Function.update_self]
            refine ⟨?_, by omega⟩
            rw [Fin.multiDegree_def, Fin.sum_univ_succ] at hγ ⊢
            simp only [Function.update_self, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
              Function.update_of_ne]
            omega
          · ext i
            by_cases hi : i = 0
            · subst hi; simp
            · simp [hi]
      rw [hcard_split, hS0, hS1, ihn (d + 1), ihd, polySpaceDim_succ_right]

lemma card_multiIndicesDegLE (n d : ℕ) :
    (multiIndicesDegLE n d).card = polySpaceDim n d := by
  rw [← card_multiIndicesDegEq_succ n d]
  refine Finset.card_bij (fun β _ ↦ Fin.cons (d - Fin.multiDegree β) β) ?_ ?_ ?_
  · intro β hβ
    rw [mem_multiIndicesDegLE_iff] at hβ
    rw [mem_multiIndicesDegEq_iff, Fin.multiDegree_def, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change d - Fin.multiDegree β + Fin.multiDegree β = d
    omega
  · intro β₁ _ β₂ _ hcons
    ext i
    simpa using congr_fun hcons i.succ
  · intro γ hγ
    rw [mem_multiIndicesDegEq_iff, Fin.multiDegree_def, Fin.sum_univ_succ] at hγ
    refine ⟨Fin.tail γ, mem_multiIndicesDegLE_iff.2 ?_, ?_⟩
    · change ∑ i : Fin n, γ i.succ ≤ d
      omega
    · ext i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        change d - ∑ j : Fin n, γ j.succ = γ 0
        omega
      | succ j => rfl

/-- Dimension identity $\dim_{R}(\mathcal{P}_d(R^n)) = h_d = \binom{n+d}{n}$
via `TauCeti.finrank_restrictTotalDegree` (Section 2, line 144 of `arXiv:2306.00216`). -/
theorem finrank_restrictTotalDegree_eq_polySpaceDim (R : Type*) [CommSemiring R]
    [StrongRankCondition R] (n d : ℕ) :
    Module.finrank R (MvPolynomial.restrictTotalDegree (Fin n) R d) = polySpaceDim n d := by
  simpa [polySpaceDim_def, Nat.add_comm] using TauCeti.finrank_restrictTotalDegree (Fin n) R d

/-- Initial-segment characterization: $|\alpha(j)| \le d$ if and only if $j < h_d$
(Section 2 of `arXiv:2306.00216`). -/
theorem multiDegree_gradedLexIndex_le_iff {n : ℕ} (hn : 1 ≤ n) (d j : ℕ) :
    Fin.multiDegree (gradedLexIndex hn j) ≤ d ↔ j < polySpaceDim n d := by
  rw [← card_multiIndicesDegLE n d]
  refine ⟨fun hdeg ↦ ?_, fun hj ↦ ?_⟩
  · have hsub : gradedLexBelow (gradedLexIndex hn j) ⊂ multiIndicesDegLE n d := by
      refine ⟨fun β hβ ↦ ?_, fun hrev ↦ ?_⟩
      · rw [mem_gradedLexBelow_iff] at hβ
        rw [mem_multiIndicesDegLE_iff]
        exact le_trans (multiDegree_le_of_gradedLexLt hβ) hdeg
      · have hmem := hrev (mem_multiIndicesDegLE_iff.2 hdeg)
        rw [mem_gradedLexBelow_iff] at hmem
        exact Fin.gradedLexLt_irrefl _ hmem
    have hcard := Finset.card_lt_card hsub
    rwa [← gradedLexRank, gradedLexRank_gradedLexIndex] at hcard
  · by_contra hgt
    push Not at hgt
    have hsub : multiIndicesDegLE n d ⊆ gradedLexBelow (gradedLexIndex hn j) := by
      intro β hβ
      rw [mem_multiIndicesDegLE_iff] at hβ
      rw [mem_gradedLexBelow_iff]
      exact gradedLexLt_of_multiDegree_lt (lt_of_le_of_lt hβ hgt)
    have hcard := Finset.card_le_card hsub
    rw [← gradedLexRank, gradedLexRank_gradedLexIndex] at hcard
    omega

lemma sum_multiDegree_multiIndicesDegLE (n d : ℕ) :
    ∑ β ∈ multiIndicesDegLE n d, Fin.multiDegree β = vandermondeTotalDeg n d := by
  rw [vandermondeTotalDeg_eq_sum_layer]
  have hpart :
      ∑ β ∈ multiIndicesDegLE n d, Fin.multiDegree β =
        ∑ i ∈ Finset.Icc 1 d, ∑ β ∈ multiIndicesDegEq n i, Fin.multiDegree β := by
    have hshift :
        ∑ k ∈ Finset.range d, (∑ β ∈ multiIndicesDegEq n (k + 1), Fin.multiDegree β) =
          ∑ i ∈ Finset.Icc 1 d, ∑ β ∈ multiIndicesDegEq n i, Fin.multiDegree β := by
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1), ihd]
    have hbi :
        ∑ β ∈ multiIndicesDegLE n d, Fin.multiDegree β =
          ∑ i ∈ Finset.range (d + 1), ∑ β ∈ multiIndicesDegEq n i, Fin.multiDegree β := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext β
        simp only [mem_multiIndicesDegLE_iff, Finset.mem_biUnion, Finset.mem_range,
          mem_multiIndicesDegEq_iff]
        exact ⟨fun h ↦ ⟨Fin.multiDegree β, Nat.lt_succ_of_le h, rfl⟩,
          fun ⟨i, hi, heq⟩ ↦ heq ▸ Nat.le_of_lt_succ hi⟩
      · intro i _ j _ hij
        refine Finset.disjoint_left.2 fun β hβi hβj ↦ hij ?_
        rw [mem_multiIndicesDegEq_iff] at hβi hβj
        exact hβi.symm.trans hβj
    rw [hbi, Finset.sum_range_succ', hshift]
    simp [multiIndicesDegEq]
  rw [hpart]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hconst : ∑ β ∈ multiIndicesDegEq n i, Fin.multiDegree β =
      (multiIndicesDegEq n i).card * i := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun β hβ ↦ mem_multiIndicesDegEq_iff.1 hβ
  rw [hconst, mul_comm]
  congr 1
  have hdisj :
      Disjoint (multiIndicesDegLE n (i - 1)) (multiIndicesDegEq n i) := by
    refine Finset.disjoint_left.2 fun β h1 h2 ↦ ?_
    rw [mem_multiIndicesDegLE_iff] at h1
    rw [mem_multiIndicesDegEq_iff] at h2
    omega
  have hunion :
      multiIndicesDegLE n (i - 1) ∪ multiIndicesDegEq n i = multiIndicesDegLE n i := by
    ext β
    simp only [Finset.mem_union, mem_multiIndicesDegLE_iff, mem_multiIndicesDegEq_iff]
    omega
  have hcard_u := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_multiIndicesDegLE, card_multiIndicesDegLE] at hcard_u
  omega

/-- Cumulative degree identity $l_d = \sum_{j=0}^{h_d - 1} |\alpha(j)|$
(Section 2 and Proof of Theorem 1 in `arXiv:2306.00216`). -/
theorem sum_multiDegree_gradedLexIndex_eq {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ∑ j ∈ Finset.range (polySpaceDim n d), Fin.multiDegree (gradedLexIndex hn j) =
      vandermondeTotalDeg n d := by
  rw [← sum_multiDegree_multiIndicesDegLE]
  refine Finset.sum_bij (fun j _ ↦ gradedLexIndex hn j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    exact mem_multiIndicesDegLE_iff.2 ((multiDegree_gradedLexIndex_le_iff hn d j).2 hj)
  · intro i _ j _ h
    exact gradedLexIndex_injective hn h
  · intro β hβ
    rw [mem_multiIndicesDegLE_iff] at hβ
    refine ⟨gradedLexRank β, Finset.mem_range.2 ?_, gradedLexIndex_gradedLexRank hn β⟩
    exact (multiDegree_gradedLexIndex_le_iff hn d (gradedLexRank β)).1 (by simpa using hβ)
  · intro _ _
    rfl

/-- Multinomial factorial bound $|\beta|! \le n^{|\beta|} \beta!$ used in the proof of
Theorem 1 (`arXiv:2306.00216`). -/
theorem factorial_multiDegree_le_pow_mul_multiFactorial {n : ℕ} (β : Fin n → ℕ) :
    (Fin.multiDegree β).factorial ≤ n ^ Fin.multiDegree β * Fin.multiFactorial β := by
  have h1 : (Fin.multiDegree β).factorial =
      Nat.multinomial Finset.univ β * Fin.multiFactorial β := by
    rw [Fin.multiDegree_def, Fin.multiFactorial_def, ← Nat.multinomial_spec, mul_comm]
  rw [h1]
  refine Nat.mul_le_mul_right _ ?_
  have hmem : β ∈ Finset.piAntidiag Finset.univ (Fin.multiDegree β) :=
    Finset.mem_piAntidiag.2 ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩
  have hle :
      Nat.multinomial Finset.univ β * (∏ i : Fin n, (1 : ℕ) ^ β i) ≤
        ∑ k ∈ Finset.piAntidiag Finset.univ (Fin.multiDegree β),
          Nat.multinomial Finset.univ k * ∏ i : Fin n, (1 : ℕ) ^ k i :=
    Finset.single_le_sum
      (f := fun k ↦ Nat.multinomial Finset.univ k * ∏ i : Fin n, (1 : ℕ) ^ k i)
      (fun _ _ ↦ Nat.zero_le _) hmem
  have hpow := Finset.sum_pow_eq_sum_piAntidiag Finset.univ
    (fun _ : Fin n ↦ (1 : ℕ)) (Fin.multiDegree β)
  simp only [Nat.cast_id] at hpow
  rw [← hpow] at hle
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hle

end SimplexDimensions

end Papers.arxiv_2306_00216
