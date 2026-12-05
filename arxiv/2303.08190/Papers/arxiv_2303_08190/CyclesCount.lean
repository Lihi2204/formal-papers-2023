module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. C. Brewster, C. M. Mynhardt, L. E.
   Teshima, "The $i$-Graphs of Paths and Cycles", arXiv:2303.08190,
   https://arxiv.org/abs/2303.08190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08190.IndepDomNumbers
public import Mathlib.Algebra.Polynomial.Coeff

import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting $i$-Sets of Cycles and the Structure of $\mathscr{I}(C_n)$ ($n \not\equiv 1 \pmod 3$)

Formalization of Section 3.1 (`eq:i:cycleEQ`, `eq:i:cycleGF`, Lemma 3.1 `lem:i:cycleSize`) and
the non-$1 \pmod 3$ part of Section 3.2 (Lemma 3.2 `lem:i:2Cn`, Figures 4–5 `fig:i:C5`,
`fig:i:C8`) of Brewster, Mynhardt, and Teshima, *The $i$-Graphs of Paths and Cycles*
(`arXiv:2303.08190`), proved under standard Lean axioms.

## Formalization Notes

None for the results in this module (`lem:i:cycleSize` and `lem:i:2Cn` hold for all $n \ge 3$).
-/

@[expose] public section

namespace Papers.arxiv_2303_08190

open SimpleGraph

/-! ### 1. Gap Sequences and the Three-Class Decomposition for Cycles -/

section CycleGapDecomposition

/-- Gap sequence `(x_1, ..., x_t)` of `X : IndepDomSet (cycleGraph n)` with `t = (n + 2) / 3 + 1`:
`x_1` is the first token index, `x_t` is the distance from the last token to `n - 1`, and interior
entries count non-token vertices between consecutive tokens. -/
def cycleGaps {n : ℕ} (X : IndepDomSet (cycleGraph n))
    (j : Fin ((n + 2) / 3 + 1)) : ℕ :=
  if j.val = 0 then (sortedVals X.carrier).getD 0 0
  else if j.val = (n + 2) / 3 then
    n - 1 - (sortedVals X.carrier).getD ((n + 2) / 3 - 1) 0
  else (sortedVals X.carrier).getD j.val 0 - (sortedVals X.carrier).getD (j.val - 1) 0 - 1

/-- Definitional equation for `cycleGaps`. -/
lemma cycleGaps_def {n : ℕ} (X : IndepDomSet (cycleGraph n)) (j : Fin ((n + 2) / 3 + 1)) :
    cycleGaps X j =
      (if j.val = 0 then (sortedVals X.carrier).getD 0 0
      else if j.val = (n + 2) / 3 then
        n - 1 - (sortedVals X.carrier).getD ((n + 2) / 3 - 1) 0
      else (sortedVals X.carrier).getD j.val 0 -
        (sortedVals X.carrier).getD (j.val - 1) 0 - 1) := rfl

/-- Initial gap value `cycleGaps X 0`. -/
@[simp]
lemma cycleGaps_zero {n : ℕ} (X : IndepDomSet (cycleGraph n)) :
    cycleGaps X 0 = (sortedVals X.carrier).getD 0 0 := by simp [cycleGaps]

/-- Terminal gap value `cycleGaps X ⟨(n + 2) / 3, _⟩` for `3 ≤ n`. -/
lemma cycleGaps_last {n : ℕ} (hn : 3 ≤ n) (X : IndepDomSet (cycleGraph n)) :
    cycleGaps X ⟨(n + 2) / 3, Nat.lt_succ_self _⟩ =
      n - 1 - (sortedVals X.carrier).getD ((n + 2) / 3 - 1) 0 := by
  simp [cycleGaps, show (n + 2) / 3 ≠ 0 by omega]

/-- Interior gap value `cycleGaps X j` for `0 < j.val < (n + 2) / 3`. -/
lemma cycleGaps_interior {n : ℕ} {X : IndepDomSet (cycleGraph n)}
    {j : Fin ((n + 2) / 3 + 1)} (hj0 : 0 < j.val) (hjk : j.val < (n + 2) / 3) :
    cycleGaps X j =
      (sortedVals X.carrier).getD j.val 0 - (sortedVals X.carrier).getD (j.val - 1) 0 - 1 := by
  simp [cycleGaps, show j.val ≠ 0 by omega, show j.val ≠ (n + 2) / 3 by omega]

private lemma sortedVals_indepDomSet_cycleGraph_length {n : ℕ} (hn : 3 ≤ n)
    (X : IndepDomSet (cycleGraph n)) : (sortedVals X.carrier).length = (n + 2) / 3 := by
  rw [sortedVals_length, X.card_eq, indepDominationNumber_cycleGraph hn]

private lemma getD_eq_getElem (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by simp [List.getD, hi]

/-- Vertex `0` belongs to `X` if and only if `cycleGaps X 0 = 0` (`3 ≤ n`). -/
lemma zero_mem_iff_cycleGaps_zero {n : ℕ} (hn : 3 ≤ n) (X : IndepDomSet (cycleGraph n)) :
    (⟨0, by omega⟩ : Fin n) ∈ X.carrier ↔ cycleGaps X 0 = 0 := by
  have hlen := sortedVals_indepDomSet_cycleGraph_length hn X
  rw [cycleGaps_zero, getD_eq_getElem _ (by omega), ← mem_sortedVals_val]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem h0
    have := sortedVals_le_of_le X.carrier (by omega) hj (Nat.zero_le j); dsimp at hjv; omega
  · change 0 ∈ sortedVals X.carrier; rw [← h0]; exact List.getElem_mem (by omega)

/-- Vertex `n - 1` belongs to `X` if and only if the last gap vanishes (`3 ≤ n`). -/
lemma last_mem_iff_cycleGaps_last {n : ℕ} (hn : 3 ≤ n) (X : IndepDomSet (cycleGraph n)) :
    (⟨n - 1, by omega⟩ : Fin n) ∈ X.carrier ↔
      cycleGaps X ⟨(n + 2) / 3, Nat.lt_succ_self _⟩ = 0 := by
  have hlen := sortedVals_indepDomSet_cycleGraph_length hn X
  have hlt := sortedVals_lt X.carrier
    (List.getElem_mem (l := sortedVals X.carrier) (n := (n + 2) / 3 - 1) (by omega))
  rw [cycleGaps_last hn, getD_eq_getElem _ (by omega), ← mem_sortedVals_val]
  refine ⟨fun hn1 ↦ ?_, fun hlast ↦ ?_⟩
  · obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hn1
    have := sortedVals_le_of_le X.carrier hj (by omega : (n + 2) / 3 - 1 < _) (by omega)
    dsimp at hjv; omega
  · change n - 1 ∈ sortedVals X.carrier
    rw [← (show (sortedVals X.carrier)[(n + 2) / 3 - 1]'(by omega) = n - 1 by omega)]
    exact List.getElem_mem (by omega)

/-- Class 1 cycle gap tuples `g : Fin t → ℕ`: `g 0 = 0`, `1 ≤ g j ≤ 2` for `0 < j`, summing to
`r` (corresponding to `v_0 ∈ X`). -/
def IsCycleGapClass1 (t r : ℕ) (g : Fin t → ℕ) : Prop :=
  (∀ j : Fin t, j.val = 0 → g j = 0) ∧
    (∀ j : Fin t, 0 < j.val → 1 ≤ g j ∧ g j ≤ 2) ∧ ∑ j : Fin t, g j = r

/-- Class 2 cycle gap tuples `g : Fin t → ℕ`: `g (t - 1) = 0`, `1 ≤ g j ≤ 2` for `j < t - 1`,
summing to `r` (corresponding to `v_{n-1} ∈ X`). -/
def IsCycleGapClass2 (t r : ℕ) (g : Fin t → ℕ) : Prop :=
  (∀ j : Fin t, j.val = t - 1 → g j = 0) ∧
    (∀ j : Fin t, j.val < t - 1 → 1 ≤ g j ∧ g j ≤ 2) ∧ ∑ j : Fin t, g j = r

/-- Class 3 cycle gap tuples `g : Fin t → ℕ`: `g 0 = 1`, `g (t - 1) = 1`, `1 ≤ g j ≤ 2` for
`0 < j < t - 1`, summing to `r` (corresponding to `v_0 ∉ X` and `v_{n-1} ∉ X`). -/
def IsCycleGapClass3 (t r : ℕ) (g : Fin t → ℕ) : Prop :=
  (∀ j : Fin t, j.val = 0 → g j = 1) ∧ (∀ j : Fin t, j.val = t - 1 → g j = 1) ∧
    (∀ j : Fin t, 0 < j.val → j.val < t - 1 → 1 ≤ g j ∧ g j ≤ 2) ∧ ∑ j : Fin t, g j = r

/-- Subtype of Class 1 cycle gap tuples. -/
abbrev CycleGapClass1 (t r : ℕ) := {g : Fin t → ℕ // IsCycleGapClass1 t r g}

/-- Subtype of Class 2 cycle gap tuples. -/
abbrev CycleGapClass2 (t r : ℕ) := {g : Fin t → ℕ // IsCycleGapClass2 t r g}

/-- Subtype of Class 3 cycle gap tuples. -/
abbrev CycleGapClass3 (t r : ℕ) := {g : Fin t → ℕ // IsCycleGapClass3 t r g}

/-- Equivalence embedding a gap-tuple subtype bounded pointwise by `3` into functions into
`Fin 3`. -/
def boundedGapEquiv {t : ℕ} (P : (Fin t → ℕ) → Prop) (hP : ∀ g, P g → ∀ j, g j < 3) :
    {g : Fin t → ℕ // P g} ≃ {f : Fin t → Fin 3 // P (fun j ↦ (f j).val)} where
  toFun g := ⟨fun j ↦ ⟨g.1 j, hP g.1 g.2 j⟩, g.2⟩
  invFun f := ⟨fun j ↦ (f.1 j).val, f.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Finiteness of `CycleGapClass1 t r`. -/
noncomputable instance instFintypeCycleGapClass1 (t r : ℕ) : Fintype (CycleGapClass1 t r) := by
  classical
  exact Fintype.ofEquiv _ (boundedGapEquiv (IsCycleGapClass1 t r) fun g hg j ↦ by
    by_cases hj : j.val = 0
    · rw [hg.1 j hj]; decide
    · exact Nat.lt_succ_of_le (hg.2.1 j (Nat.pos_of_ne_zero hj)).2).symm

/-- Finiteness of `CycleGapClass2 t r`. -/
noncomputable instance instFintypeCycleGapClass2 (t r : ℕ) : Fintype (CycleGapClass2 t r) := by
  classical
  exact Fintype.ofEquiv _ (boundedGapEquiv (IsCycleGapClass2 t r) fun g hg j ↦ by
    have := j.isLt
    by_cases hj : j.val = t - 1
    · rw [hg.1 j hj]; decide
    · exact Nat.lt_succ_of_le (hg.2.1 j (by omega)).2).symm

/-- Finiteness of `CycleGapClass3 t r`. -/
noncomputable instance instFintypeCycleGapClass3 (t r : ℕ) : Fintype (CycleGapClass3 t r) := by
  classical
  exact Fintype.ofEquiv _ (boundedGapEquiv (IsCycleGapClass3 t r) fun g hg j ↦ by
    have := j.isLt
    by_cases hj0 : j.val = 0
    · rw [hg.1 j hj0]; decide
    · by_cases hjt : j.val = t - 1
      · rw [hg.2.1 j hjt]; decide
      · exact Nat.lt_succ_of_le (hg.2.2.1 j (Nat.pos_of_ne_zero hj0) (by omega)).2).symm

/-- Unified validity predicate for cycle gap sequences `g : Fin ((n + 2) / 3 + 1) → ℕ`. -/
def IsValidCycleGapSeq (n : ℕ) (g : Fin ((n + 2) / 3 + 1) → ℕ) : Prop :=
  (∀ j : Fin ((n + 2) / 3 + 1), 0 < j.val → j.val < (n + 2) / 3 → 1 ≤ g j ∧ g j ≤ 2) ∧
    (1 ≤ g 0 + g ⟨(n + 2) / 3, Nat.lt_succ_self _⟩ ∧
      g 0 + g ⟨(n + 2) / 3, Nat.lt_succ_self _⟩ ≤ 2) ∧
    ∑ j : Fin ((n + 2) / 3 + 1), g j = n - (n + 2) / 3

/-- Equivalence between `IsValidCycleGapSeq n g` and the union of the three classes (`3 ≤ n`). -/
lemma isValidCycleGapSeq_iff_classes {n : ℕ} (hn : 3 ≤ n) (g : Fin ((n + 2) / 3 + 1) → ℕ) :
    IsValidCycleGapSeq n g ↔
      IsCycleGapClass1 ((n + 2) / 3 + 1) (n - (n + 2) / 3) g ∨
        IsCycleGapClass2 ((n + 2) / 3 + 1) (n - (n + 2) / 3) g ∨
        IsCycleGapClass3 ((n + 2) / 3 + 1) (n - (n + 2) / 3) g := by
  have hk : 1 ≤ (n + 2) / 3 := by omega
  constructor
  · rintro ⟨hint, hwrap, hsum⟩
    by_cases hg0 : g 0 = 0
    · refine Or.inl ⟨fun j hj ↦ (Fin.ext hj : j = 0) ▸ hg0, fun j hj ↦ ?_, hsum⟩
      have := j.isLt
      by_cases hjk : j.val = (n + 2) / 3
      · rw [show j = ⟨(n + 2) / 3, Nat.lt_succ_self _⟩ from Fin.ext hjk]; omega
      · exact hint j hj (by omega)
    · by_cases hgk : g ⟨(n + 2) / 3, Nat.lt_succ_self _⟩ = 0
      · refine Or.inr (Or.inl ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, hsum⟩)
        · rw [show j = ⟨(n + 2) / 3, Nat.lt_succ_self _⟩ from
            Fin.ext (by simp only [Nat.add_sub_cancel] at hj; exact hj)]; exact hgk
        · by_cases hj0 : j.val = 0
          · rw [show j = 0 from Fin.ext hj0]; omega
          · exact hint j (Nat.pos_of_ne_zero hj0) (by simp only [Nat.add_sub_cancel] at hj; omega)
      · refine Or.inr (Or.inr ⟨fun j hj ↦ (Fin.ext hj : j = 0) ▸ (by omega),
          fun j hj ↦ ?_, fun j hj0 hjk ↦ hint j hj0 (by omega), hsum⟩)
        rw [show j = ⟨(n + 2) / 3, Nat.lt_succ_self _⟩ from
          Fin.ext (by simp only [Nat.add_sub_cancel] at hj; exact hj)]; omega
  · rintro (h1 | h2 | h3)
    · have := h1.1 0 rfl; have := h1.2.1 ⟨(n + 2) / 3, Nat.lt_succ_self _⟩ hk
      exact ⟨fun j hj0 _ ↦ h1.2.1 j hj0, by omega, h1.2.2⟩
    · have := h2.1 ⟨(n + 2) / 3, Nat.lt_succ_self _⟩ (by simp)
      have := h2.2.1 0 (by simp; omega)
      exact ⟨fun j _ hjk ↦ h2.2.1 j (by omega), by omega, h2.2.2⟩
    · have := h3.1 0 rfl; have := h3.2.1 ⟨(n + 2) / 3, Nat.lt_succ_self _⟩ (by simp)
      exact ⟨fun j hj0 hjk ↦ h3.2.2.1 j hj0 (by omega), by omega, h3.2.2.2⟩

private lemma partial_sum_fin_add_one {k : ℕ} (g : Fin (k + 1) → ℕ) (m : ℕ) (hm : m + 1 ≤ k) :
    (∑ r : Fin (k + 1), if r.val ≤ m + 1 then g r else 0) =
      (∑ r : Fin (k + 1), if r.val ≤ m then g r else 0) + g ⟨m + 1, by omega⟩ := by
  have hd : ∀ r : Fin (k + 1), (if r.val ≤ m + 1 then g r else 0) =
      (if r.val ≤ m then g r else 0) + (if r = ⟨m + 1, by omega⟩ then g r else 0) := fun r ↦ by
    by_cases h1 : r.val = m + 1
    · rw [show r = ⟨m + 1, by omega⟩ from Fin.ext h1]; simp
    · have hr : r ≠ ⟨m + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
      by_cases h2 : r.val ≤ m <;> [simp [show r.val ≤ m + 1 by omega, h2, hr];
        simp [show ¬ (r.val ≤ m + 1) by omega, h2, hr]]
  simp_rw [hd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_le_fin_last {k : ℕ} (g : Fin (k + 1) → ℕ) (hk : 1 ≤ k) :
    (∑ r : Fin (k + 1), if r.val ≤ k - 1 then g r else 0) + g ⟨k, by omega⟩ =
      ∑ r : Fin (k + 1), g r := by
  rw [Fin.sum_univ_castSucc]
  have h1 : ∀ r : Fin k, (if r.castSucc.val ≤ k - 1 then g r.castSucc else 0) = g r.castSucc :=
    fun r ↦ ite_eq_left_iff.mpr fun h ↦ by
      have := r.isLt; simp only [Fin.val_castSucc] at h; omega
  have h2 : (if (Fin.last k).val ≤ k - 1 then g (Fin.last k) else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ by simp only [Fin.val_last] at h; omega
  rw [Finset.sum_congr rfl fun r _ ↦ h1 r, h2, add_zero, Fin.sum_univ_castSucc]; rfl

private lemma sum_le_zero_fin {k : ℕ} (g : Fin (k + 1) → ℕ) :
    (∑ r : Fin (k + 1), if r.val ≤ 0 then g r else 0) = g 0 := by
  rw [Fin.sum_univ_succ]; simp

private lemma sortedVals_getElem_eq_partial_sum_cycle {n : ℕ} (hn : 3 ≤ n)
    (X : IndepDomSet (cycleGraph n)) : ∀ m : ℕ, (hm : m < (n + 2) / 3) →
      (sortedVals X.carrier)[m]'(by
          rw [sortedVals_indepDomSet_cycleGraph_length hn X]; exact hm) =
        m + ∑ r : Fin ((n + 2) / 3 + 1), if r.val ≤ m then cycleGaps X r else 0 := by
  have hlen := sortedVals_indepDomSet_cycleGraph_length hn X
  intro m; induction m with
  | zero => intro _; rw [sum_le_zero_fin, zero_add, cycleGaps_zero, getD_eq_getElem _ (by omega)]
  | succ m ih =>
    intro hm; have ihm := ih (by omega)
    have hps := partial_sum_fin_add_one (cycleGaps X) m (by omega)
    have hgap := cycleGaps_interior (X := X) (j := ⟨m + 1, by omega⟩) (by simp) hm
    dsimp only at hgap
    rw [getD_eq_getElem _ (by omega), getD_eq_getElem _ (by omega)] at hgap
    simp only [Nat.add_sub_cancel] at hgap
    have hinc :=
      sortedVals_strictlyIncreasing X.carrier (by omega) (by omega) (Nat.lt_succ_self m)
    simp only [Nat.succ_eq_add_one] at hinc; rw [hps]; omega

/-- Every `X : IndepDomSet (cycleGraph n)` (`3 ≤ n`) yields a valid cycle gap sequence. -/
theorem cycleGaps_isValid {n : ℕ} (hn : 3 ≤ n) (X : IndepDomSet (cycleGraph n)) :
    IsValidCycleGapSeq n (cycleGaps X) := by
  obtain ⟨_, hstep, hwrap1, hwrap2⟩ :=
    (isIndepDominatingSet_cycleGraph_iff_sortedVals hn X.carrier).mp X.isIndepDominating
  have hlen := sortedVals_indepDomSet_cycleGraph_length hn X
  refine ⟨fun j hj0 hjk ↦ ?_, ?_, ?_⟩
  · rw [cycleGaps_interior hj0 hjk, getD_eq_getElem _ (by omega), getD_eq_getElem _ (by omega)]
    have hs := hstep (j.val - 1) (by omega); simp only [show j.val - 1 + 1 = j.val by omega] at hs
    omega
  · rw [cycleGaps_zero, cycleGaps_last hn, getD_eq_getElem _ (by omega),
      getD_eq_getElem _ (by omega)]
    simp only [hlen] at hwrap1 hwrap2; exact ⟨hwrap1, hwrap2⟩
  · have := sortedVals_getElem_eq_partial_sum_cycle hn X ((n + 2) / 3 - 1) (by omega)
    have hgap_k := cycleGaps_last hn X; rw [getD_eq_getElem _ (by omega)] at hgap_k
    have := sortedVals_lt X.carrier
      (List.getElem_mem (l := sortedVals X.carrier) (n := (n + 2) / 3 - 1) (by omega))
    have := sum_le_fin_last (cycleGaps X) (by omega); omega

/-- Sorted list of `cycleGraph n` vertex indices reconstructed from a gap sequence `g`. -/
def cyclePositionsList (k : ℕ) (g : Fin (k + 1) → ℕ) : List ℕ :=
  (List.finRange k).map fun m ↦ m.val + ∑ r : Fin (k + 1), if r.val ≤ m.val then g r else 0

/-- Length of `cyclePositionsList k g` equals `k`. -/
@[simp]
lemma cyclePositionsList_length (k : ℕ) (g : Fin (k + 1) → ℕ) :
    (cyclePositionsList k g).length = k := by simp [cyclePositionsList]

private lemma cyclePositionsList_getElem {k : ℕ} (g : Fin (k + 1) → ℕ) {i : ℕ}
    (hi : i < (cyclePositionsList k g).length) :
    (cyclePositionsList k g)[i] = i + ∑ r : Fin (k + 1), if r.val ≤ i then g r else 0 := by
  simp [cyclePositionsList]

/-- Every vertex index in `cyclePositionsList ((n + 2) / 3) g` is strictly less than `n`. -/
lemma cyclePositionsList_lt {n : ℕ} (hn : 3 ≤ n) {g : Fin ((n + 2) / 3 + 1) → ℕ}
    (hg : IsValidCycleGapSeq n g) : ∀ x ∈ cyclePositionsList ((n + 2) / 3) g, x < n := by
  intro x hx; obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx; have hm := m.isLt
  have hsub : (∑ r : Fin ((n + 2) / 3 + 1), if r.val ≤ m.val then g r else 0) ≤
      ∑ r : Fin ((n + 2) / 3 + 1), g r := Finset.sum_le_sum fun r _ ↦ by split_ifs <;> omega
  have := hg.2.2; omega

/-- Adjacent entries of `cyclePositionsList ((n + 2) / 3) g` strictly increase (`3 ≤ n`). -/
lemma cyclePositionsList_succ_lt {n : ℕ} {g : Fin ((n + 2) / 3 + 1) → ℕ}
    (hg : IsValidCycleGapSeq n g) :
    ∀ i (hi : i + 1 < (cyclePositionsList ((n + 2) / 3) g).length),
      (cyclePositionsList ((n + 2) / 3) g)[i] <
        (cyclePositionsList ((n + 2) / 3) g)[i + 1] := fun i hi ↦ by
  have hlen : (cyclePositionsList ((n + 2) / 3) g).length = (n + 2) / 3 :=
    cyclePositionsList_length _ g
  rw [cyclePositionsList_getElem g (by omega), cyclePositionsList_getElem g hi,
    partial_sum_fin_add_one g i (by omega)]
  have := hg.1 ⟨i + 1, by omega⟩ (by simp) (by dsimp; omega); omega

/-- Reconstruct `IndepDomSet (cycleGraph n)` (`3 ≤ n`) from a valid cycle gap sequence `g`. -/
def indepDomSetOfCycleGaps {n : ℕ} (hn : 3 ≤ n)
    (g : Fin ((n + 2) / 3 + 1) → ℕ) (hg : IsValidCycleGapSeq n g) :
    IndepDomSet (cycleGraph n) :=
  let L := cyclePositionsList ((n + 2) / 3) g
  let hL : ∀ x ∈ L, x < n := cyclePositionsList_lt hn hg
  let hinc := cyclePositionsList_succ_lt hg
  have hsorted : sortedVals (finsetOfSortedVals L hL) = L :=
    sortedVals_finsetOfSortedVals_of_succ_lt hL hinc
  have hdom : (cycleGraph n).IsIndepDominatingSet ((finsetOfSortedVals L hL : Finset (Fin n)) :
      Set (Fin n)) := by
    rw [isIndepDominatingSet_cycleGraph_iff_sortedVals hn]; simp only [hsorted]
    have hlen : L.length = (n + 2) / 3 := cyclePositionsList_length _ g
    refine ⟨by rw [hlen]; omega, fun i hi ↦ ?_, ?_, ?_⟩
    · rw [cyclePositionsList_getElem g (Nat.lt_of_succ_lt hi), cyclePositionsList_getElem g hi,
        partial_sum_fin_add_one g i (by rw [← hlen]; exact Nat.le_of_lt hi)]
      have := hg.1 ⟨i + 1, by omega⟩ (by simp) (by dsimp; rw [← hlen]; exact hi); omega
    all_goals
      rw [cyclePositionsList_getElem g (by rw [hlen]; omega),
        cyclePositionsList_getElem g (by rw [hlen]; omega), sum_le_zero_fin]
      simp only [hlen]
      have := sum_le_fin_last g (by omega : 1 ≤ (n + 2) / 3); have := hg.2.2; have := hg.2.1
      have hle := hL _ (List.getElem_mem (l := L) (n := (n + 2) / 3 - 1) (by omega))
      rw [cyclePositionsList_getElem g (by rw [hlen]; omega)] at hle; omega
  ⟨finsetOfSortedVals L hL, hdom, by
    rw [indepDominationNumber_cycleGraph hn,
      card_finsetOfSortedVals hL (sortedLT_of_succ_lt hinc), cyclePositionsList_length]⟩

private lemma sortedVals_indepDomSetOfCycleGaps {n : ℕ} (hn : 3 ≤ n)
    (g : Fin ((n + 2) / 3 + 1) → ℕ) (hg : IsValidCycleGapSeq n g) :
    sortedVals (indepDomSetOfCycleGaps hn g hg).carrier = cyclePositionsList ((n + 2) / 3) g :=
  sortedVals_finsetOfSortedVals_of_succ_lt (cyclePositionsList_lt hn hg)
    (cyclePositionsList_succ_lt hg)

/-- Equivalence between `IndepDomSet (cycleGraph n)` (`3 ≤ n`) and valid cycle gap sequences. -/
def indepDomSetCycleEquivGapSeq {n : ℕ} (hn : 3 ≤ n) :
    IndepDomSet (cycleGraph n) ≃ {g : Fin ((n + 2) / 3 + 1) → ℕ // IsValidCycleGapSeq n g} where
  toFun X := ⟨cycleGaps X, cycleGaps_isValid hn X⟩
  invFun g := indepDomSetOfCycleGaps hn g.1 g.2
  left_inv X := by
    apply IndepDomSet.ext; apply sortedVals_inj; rw [sortedVals_indepDomSetOfCycleGaps hn]
    refine List.ext_getElem (by
      rw [cyclePositionsList_length, sortedVals_indepDomSet_cycleGraph_length hn])
      fun m hm1 _ ↦ ?_
    rw [cyclePositionsList_getElem _ hm1]; rw [cyclePositionsList_length] at hm1
    exact (sortedVals_getElem_eq_partial_sum_cycle hn X m hm1).symm
  right_inv g := by
    obtain ⟨g, hg⟩ := g; ext j; dsimp only
    have hsorted := sortedVals_indepDomSetOfCycleGaps hn g hg
    have hlen : (cyclePositionsList ((n + 2) / 3) g).length = (n + 2) / 3 :=
      cyclePositionsList_length _ g
    by_cases hj0 : j.val = 0
    · rw [show j = 0 from Fin.ext hj0, cycleGaps_zero, hsorted, getD_eq_getElem _ (by omega),
        cyclePositionsList_getElem g (by omega), sum_le_zero_fin, zero_add]
    · by_cases hjk : j.val = (n + 2) / 3
      · rw [show j = ⟨(n + 2) / 3, Nat.lt_succ_self _⟩ from Fin.ext hjk, cycleGaps_last hn,
          hsorted, getD_eq_getElem _ (by omega), cyclePositionsList_getElem g (by omega)]
        have := sum_le_fin_last g (by omega : 1 ≤ (n + 2) / 3); have := hg.2.2; omega
      · have hj_lt : j.val < (n + 2) / 3 := by have := j.isLt; omega
        rw [cycleGaps_interior (Nat.pos_of_ne_zero hj0) hj_lt, hsorted,
          getD_eq_getElem _ (by omega), getD_eq_getElem _ (by omega),
          cyclePositionsList_getElem g (by omega), cyclePositionsList_getElem g (by omega)]
        have hps := partial_sum_fin_add_one g (j.val - 1) (by omega)
        simp only [show j.val - 1 + 1 = j.val by omega] at hps
        rw [hps, show (⟨j.val, by omega⟩ : Fin ((n + 2) / 3 + 1)) = j from Fin.ext rfl]; omega

/-- Disjointness of Class 1 and Class 2 cycle gap predicates for `2 ≤ t`. -/
lemma isCycleGapClass1_disjoint_class2 {t r : ℕ} (ht : 2 ≤ t) {g : Fin t → ℕ}
    (h1 : IsCycleGapClass1 t r g) (h2 : IsCycleGapClass2 t r g) : False := by
  have := h1.1 ⟨0, by omega⟩ rfl; have := h2.2.1 ⟨0, by omega⟩ (by dsimp; omega); omega

/-- Disjointness of Class 1 and Class 3 cycle gap predicates for `2 ≤ t`. -/
lemma isCycleGapClass1_disjoint_class3 {t r : ℕ} (ht : 2 ≤ t) {g : Fin t → ℕ}
    (h1 : IsCycleGapClass1 t r g) (h3 : IsCycleGapClass3 t r g) : False := by
  have := h1.1 ⟨0, by omega⟩ rfl; have := h3.1 ⟨0, by omega⟩ rfl; omega

/-- Disjointness of Class 2 and Class 3 cycle gap predicates for `2 ≤ t`. -/
lemma isCycleGapClass2_disjoint_class3 {t r : ℕ} (ht : 2 ≤ t) {g : Fin t → ℕ}
    (h2 : IsCycleGapClass2 t r g) (h3 : IsCycleGapClass3 t r g) : False := by
  have := h2.1 ⟨t - 1, by omega⟩ rfl; have := h3.2.1 ⟨t - 1, by omega⟩ rfl; omega

/-- Three-class edge-removal bijection between `IndepDomSet (cycleGraph n)` (`3 ≤ n`) and
`CycleGapClass1 t r ⊕ CycleGapClass2 t r ⊕ CycleGapClass3 t r` (`t = (n + 2) / 3 + 1`,
`r = n - (n + 2) / 3`). -/
noncomputable def indepDomSetCycleEquivGapSum {n : ℕ} (hn : 3 ≤ n) :
    IndepDomSet (cycleGraph n) ≃
      CycleGapClass1 ((n + 2) / 3 + 1) (n - (n + 2) / 3) ⊕
        CycleGapClass2 ((n + 2) / 3 + 1) (n - (n + 2) / 3) ⊕
        CycleGapClass3 ((n + 2) / 3 + 1) (n - (n + 2) / 3) := by
  classical
  let t := (n + 2) / 3 + 1; let r := n - (n + 2) / 3; have ht : 2 ≤ t := by omega
  let sumEquiv : {g : Fin t → ℕ // IsValidCycleGapSeq n g} ≃
      CycleGapClass1 t r ⊕ CycleGapClass2 t r ⊕ CycleGapClass3 t r :=
    { toFun := fun ⟨g, hg⟩ ↦
        if h1 : IsCycleGapClass1 t r g then Sum.inl ⟨g, h1⟩
        else if h2 : IsCycleGapClass2 t r g then Sum.inr (Sum.inl ⟨g, h2⟩)
        else Sum.inr (Sum.inr ⟨g, by
          rcases (isValidCycleGapSeq_iff_classes hn g).mp hg with h | h | h
          exacts [absurd h h1, absurd h h2, h]⟩)
      invFun := fun
        | Sum.inl g => ⟨g.1, (isValidCycleGapSeq_iff_classes hn g.1).mpr (Or.inl g.2)⟩
        | Sum.inr (Sum.inl g) =>
            ⟨g.1, (isValidCycleGapSeq_iff_classes hn g.1).mpr (Or.inr (Or.inl g.2))⟩
        | Sum.inr (Sum.inr g) =>
            ⟨g.1, (isValidCycleGapSeq_iff_classes hn g.1).mpr (Or.inr (Or.inr g.2))⟩
      left_inv := fun ⟨g, _⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨g, h1⟩ | ⟨g, h2⟩ | ⟨g, h3⟩
        · dsimp only; split_ifs; rfl
        · dsimp only; split_ifs with c1
          · exact absurd h2 (isCycleGapClass1_disjoint_class2 ht c1)
          · rfl
        · dsimp only; split_ifs with c1 c2
          · exact absurd h3 (isCycleGapClass1_disjoint_class3 ht c1)
          · exact absurd h3 (isCycleGapClass2_disjoint_class3 ht c2)
          · rfl }
  exact (indepDomSetCycleEquivGapSeq hn).trans sumEquiv

end CycleGapDecomposition

/-! ### 2. Generating Function and Class Cardinalities -/

section GeneratingFunction

/-- Polynomial identity for the cycle $i$-set generating function (`2 ≤ t`):
`(X + X^2)^(t-1) + (X + X^2)^(t-1) + X^2 * (X + X^2)^(t-2)` equals
`2 * X^(t-1) * (1 + X)^(t-1) + X^t * (1 + X)^(t-2)`. -/
theorem cycleGF_eq (t : ℕ) (ht : 2 ≤ t) :
    (Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (t - 1) +
      (Polynomial.X + Polynomial.X ^ 2) ^ (t - 1) +
      Polynomial.X ^ 2 * (Polynomial.X + Polynomial.X ^ 2) ^ (t - 2) =
      2 * Polynomial.X ^ (t - 1) * (1 + Polynomial.X) ^ (t - 1) +
        Polynomial.X ^ t * (1 + Polynomial.X) ^ (t - 2) := by
  have hfac : (Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) =
      Polynomial.X * (1 + Polynomial.X) := by ring
  rw [hfac, mul_pow, mul_pow, ← mul_assoc (Polynomial.X ^ 2), ← pow_add,
    show 2 + (t - 2) = t by omega]; ring

private lemma sum_one_add_ind (m : ℕ) (S : Finset (Fin m)) :
    (∑ j : Fin m, (1 + if j ∈ S then 1 else 0)) = S.card + m := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
    Finset.univ_inter]; omega

private lemma card_of_equiv_unitGap {α : Type*} [Fintype α] (m c r : ℕ)
    (e : α ≃ {h : Fin m → ℕ // (∀ j, 1 ≤ h j ∧ h j ≤ 2) ∧ (∑ j, h j) + c = r}) :
    Fintype.card α = if m + c ≤ r then m.choose (r - (m + c)) else 0 := by
  split_ifs with hcr
  · let e1 : {h : Fin m → ℕ // (∀ j, 1 ≤ h j ∧ h j ≤ 2) ∧ (∑ j, h j) + c = r} ≃
        Finset.powersetCard (r - (m + c)) (Finset.univ : Finset (Fin m)) :=
      { toFun := fun h ↦ ⟨Finset.univ.filter fun j ↦ h.1 j = 2,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            have hsum : ∑ j : Fin m, h.1 j = ∑ j : Fin m,
                (1 + if j ∈ Finset.univ.filter (fun j ↦ h.1 j = 2) then 1 else 0) :=
              Finset.sum_congr rfl fun j _ ↦ by
                have := h.2.1 j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega
            rw [sum_one_add_ind] at hsum; have := h.2.2; omega⟩⟩
        invFun := fun S ↦ ⟨fun j ↦ if j ∈ S.1 then 2 else 1,
          ⟨fun j ↦ by dsimp only; split_ifs <;> omega, by
            have hsum : ∑ j : Fin m, (if j ∈ S.1 then 2 else 1) =
                ∑ j : Fin m, (1 + if j ∈ S.1 then 1 else 0) :=
              Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> omega
            rw [hsum, sum_one_add_ind, (Finset.mem_powersetCard.mp S.2).2]; omega⟩⟩
        left_inv := fun ⟨h, hh⟩ ↦ Subtype.ext <| funext fun j ↦ by
          have := hh.1 j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> omega
        right_inv := fun ⟨S, _⟩ ↦ Subtype.ext <| by ext j; simp }
    rw [Fintype.card_congr (e.trans e1), Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · have : IsEmpty α := ⟨fun a ↦ by
      have hmin : m ≤ ∑ j : Fin m, (e a).1 j := by
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
          fun j _ ↦ ((e a).2.1 j).1
      have := (e a).2.2; omega⟩
    exact Fintype.card_eq_zero

/-- Number of Class 1 gap tuples for `2 ≤ t`. -/
theorem card_cycleGapClass1 (t r : ℕ) (ht : 2 ≤ t) :
    Fintype.card (CycleGapClass1 t r) =
      if t - 1 ≤ r then (t - 1).choose (r - (t - 1)) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ t)
  let e : CycleGapClass1 (m + 1) r ≃
      {h : Fin m → ℕ // (∀ j, 1 ≤ h j ∧ h j ≤ 2) ∧ (∑ j, h j) + 0 = r} :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨fun j ↦ g j.succ,
        ⟨fun j ↦ hg.2.1 j.succ (Fin.succ_pos j), by
          have hs := hg.2.2; rw [Fin.sum_univ_succ, hg.1 0 rfl, zero_add] at hs; simpa using hs⟩⟩
      invFun := fun ⟨h, hh⟩ ↦ ⟨Fin.cons 0 h,
        ⟨fun j hj ↦ (Fin.ext hj : j = 0) ▸ rfl, fun j hj ↦ by
          obtain ⟨j', rfl⟩ := (Fin.exists_succ_eq (x := j)).mpr
            (Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega))
          exact hh.1 j',
          by rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]; simpa using hh.2⟩⟩
      left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| by
        ext j; refine Fin.cases ?_ (fun _ ↦ by simp) j; simp [hg.1 0 rfl]
      right_inv := fun ⟨h, _⟩ ↦ Subtype.ext <| by ext j; simp }
  simpa using card_of_equiv_unitGap m 0 r e

private def revFinEquiv (t : ℕ) : Fin t ≃ Fin t where
  toFun j := ⟨t - 1 - j.val, by have := j.isLt; omega⟩
  invFun j := ⟨t - 1 - j.val, by have := j.isLt; omega⟩
  left_inv j := Fin.ext (by have := j.isLt; dsimp; omega)
  right_inv j := Fin.ext (by have := j.isLt; dsimp; omega)

private def cycleGapClass1EquivClass2 (t r : ℕ) : CycleGapClass1 t r ≃ CycleGapClass2 t r where
  toFun g := ⟨fun j ↦ g.1 (revFinEquiv t j),
    ⟨fun j hj ↦ g.2.1 _ (by dsimp [revFinEquiv]; have := j.isLt; omega),
      fun j hj ↦ g.2.2.1 _ (by dsimp [revFinEquiv]; have := j.isLt; omega),
      (Equiv.sum_comp (revFinEquiv t) g.1).trans g.2.2.2⟩⟩
  invFun g := ⟨fun j ↦ g.1 (revFinEquiv t j),
    ⟨fun j hj ↦ g.2.1 _ (by dsimp [revFinEquiv]; have := j.isLt; omega),
      fun j hj ↦ g.2.2.1 _ (by dsimp [revFinEquiv]; have := j.isLt; omega),
      (Equiv.sum_comp (revFinEquiv t) g.1).trans g.2.2.2⟩⟩
  left_inv g := Subtype.ext <| funext fun j ↦ congrArg g.1 ((revFinEquiv t).left_inv j)
  right_inv g := Subtype.ext <| funext fun j ↦ congrArg g.1 ((revFinEquiv t).right_inv j)

/-- Number of Class 2 gap tuples for `2 ≤ t`. -/
theorem card_cycleGapClass2 (t r : ℕ) (ht : 2 ≤ t) :
    Fintype.card (CycleGapClass2 t r) =
      if t - 1 ≤ r then (t - 1).choose (r - (t - 1)) else 0 := by
  rw [← Fintype.card_congr (cycleGapClass1EquivClass2 t r), card_cycleGapClass1 t r ht]

/-- Number of Class 3 gap tuples for `2 ≤ t`. -/
theorem card_cycleGapClass3 (t r : ℕ) (ht : 2 ≤ t) :
    Fintype.card (CycleGapClass3 t r) = if t ≤ r then (t - 2).choose (r - t) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  let e : CycleGapClass3 (m + 2) r ≃
      {h : Fin m → ℕ // (∀ j, 1 ≤ h j ∧ h j ≤ 2) ∧ (∑ j, h j) + 2 = r} :=
    { toFun := fun ⟨g, hg⟩ ↦ ⟨fun j ↦ g j.castSucc.succ,
        ⟨fun j ↦ hg.2.2.1 j.castSucc.succ (by simp) (by simp [j.isLt]), by
          have hs := hg.2.2.2
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last, hg.1 0 rfl,
            hg.2.1 (Fin.last (m + 1)) (by simp)] at hs; dsimp only; omega⟩⟩
      invFun := fun ⟨h, hh⟩ ↦ ⟨Fin.cons 1 (Fin.snoc h 1),
        ⟨fun j hj ↦ (Fin.ext hj : j = 0) ▸ rfl,
          fun j hj ↦ by rw [show j = Fin.last (m + 1) from Fin.ext (by simpa using hj)]; simp,
          fun j hj0 hjt ↦ by
            obtain ⟨j', rfl⟩ := (Fin.exists_succ_eq (x := j)).mpr
              (Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega))
            obtain ⟨j'', rfl⟩ := (Fin.exists_castSucc_eq (i := j')).mpr
              (Fin.ne_of_val_ne (by rw [Fin.val_last]; simp at hjt; omega))
            simpa using hh.1 j'',
          by rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.cons_zero]
             simp only [Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc]; have := hh.2; omega⟩⟩
      left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| by
        ext j; refine Fin.cases ?_ (Fin.lastCases ?_ fun _ ↦ by simp) j
        · simp [hg.1 0 rfl]
        · simp [hg.2.1 (Fin.last (m + 1)) (by simp)]
      right_inv := fun ⟨h, _⟩ ↦ Subtype.ext <| by ext j; simp }
  simpa using card_of_equiv_unitGap m 2 r e

/-- Class 1 gap count as a generating function coefficient. -/
theorem card_cycleGapClass1_eq_coeff (t r : ℕ) (ht : 2 ≤ t) :
    Fintype.card (CycleGapClass1 t r) =
      (Polynomial.X ^ (t - 1) * (1 + Polynomial.X : Polynomial ℕ) ^ (t - 1)).coeff r := by
  rw [card_cycleGapClass1 t r ht, Polynomial.coeff_X_pow_mul']
  split_ifs <;> [rw [Polynomial.coeff_one_add_X_pow, Nat.cast_id]; rfl]

/-- Class 2 gap count as a generating function coefficient. -/
theorem card_cycleGapClass2_eq_coeff (t r : ℕ) (ht : 2 ≤ t) :
    Fintype.card (CycleGapClass2 t r) =
      (Polynomial.X ^ (t - 1) * (1 + Polynomial.X : Polynomial ℕ) ^ (t - 1)).coeff r := by
  rw [card_cycleGapClass2 t r ht, ← card_cycleGapClass1 t r ht,
    card_cycleGapClass1_eq_coeff t r ht]

/-- Class 3 gap count as a generating function coefficient. -/
theorem card_cycleGapClass3_eq_coeff (t r : ℕ) (ht : 2 ≤ t) :
    Fintype.card (CycleGapClass3 t r) =
      (Polynomial.X ^ t * (1 + Polynomial.X : Polynomial ℕ) ^ (t - 2)).coeff r := by
  rw [card_cycleGapClass3 t r ht, Polynomial.coeff_X_pow_mul']
  split_ifs <;> [rw [Polynomial.coeff_one_add_X_pow, Nat.cast_id]; rfl]

/-- Order of `IndepDomSet (cycleGraph n)` (`3 ≤ n`) as the `x^r` coefficient of
`2 * X^(t-1) * (1 + X)^(t-1) + X^t * (1 + X)^(t-2)`. -/
theorem card_indepDomSet_cycleGraph_eq_coeff {n : ℕ} (hn : 3 ≤ n) :
    let t := (n + 2) / 3 + 1; let r := n - (n + 2) / 3
    Fintype.card (IndepDomSet (cycleGraph n)) =
      (2 * Polynomial.X ^ (t - 1) * (1 + Polynomial.X : Polynomial ℕ) ^ (t - 1) +
        Polynomial.X ^ t * (1 + Polynomial.X : Polynomial ℕ) ^ (t - 2)).coeff r := by
  intro t r; have ht : 2 ≤ t := by omega
  have hcard := Fintype.card_congr (indepDomSetCycleEquivGapSum hn)
  simp only [Fintype.card_sum] at hcard
  rw [hcard, card_cycleGapClass1_eq_coeff t r ht, card_cycleGapClass2_eq_coeff t r ht,
    card_cycleGapClass3_eq_coeff t r ht,
    show (2 * Polynomial.X ^ (t - 1) * (1 + Polynomial.X : Polynomial ℕ) ^ (t - 1)) =
      Polynomial.X ^ (t - 1) * (1 + Polynomial.X) ^ (t - 1) +
        Polynomial.X ^ (t - 1) * (1 + Polynomial.X) ^ (t - 1) by ring,
    Polynomial.coeff_add, Polynomial.coeff_add, add_assoc]

/-- Order of `IndepDomSet (cycleGraph n)` (`3 ≤ n`) as the `x^r` coefficient of
`(X + X^2)^(t-1) + (X + X^2)^(t-1) + X^2 * (X + X^2)^(t-2)`. -/
theorem card_indepDomSet_cycleGraph_eq_gapGF_coeff {n : ℕ} (hn : 3 ≤ n) :
    let t := (n + 2) / 3 + 1; let r := n - (n + 2) / 3
    Fintype.card (IndepDomSet (cycleGraph n)) =
      ((Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (t - 1) +
        (Polynomial.X + Polynomial.X ^ 2) ^ (t - 1) +
        Polynomial.X ^ 2 * (Polynomial.X + Polynomial.X ^ 2) ^ (t - 2)).coeff r := by
  intro t r; rw [cycleGF_eq t (by omega)]; exact card_indepDomSet_cycleGraph_eq_coeff hn

end GeneratingFunction

/-! ### 3. Order of $\mathscr{I}(C_n)$ -/

section CycleOrder

private lemma two_mul_choose_two : ∀ m : ℕ, 2 * m.choose 2 = m * (m - 1)
  | 0 => rfl
  | m + 1 => by
    rw [Nat.choose_succ_succ m 1, show Nat.succ 1 = 2 from rfl, Nat.choose_one_right, mul_add,
      two_mul_choose_two m]
    cases m
    · decide
    · simp only [Nat.add_sub_cancel]; ring

private lemma two_mul_choose_add_choose (k : ℕ) :
    2 * (k + 1).choose 2 + k.choose 2 = k * (3 * k + 1) / 2 := by
  cases k with
  | zero => decide
  | succ k =>
    refine Nat.eq_div_of_mul_eq_right (by decide : 2 ≠ 0) ?_
    have h1 : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
      simpa [Nat.add_sub_cancel] using two_mul_choose_two (k + 2)
    have h2 := two_mul_choose_two (k + 1)
    rw [show 2 * (2 * (k + 1 + 1).choose 2 + (k + 1).choose 2) =
      2 * (2 * (k + 2).choose 2) + 2 * (k + 1).choose 2 by ring, h1, h2]
    simp only [Nat.add_sub_cancel]; ring

/-- For `1 ≤ k`, the cycle $C_{3k}$ has `3` minimum independent dominating sets. -/
theorem card_indepDomSet_cycleGraph_mod_zero {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (IndepDomSet (cycleGraph (3 * k))) = 3 := by
  have h := Fintype.card_congr (indepDomSetCycleEquivGapSum (by omega : 3 ≤ 3 * k))
  simp only [Fintype.card_sum] at h
  rw [h, show (3 * k + 2) / 3 = k by omega, show 3 * k - k = 2 * k by omega,
    card_cycleGapClass1 _ _ (by omega), card_cycleGapClass2 _ _ (by omega),
    card_cycleGapClass3 _ _ (by omega)]
  simp only [Nat.add_sub_cancel, show k ≤ 2 * k by omega, ↓reduceIte,
    show k + 1 ≤ 2 * k by omega, show 2 * k - k = k by omega,
    show k + 1 - 2 = k - 1 by omega, show 2 * k - (k + 1) = k - 1 by omega, Nat.choose_self]

/-- For `1 ≤ k`, the cycle $C_{3k+1}$ has `k * (3 * k + 1) / 2` minimum independent dominating
sets. -/
theorem card_indepDomSet_cycleGraph_mod_one {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (IndepDomSet (cycleGraph (3 * k + 1))) = k * (3 * k + 1) / 2 := by
  have h := Fintype.card_congr (indepDomSetCycleEquivGapSum (by omega : 3 ≤ 3 * k + 1))
  simp only [Fintype.card_sum] at h
  rw [h, show (3 * k + 1 + 2) / 3 = k + 1 by omega, show 3 * k + 1 - (k + 1) = 2 * k by omega,
    card_cycleGapClass1 _ _ (by omega), card_cycleGapClass2 _ _ (by omega),
    card_cycleGapClass3 _ _ (by omega)]
  simp only [Nat.add_sub_cancel, show k + 1 ≤ 2 * k by omega, ↓reduceIte,
    show k + 1 + 1 - 2 = k by omega, show 2 * k - (k + 1) = k - 1 by omega]
  have hc1 : (k + 1).choose (k - 1) = (k + 1).choose 2 := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ k + 1), show k + 1 - (k - 1) = 2 by omega]
  have hc3 : (if k + 1 + 1 ≤ 2 * k then k.choose (2 * k - (k + 1 + 1)) else 0) = k.choose 2 := by
    split_ifs with hk2
    · rw [← Nat.choose_symm (by omega : 2 * k - (k + 1 + 1) ≤ k),
        show k - (2 * k - (k + 1 + 1)) = 2 by omega]
    · obtain rfl : k = 1 := by omega
      decide
  rw [hc1, hc3, ← add_assoc, ← two_mul, two_mul_choose_add_choose]

/-- For `1 ≤ k`, the cycle $C_{3k+2}$ has `3 * k + 2` minimum independent dominating sets. -/
theorem card_indepDomSet_cycleGraph_mod_two {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (IndepDomSet (cycleGraph (3 * k + 2))) = 3 * k + 2 := by
  have h := Fintype.card_congr (indepDomSetCycleEquivGapSum (by omega : 3 ≤ 3 * k + 2))
  simp only [Fintype.card_sum] at h
  rw [h, show (3 * k + 2 + 2) / 3 = k + 1 by omega,
    show 3 * k + 2 - (k + 1) = 2 * k + 1 by omega, card_cycleGapClass1 _ _ (by omega),
    card_cycleGapClass2 _ _ (by omega), card_cycleGapClass3 _ _ (by omega)]
  simp only [Nat.add_sub_cancel, show k + 1 ≤ 2 * k + 1 by omega, ↓reduceIte,
    show k + 1 + 1 ≤ 2 * k + 1 by omega, show k + 1 + 1 - 2 = k by omega,
    show 2 * k + 1 - (k + 1) = k by omega, show 2 * k + 1 - (k + 1 + 1) = k - 1 by omega]
  have hc1 : (k + 1).choose k = k + 1 := by
    rw [← Nat.choose_symm (by omega : k ≤ k + 1), Nat.add_sub_cancel_left, Nat.choose_one_right]
  have hc3 : k.choose (k - 1) = k := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ k), show k - (k - 1) = 1 by omega,
      Nat.choose_one_right]
  rw [hc1, hc3]; omega

/-- Combined formula for the number of minimum independent dominating sets of `cycleGraph n` for
all `3 ≤ n`. -/
theorem card_indepDomSet_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (n % 3 = 0 → Fintype.card (IndepDomSet (cycleGraph n)) = 3) ∧
    (n % 3 = 1 → Fintype.card (IndepDomSet (cycleGraph n)) = (n / 3) * n / 2) ∧
    (n % 3 = 2 → Fintype.card (IndepDomSet (cycleGraph n)) = n) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show n = 3 * (n / 3) by omega]; exact card_indepDomSet_cycleGraph_mod_zero (by omega)
  · have hnk : n = 3 * (n / 3) + 1 := by omega
    conv_lhs => rw [hnk]; rw [card_indepDomSet_cycleGraph_mod_one (by omega), ← hnk]
  · have hnk : n = 3 * (n / 3) + 2 := by omega
    conv_lhs => rw [hnk]; rw [card_indepDomSet_cycleGraph_mod_two (by omega), ← hnk]

end CycleOrder

/-! ### 4. Structure of $\mathscr{I}(C_n)$ for $n \not\equiv 1 \pmod 3$ -/

section CycleIGraphNonOne

/-- For `n = 3`, $\mathscr{I}(C_3)$ is isomorphic to the complete graph $K_3$. -/
theorem iGraph_cycleGraph_three : Nonempty (iGraph (cycleGraph 3) ≃g completeGraph (Fin 3)) := by
  rw [show cycleGraph 3 = completeGraph (Fin 3) from cycleGraph_eq_top_iff.mpr (by decide)]
  exact iGraph_completeGraph_iso (by decide : 1 ≤ 3)

/-- For `n = 3`, $\mathscr{I}(C_3)$ is isomorphic to $C_3$. -/
theorem iGraph_cycleGraph_three_iso_cycleGraph :
    Nonempty (iGraph (cycleGraph 3) ≃g cycleGraph 3) := by
  rw [show cycleGraph 3 = completeGraph (Fin 3) from cycleGraph_eq_top_iff.mpr (by decide)]
  exact iGraph_completeGraph_iso (by decide : 1 ≤ 3)

/-- Canonical $i(C_{3k})$-set consisting of vertices congruent to `c` modulo `3` (`1 ≤ k`). -/
def cycleModZeroSet (k : ℕ) (hk : 1 ≤ k) (c : Fin 3) : IndepDomSet (cycleGraph (3 * k)) :=
  let S : Finset (Fin (3 * k)) := Finset.univ.filter fun v ↦ v.val % 3 = c.val
  have hcard : S.card = k := by
    rw [← Fintype.card_coe]
    let e : Fin k ≃ {v : Fin (3 * k) // v ∈ S} :=
      { toFun := fun s ↦ ⟨⟨3 * s.val + c.val, by have := s.isLt; have := c.isLt; omega⟩, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; have := c.isLt; omega⟩
        invFun := fun v ↦ ⟨v.1.val / 3, by have := v.1.isLt; omega⟩
        left_inv := fun s ↦ Fin.ext (by have := c.isLt; dsimp; omega)
        right_inv := fun v ↦ Subtype.ext <| Fin.ext (by
          have := (Finset.mem_filter.mp v.2).2; dsimp; omega) }
    exact (Fintype.card_congr e).symm.trans (Fintype.card_fin k)
  have hind : (cycleGraph (3 * k)).IsIndepDominatingSet (S : Set (Fin (3 * k))) := by
    refine ⟨fun u hu v hv _ hadj ↦ ?_, fun u hu ↦ ?_⟩
    · simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have := c.isLt; rw [cycleGraph_adj_iff (by omega), pathGraph_adj] at hadj; omega
    · simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hne0 : NeZero (3 * k) := ⟨by omega⟩
      have hu_lt := u.isLt; have hc_lt := c.isLt
      have h1v : (1 : Fin (3 * k)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < 3 * k)
      by_cases h1 : (u.val + 1) % 3 = c.val
      · refine ⟨u + 1, ?_, (cycleGraph_adj' (n := 3 * k)).mpr (Or.inr ?_)⟩
        · simpa only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.val_add, h1v, Nat.mod_mod_of_dvd _ (dvd_mul_right 3 k)] using h1
        · rw [add_sub_cancel_left]; exact h1v
      · refine ⟨u - 1, ?_, (cycleGraph_adj' (n := 3 * k)).mpr (Or.inl ?_)⟩
        · simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            sub_eq_add_neg, Fin.val_add, Fin.val_neg', h1v,
            Nat.mod_eq_of_lt (by omega : 3 * k - 1 < 3 * k),
            Nat.mod_mod_of_dvd _ (dvd_mul_right 3 k)]; omega
        · rw [sub_sub_cancel]; exact h1v
  ⟨S, hind, by rw [hcard, indepDominationNumber_cycleGraph (by omega)]; omega⟩

/-- Membership characterization for `cycleModZeroSet k hk c`. -/
@[simp]
lemma mem_cycleModZeroSet_iff {k : ℕ} (hk : 1 ≤ k) (c : Fin 3) (v : Fin (3 * k)) :
    v ∈ (cycleModZeroSet k hk c).carrier ↔ v.val % 3 = c.val := by simp [cycleModZeroSet]

private lemma sortedVals_le_add_three_mul {L : List ℕ}
    (hstep : ∀ i (hi : i + 1 < L.length), L[i + 1] ≤ L[i] + 3) :
    ∀ a b (hb : b < L.length) (hab : a ≤ b), L[b] ≤ L[a]'(by omega) + 3 * (b - a) := by
  intro a b; induction b with
  | zero => intro _ hab; obtain rfl := Nat.le_zero.mp hab; simp
  | succ b ih =>
    intro hb hab; by_cases heq : a = b + 1
    · subst heq; simp
    · have ihb := ih (by omega) (by omega); have hs := hstep b hb; omega

private lemma exists_eq_cycleModZeroSet {k : ℕ} (hk : 1 ≤ k)
    (X : IndepDomSet (cycleGraph (3 * k))) : ∃ c : Fin 3, X = cycleModZeroSet k hk c := by
  have hn : 3 ≤ 3 * k := by omega
  obtain ⟨hpos, hstep, _, hwrap2⟩ :=
    (isIndepDominatingSet_cycleGraph_iff_sortedVals hn X.carrier).mp X.isIndepDominating
  have hlen : (sortedVals X.carrier).length = k := by
    rw [sortedVals_length, X.card_eq, indepDominationNumber_cycleGraph hn]; omega
  have hlast_lt := sortedVals_lt X.carrier
    (List.getElem_mem (l := sortedVals X.carrier) (n := k - 1) (by omega))
  simp only [hlen] at hwrap2
  have h0_lt : (sortedVals X.carrier)[0]'hpos < 3 := by omega
  refine ⟨⟨(sortedVals X.carrier)[0]'hpos, h0_lt⟩, IndepDomSet.ext ?_⟩
  refine Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_)
    (by rw [X.card_eq, (cycleModZeroSet k hk _).card_eq])
  obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem ((mem_sortedVals_val X.carrier v).mpr hv)
  have hb1 := sortedVals_le_add_three_mul (fun m hm ↦ (hstep m hm).2) 0 i hi (Nat.zero_le i)
  have hb2 := sortedVals_le_add_three_mul (fun m hm ↦ (hstep m hm).2) i (k - 1)
    (by rw [hlen]; omega) (by rw [hlen] at hi; omega)
  have hi_eq : (sortedVals X.carrier)[i] = (sortedVals X.carrier)[0]'hpos + 3 * i := by
    rw [hlen] at hi; omega
  rw [mem_cycleModZeroSet_iff]; dsimp only
  rw [← hiv, hi_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0_lt]

/-- For `2 ≤ k`, no two `i`-sets of `cycleGraph (3 * k)` are adjacent in `iGraph`. -/
theorem iGraph_cycleGraph_mod_zero_not_adj {k : ℕ} (hk : 2 ≤ k)
    (X Y : IndepDomSet (cycleGraph (3 * k))) : ¬ (iGraph (cycleGraph (3 * k))).Adj X Y := by
  intro hadj
  obtain ⟨x, _, hx, _, hY⟩ := (iGraph_adj (cycleGraph (3 * k)) X Y).mp hadj
  have hk1 : 1 ≤ k := by omega
  obtain ⟨cX, rfl⟩ := exists_eq_cycleModZeroSet hk1 X
  obtain ⟨cY, rfl⟩ := exists_eq_cycleModZeroSet hk1 Y
  have hcard : ((cycleModZeroSet k hk1 cX).carrier.erase x).card = k - 1 := by
    rw [Finset.card_erase_of_mem hx, (cycleModZeroSet k hk1 cX).card_eq,
      indepDominationNumber_cycleGraph (by omega)]; omega
  obtain ⟨z, hz⟩ :=
    Finset.card_pos.mp (by omega : 0 < ((cycleModZeroSet k hk1 cX).carrier.erase x).card)
  have hzX : z ∈ (cycleModZeroSet k hk1 cX).carrier := Finset.erase_subset x _ hz
  have hzY : z ∈ (cycleModZeroSet k hk1 cY).carrier := by
    rw [hY]; exact Finset.mem_insert_of_mem hz
  rw [mem_cycleModZeroSet_iff] at hzX hzY
  have hc : cX = cY := Fin.ext (hzX.symm.trans hzY); subst hc
  exact (iGraph (cycleGraph (3 * k))).loopless.irrefl _ hadj

/-- For `2 ≤ k`, every token of every `i`-set of `cycleGraph (3 * k)` is frozen. -/
theorem isFrozenToken_cycleGraph_mod_zero {k : ℕ} (hk : 2 ≤ k)
    (X : IndepDomSet (cycleGraph (3 * k))) {v : Fin (3 * k)} (hv : v ∈ X.carrier) :
    IsFrozenToken (cycleGraph (3 * k)) X v :=
  (isFrozenToken_iff_no_slide (cycleGraph (3 * k)) X v).mpr
    ⟨hv, fun _ Y hslide ↦ iGraph_cycleGraph_mod_zero_not_adj hk X Y ⟨v, _, hslide⟩⟩

/-- For `2 ≤ k`, $\mathscr{I}(C_{3k})$ is isomorphic to the empty graph on `3` vertices (`3K_1`).
-/
theorem iGraph_cycleGraph_mod_zero {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (iGraph (cycleGraph (3 * k)) ≃g (⊥ : SimpleGraph (Fin 3))) := by
  have hk1 : 1 ≤ k := by omega
  let f : Fin 3 → IndepDomSet (cycleGraph (3 * k)) := cycleModZeroSet k hk1
  have hbij : Function.Bijective f := by
    refine ⟨fun c₁ c₂ h ↦ ?_,
      fun X ↦ let ⟨c, hc⟩ := exists_eq_cycleModZeroSet hk1 X; ⟨c, hc.symm⟩⟩
    have hv1 : (⟨c₁.val, by have := c₁.isLt; omega⟩ : Fin (3 * k)) ∈ (f c₁).carrier := by
      rw [mem_cycleModZeroSet_iff]; exact Nat.mod_eq_of_lt c₁.isLt
    rw [h, mem_cycleModZeroSet_iff] at hv1
    exact Fin.ext (by rw [← Nat.mod_eq_of_lt c₁.isLt, hv1])
  refine ⟨{ toEquiv := (Equiv.ofBijective f hbij).symm, map_rel_iff' := fun {X Y} ↦ ?_ }⟩
  exact iff_of_false (by simp) (iGraph_cycleGraph_mod_zero_not_adj hk X Y)

private lemma fin_one_val_mod2 {k : ℕ} (hk : 1 ≤ k) : (1 : Fin (3 * k + 2)).val = 1 :=
  Nat.mod_eq_of_lt (by omega : 1 < 3 * k + 2)

private lemma fin_two_val_mod2 {k : ℕ} (hk : 1 ≤ k) : (2 : Fin (3 * k + 2)).val = 2 :=
  Nat.mod_eq_of_lt (by omega : 2 < 3 * k + 2)

private lemma fin_three_val_mod2 {k : ℕ} (hk : 1 ≤ k) : (3 : Fin (3 * k + 2)).val = 3 :=
  Nat.mod_eq_of_lt (by omega : 3 < 3 * k + 2)

private lemma fin_one_add_one_mod2 {k : ℕ} (hk : 1 ≤ k) : (1 : Fin (3 * k + 2)) + 1 = 2 :=
  Fin.ext (by rw [Fin.val_add, fin_one_val_mod2 hk, fin_two_val_mod2 hk,
    Nat.mod_eq_of_lt (by omega : 1 + 1 < 3 * k + 2)])

private lemma fin_one_add_two_mod2 {k : ℕ} (hk : 1 ≤ k) : (1 : Fin (3 * k + 2)) + 2 = 3 :=
  Fin.ext (by rw [Fin.val_add, fin_one_val_mod2 hk, fin_two_val_mod2 hk,
    fin_three_val_mod2 hk, Nat.mod_eq_of_lt (by omega : 1 + 2 < 3 * k + 2)])

private lemma fin_add_one_val {k : ℕ} (hk : 1 ≤ k) (a : Fin (3 * k + 2)) :
    (a + 1).val = if a.val + 1 = 3 * k + 2 then 0 else a.val + 1 := by
  have ha := a.isLt
  rw [Fin.val_add, fin_one_val_mod2 hk]; split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma fin_sub_one_val {k : ℕ} (hk : 1 ≤ k) (a : Fin (3 * k + 2)) :
    (a - 1).val = if a.val = 0 then 3 * k + 1 else a.val - 1 := by
  have ha := a.isLt; have h1 := fin_one_val_mod2 hk
  split_ifs with h
  · rw [show a = 0 from Fin.ext h, zero_sub, Fin.val_neg', h1,
      Nat.mod_eq_of_lt (by omega : 3 * k + 2 - 1 < 3 * k + 2)]; omega
  · rw [Fin.sub_val_of_le (by rw [Fin.le_def, h1]; omega), h1]

/-- Canonical $i(C_{3k+2})$-set `{j + 1 + 3s | s < k + 1}` with unique doubly-dominated vertex
`j` (`1 ≤ k`). -/
def cycleModTwoSet (k : ℕ) (hk : 1 ≤ k) (j : Fin (3 * k + 2)) :
    IndepDomSet (cycleGraph (3 * k + 2)) :=
  let S : Finset (Fin (3 * k + 2)) := Finset.univ.filter fun v ↦ (v - j).val % 3 = 1
  have hcard : S.card = k + 1 := by
    rw [← Fintype.card_coe]
    let e : Fin (k + 1) ≃ {v : Fin (3 * k + 2) // v ∈ S} :=
      { toFun := fun s ↦ ⟨j + ⟨3 * s.val + 1, by have := s.isLt; omega⟩, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_left]
          have := s.isLt; omega⟩
        invFun := fun v ↦ ⟨(v.1 - j).val / 3, by
          have := (v.1 - j).isLt; have := (Finset.mem_filter.mp v.2).2; omega⟩
        left_inv := fun s ↦ Fin.ext (by simp only [add_sub_cancel_left, Fin.val_mk]; omega)
        right_inv := fun v ↦ Subtype.ext <| by
          have hv := (Finset.mem_filter.mp v.2).2; have := (v.1 - j).isLt
          calc j + ⟨3 * ((v.1 - j).val / 3) + 1, by omega⟩
              = j + (v.1 - j) := congrArg (j + ·) (Fin.ext (by dsimp; omega))
            _ = v.1 := add_sub_cancel j v.1 }
    exact (Fintype.card_congr e).symm.trans (Fintype.card_fin (k + 1))
  have hind : (cycleGraph (3 * k + 2)).IsIndepDominatingSet (S : Set (Fin (3 * k + 2))) := by
    refine ⟨fun u hu v hv _ hadj ↦ ?_, fun u hu ↦ ?_⟩
    · simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have hsub : ∀ a b : Fin (3 * k + 2),
          (a - j).val % 3 = 1 → (b - j).val % 3 = 1 → a - b ≠ 1 := fun a b ha hb heq ↦ by
        have ha_lt := (a - j).isLt
        have h2 := congrArg Fin.val (show b - j = (a - j) - 1 by rw [← heq]; abel)
        rw [fin_sub_one_val hk] at h2; split_ifs at h2 <;> omega
      rcases cycleGraph_adj.mp hadj with h1 | h2
      · exact hsub u v hu hv h1
      · exact hsub v u hv hu h2
    · simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have ha_lt := (u - j).isLt
      rcases (show (u - j).val % 3 = 0 ∨ (u - j).val % 3 = 2 by omega) with h0 | h2
      · refine ⟨u + 1, ?_, cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left u 1))⟩
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          add_sub_right_comm, fin_add_one_val hk]; split_ifs <;> omega
      · refine ⟨u - 1, ?_, cycleGraph_adj.mpr (Or.inl (sub_sub_cancel u 1))⟩
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          sub_right_comm u 1 j, fin_sub_one_val hk]; split_ifs <;> omega
  ⟨S, hind, by rw [hcard, indepDominationNumber_cycleGraph (by omega)]; omega⟩

/-- Membership characterization for `cycleModTwoSet k hk j`. -/
@[simp]
lemma mem_cycleModTwoSet_iff {k : ℕ} (hk : 1 ≤ k) (j v : Fin (3 * k + 2)) :
    v ∈ (cycleModTwoSet k hk j).carrier ↔ (v - j).val % 3 = 1 := by simp [cycleModTwoSet]

private lemma doublyDominated_cycleModTwoSet_iff {k : ℕ} (hk : 1 ≤ k) (j v : Fin (3 * k + 2)) :
    (v ∉ (cycleModTwoSet k hk j).carrier ∧ v - 1 ∈ (cycleModTwoSet k hk j).carrier ∧
      v + 1 ∈ (cycleModTwoSet k hk j).carrier) ↔ v = j := by
  constructor
  · rintro ⟨hnv, hprev, hnext⟩
    rw [mem_cycleModTwoSet_iff] at hnv
    rw [mem_cycleModTwoSet_iff, sub_right_comm, fin_sub_one_val hk] at hprev
    rw [mem_cycleModTwoSet_iff, add_sub_right_comm, fin_add_one_val hk] at hnext
    have := (v - j).isLt
    by_cases h0 : (v - j).val = 0
    · exact sub_eq_zero.mp (Fin.ext h0)
    · exfalso; split_ifs at hprev hnext <;> omega
  · rintro rfl
    refine ⟨by rw [mem_cycleModTwoSet_iff, sub_self, Fin.val_zero]; decide, ?_, ?_⟩
    · rw [mem_cycleModTwoSet_iff, show v - 1 - v = 0 - 1 by abel, fin_sub_one_val hk]
      simp only [Fin.val_zero, ↓reduceIte]; omega
    · rw [mem_cycleModTwoSet_iff, show v + 1 - v = 0 + 1 by abel, fin_add_one_val hk]
      simp only [Fin.val_zero, zero_add]; split_ifs <;> omega

private lemma cycleModTwoSet_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (cycleModTwoSet k hk) := fun i j hij ↦
  (doublyDominated_cycleModTwoSet_iff hk j i).mp
    (hij ▸ (doublyDominated_cycleModTwoSet_iff hk i i).mpr rfl)

private lemma cycleModTwoSet_bijective {k : ℕ} (hk : 1 ≤ k) :
    Function.Bijective (cycleModTwoSet k hk) :=
  (Fintype.bijective_iff_injective_and_card (cycleModTwoSet k hk)).mpr
    ⟨cycleModTwoSet_injective hk, by
      rw [Fintype.card_fin, card_indepDomSet_cycleGraph_mod_two hk]⟩

private lemma cycleModTwoSet_slide_add {k : ℕ} (hk : 1 ≤ k) (j : Fin (3 * k + 2)) :
    (cycleModTwoSet k hk (j + 3)).carrier =
      insert (j + 2) ((cycleModTwoSet k hk j).carrier.erase (j + 1)) := by
  have h1v := fin_one_val_mod2 hk; have h2v := fin_two_val_mod2 hk
  have h3v := fin_three_val_mod2 hk
  ext w
  simp only [Finset.mem_insert, Finset.mem_erase, mem_cycleModTwoSet_iff, sub_add_eq_sub_sub,
    ne_eq]
  have hd_lt := (w - j).isLt
  have hw2 : w = j + 2 ↔ (w - j).val = 2 := by rw [← sub_eq_iff_eq_add', Fin.ext_iff, h2v]
  have hw1 : w = j + 1 ↔ (w - j).val = 1 := by rw [← sub_eq_iff_eq_add', Fin.ext_iff, h1v]
  by_cases hge3 : (3 : Fin (3 * k + 2)) ≤ w - j
  · have : 3 ≤ (w - j).val := by rw [Fin.le_def, h3v] at hge3; exact hge3
    rw [Fin.sub_val_of_le hge3, h3v, hw2, hw1]; omega
  · have hlt3 := lt_of_not_ge hge3
    have : (w - j).val < 3 := by rw [Fin.lt_def, h3v] at hlt3; exact hlt3
    rw [Fin.coe_sub_iff_lt.mpr hlt3, h3v, hw2, hw1]; omega

private lemma cycleGraph_adj_eq_sub_or_add {m : ℕ} {u w : Fin (m + 2)}
    (h : (cycleGraph (m + 2)).Adj u w) : w = u - 1 ∨ w = u + 1 := by
  rcases cycleGraph_adj.mp h with h1 | h2
  · left; exact (sub_sub_cancel u w).symm.trans (by rw [h1])
  · right; exact (sub_add_cancel w u).symm.trans (by rw [h2, add_comm 1 u])

private lemma no_dom_pair {m : ℕ} {Y : Finset (Fin (m + 2))}
    (hdom : (cycleGraph (m + 2)).IsIndepDominatingSet (Y : Set (Fin (m + 2))))
    {u : Fin (m + 2)} (hu : u ∉ Y) (h1 : u - 1 ∉ Y) (h2 : u + 1 ∉ Y) : False := by
  obtain ⟨w, hw, hadj⟩ := hdom.isDominatingSet u hu
  rcases cycleGraph_adj_eq_sub_or_add hadj with rfl | rfl <;> contradiction

private lemma cycleModTwoSet_slide_sub_one {k : ℕ} (hk : 1 ≤ k) {i j x y : Fin (3 * k + 2)}
    (hs : SlideEdge (cycleGraph (3 * k + 2))
      (cycleModTwoSet k hk i) x y (cycleModTwoSet k hk j))
    (hxy : x - y = 1) : i = j + 3 := by
  have h1v := fin_one_val_mod2 hk; have h2v := fin_two_val_mod2 hk
  have h3v := fin_three_val_mod2 hk; have h11 := fin_one_add_one_mod2 hk
  have h12 := fin_one_add_two_mod2 hk
  have hx := (mem_cycleModTwoSet_iff hk i x).mp hs.1
  have hy : y = x - 1 := (sub_sub_cancel x y).symm.trans (by rw [hxy])
  have hs_lt : (x - i).val / 3 < k + 1 := by have := (x - i).isLt; omega
  by_cases hsk : (x - i).val / 3 = k
  · have hxi : x = i - 1 := (add_sub_cancel i x).symm.trans (by
      rw [show x - i = -1 from Fin.ext (by
        rw [Fin.val_neg', h1v, Nat.mod_eq_of_lt (by omega : 3 * k + 2 - 1 < 3 * k + 2)]; omega),
        ← sub_eq_add_neg])
    have hy' : y = i - 2 := by rw [hy, hxi, ← h11]; abel
    have hslide := cycleModTwoSet_slide_add hk (i - 3)
    rw [sub_add_cancel, show i - 3 + 2 = i - 1 by rw [← h12, ← h11]; abel,
      show i - 3 + 1 = i - 2 by rw [← h12, ← h11]; abel] at hslide
    have hsym := SlideEdge.symm (G := cycleGraph (3 * k + 2))
      (X := cycleModTwoSet k hk (i - 3)) (Y := cycleModTwoSet k hk i)
      ⟨by rw [mem_cycleModTwoSet_iff, show i - 2 - (i - 3) = 1 by rw [← h12, ← h11]; abel, h1v],
       cycleGraph_adj.mpr (Or.inr (by rw [← h11]; abel)), hslide⟩
    have heq : (cycleModTwoSet k hk j).carrier = (cycleModTwoSet k hk (i - 3)).carrier := by
      rw [hs.2.2, hxi, hy', hsym.2.2]
    rw [cycleModTwoSet_injective hk (IndepDomSet.ext heq), sub_add_cancel]
  · exfalso
    refine no_dom_pair (cycleModTwoSet k hk j).isIndepDominating (u := x + 1) ?_ ?_ ?_
    · rw [hs.2.2, Finset.mem_insert, Finset.mem_erase, mem_cycleModTwoSet_iff,
        add_sub_right_comm, fin_add_one_val hk]
      rintro (hu | ⟨_, hu⟩)
      · have h0 : (2 : Fin (3 * k + 2)) = 0 := by
          calc (2 : Fin _) = (x + 1) - (x - 1) := by rw [← h11]; abel
            _ = 0 := by rw [← hy, ← hu, sub_self]
        have := congrArg Fin.val h0; rw [h2v, Fin.val_zero] at this; omega
      · split_ifs at hu; omega
    · rw [add_sub_cancel_right, hs.2.2, Finset.mem_insert, Finset.mem_erase]
      rintro (hxy' | ⟨hne, _⟩)
      · exact (cycleGraph (3 * k + 2)).ne_of_adj hs.2.1 hxy'
      · exact hne rfl
    · rw [hs.2.2, Finset.mem_insert, Finset.mem_erase, mem_cycleModTwoSet_iff,
        show x + 1 + 1 - i = (x - i + 1) + 1 by abel, fin_add_one_val hk, fin_add_one_val hk]
      rintro (hwy | ⟨_, hwX⟩)
      · have h0 : (3 : Fin (3 * k + 2)) = 0 := by
          calc (3 : Fin _) = (x + 1 + 1) - (x - 1) := by rw [← h12, ← h11]; abel
            _ = 0 := by rw [← hy, hwy, sub_self]
        have := congrArg Fin.val h0; rw [h3v, Fin.val_zero] at this; omega
      · split_ifs at hwX <;> omega

/-- Explicit adjacency characterization for `cycleModTwoSet` in `iGraph (cycleGraph (3 * k + 2))`
(`1 ≤ k`). -/
theorem iGraph_cycleGraph_mod_two_adj_iff {k : ℕ} (hk : 1 ≤ k) (i j : Fin (3 * k + 2)) :
    (iGraph (cycleGraph (3 * k + 2))).Adj (cycleModTwoSet k hk i) (cycleModTwoSet k hk j) ↔
      j = i + 3 ∨ i = j + 3 := by
  have h1v := fin_one_val_mod2 hk; have h11 := fin_one_add_one_mod2 hk
  constructor
  · rintro ⟨x, y, hs⟩
    rcases cycleGraph_adj.mp hs.2.1 with h1 | h2
    · exact Or.inr (cycleModTwoSet_slide_sub_one hk hs h1)
    · exact Or.inl (cycleModTwoSet_slide_sub_one hk hs.symm h2)
  · rintro (rfl | rfl)
    · exact ⟨i + 1, i + 2, by rw [mem_cycleModTwoSet_iff, add_sub_cancel_left, h1v],
        cycleGraph_adj.mpr (Or.inr (by rw [← h11]; abel)), cycleModTwoSet_slide_add hk i⟩
    · exact ((iGraph_adj _ _ _).mpr ⟨j + 1, j + 2,
        by rw [mem_cycleModTwoSet_iff, add_sub_cancel_left, h1v],
        cycleGraph_adj.mpr (Or.inr (by rw [← h11]; abel)), cycleModTwoSet_slide_add hk j⟩).symm

/-- Every vertex of `iGraph (cycleGraph (3 * k + 2))` (`1 ≤ k`) has degree `2`. -/
theorem iGraph_cycleGraph_mod_two_degree {k : ℕ} (hk : 1 ≤ k)
    (X : IndepDomSet (cycleGraph (3 * k + 2))) :
    (iGraph (cycleGraph (3 * k + 2))).degree X = 2 := by
  obtain ⟨j, rfl⟩ := (cycleModTwoSet_bijective hk).2 X
  have hnf : (iGraph (cycleGraph (3 * k + 2))).neighborFinset (cycleModTwoSet k hk j) =
      {cycleModTwoSet k hk (j + 3), cycleModTwoSet k hk (j - 3)} := by
    ext Y; obtain ⟨m, rfl⟩ := (cycleModTwoSet_bijective hk).2 Y
    rw [mem_neighborFinset, iGraph_cycleGraph_mod_two_adj_iff hk, Finset.mem_insert,
      Finset.mem_singleton, (cycleModTwoSet_injective hk).eq_iff,
      (cycleModTwoSet_injective hk).eq_iff]
    constructor
    · rintro (rfl | h) <;> [exact Or.inl rfl; exact Or.inr (by rw [h, add_sub_cancel_right])]
    · rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr (by rw [sub_add_cancel])]
  have hne : cycleModTwoSet k hk (j + 3) ≠ cycleModTwoSet k hk (j - 3) := fun heq ↦ by
    have h6 := cycleModTwoSet_injective hk heq
    have h6v : (3 + 3 : Fin (3 * k + 2)).val = 6 % (3 * k + 2) := by
      rw [Fin.val_add, fin_three_val_mod2 hk]
    rw [show (3 + 3 : Fin (3 * k + 2)) = 0 by
      calc (3 + 3 : Fin (3 * k + 2)) = (j + 3) - (j - 3) := by abel
        _ = 0 := by rw [h6, sub_self], Fin.val_zero] at h6v
    by_cases hk1 : k = 1
    · subst hk1; revert h6v; decide
    · rw [Nat.mod_eq_of_lt (by omega : 6 < 3 * k + 2)] at h6v; omega
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_pair hne]

/-- For `1 ≤ k`, $\mathscr{I}(C_{3k+2})$ is isomorphic to $C_{3k+2}$. -/
theorem iGraph_cycleGraph_mod_two {k : ℕ} (hk : 1 ≤ k) :
    Nonempty (iGraph (cycleGraph (3 * k + 2)) ≃g cycleGraph (3 * k + 2)) := by
  let inv3 : Fin (3 * k + 2) := ⟨k + 1, by omega⟩
  have h3k : (3 : Fin (3 * k + 2)) * inv3 = 1 := by
    ext; change ((3 : Fin (3 * k + 2)).val * inv3.val) % (3 * k + 2) = (1 : Fin (3 * k + 2)).val
    rw [fin_three_val_mod2 hk, fin_one_val_mod2 hk, show inv3.val = k + 1 from rfl,
      show 3 * (k + 1) = (3 * k + 2) + 1 by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : 1 < 3 * k + 2)]
  let mul3 : Fin (3 * k + 2) ≃ Fin (3 * k + 2) :=
    { toFun := fun m ↦ 3 * m, invFun := fun r ↦ inv3 * r
      left_inv := fun m ↦ by dsimp only; rw [← mul_assoc, mul_comm inv3 3, h3k, one_mul]
      right_inv := fun r ↦ by dsimp only; rw [← mul_assoc, h3k, one_mul] }
  let iso : cycleGraph (3 * k + 2) ≃g iGraph (cycleGraph (3 * k + 2)) :=
    { toEquiv :=
        mul3.trans (Equiv.ofBijective (cycleModTwoSet k hk) (cycleModTwoSet_bijective hk))
      map_rel_iff' := by
        intro a b
        change (iGraph (cycleGraph (3 * k + 2))).Adj
            (cycleModTwoSet k hk (mul3 a)) (cycleModTwoSet k hk (mul3 b)) ↔
          (cycleGraph (3 * k + 2)).Adj a b
        have hstep : ∀ x y : Fin (3 * k + 2), (mul3 y = mul3 x + 3 ↔ y = x + 1) := fun x y ↦ by
          dsimp [mul3]; rw [show 3 * x + 3 = 3 * (x + 1) by rw [mul_add, mul_one]]
          exact ⟨fun h ↦ mul3.injective h, fun h ↦ by rw [h]⟩
        have hsub : ∀ x y : Fin (3 * k + 2), x - y = 1 ↔ x = y + 1 :=
          fun x y ↦ sub_eq_iff_eq_add.trans (by rw [add_comm 1 y])
        rw [iGraph_cycleGraph_mod_two_adj_iff hk, hstep a b, hstep b a, cycleGraph_adj,
          hsub a b, hsub b a, or_comm] }
  exact ⟨iso.symm⟩

/-- Combined classification of $\mathscr{I}(C_n)$ for `3 ≤ n` and `n % 3 ≠ 1`. -/
theorem iGraph_cycleGraph_nonOne_classification {n : ℕ} (hn : 3 ≤ n) :
    (n = 3 → Nonempty (iGraph (cycleGraph n) ≃g completeGraph (Fin 3))) ∧
    (n % 3 = 0 → 6 ≤ n → Nonempty (iGraph (cycleGraph n) ≃g (⊥ : SimpleGraph (Fin 3)))) ∧
    (n % 3 = 2 → Nonempty (iGraph (cycleGraph n) ≃g cycleGraph n)) := by
  refine ⟨fun h3 ↦ ?_, fun h0 h6 ↦ ?_, fun h2 ↦ ?_⟩
  · subst h3; exact iGraph_cycleGraph_three
  · rw [show n = 3 * (n / 3) by omega]; exact iGraph_cycleGraph_mod_zero (by omega)
  · rw [show n = 3 * (n / 3) + 2 by omega]; exact iGraph_cycleGraph_mod_two (by omega)

end CycleIGraphNonOne

/-! ### 5. Concrete $C_5$ and $C_8$ Checks -/

section ConcreteCycles

/-- The $i(C_5)$-set `{v_1, v_3}` in `cycleGraph 5`. -/
def c5Set13 : IndepDomSet (cycleGraph 5) :=
  ⟨{1, 3}, by decide, by rw [indepDominationNumber_cycleGraph (by decide)]; decide⟩

/-- Neighbor `{v_0, v_3}` of `{v_1, v_3}` in $\mathscr{I}(C_5)$ via `v_1 → v_0`. -/
def c5Set03 : IndepDomSet (cycleGraph 5) :=
  ⟨{0, 3}, by decide, by rw [indepDominationNumber_cycleGraph (by decide)]; decide⟩

/-- Neighbor `{v_1, v_4}` of `{v_1, v_3}` in $\mathscr{I}(C_5)$ via `v_3 → v_4`. -/
def c5Set14 : IndepDomSet (cycleGraph 5) :=
  ⟨{1, 4}, by decide, by rw [indepDominationNumber_cycleGraph (by decide)]; decide⟩

/-- `c5Set13` coincides with `cycleModTwoSet 1 _ 2`. -/
lemma c5Set13_eq_cycleModTwoSet : c5Set13 = cycleModTwoSet 1 (by decide) 2 := by
  ext v; fin_cases v <;> decide

/-- Sliding `v_1 → v_0` connects `c5Set13` and `c5Set03` in $\mathscr{I}(C_5)$. -/
theorem c5Set13_adj_c5Set03 : (iGraph (cycleGraph 5)).Adj c5Set13 c5Set03 :=
  ⟨1, 0, by decide, by decide, by decide⟩

/-- Sliding `v_3 → v_4` connects `c5Set13` and `c5Set14` in $\mathscr{I}(C_5)$. -/
theorem c5Set13_adj_c5Set14 : (iGraph (cycleGraph 5)).Adj c5Set13 c5Set14 :=
  ⟨3, 4, by decide, by decide, by decide⟩

/-- In $\mathscr{I}(C_5)$, the vertex `c5Set13` has degree `2`. -/
theorem c5Set13_degree_two : (iGraph (cycleGraph 5)).degree c5Set13 = 2 := by
  rw [c5Set13_eq_cycleModTwoSet]
  exact iGraph_cycleGraph_mod_two_degree (hk := (by decide : 1 ≤ (1 : ℕ))) _

/-- The $i(C_8)$-set `{v_1, v_3, v_6}` in `cycleGraph 8`. -/
def c8Set136 : IndepDomSet (cycleGraph 8) :=
  ⟨{1, 3, 6}, by decide, by rw [indepDominationNumber_cycleGraph (by decide)]; decide⟩

/-- Neighbor `{v_0, v_3, v_6}` of `{v_1, v_3, v_6}` in $\mathscr{I}(C_8)$ via `v_1 → v_0`. -/
def c8Set036 : IndepDomSet (cycleGraph 8) :=
  ⟨{0, 3, 6}, by decide, by rw [indepDominationNumber_cycleGraph (by decide)]; decide⟩

/-- Neighbor `{v_1, v_4, v_6}` of `{v_1, v_3, v_6}` in $\mathscr{I}(C_8)$ via `v_3 → v_4`. -/
def c8Set146 : IndepDomSet (cycleGraph 8) :=
  ⟨{1, 4, 6}, by decide, by rw [indepDominationNumber_cycleGraph (by decide)]; decide⟩

/-- `c8Set136` coincides with `cycleModTwoSet 2 _ 2`. -/
lemma c8Set136_eq_cycleModTwoSet : c8Set136 = cycleModTwoSet 2 (by decide) 2 := by
  ext v; fin_cases v <;> decide

/-- The token at `v_6` (`6 : Fin 8`) in `c8Set136` is frozen in `cycleGraph 8`. -/
theorem c8Set136_frozen_six : IsFrozenToken (cycleGraph 8) c8Set136 6 := by
  refine ⟨by decide, fun y hadj ↦ ?_⟩; fin_cases y <;> revert hadj <;> decide

/-- Sliding `v_1 → v_0` connects `c8Set136` and `c8Set036` in $\mathscr{I}(C_8)$. -/
theorem c8Set136_adj_c8Set036 : (iGraph (cycleGraph 8)).Adj c8Set136 c8Set036 :=
  ⟨1, 0, by decide, by decide, by decide⟩

/-- Sliding `v_3 → v_4` connects `c8Set136` and `c8Set146` in $\mathscr{I}(C_8)$. -/
theorem c8Set136_adj_c8Set146 : (iGraph (cycleGraph 8)).Adj c8Set136 c8Set146 :=
  ⟨3, 4, by decide, by decide, by decide⟩

/-- In $\mathscr{I}(C_8)$, the vertex `c8Set136` has degree `2`. -/
theorem c8Set136_degree_two : (iGraph (cycleGraph 8)).degree c8Set136 = 2 := by
  rw [c8Set136_eq_cycleModTwoSet]
  exact iGraph_cycleGraph_mod_two_degree (hk := (by decide : 1 ≤ (2 : ℕ))) _

end ConcreteCycles

end Papers.arxiv_2303_08190
