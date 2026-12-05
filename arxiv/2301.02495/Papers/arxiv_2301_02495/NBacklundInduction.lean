module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Wu, Nianhua Li, "Backlund
   transformation of the Geng-Xue system", arXiv:2301.02495 (v1),
   https://arxiv.org/abs/2301.02495. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02495.NBacklundSequences

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Full Inductive Proof of Theorem 1 for the Geng–Xue `N`-Bäcklund Hierarchy

This module closes the full mathematical induction on `N` for Theorem 1 (`\eqref{wn3}` and
`\eqref{sin3}`) in Section 3 of Wu and Li (`arXiv:2301.02495v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Index-substitution functoriality**: `substPrefix` and preservation of `gxAbSeq`, `gxWSeq`,
   `gxSigmaSeq`, `gxDelta`, `gxDetSigma`, and `gxMinorA`–`gxMinorH`.
2. **Nondegeneracy predicate and witness**: `IsGXNBacklundNondeg` and explicit `N = 3` witness
   `isGXNBacklundNondeg_three_witness`.
3. **Full inductive Theorem 1**: `theorem1_gx_w_closed_form` (`N ≥ 1`),
   `theorem1_gx_sigma_closed_form` (`N ≥ 3`), and the derived nonvanishing invariants used for
   Theorem 2 (`Papers.arxiv_2301_02495.NBacklundTheorem2`).

## Main declarations

* `substPrefix`, `IsGXNBacklundNondeg`, `isGXNBacklundNondeg_three_witness`: substitution map and
  satisfiable nondegeneracy hypothesis.
* `theorem1_gx_w_closed_form`, `theorem1_gx_sigma_closed_form`: full inductive Theorem 1.
* `theorem1_gx_a_sq_sub_one_ne_zero`, `theorem1_gx_w_sq_sub_one_ne_zero`,
  `theorem1_gx_a_add_w_ne_zero`, `theorem1_gx_b_ne_zero`: nonvanishing along the hierarchy.

## Source correspondence

* Section 3, Theorem 1, Eqs. `\eqref{wn3}`–`\eqref{wn4}`, `\eqref{sin3}`:
  `theorem1_gx_w_closed_form`, `theorem1_gx_sigma_closed_form`.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2301_02495

/-! ### 1. Index-substitution functoriality and full Theorem 1 (`\eqref{wn3}`, `\eqref{sin3}`) -/

section Theorem1Full

/-- Index-substitution map keeping prefix `< n` and replacing all indices `≥ n` by `j`. -/
def substPrefix {α : Type*} (n j : ℕ) (f : ℕ → α) (i : ℕ) : α :=
  if i < n then f i else f j

theorem substPrefix_def {α : Type*} (n j : ℕ) (f : ℕ → α) (i : ℕ) :
    substPrefix n j f i = if i < n then f i else f j := by rfl

theorem gxAbSeq_substPrefix (m n j : ℕ) (hm : m ≤ n) (lam a b : ℕ → ℝ) (i : ℕ) :
    gxAbSeq m (substPrefix n j lam) (substPrefix n j a) (substPrefix n j b) i =
      gxAbSeq m lam a b (if i < n then i else j) := by
  induction m generalizing i with
  | zero =>
    simp only [gxAbSeq_zero, substPrefix_def]
    split_ifs <;> rfl
  | succ m ih =>
    have hmn : m < n := hm
    have hms : m ≤ n := Nat.le_of_lt hmn
    simp only [gxAbSeq_succ, ih hms m, ih hms i, substPrefix_def, hmn, ↓reduceIte]
    split_ifs <;> rfl

theorem gxASeq_substPrefix (m n j : ℕ) (hm : m ≤ n) (lam a b : ℕ → ℝ) (i : ℕ) :
    gxASeq m (substPrefix n j lam) (substPrefix n j a) (substPrefix n j b) i =
      gxASeq m lam a b (if i < n then i else j) := by
  simp only [gxASeq_def, gxAbSeq_substPrefix m n j hm lam a b i]

theorem gxBSeq_substPrefix (m n j : ℕ) (hm : m ≤ n) (lam a b : ℕ → ℝ) (i : ℕ) :
    gxBSeq m (substPrefix n j lam) (substPrefix n j a) (substPrefix n j b) i =
      gxBSeq m lam a b (if i < n then i else j) := by
  simp only [gxBSeq_def, gxAbSeq_substPrefix m n j hm lam a b i]

theorem gxWSeq_substPrefix (m n j : ℕ) (hm : m ≤ n) (lam a b : ℕ → ℝ) (i : ℕ) :
    gxWSeq m (substPrefix n j lam) (substPrefix n j a) (substPrefix n j b) i =
      gxWSeq m lam a b (if i < n then i else j) := by
  induction m generalizing i with
  | zero =>
    simp only [gxWSeq_zero, substPrefix_def]
    split_ifs <;> rfl
  | succ m ih =>
    have hmn : m < n := hm
    simp only [gxWSeq_succ, gxASeq_substPrefix (m + 1) n j hm lam a b i,
      ih (Nat.le_of_lt hmn) m, hmn, ↓reduceIte]

theorem gxSigmaSeq_substPrefix (m n j : ℕ) (hm : m < n) (lam a b : ℕ → ℝ) (i : ℕ) :
    gxSigmaSeq m (substPrefix n j lam) (substPrefix n j a) (substPrefix n j b) i =
      gxSigmaSeq m lam a b (if i < n then i else j) := by
  simp only [gxSigmaSeq_def, gxBSeq_substPrefix m n j (Nat.le_of_lt hm) lam a b i,
    gxBSeq_substPrefix m n j (Nat.le_of_lt hm) lam a b m, hm, ↓reduceIte]

private lemma succAbove_nat {m : ℕ} (i : Fin (m + 1)) (k : Fin m) :
    (i.succAbove k : ℕ) = if (k : ℕ) < (i : ℕ) then (k : ℕ) else (k : ℕ) + 1 := by
  by_cases hk : (k : ℕ) < (i : ℕ)
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hk)]; simp [hk]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega))]
    simp [hk]

private lemma del2_nat {m : ℕ} (a b : Fin (m + 2)) (hab : a < b) (k : Fin m) :
    (del2 a b hab k : ℕ) =
      if (k : ℕ) < (a : ℕ) then (k : ℕ)
      else if (k : ℕ) + 1 < (b : ℕ) then (k : ℕ) + 1
      else (k : ℕ) + 2 := by
  rw [del2_apply, succAbove_nat, succAbove_nat, Fin.val_pred]
  have ha : (a : ℕ) < (b : ℕ) := hab
  split_ifs <;> omega

private lemma gxDeltaEntry_substPrefix {R : Type*} [CommRing R] (n j : ℕ)
    (lam a b : ℕ → R) (i k : ℕ) :
    gxDeltaEntry (substPrefix n j lam) (substPrefix n j a) (substPrefix n j b) i k =
      gxDeltaEntry lam a b (if i < n then i else j) k := by
  rw [gxDeltaEntry_def, gxDeltaEntry_def, substPrefix_def, substPrefix_def, substPrefix_def]
  split_ifs <;> rfl

private lemma gxDeltaEntry_congr {R : Type*} [CommRing R] {lam₁ a₁ b₁ lam₂ a₂ b₂ : ℕ → R}
    {i k : ℕ} (hl : lam₁ i = lam₂ i) (ha : a₁ i = a₂ i) (hb : b₁ i = b₂ i) :
    gxDeltaEntry lam₁ a₁ b₁ i k = gxDeltaEntry lam₂ a₂ b₂ i k := by
  rw [gxDeltaEntry_def, gxDeltaEntry_def, hl, ha, hb]

private lemma gxDelta_congr {R : Type*} [CommRing R] (N : ℕ) {lam₁ a₁ b₁ lam₂ a₂ b₂ : ℕ → R}
    (h : ∀ i < N, lam₁ i = lam₂ i ∧ a₁ i = a₂ i ∧ b₁ i = b₂ i) :
    gxDelta N lam₁ a₁ b₁ = gxDelta N lam₂ a₂ b₂ := by
  rw [gxDelta_def, gxDelta_def]
  congr 1; ext r s
  simp only [gxDeltaMat_apply]
  obtain ⟨hl, ha, hb⟩ := h (r : ℕ) r.isLt
  exact gxDeltaEntry_congr hl ha hb

private lemma gxMinorA_congr {R : Type*} [CommRing R] (N : ℕ) {lam₁ a₁ b₁ lam₂ a₂ b₂ : ℕ → R}
    (h : ∀ i < N, lam₁ i = lam₂ i ∧ a₁ i = a₂ i ∧ b₁ i = b₂ i) :
    gxMinorA N lam₁ a₁ b₁ = gxMinorA N lam₂ a₂ b₂ := by
  rw [gxMinorA_def, gxMinorA_def]
  congr 1; ext r s
  simp only [Matrix.submatrix_apply, gxDeltaMat_apply, succAbove_nat, Fin.val_last, r.isLt,
    ↓reduceIte]
  obtain ⟨hl, ha, hb⟩ := h (r : ℕ) r.isLt
  exact gxDeltaEntry_congr hl ha hb

private lemma gxMinorB_congr {R : Type*} [CommRing R] (N : ℕ) (hN : 1 ≤ N)
    {lam₁ a₁ b₁ lam₂ a₂ b₂ : ℕ → R}
    (h : ∀ i < N, lam₁ i = lam₂ i ∧ a₁ i = a₂ i ∧ b₁ i = b₂ i) :
    gxMinorB N hN lam₁ a₁ b₁ = gxMinorB N hN lam₂ a₂ b₂ := by
  rw [gxMinorB_def, gxMinorB_def]
  congr 1; ext r s
  simp only [Matrix.submatrix_apply, gxDeltaMat_apply, succAbove_nat, Fin.val_last, r.isLt,
    ↓reduceIte]
  obtain ⟨hl, ha, hb⟩ := h (r : ℕ) r.isLt
  exact gxDeltaEntry_congr hl ha hb

private lemma gxDeltaDel22_congr {R : Type*} [CommRing R] (M : ℕ)
    {lam₁ a₁ b₁ lam₂ a₂ b₂ : ℕ → R}
    (h : ∀ i < M, lam₁ i = lam₂ i ∧ a₁ i = a₂ i ∧ b₁ i = b₂ i) :
    gxDeltaDel22 M lam₁ a₁ b₁ ⟨M, by omega⟩ (Fin.last (M + 1)) (0 : Fin (M + 2)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) =
    gxDeltaDel22 M lam₂ a₂ b₂ ⟨M, by omega⟩ (Fin.last (M + 1)) (0 : Fin (M + 2)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) := by
  rw [gxDeltaDel22_def, gxDeltaDel22_def]
  congr 1; ext r s
  have hr := r.isLt
  have hrow : (del2 ⟨M, by omega⟩ (Fin.last (M + 1))
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) r : ℕ) = (r : ℕ) := by
    rw [del2_nat]; dsimp only; simp [hr]
  simp only [Matrix.submatrix_apply, gxDeltaMat_apply, hrow]
  obtain ⟨hl, ha, hb⟩ := h (r : ℕ) hr
  exact gxDeltaEntry_congr hl ha hb

private lemma del2_zero_last_val {m : ℕ} (s : Fin m) :
    (del2 (0 : Fin (m + 2)) (Fin.last (m + 1))
      (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)) s : ℕ) = (s : ℕ) + 1 := by
  have hs := s.isLt
  rw [del2_nat, Fin.val_zero, Fin.val_last]
  split_ifs <;> omega

private lemma del2_one_last_val {m : ℕ} (hm : 1 < m + 1) (s : Fin m) :
    (del2 (⟨1, by omega⟩ : Fin (m + 2)) (Fin.last (m + 1))
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) s : ℕ) =
      if (s : ℕ) = 0 then 0 else (s : ℕ) + 1 := by
  have hs := s.isLt
  rw [del2_nat, Fin.val_last]; dsimp only
  split_ifs <;> omega

private lemma succAbove_zero_val {m : ℕ} (s : Fin m) :
    ((0 : Fin (m + 1)).succAbove s : ℕ) = (s : ℕ) + 1 := by
  rw [succAbove_nat, Fin.val_zero]; split_ifs <;> omega

private lemma succAbove_one_val {m : ℕ} (hm : 1 ≤ m) (s : Fin m) :
    ((⟨1, by omega⟩ : Fin (m + 1)).succAbove s : ℕ) = if (s : ℕ) = 0 then 0 else (s : ℕ) + 1 := by
  rw [succAbove_nat]; dsimp only; split_ifs <;> omega

theorem gxMinorA_substPrefix_of_le {R : Type*} [CommRing R] (m n j : ℕ) (hm : m ≤ n)
    (lam a b : ℕ → R) :
    gxMinorA m (substPrefix n j lam) (substPrefix n j a) (substPrefix n j b) =
      gxMinorA m lam a b :=
  gxMinorA_congr m fun i hi ↦ by simp [substPrefix_def, show i < n by omega]

theorem gxMinorB_substPrefix_of_le {R : Type*} [CommRing R] (m n j : ℕ) (hm : m ≤ n)
    (h1 : 1 ≤ m) (lam a b : ℕ → R) :
    gxMinorB m h1 (substPrefix n j lam) (substPrefix n j a) (substPrefix n j b) =
      gxMinorB m h1 lam a b :=
  gxMinorB_congr m h1 fun i hi ↦ by simp [substPrefix_def, show i < n by omega]

theorem gxDelta_substPrefix_of_le {R : Type*} [CommRing R] (m n j : ℕ) (hm : m ≤ n)
    (lam a b : ℕ → R) :
    gxDelta m (substPrefix n j lam) (substPrefix n j a) (substPrefix n j b) =
      gxDelta m lam a b :=
  gxDelta_congr m fun i hi ↦ by simp [substPrefix_def, show i < n by omega]

theorem gxMinorA_substPrefix_succ {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R) :
    gxMinorA (M + 2) (substPrefix (M + 1) (M + 2) lam) (substPrefix (M + 1) (M + 2) a)
        (substPrefix (M + 1) (M + 2) b) =
      gxMinorC (M + 2) (by omega) lam a b := by
  rw [gxMinorA_def, gxMinorC_def]
  congr 1; ext r s
  have hr := r.isLt
  simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_substPrefix]
  refine congrArg₂ (gxDeltaEntry lam a b) ?_ rfl
  simp only [succAbove_nat, Fin.val_last, hr, ↓reduceIte]
  split_ifs <;> omega

theorem gxMinorB_substPrefix_succ {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R) :
    gxMinorB (M + 2) (by omega) (substPrefix (M + 1) (M + 2) lam)
        (substPrefix (M + 1) (M + 2) a) (substPrefix (M + 1) (M + 2) b) =
      gxMinorD (M + 2) (by omega) lam a b := by
  rw [gxMinorB_def, gxMinorD_def]
  congr 1; ext r s
  have hr := r.isLt
  simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_substPrefix]
  refine congrArg₂ (gxDeltaEntry lam a b) ?_ rfl
  simp only [succAbove_nat, Fin.val_last, hr, ↓reduceIte]
  split_ifs <;> omega

theorem gxMinorA_substPrefix_succ2 {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R) :
    gxMinorA (M + 2) (substPrefix (M + 1) (M + 3) lam) (substPrefix (M + 1) (M + 3) a)
        (substPrefix (M + 1) (M + 3) b) =
      gxMinorE (M + 2) (by omega) lam a b := by
  rw [gxMinorA_def, gxMinorE_def]
  congr 1; ext r s
  have hr := r.isLt
  simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_substPrefix]
  refine congrArg₂ (gxDeltaEntry lam a b) ?_ ?_
  · simp only [succAbove_nat, del2_nat, Fin.val_last, hr, ↓reduceIte]
    split_ifs <;> omega
  · exact (succAbove_zero_val s).trans (del2_zero_last_val s).symm

theorem gxMinorB_substPrefix_succ2 {R : Type*} [CommRing R] (M : ℕ) (lam a b : ℕ → R) :
    gxMinorB (M + 2) (by omega) (substPrefix (M + 1) (M + 3) lam)
        (substPrefix (M + 1) (M + 3) a) (substPrefix (M + 1) (M + 3) b) =
      gxMinorH (M + 2) (by omega) lam a b := by
  rw [gxMinorB_def, gxMinorH_def]
  congr 1; ext r s
  have hr := r.isLt
  simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_substPrefix]
  refine congrArg₂ (gxDeltaEntry lam a b) ?_ ?_
  · simp only [succAbove_nat, del2_nat, Fin.val_last, hr, ↓reduceIte]
    split_ifs <;> omega
  · exact (succAbove_one_val (by omega) s).trans (del2_one_last_val (by omega) s).symm

theorem gxMinorC_substPrefix_succ2 {R : Type*} [CommRing R] (k : ℕ) (lam a b : ℕ → R) :
    gxMinorC (k + 2) (by omega) (substPrefix (k + 2) (k + 3) lam)
        (substPrefix (k + 2) (k + 3) a) (substPrefix (k + 2) (k + 3) b) =
      gxMinorE (k + 2) (by omega) lam a b := by
  rw [gxMinorC_def, gxMinorE_def]
  congr 1; ext r s
  have hr := r.isLt
  simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_substPrefix]
  refine congrArg₂ (gxDeltaEntry lam a b) ?_ ?_
  · simp only [succAbove_nat, del2_nat]; split_ifs <;> omega
  · exact (succAbove_zero_val s).trans (del2_zero_last_val s).symm

theorem gxMinorD_substPrefix_succ2 {R : Type*} [CommRing R] (k : ℕ) (lam a b : ℕ → R) :
    gxMinorD (k + 2) (by omega) (substPrefix (k + 2) (k + 3) lam)
        (substPrefix (k + 2) (k + 3) a) (substPrefix (k + 2) (k + 3) b) =
      gxMinorH (k + 2) (by omega) lam a b := by
  rw [gxMinorD_def, gxMinorH_def]
  congr 1; ext r s
  have hr := r.isLt
  simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_substPrefix]
  refine congrArg₂ (gxDeltaEntry lam a b) ?_ ?_
  · simp only [succAbove_nat, del2_nat]; split_ifs <;> omega
  · exact (succAbove_one_val (by omega) s).trans (del2_one_last_val (by omega) s).symm

theorem gxDelta_substPrefix_succ {R : Type*} [CommRing R] (k : ℕ) (lam a b : ℕ → R) :
    gxDelta (k + 3) (substPrefix (k + 2) (k + 3) lam)
        (substPrefix (k + 2) (k + 3) a) (substPrefix (k + 2) (k + 3) b) =
      gxDeltaDel11 (k + 3) lam a b ⟨k + 2, by omega⟩ (Fin.last (k + 3)) := by
  rw [gxDelta_def, gxDeltaDel11_def]
  congr 1; ext r s
  have hr := r.isLt; have hs := s.isLt
  simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_substPrefix]
  refine congrArg₂ (gxDeltaEntry lam a b) ?_ ?_
  · simp only [succAbove_nat]; split_ifs <;> omega
  · simp only [succAbove_nat, Fin.val_last, hs, ↓reduceIte]

theorem gxDetSigma_substPrefix_succ (k : ℕ) (lam a b : ℕ → ℝ) :
    gxDetSigma k (substPrefix (k + 2) (k + 3) lam) (substPrefix (k + 2) (k + 3) a)
        (substPrefix (k + 2) (k + 3) b) =
      (lam (k + 1) *
        (gxMinorA (k + 1) lam a b * gxMinorB (k + 2) (by omega) lam a b -
          gxMinorA (k + 2) lam a b * gxMinorB (k + 1) (by omega) lam a b) *
        (gxMinorE (k + 2) (by omega) lam a b * gxMinorD (k + 3) (by omega) lam a b -
          gxMinorC (k + 3) (by omega) lam a b * gxMinorH (k + 2) (by omega) lam a b)) /
      (lam (k + 3) *
        (gxMinorA (k + 1) lam a b * gxMinorH (k + 2) (by omega) lam a b -
          gxMinorB (k + 1) (by omega) lam a b * gxMinorE (k + 2) (by omega) lam a b) *
        (gxMinorA (k + 2) lam a b * gxMinorD (k + 3) (by omega) lam a b -
          gxMinorC (k + 3) (by omega) lam a b * gxMinorB (k + 2) (by omega) lam a b)) := by
  rw [gxDetSigma_def]
  have hlam1 : substPrefix (k + 2) (k + 3) lam (k + 1) = lam (k + 1) := by simp [substPrefix_def]
  have hlam3 : substPrefix (k + 2) (k + 3) lam (k + 2) = lam (k + 3) := by simp [substPrefix_def]
  rw [hlam1, hlam3,
    gxMinorA_substPrefix_of_le (k + 1) (k + 2) (k + 3) (by omega),
    gxMinorB_substPrefix_of_le (k + 1) (k + 2) (k + 3) (by omega) (by omega),
    gxMinorA_substPrefix_of_le (k + 2) (k + 2) (k + 3) (by omega),
    gxMinorB_substPrefix_of_le (k + 2) (k + 2) (k + 3) (by omega) (by omega),
    gxMinorC_substPrefix_succ2, gxMinorD_substPrefix_succ2,
    gxMinorA_substPrefix_succ (k + 1), gxMinorB_substPrefix_succ (k + 1),
    mul_comm (gxMinorE (k + 2) _ lam a b) (gxMinorB (k + 1) _ lam a b),
    mul_comm (gxMinorB (k + 2) _ lam a b) (gxMinorC (k + 3) _ lam a b)]

/-- Nondegeneracy predicate for the `N`-fold Bäcklund hierarchy up to index `N`:
every strictly increasing sub-tuple `(f 0, ..., f m)` inside `{0, ..., N}` satisfies the
algebraic and determinantal nonvanishing conditions needed throughout Theorems 1 and 2. -/
def IsGXNBacklundNondeg (N : ℕ) (lam a b : ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) (f : ℕ → ℕ), m ≤ N →
    (∀ i₁ i₂, i₁ < i₂ → i₂ ≤ m → f i₁ < f i₂) → (∀ i ≤ m, f i ≤ N) →
    let lam' := lam ∘ f
    let a' := a ∘ f
    let b' := b ∘ f
    lam' m ≠ 0 ∧ b' m ≠ 0 ∧
      gxMinorB (m + 1) (by omega) lam' a' b' ≠ 0 ∧
      gxMinorB (m + 1) (by omega) lam' a' b' ^ 2 - gxMinorA (m + 1) lam' a' b' ^ 2 ≠ 0 ∧
      gxDelta (m + 1) lam' a' b' ≠ 0 ∧
      gxDeltaDel22 (m + 1) lam' a' b' ⟨m + 1, by omega⟩ (Fin.last (m + 2))
        (0 : Fin (m + 3)) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) ≠ 0 ∧
      (∀ hm1 : 1 ≤ m,
        gxMinorA m lam' a' b' * gxMinorB (m + 1) (by omega) lam' a' b' -
          gxMinorB m hm1 lam' a' b' * gxMinorA (m + 1) lam' a' b' ≠ 0)

theorem isGXNBacklundNondeg_def (N : ℕ) (lam a b : ℕ → ℝ) :
    IsGXNBacklundNondeg N lam a b ↔
      ∀ (m : ℕ) (f : ℕ → ℕ), m ≤ N →
        (∀ i₁ i₂, i₁ < i₂ → i₂ ≤ m → f i₁ < f i₂) → (∀ i ≤ m, f i ≤ N) →
        let lam' := lam ∘ f
        let a' := a ∘ f
        let b' := b ∘ f
        lam' m ≠ 0 ∧ b' m ≠ 0 ∧
          gxMinorB (m + 1) (by omega) lam' a' b' ≠ 0 ∧
          gxMinorB (m + 1) (by omega) lam' a' b' ^ 2 - gxMinorA (m + 1) lam' a' b' ^ 2 ≠ 0 ∧
          gxDelta (m + 1) lam' a' b' ≠ 0 ∧
          gxDeltaDel22 (m + 1) lam' a' b' ⟨m + 1, by omega⟩ (Fin.last (m + 2))
            (0 : Fin (m + 3)) ⟨1, by omega⟩
            (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
            (Fin.lt_def.mpr Nat.zero_lt_one) ≠ 0 ∧
          (∀ hm1 : 1 ≤ m,
            gxMinorA m lam' a' b' * gxMinorB (m + 1) (by omega) lam' a' b' -
              gxMinorB m hm1 lam' a' b' * gxMinorA (m + 1) lam' a' b' ≠ 0) := by
  rfl

theorem isGXNBacklundNondeg_mono {M N : ℕ} (hMN : M ≤ N) {lam a b : ℕ → ℝ}
    (hnd : IsGXNBacklundNondeg N lam a b) : IsGXNBacklundNondeg M lam a b := by
  rw [isGXNBacklundNondeg_def] at hnd ⊢
  intro m f hm hf_mono hf_le
  exact hnd m f (le_trans hm hMN) hf_mono (fun i hi ↦ le_trans (hf_le i hi) hMN)

theorem isGXNBacklundNondeg_substPrefix (n j N : ℕ) (hnj : n ≤ j) (hjN : j ≤ N)
    {lam a b : ℕ → ℝ} (hnd : IsGXNBacklundNondeg N lam a b) :
    IsGXNBacklundNondeg n (substPrefix n j lam) (substPrefix n j a) (substPrefix n j b) := by
  rw [isGXNBacklundNondeg_def] at hnd ⊢
  intro m f hm hf_mono hf_le
  let g : ℕ → ℕ := fun i ↦ if f i < n then f i else j
  have hg_mono : ∀ i₁ i₂, i₁ < i₂ → i₂ ≤ m → g i₁ < g i₂ := by
    intro i₁ i₂ h12 h2m
    have hlt := hf_mono i₁ i₂ h12 h2m
    have hle := hf_le i₂ h2m
    dsimp only [g]; split_ifs <;> omega
  have hg_le : ∀ i ≤ m, g i ≤ N := by
    intro i hi; have hle := hf_le i hi; dsimp only [g]; split_ifs <;> omega
  have hagree : ∀ i < m + 1,
      (substPrefix n j lam ∘ f) i = (lam ∘ g) i ∧
      (substPrefix n j a ∘ f) i = (a ∘ g) i ∧
      (substPrefix n j b ∘ f) i = (b ∘ g) i := by
    intro i _
    by_cases hfi : f i < n <;> simp [Function.comp_apply, substPrefix_def, g, hfi]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hnd m g (le_trans hm (le_trans hnj hjN)) hg_mono hg_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [(hagree m (by omega)).1]
  · rwa [(hagree m (by omega)).2.2]
  · rwa [gxMinorB_congr (m + 1) (by omega) hagree]
  · rwa [gxMinorB_congr (m + 1) (by omega) hagree, gxMinorA_congr (m + 1) hagree]
  · rwa [gxDelta_congr (m + 1) hagree]
  · rwa [gxDeltaDel22_congr (m + 1) hagree]
  · intro hm1
    have hagree' : ∀ i < m, (substPrefix n j lam ∘ f) i = (lam ∘ g) i ∧
        (substPrefix n j a ∘ f) i = (a ∘ g) i ∧ (substPrefix n j b ∘ f) i = (b ∘ g) i :=
      fun i hi ↦ hagree i (by omega)
    rw [gxMinorA_congr m hagree', gxMinorB_congr m hm1 hagree',
      gxMinorA_congr (m + 1) hagree, gxMinorB_congr (m + 1) (by omega) hagree]
    exact h7 hm1

/-- Explicit integer non-vacuity witness for `IsGXNBacklundNondeg 3`:
`λ_i = i + 1`, `a = [0, 2, 3, 4]`, `b_i = i^2 + i + 1` (`[1, 3, 7, 13]`). -/
theorem isGXNBacklundNondeg_three_witness :
    IsGXNBacklundNondeg 3 (fun i ↦ ((i + 1 : ℕ) : ℝ))
      (fun i ↦ if i = 0 then (0 : ℝ) else ((i + 1 : ℕ) : ℝ))
      (fun i ↦ ((i ^ 2 + i + 1 : ℕ) : ℝ)) := by
  rw [isGXNBacklundNondeg_def]
  intro m f hm hf_mono hf_le
  dsimp only
  have hm_lt : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_lt with rfl | rfl | rfl | rfl
  · have hf0 : f 0 ≤ 3 := hf_le 0 (le_refl 0)
    have hDel1 : gxDeltaDel22 1 ((fun i ↦ ((i + 1 : ℕ) : ℝ)) ∘ f)
        ((fun i ↦ if i = 0 then (0 : ℝ) else ((i + 1 : ℕ) : ℝ)) ∘ f)
        ((fun i ↦ ((i ^ 2 + i + 1 : ℕ) : ℝ)) ∘ f)
        ⟨1, by omega⟩ (Fin.last 2) (0 : Fin 3) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) =
        (((f 0 + 1 : ℕ) : ℝ) * ((f 0 ^ 2 + f 0 + 1 : ℕ) : ℝ)) := by
      rw [gxDeltaDel22_def, Matrix.det_fin_one, Matrix.submatrix_apply, gxDeltaMat_apply,
        gxDeltaEntry_def, del2_apply, del2_apply]
      simp [Fin.succAbove, Fin.pred]
    rw [gxMinorB_one_eq, gxMinorA_one_eq, gxDelta_one, hDel1]
    simp only [Function.comp_apply]
    have h0 : f 0 = 0 ∨ f 0 = 1 ∨ f 0 = 2 ∨ f 0 = 3 := by omega
    rcases h0 with h | h | h | h <;> simp [h] <;> norm_num
  · have hf0 := hf_le 0 (by omega); have hf1 := hf_le 1 (by omega)
    have hf01 := hf_mono 0 1 (by omega) (by omega)
    have hDel2 : gxDeltaDel22 2 ((fun i ↦ ((i + 1 : ℕ) : ℝ)) ∘ f)
        ((fun i ↦ if i = 0 then (0 : ℝ) else ((i + 1 : ℕ) : ℝ)) ∘ f)
        ((fun i ↦ ((i ^ 2 + i + 1 : ℕ) : ℝ)) ∘ f)
        ⟨2, by omega⟩ (Fin.last 3) (0 : Fin 4) ⟨1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (Fin.lt_def.mpr Nat.zero_lt_one) =
        ((f 0 + 1 : ℕ) : ℝ) * ((f 1 + 1 : ℕ) : ℝ) *
          (((f 1 + 1 : ℕ) : ℝ) * ((f 0 ^ 2 + f 0 + 1 : ℕ) : ℝ) -
            ((f 0 + 1 : ℕ) : ℝ) * ((f 1 ^ 2 + f 1 + 1 : ℕ) : ℝ)) := by
      rw [gxDeltaDel22_def, Matrix.det_fin_two]
      simp [gxDeltaMat_apply, gxDeltaEntry_def, del2_nat]; ring
    simp only [Nat.reduceAdd]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun hm1 ↦ ?_⟩
    · simp only [Function.comp_apply]; positivity
    · simp only [Function.comp_apply]; positivity
    · rw [gxMinorB_two_eq]; simp only [Function.comp_apply]
      rcases (by omega : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 0 ∧ f 1 = 3) ∨
        (f 0 = 1 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 3) ∨ (f 0 = 2 ∧ f 1 = 3)) with
        ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        simp [h0, h1] <;> norm_num
    · rw [gxMinorB_two_eq, gxMinorA_two_eq]; simp only [Function.comp_apply]
      rcases (by omega : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 0 ∧ f 1 = 3) ∨
        (f 0 = 1 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 3) ∨ (f 0 = 2 ∧ f 1 = 3)) with
        ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        simp [h0, h1] <;> norm_num
    · rw [gxDelta_two]; simp only [Function.comp_apply]
      rcases (by omega : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 0 ∧ f 1 = 3) ∨
        (f 0 = 1 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 3) ∨ (f 0 = 2 ∧ f 1 = 3)) with
        ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        simp [h0, h1] <;> norm_num
    · rw [hDel2]
      rcases (by omega : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 0 ∧ f 1 = 3) ∨
        (f 0 = 1 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 3) ∨ (f 0 = 2 ∧ f 1 = 3)) with
        ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        simp [h0, h1] <;> norm_num
    · rw [gxMinorA_one_eq, gxMinorB_one_eq, gxMinorA_two_eq, gxMinorB_two_eq]
      simp only [Function.comp_apply]
      rcases (by omega : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 0 ∧ f 1 = 2) ∨ (f 0 = 0 ∧ f 1 = 3) ∨
        (f 0 = 1 ∧ f 1 = 2) ∨ (f 0 = 1 ∧ f 1 = 3) ∨ (f 0 = 2 ∧ f 1 = 3)) with
        ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        simp [h0, h1] <;> norm_num
  · have hf0 := hf_le 0 (by omega); have hf1 := hf_le 1 (by omega); have hf2 := hf_le 2 (by omega)
    have hf01 := hf_mono 0 1 (by omega) (by omega); have hf12 := hf_mono 1 2 (by omega) (by omega)
    simp only [Nat.reduceAdd]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun hm1 ↦ ?_⟩
    · simp only [Function.comp_apply]; positivity
    · simp only [Function.comp_apply]; positivity
    · rw [gxMinorB_def, Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove,
        Function.comp_apply]
      rcases (by omega : (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2) ∨ (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 3) ∨
        (f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 3) ∨ (f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 3)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1, h2] <;> norm_num
    · rw [gxMinorB_def, gxMinorA_def, Matrix.det_fin_three, Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove,
        Function.comp_apply]
      rcases (by omega : (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2) ∨ (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 3) ∨
        (f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 3) ∨ (f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 3)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1, h2] <;> norm_num
    · rw [gxDelta_def, Matrix.det_fin_three]
      simp only [gxDeltaMat_apply, gxDeltaEntry_def, Function.comp_apply]
      rcases (by omega : (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2) ∨ (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 3) ∨
        (f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 3) ∨ (f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 3)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1, h2] <;> norm_num
    · rw [gxDeltaDel22_def, Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_def, del2_apply,
        Fin.succAbove, Fin.pred, Function.comp_apply]
      rcases (by omega : (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2) ∨ (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 3) ∨
        (f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 3) ∨ (f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 3)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1, h2] <;> norm_num
    · rw [gxMinorA_two_eq, gxMinorB_two_eq, gxMinorA_def, gxMinorB_def,
        Matrix.det_fin_three, Matrix.det_fin_three]
      simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove,
        Function.comp_apply]
      rcases (by omega : (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2) ∨ (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 3) ∨
        (f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 3) ∨ (f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 3)) with
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1, h2] <;> norm_num
  · have hf01 := hf_mono 0 1 (by omega) (by omega); have hf12 := hf_mono 1 2 (by omega) (by omega)
    have hf23 := hf_mono 2 3 (by omega) (by omega); have hf3 := hf_le 3 (by omega)
    have h0123 : f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2 ∧ f 3 = 3 := by omega
    have hagree : ∀ i < 4,
        ((fun k ↦ ((k + 1 : ℕ) : ℝ)) ∘ f) i = ((i + 1 : ℕ) : ℝ) ∧
        ((fun k ↦ if k = 0 then (0 : ℝ) else ((k + 1 : ℕ) : ℝ)) ∘ f) i =
          (if i = 0 then (0 : ℝ) else ((i + 1 : ℕ) : ℝ)) ∧
        ((fun k ↦ ((k ^ 2 + k + 1 : ℕ) : ℝ)) ∘ f) i = ((i ^ 2 + i + 1 : ℕ) : ℝ) := by
      intro i hi
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi' with rfl | rfl | rfl | rfl <;>
        simp [Function.comp_apply, h0123.1, h0123.2.1, h0123.2.2.1, h0123.2.2.2] <;> norm_num
    simp only [Nat.reduceAdd]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun hm1 ↦ ?_⟩
    · rw [(hagree 3 (by omega)).1]; norm_num
    · rw [(hagree 3 (by omega)).2.2]; norm_num
    · rw [gxMinorB_congr 4 (by omega) hagree, gxMinorB_def,
        Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove,
        Matrix.det_fin_three]
      norm_num
    · rw [gxMinorB_congr 4 (by omega) hagree, gxMinorA_congr 4 hagree,
        gxMinorB_def, gxMinorA_def, Matrix.det_succ_row_zero, Matrix.det_succ_row_zero,
        Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove,
        Matrix.det_fin_three]
      norm_num
    · rw [gxDelta_congr 4 hagree, gxDelta_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove,
        Matrix.det_fin_three]
      norm_num
    · rw [gxDeltaDel22_congr 4 hagree, gxDeltaDel22_def, Matrix.det_succ_row_zero,
        Fin.sum_univ_four]
      simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_def, Matrix.det_fin_three,
        del2_nat, Fin.val_last, Fin.succAbove]
      norm_num
    · rw [gxMinorA_congr 3 (fun i hi ↦ hagree i (by omega)),
        gxMinorB_congr 3 hm1 (fun i hi ↦ hagree i (by omega)),
        gxMinorA_congr 4 hagree, gxMinorB_congr 4 (by omega) hagree]
      let l0 : ℕ → ℝ := fun i ↦ ((i + 1 : ℕ) : ℝ)
      let a0 : ℕ → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else ((i + 1 : ℕ) : ℝ)
      let b0 : ℕ → ℝ := fun i ↦ ((i ^ 2 + i + 1 : ℕ) : ℝ)
      have hA3 : gxMinorA 3 l0 a0 b0 = 18 := by
        rw [gxMinorA_def, Matrix.det_fin_three]
        simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove, l0,
          a0, b0]
        norm_num
      have hB3 : gxMinorB 3 hm1 l0 a0 b0 = -20 := by
        rw [gxMinorB_def, Matrix.det_fin_three]
        simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove, l0,
          a0, b0]
        norm_num
      have hA4 : gxMinorA 4 l0 a0 b0 = -96 := by
        rw [gxMinorA_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
        simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove,
          Matrix.det_fin_three, l0, a0, b0]
        norm_num
      have hB4 : gxMinorB 4 (by omega) l0 a0 b0 = -38 := by
        rw [gxMinorB_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
        simp only [Matrix.submatrix_apply, gxDeltaMat_apply, gxDeltaEntry_def, Fin.succAbove,
          Matrix.det_fin_three, l0, a0, b0]
        norm_num
      change gxMinorA 3 l0 a0 b0 * gxMinorB 4 (by omega) l0 a0 b0 -
        gxMinorB 3 hm1 l0 a0 b0 * gxMinorA 4 l0 a0 b0 ≠ 0
      rw [hA3, hB3, hA4, hB4]
      norm_num

private lemma gxMinor_M33_eq {R : Type*} [CommRing R] (k : ℕ) (lam a b : ℕ → R) :
    ((gxDeltaMat (k + 5) lam a b).submatrix
      (del2 ⟨k + 2, by omega⟩ (Fin.last (k + 4))
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))
      (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)) |>.submatrix
        (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
        (del2 (0 : Fin (k + 3)) (Fin.last (k + 2))
          (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)))).det =
      (∏ i : Fin (k + 1), lam (i : ℕ) ^ 2) * gxDelta (k + 1) lam a b := by
  let w : Fin (k + 1) → R := fun r ↦ lam (r : ℕ) ^ 2
  have hrow : ∀ r : Fin (k + 1),
      ((del2 ⟨k + 2, by omega⟩ (Fin.last (k + 4))
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
        (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)) r) :
          Fin (k + 5)) : ℕ) = (r : ℕ) := by
    intro r
    have hr := r.isLt
    simp only [del2_nat, Fin.val_last]
    split_ifs <;> omega
  have hcol : ∀ s : Fin (k + 1),
      ((del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)
        (del2 (0 : Fin (k + 3)) (Fin.last (k + 2))
          (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)) s) : Fin (k + 5)) : ℕ) =
        (s : ℕ) + 3 := by
    intro s
    have hs := s.isLt
    set t := del2 (0 : Fin (k + 3)) (Fin.last (k + 2))
      (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)) s
    have ht : (t : ℕ) = (s : ℕ) + 1 := by
      dsimp only [t]; rw [del2_nat, Fin.val_zero, Fin.val_last]; split_ifs <;> omega
    rw [del2_nat]
    simp only [Fin.val_zero, ht]
    split_ifs <;> omega
  have hmat : ((gxDeltaMat (k + 5) lam a b).submatrix
      (del2 ⟨k + 2, by omega⟩ (Fin.last (k + 4))
        (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))
      (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)) |>.submatrix
        (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
        (del2 (0 : Fin (k + 3)) (Fin.last (k + 2))
          (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)))) =
      Matrix.of fun r s ↦ w r * gxDeltaMat (k + 1) lam a b r s := by
    ext r s
    simp only [Matrix.submatrix_apply, gxDeltaMat_apply, Matrix.of_apply, w]
    rw [hrow r, hcol s, gxDeltaEntry_add_three]
  rw [hmat, Matrix.det_mul_column, gxDelta_def]

private lemma theorem1_step_sigma_den_ne_zero (k : ℕ) (lam a b : ℕ → ℝ)
    (hlam_prod : (∏ i : Fin (k + 1), lam (i : ℕ) ^ 2) ≠ 0)
    (hlamN : lam (k + 2) ≠ 0)
    (hAD_Nm1 : gxMinorA (k + 1) lam a b * gxMinorD (k + 2) (by omega) lam a b -
      gxMinorC (k + 2) (by omega) lam a b * gxMinorB (k + 1) (by omega) lam a b ≠ 0)
    (hAB_BA : gxMinorA (k + 2) lam a b * gxMinorB (k + 3) (by omega) lam a b -
      gxMinorB (k + 2) (by omega) lam a b * gxMinorA (k + 3) lam a b ≠ 0)
    (hDelNm2 : gxDelta (k + 1) lam a b ≠ 0)
    (hDelN : gxDelta (k + 3) lam a b ≠ 0)
    (hDel22_Nm1N : gxDeltaDel22 (k + 1) lam a b ⟨k + 1, by omega⟩ (Fin.last (k + 2))
      (0 : Fin (k + 3)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) ≠ 0)
    (hDel22_Np1 : gxDeltaDel22 (k + 3) lam a b ⟨k + 3, by omega⟩ (Fin.last (k + 4))
      (0 : Fin (k + 5)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) ≠ 0) :
    lam (k + 2) - lam (k + 1) * gxDetSigma k lam a b ≠ 0 := by
  rw [gxDetSigma_def]
  set pLam := ∏ i : Fin (k + 1), lam (i : ℕ) ^ 2
  set A_Nm2 := gxMinorA (k + 1) lam a b
  set B_Nm2 := gxMinorB (k + 1) (by omega) lam a b
  set A_Nm1 := gxMinorA (k + 2) lam a b
  set B_Nm1 := gxMinorB (k + 2) (by omega) lam a b
  set C_Nm1 := gxMinorC (k + 2) (by omega) lam a b
  set D_Nm1 := gxMinorD (k + 2) (by omega) lam a b
  set A_N := gxMinorA (k + 3) lam a b
  set B_N := gxMinorB (k + 3) (by omega) lam a b
  set M_DelNm1 := gxDelta (k + 2) lam a b
  set M_N_Np1 := gxDeltaDel11 (k + 2) lam a b ⟨k + 1, by omega⟩ (Fin.last (k + 2))
  set M_Nm1N12 := gxDeltaDel22 (k + 1) lam a b ⟨k + 1, by omega⟩ (Fin.last (k + 2))
    (0 : Fin (k + 3)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) (Fin.lt_def.mpr Nat.zero_lt_one)
  set M_N12 := gxDeltaDel22 (k + 2) lam a b ⟨k + 2, by omega⟩ (Fin.last (k + 3))
    (0 : Fin (k + 4)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) (Fin.lt_def.mpr Nat.zero_lt_one)
  set M_Nm1Np112 := gxDeltaDel22 (k + 2) lam a b ⟨k + 1, by omega⟩ (Fin.last (k + 3))
    (0 : Fin (k + 4)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) (Fin.lt_def.mpr Nat.zero_lt_one)
  set M_Np1p2_12 := gxDeltaDel22 (k + 3) lam a b ⟨k + 3, by omega⟩ (Fin.last (k + 4))
    (0 : Fin (k + 5)) ⟨1, by omega⟩
    (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)) (Fin.lt_def.mpr Nat.zero_lt_one)
  set M_33 := ((gxDeltaMat (k + 5) lam a b).submatrix
    (del2 ⟨k + 2, by omega⟩ (Fin.last (k + 4))
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega)))
    (del2 (0 : Fin (k + 5)) ⟨1, by omega⟩ (Fin.lt_def.mpr Nat.zero_lt_one)) |>.submatrix
      (del2 ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega)))
      (del2 (0 : Fin (k + 3)) (Fin.last (k + 2))
        (Fin.lt_def.mpr (by rw [Fin.val_zero, Fin.val_last]; omega)))).det
  have hplu1 : A_Nm1 * B_N - A_N * B_Nm1 = gxDelta (k + 3) lam a b * M_N12 :=
    appendix_plu2_1 (k + 1) lam a b
  have hplu2 : C_Nm1 * B_N - A_N * D_Nm1 = gxDelta (k + 3) lam a b * M_Nm1Np112 :=
    appendix_plu2_2 (k + 1) lam a b
  have hplu1_prev : A_Nm2 * B_Nm1 - A_Nm1 * B_Nm2 = M_DelNm1 * M_Nm1N12 :=
    appendix_plu2_1 k lam a b
  have hplu3_prev : A_Nm2 * D_Nm1 - C_Nm1 * B_Nm2 = M_N_Np1 * M_Nm1N12 :=
    appendix_plu2_3 k lam a b
  have hR4 := appendix_jac2_R4 k lam a b
  rw [← appendix_jac2_33_eq k lam a b] at hR4
  have hDel33 : M_33 ≠ 0 := by
    rw [show M_33 = pLam * gxDelta (k + 1) lam a b from gxMinor_M33_eq k lam a b]
    exact mul_ne_zero hlam_prod hDelNm2
  set R4_in := lam (k + 2) ^ 2 * M_N_Np1 * M_N12 - lam (k + 1) ^ 2 * M_DelNm1 * M_Nm1Np112
  have hR4_in_ne : R4_in ≠ 0 := by
    intro h0
    have hzero : M_Np1p2_12 * M_33 = 0 := by linear_combination -hR4 + pLam * h0
    exact mul_ne_zero hDel22_Np1 hDel33 hzero
  set R2 := lam (k + 2) ^ 2 * (A_Nm2 * D_Nm1 - C_Nm1 * B_Nm2) * (A_Nm1 * B_N - A_N * B_Nm1) -
    lam (k + 1) ^ 2 * (C_Nm1 * B_N - A_N * D_Nm1) * (A_Nm2 * B_Nm1 - A_Nm1 * B_Nm2)
  have hR2_eq : R2 = gxDelta (k + 3) lam a b * M_Nm1N12 * R4_in := by
    dsimp only [R2, R4_in]
    linear_combination
      (lam (k + 2) ^ 2 * M_N_Np1 * M_Nm1N12) * hplu1 +
      (lam (k + 2) ^ 2 * (A_Nm1 * B_N - A_N * B_Nm1)) * hplu3_prev -
      (lam (k + 1) ^ 2 * M_DelNm1 * M_Nm1N12) * hplu2 -
      (lam (k + 1) ^ 2 * (C_Nm1 * B_N - A_N * D_Nm1)) * hplu1_prev
  have hR2_ne : R2 ≠ 0 := by
    rw [hR2_eq]; exact mul_ne_zero (mul_ne_zero hDelN hDel22_Nm1N) hR4_in_ne
  have hAB_BA' : A_Nm1 * B_N - B_Nm1 * A_N ≠ 0 := hAB_BA
  set S_den := lam (k + 2) * (A_Nm2 * D_Nm1 - C_Nm1 * B_Nm2) * (A_Nm1 * B_N - B_Nm1 * A_N)
  have hS_den_ne : S_den ≠ 0 := mul_ne_zero (mul_ne_zero hlamN hAD_Nm1) hAB_BA'
  have heq : lam (k + 2) - lam (k + 1) *
      ((lam (k + 1) * (A_Nm2 * B_Nm1 - A_Nm1 * B_Nm2) * (C_Nm1 * B_N - A_N * D_Nm1)) / S_den) =
      R2 / S_den := by
    rw [mul_div_assoc', eq_div_iff hS_den_ne, sub_mul, div_mul_cancel₀ _ hS_den_ne]
    dsimp only [R2, S_den]; ring
  change lam (k + 2) - lam (k + 1) *
    ((lam (k + 1) * (A_Nm2 * B_Nm1 - A_Nm1 * B_Nm2) * (C_Nm1 * B_N - A_N * D_Nm1)) / S_den) ≠ 0
  rw [heq]
  exact div_ne_zero hR2_ne hS_den_ne

private lemma minor_ratio_sq_sub_one_ne_zero {A B : ℝ} (hB : B ≠ 0) (hBA : B ^ 2 - A ^ 2 ≠ 0) :
    (A / B) ^ 2 - 1 ≠ 0 := by
  rw [div_pow, div_sub_one (pow_ne_zero 2 hB)]
  exact div_ne_zero (fun h ↦ hBA (by linear_combination -h)) (pow_ne_zero 2 hB)

private lemma gxASeq_sq_sub_one_ne_zero (m : ℕ) (lam a b : ℕ → ℝ)
    (hw0_sq : gxWSeq m lam a b m ^ 2 - 1 ≠ 0)
    (hw1_sq : gxWSeq (m + 1) lam a b (m + 1) ^ 2 - 1 ≠ 0)
    (hadd : gxASeq (m + 1) lam a b (m + 1) + gxWSeq m lam a b m ≠ 0) :
    gxASeq (m + 1) lam a b (m + 1) ^ 2 - 1 ≠ 0 := by
  have hw10 := gxWSeq_succ_sub_ne_zero m lam a b (m + 1) hw0_sq hadd
  rw [gxASeq_eq_wRatio m lam a b (m + 1) hw0_sq hadd]
  set w0 := gxWSeq m lam a b m; set w1 := gxWSeq (m + 1) lam a b (m + 1)
  have heq : ((1 - w0 * w1) / (w1 - w0)) ^ 2 - 1 =
      ((w0 ^ 2 - 1) * (w1 ^ 2 - 1)) / (w1 - w0) ^ 2 := by
    field_simp [hw10]; ring
  rw [heq]
  exact div_ne_zero (mul_ne_zero hw0_sq hw1_sq) (pow_ne_zero 2 hw10)

private lemma wRatio_sub_ne_zero' {w0 w1 w2 : ℝ}
    (hw0 : 1 - w0 ^ 2 ≠ 0) (hw10 : w1 - w0 ≠ 0) (hw20 : w2 - w0 ≠ 0) (hw12 : w1 - w2 ≠ 0) :
    (1 - w0 * w2) / (w2 - w0) - (1 - w0 * w1) / (w1 - w0) ≠ 0 := by
  have heq : (1 - w0 * w2) / (w2 - w0) - (1 - w0 * w1) / (w1 - w0) =
      ((1 - w0 ^ 2) * (w1 - w2)) / ((w2 - w0) * (w1 - w0)) := by
    field_simp [hw20, hw10]; ring
  rw [heq]
  exact div_ne_zero (mul_ne_zero hw0 hw12) (mul_ne_zero hw20 hw10)

private lemma div_sub_div_ne_zero'' {a b c d : ℝ}
    (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d - b * c ≠ 0) : a / b - c / d ≠ 0 := by
  intro h0
  apply h
  rw [div_sub_div _ _ hb hd, div_eq_zero_iff] at h0
  linear_combination h0.resolve_right (mul_ne_zero hb hd)

private lemma gxASeq_succ_diff_ne_zero (M : ℕ) (lam a b : ℕ → ℝ)
    (hw0_sq : gxWSeq M lam a b M ^ 2 - 1 ≠ 0)
    (hden1 : gxASeq (M + 1) lam a b (M + 1) + gxWSeq M lam a b M ≠ 0)
    (hden2 : gxASeq (M + 1) lam a b (M + 2) + gxWSeq M lam a b M ≠ 0)
    (hw0_eq : gxWSeq M lam a b M = gxMinorA (M + 1) lam a b / gxMinorB (M + 1) (by omega) lam a b)
    (hw1_eq : gxWSeq (M + 1) lam a b (M + 1) =
      gxMinorA (M + 2) lam a b / gxMinorB (M + 2) (by omega) lam a b)
    (hw2_eq : gxWSeq (M + 1) lam a b (M + 2) =
      gxMinorC (M + 2) (by omega) lam a b / gxMinorD (M + 2) (by omega) lam a b)
    (hB0 : gxMinorB (M + 1) (by omega) lam a b ≠ 0)
    (hB1 : gxMinorB (M + 2) (by omega) lam a b ≠ 0)
    (hD1 : gxMinorD (M + 2) (by omega) lam a b ≠ 0)
    (hB0_sq : gxMinorB (M + 1) (by omega) lam a b ^ 2 - gxMinorA (M + 1) lam a b ^ 2 ≠ 0)
    (hAD0 : gxMinorA (M + 1) lam a b * gxMinorD (M + 2) (by omega) lam a b -
      gxMinorB (M + 1) (by omega) lam a b * gxMinorC (M + 2) (by omega) lam a b ≠ 0)
    (hAB0 : gxMinorA (M + 1) lam a b * gxMinorB (M + 2) (by omega) lam a b -
      gxMinorB (M + 1) (by omega) lam a b * gxMinorA (M + 2) lam a b ≠ 0)
    (hDel : gxDelta (M + 3) lam a b ≠ 0)
    (hDel22 : gxDeltaDel22 (M + 1) lam a b ⟨M + 1, by omega⟩ (Fin.last (M + 2))
      (0 : Fin (M + 3)) ⟨1, by omega⟩
      (Fin.lt_def.mpr (by dsimp only; rw [Fin.val_last]; omega))
      (Fin.lt_def.mpr Nat.zero_lt_one) ≠ 0) :
    gxASeq (M + 1) lam a b (M + 2) - gxASeq (M + 1) lam a b (M + 1) ≠ 0 := by
  rw [gxASeq_eq_wRatio M lam a b (M + 2) hw0_sq hden2,
    gxASeq_eq_wRatio M lam a b (M + 1) hw0_sq hden1, hw0_eq, hw1_eq, hw2_eq]
  have hCB : gxMinorC (M + 2) (by omega) lam a b * gxMinorB (M + 2) (by omega) lam a b -
      gxMinorA (M + 2) lam a b * gxMinorD (M + 2) (by omega) lam a b ≠ 0 := by
    rw [appendix_jac_1 (M + 1) lam a b]; exact mul_ne_zero hDel hDel22
  refine wRatio_sub_ne_zero' ?_
    (div_sub_div_ne_zero'' hB1 hB0 fun h ↦ hAB0 (by linear_combination -h))
    (div_sub_div_ne_zero'' hD1 hB0 fun h ↦ hAD0 (by linear_combination -h))
    (div_sub_div_ne_zero'' hB1 hD1 fun h ↦ hCB (by linear_combination -h))
  have h1 := minor_ratio_sq_sub_one_ne_zero hB0 hB0_sq
  exact fun h ↦ h1 (by linear_combination -h)

private lemma gxNBacklund_induction :
    ∀ (n : ℕ) (lam a b : ℕ → ℝ), IsGXNBacklundNondeg n lam a b →
      gxWSeq n lam a b n = gxMinorA (n + 1) lam a b / gxMinorB (n + 1) (by omega) lam a b ∧
        (1 ≤ n → gxASeq n lam a b n + gxWSeq (n - 1) lam a b (n - 1) ≠ 0) ∧
        gxBSeq n lam a b n ≠ 0 ∧
        gxASeq n lam a b n ^ 2 - 1 ≠ 0 ∧
        (∀ k, n = k + 2 → gxSigmaSeq (k + 1) lam a b (k + 2) = gxDetSigma k lam a b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro lam a b hnd
    rcases n with _ | _ | M
    · obtain ⟨_, hb0, _, h1a0, _, _, _⟩ := hnd 0 id (le_refl 0)
        (fun _ _ h _ ↦ h) (fun _ hi ↦ hi)
      simp only [Function.comp_id] at hb0 h1a0
      rw [gxMinorB_one_eq, gxMinorA_one_eq] at h1a0
      have ha0 : a 0 ^ 2 - 1 ≠ 0 := fun h ↦ h1a0 (by linear_combination -h)
      refine ⟨gxWSeq_base_one lam a b, fun h ↦ by omega, ?_, ?_, fun _ h ↦ by omega⟩
      · rw [gxBSeq_zero]; exact hb0
      · rw [gxASeq_zero]; exact ha0
    · obtain ⟨hlam0, hb0, _, h1a0, _, _, _⟩ := hnd 0 id (by omega)
        (fun _ _ h _ ↦ h) (fun _ hi ↦ Nat.le_trans hi (by omega))
      obtain ⟨hlam1, _, hB2, hB2sq, hDel2, hDel22, _⟩ := hnd 1 id (le_refl 1)
        (fun _ _ h _ ↦ h) (fun _ hi ↦ hi)
      simp only [Function.comp_id] at hlam0 hb0 h1a0 hlam1 hB2 hB2sq hDel2 hDel22
      rw [gxMinorB_one_eq, gxMinorA_one_eq] at h1a0
      have ha0 : a 0 ^ 2 - 1 ≠ 0 := fun h ↦ h1a0 (by linear_combination -h)
      have hB2_ne : gxMinorB 2 (by omega) lam a b ≠ 0 := hB2
      rw [gxMinorB_two_eq] at hB2; rw [gxDelta_two] at hDel2
      have hDel22' : lam 0 * lam 1 * (lam 1 * b 0 - lam 0 * b 1) ≠ 0 := by
        convert hDel22 using 1
        rw [gxDeltaDel22_def, Matrix.det_fin_two]
        simp [gxDeltaMat_apply, gxDeltaEntry_def, del2_nat]; ring
      have hd1 : lam 1 * b 0 - lam 0 * b 1 ≠ 0 := fun h ↦ hDel22' (by rw [h, mul_zero])
      obtain ⟨hden1, hw1_eq⟩ := gxWSeq_one_eq lam a b 1 hlam0 hb0 ha0 hDel2 hB2
      have hw1 : gxWSeq 1 lam a b 1 = gxMinorA 2 lam a b / gxMinorB 2 (by omega) lam a b := by
        rw [hw1_eq, gxMinorA_two_eq, gxMinorB_two_eq]
      have hw1_sq : gxWSeq 1 lam a b 1 ^ 2 - 1 ≠ 0 := by
        rw [hw1]; exact minor_ratio_sq_sub_one_ne_zero hB2_ne hB2sq
      have ha1_sq := gxASeq_sq_sub_one_ne_zero 0 lam a b (by rw [gxWSeq_zero]; exact ha0)
        hw1_sq hden1
      refine ⟨hw1, fun _ ↦ hden1, ?_, ha1_sq, fun _ h ↦ by omega⟩
      simp only [gxBSeq_succ, gxBSeq_zero, gxASeq_zero, bianchiB12_def]
      exact div_ne_zero (mul_ne_zero hd1 (gxDarbouxC_ne_zero ha0)) (mul_ne_zero hlam0 hDel2)
    · have hndM := isGXNBacklundNondeg_mono (show M ≤ M + 2 by omega) hnd
      have hndMp1 := isGXNBacklundNondeg_mono (show M + 1 ≤ M + 2 by omega) hnd
      have hndC := isGXNBacklundNondeg_substPrefix (M + 1) (M + 2) (M + 2) (by omega) (by omega) hnd
      obtain ⟨hw0_eq, _, hb0_ne, _, _⟩ := ih M (by omega) lam a b hndM
      obtain ⟨hw1_eq, hden1, hb1_ne, ha1_sq, _⟩ := ih (M + 1) (by omega) lam a b hndMp1
      obtain ⟨hw2_raw, hden2_raw, _, _, _⟩ := ih (M + 1) (by omega) _ _ _ hndC
      have hw2_eq : gxWSeq (M + 1) lam a b (M + 2) =
          gxMinorC (M + 2) (by omega) lam a b / gxMinorD (M + 2) (by omega) lam a b := by
        simpa only [gxWSeq_substPrefix (M + 1) (M + 1) (M + 2) (le_refl _), lt_irrefl, ↓reduceIte,
          gxMinorA_substPrefix_succ, gxMinorB_substPrefix_succ] using hw2_raw
      have hden2 : gxASeq (M + 1) lam a b (M + 2) + gxWSeq M lam a b M ≠ 0 := by
        simpa only [gxASeq_substPrefix (M + 1) (M + 1) (M + 2) (le_refl _), lt_irrefl, ↓reduceIte,
          Nat.add_sub_cancel, gxWSeq_substPrefix M (M + 1) (M + 2) (by omega),
          show M < M + 1 by omega] using hden2_raw (by omega)
      have hden1' : gxASeq (M + 1) lam a b (M + 1) + gxWSeq M lam a b M ≠ 0 := by
        simpa only [Nat.add_sub_cancel] using hden1 (by omega)
      obtain ⟨_, _, hB_Nm1, hBsq_Nm1, _, hDel22_N, _⟩ := hnd M id (by omega)
        (fun _ _ h _ ↦ h) (fun _ hi ↦ Nat.le_trans hi (by omega))
      obtain ⟨hlam_N, _, hB_N, hBsq_N, _, hDel22_M2, hAB_BA⟩ := hnd (M + 1) id (by omega)
        (fun _ _ h _ ↦ h) (fun _ hi ↦ Nat.le_trans hi (by omega))
      obtain ⟨hlam_Np1, _, hB_Np1, hBsq_Np1, hDel_Np1, hDel22_Np1, hAB_Np1⟩ :=
        hnd (M + 2) id (le_refl _) (fun _ _ h _ ↦ h) (fun _ hi ↦ hi)
      obtain ⟨_, _, hD_N, _, _, _, hAD_BC⟩ := hndC (M + 1) id (le_refl _)
        (fun _ _ h _ ↦ h) (fun _ hi ↦ hi)
      simp only [Function.comp_id] at hB_Nm1 hBsq_Nm1 hDel22_N hlam_N hB_N hBsq_N hDel22_M2 hAB_BA
      simp only [Function.comp_id] at hlam_Np1 hB_Np1 hBsq_Np1 hDel_Np1 hDel22_Np1 hAB_Np1
      simp only [Function.comp_id] at hD_N hAD_BC
      rw [gxMinorB_substPrefix_succ] at hD_N
      have hAB_BA' : gxMinorA (M + 1) lam a b * gxMinorB (M + 2) (by omega) lam a b -
          gxMinorB (M + 1) (by omega) lam a b * gxMinorA (M + 2) lam a b ≠ 0 := hAB_BA (by omega)
      have hAB_Np1' : gxMinorA (M + 2) lam a b * gxMinorB (M + 3) (by omega) lam a b -
          gxMinorB (M + 2) (by omega) lam a b * gxMinorA (M + 3) lam a b ≠ 0 := hAB_Np1 (by omega)
      have hAD_BC' : gxMinorA (M + 1) lam a b * gxMinorD (M + 2) (by omega) lam a b -
          gxMinorB (M + 1) (by omega) lam a b * gxMinorC (M + 2) (by omega) lam a b ≠ 0 := by
        have h := hAD_BC (by omega)
        rw [gxMinorA_substPrefix_of_le (M + 1) (M + 1) (M + 2) (le_refl _),
          gxMinorB_substPrefix_of_le (M + 1) (M + 1) (M + 2) (le_refl _) (by omega),
          gxMinorA_substPrefix_succ, gxMinorB_substPrefix_succ] at h
        exact h
      have hw0_sq : gxWSeq M lam a b M ^ 2 - 1 ≠ 0 := by
        rw [hw0_eq]; exact minor_ratio_sq_sub_one_ne_zero hB_Nm1 hBsq_Nm1
      have hw1_sq : gxWSeq (M + 1) lam a b (M + 1) ^ 2 - 1 ≠ 0 := by
        rw [hw1_eq]; exact minor_ratio_sq_sub_one_ne_zero hB_N hBsq_N
      have ha12_diff : gxASeq (M + 1) lam a b (M + 2) - gxASeq (M + 1) lam a b (M + 1) ≠ 0 :=
        gxASeq_succ_diff_ne_zero M lam a b hw0_sq hden1' hden2 hw0_eq hw1_eq hw2_eq
          hB_Nm1 hB_N hD_N hBsq_Nm1 hAD_BC' hAB_BA' hDel_Np1 hDel22_N
      have hsig_eq : gxSigmaSeq (M + 1) lam a b (M + 2) = gxDetSigma M lam a b := by
        rcases M with _ | k
        · obtain ⟨hlam0, hb0, _, h1a0, _, _, _⟩ := hnd 0 id (by omega)
            (fun _ _ h _ ↦ h) (fun _ hi ↦ Nat.le_trans hi (by omega))
          obtain ⟨hlam1, _, _, _, hDel2, hDel22_1, _⟩ := hnd 1 id (by omega)
            (fun _ _ h _ ↦ h) (fun _ hi ↦ Nat.le_trans hi (by omega))
          obtain ⟨hlam2, _, _, _, hDel3, _, _⟩ := hnd 2 id (le_refl 2)
            (fun _ _ h _ ↦ h) (fun _ hi ↦ hi)
          obtain ⟨_, _, _, _, hDel02, _, _⟩ := hnd 1 (fun i ↦ if i = 0 then 0 else 2) (by omega)
            (fun i₁ i₂ h12 h2 ↦ by simp [show i₁ = 0 by omega, show i₂ = 1 by omega])
            (fun i hi ↦ by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp)
          simp only [Function.comp_id] at hlam0 hb0 h1a0 hlam1 hDel2 hDel22_1 hlam2 hDel3
          rw [gxMinorB_one_eq, gxMinorA_one_eq] at h1a0
          have ha0 : a 0 ^ 2 - 1 ≠ 0 := fun h ↦ h1a0 (by linear_combination -h)
          rw [gxDelta_two] at hDel2 hDel02
          have hDel22' : lam 0 * lam 1 * (lam 1 * b 0 - lam 0 * b 1) ≠ 0 := by
            convert hDel22_1 using 1
            rw [gxDeltaDel22_def, Matrix.det_fin_two]
            simp [gxDeltaMat_apply, gxDeltaEntry_def, del2_nat]; ring
          have hd1 : lam 1 * b 0 - lam 0 * b 1 ≠ 0 := fun h ↦ hDel22' (by rw [h, mul_zero])
          exact gxSigmaSeq_base_three lam a b hlam0 hlam1 hlam2 hb0 ha0 hDel2 hDel02 hd1 hDel3
        · have hndD := isGXNBacklundNondeg_substPrefix (k + 2) (k + 3) (k + 3)
            (by omega) (by omega) hnd
          have hndE := isGXNBacklundNondeg_substPrefix (k + 1) (k + 3) (k + 3)
            (by omega) (by omega) hnd
          have hndCk := isGXNBacklundNondeg_substPrefix (k + 1) (k + 2) (k + 3)
            (by omega) (by omega) hnd
          obtain ⟨hwk_eq, _, _, _, _⟩ := ih k (by omega) lam a b
            (isGXNBacklundNondeg_mono (by omega) hnd)
          obtain ⟨hwk1_eq, hden_k1, hbk1_ne, hak1_sq, _⟩ := ih (k + 1) (by omega) lam a b
            (isGXNBacklundNondeg_mono (by omega) hnd)
          obtain ⟨hwk2_raw, hden_k2_raw, _, _, _⟩ := ih (k + 1) (by omega) _ _ _ hndCk
          obtain ⟨hwk3_raw, hden_k3_raw, _, _, _⟩ := ih (k + 1) (by omega) _ _ _ hndE
          obtain ⟨_, _, _, _, hsig_prev_fn⟩ := ih (k + 2) (by omega) lam a b
            (isGXNBacklundNondeg_mono (by omega) hnd)
          obtain ⟨_, _, _, _, hsig_next_fn⟩ := ih (k + 2) (by omega) _ _ _ hndD
          have hwk2_eq : gxWSeq (k + 1) lam a b (k + 2) =
              gxMinorC (k + 2) (by omega) lam a b / gxMinorD (k + 2) (by omega) lam a b := by
            simpa only [gxWSeq_substPrefix (k + 1) (k + 1) (k + 2) (le_refl _), lt_irrefl,
              ↓reduceIte, gxMinorA_substPrefix_succ, gxMinorB_substPrefix_succ] using hwk2_raw
          have hwk3_eq : gxWSeq (k + 1) lam a b (k + 3) =
              gxMinorE (k + 2) (by omega) lam a b / gxMinorH (k + 2) (by omega) lam a b := by
            simpa only [gxWSeq_substPrefix (k + 1) (k + 1) (k + 3) (le_refl _), lt_irrefl,
              ↓reduceIte, gxMinorA_substPrefix_succ2, gxMinorB_substPrefix_succ2] using hwk3_raw
          have hden_k1' : gxASeq (k + 1) lam a b (k + 1) + gxWSeq k lam a b k ≠ 0 := by
            simpa only [Nat.add_sub_cancel] using hden_k1 (by omega)
          have hden_k2 : gxASeq (k + 1) lam a b (k + 2) + gxWSeq k lam a b k ≠ 0 := by
            simpa only [gxASeq_substPrefix (k + 1) (k + 1) (k + 2) (le_refl _), lt_irrefl,
              ↓reduceIte, Nat.add_sub_cancel, gxWSeq_substPrefix k (k + 1) (k + 2) (by omega),
              show k < k + 1 by omega] using hden_k2_raw (by omega)
          have hden_k3 : gxASeq (k + 1) lam a b (k + 3) + gxWSeq k lam a b k ≠ 0 := by
            simpa only [gxASeq_substPrefix (k + 1) (k + 1) (k + 3) (le_refl _), lt_irrefl,
              ↓reduceIte, Nat.add_sub_cancel, gxWSeq_substPrefix k (k + 1) (k + 3) (by omega),
              show k < k + 1 by omega] using hden_k3_raw (by omega)
          have hsig_prev : gxSigmaSeq (k + 1) lam a b (k + 2) = gxDetSigma k lam a b :=
            hsig_prev_fn k rfl
          have hsig_next : gxSigmaSeq (k + 1) lam a b (k + 3) =
              gxDetSigma k (substPrefix (k + 2) (k + 3) lam)
                (substPrefix (k + 2) (k + 3) a) (substPrefix (k + 2) (k + 3) b) := by
            simpa only [gxSigmaSeq_substPrefix (k + 1) (k + 2) (k + 3) (by omega),
              lt_irrefl, ↓reduceIte] using hsig_next_fn k rfl
          obtain ⟨_, _, hB_k, hBsq_k, hDel_k, hDel22_k, _⟩ := hnd k id (by omega)
            (fun _ _ h _ ↦ h) (fun _ hi ↦ Nat.le_trans hi (by omega))
          obtain ⟨hlam_k1, _, hB_k1, _, _, _, hAB_k1⟩ := hnd (k + 1) id (by omega)
            (fun _ _ h _ ↦ h) (fun _ hi ↦ Nat.le_trans hi (by omega))
          obtain ⟨_, _, _, _, hDel_k2, _, _⟩ := hnd (k + 2) id (by omega)
            (fun _ _ h _ ↦ h) (fun _ hi ↦ Nat.le_trans hi (by omega))
          obtain ⟨_, _, hD_k1, _, _, _, hAD_k1⟩ := hndCk (k + 1) id (le_refl _)
            (fun _ _ h _ ↦ h) (fun _ hi ↦ hi)
          obtain ⟨_, _, hH_k1, _, _, _, hAH_k1⟩ := hndE (k + 1) id (le_refl _)
            (fun _ _ h _ ↦ h) (fun _ hi ↦ hi)
          obtain ⟨_, _, _, _, hDelNp1_11, _, _⟩ := hndD (k + 2) id (le_refl _)
            (fun _ _ h _ ↦ h) (fun _ hi ↦ hi)
          simp only [Function.comp_id] at hB_k hBsq_k hDel_k hDel22_k hlam_k1 hB_k1 hAB_k1 hDel_k2
          simp only [Function.comp_id] at hD_k1 hAD_k1 hH_k1 hAH_k1 hDelNp1_11
          rw [gxMinorB_substPrefix_succ] at hD_k1
          rw [gxMinorB_substPrefix_succ2] at hH_k1
          rw [gxDelta_substPrefix_succ] at hDelNp1_11
          have hAB_k1' : gxMinorA (k + 2) lam a b * gxMinorB (k + 1) (by omega) lam a b -
              gxMinorA (k + 1) lam a b * gxMinorB (k + 2) (by omega) lam a b ≠ 0 := by
            have := hAB_k1 (by omega); exact fun h ↦ this (by linear_combination -h)
          have hAD_k1' : gxMinorC (k + 2) (by omega) lam a b * gxMinorB (k + 1) (by omega) lam a b -
              gxMinorA (k + 1) lam a b * gxMinorD (k + 2) (by omega) lam a b ≠ 0 := by
            have h := hAD_k1 (by omega)
            rw [gxMinorA_substPrefix_of_le (k + 1) (k + 1) (k + 2) (le_refl _),
              gxMinorB_substPrefix_of_le (k + 1) (k + 1) (k + 2) (le_refl _) (by omega),
              gxMinorA_substPrefix_succ, gxMinorB_substPrefix_succ] at h
            exact fun h0 ↦ h (by linear_combination -h0)
          have hAH_k1' : gxMinorE (k + 2) (by omega) lam a b * gxMinorB (k + 1) (by omega) lam a b -
              gxMinorA (k + 1) lam a b * gxMinorH (k + 2) (by omega) lam a b ≠ 0 := by
            have h := hAH_k1 (by omega)
            rw [gxMinorA_substPrefix_of_le (k + 1) (k + 1) (k + 3) (le_refl _),
              gxMinorB_substPrefix_of_le (k + 1) (k + 1) (k + 3) (le_refl _) (by omega),
              gxMinorA_substPrefix_succ2, gxMinorB_substPrefix_succ2] at h
            exact fun h0 ↦ h (by linear_combination -h0)
          have hlam_prod : (∏ i : Fin (k + 1), lam (i : ℕ) ^ 2) ≠ 0 := by
            rw [Finset.prod_ne_zero_iff]; intro i _
            obtain ⟨hlami, _, _, _, _, _, _⟩ := hnd (i : ℕ) id (by omega)
              (fun _ _ h _ ↦ h) (fun _ hi ↦ Nat.le_trans hi (by omega))
            exact hlami |> fun h ↦ pow_ne_zero 2 h
          have hwk_sq : gxWSeq k lam a b k ^ 2 - 1 ≠ 0 := by
            rw [hwk_eq]; exact minor_ratio_sq_sub_one_ne_zero hB_k hBsq_k
          have hsig_den : lam (k + 2) - lam (k + 1) * gxSigmaSeq (k + 1) lam a b (k + 2) ≠ 0 := by
            rw [hsig_prev]
            exact theorem1_step_sigma_den_ne_zero k lam a b hlam_prod hlam_N
              (fun h ↦ hAD_k1' (by linear_combination -h)) hAB_BA' hDel_k hDel_k2
              hDel22_k hDel22_M2
          have ha12_k : gxASeq (k + 1) lam a b (k + 2) - gxASeq (k + 1) lam a b (k + 1) ≠ 0 :=
            gxASeq_succ_diff_ne_zero k lam a b hwk_sq hden_k1' hden_k2 hwk_eq hwk1_eq hwk2_eq
              hB_k hB_k1 hD_k1 hBsq_k (fun h ↦ hAD_k1' (by linear_combination -h))
              (fun h ↦ hAB_k1' (by linear_combination -h)) hDel_k2 hDel22_k
          have ha13_k : gxASeq (k + 1) lam a b (k + 3) - gxASeq (k + 1) lam a b (k + 1) ≠ 0 := by
            rw [gxASeq_eq_wRatio k lam a b (k + 3) hwk_sq hden_k3,
              gxASeq_eq_wRatio k lam a b (k + 1) hwk_sq hden_k1', hwk_eq, hwk1_eq, hwk3_eq]
            have hEB : gxMinorE (k + 2) (by omega) lam a b * gxMinorB (k + 2) (by omega) lam a b -
                gxMinorA (k + 2) lam a b * gxMinorH (k + 2) (by omega) lam a b ≠ 0 := by
              rw [appendix_jac_2 (k + 1) lam a b]; exact mul_ne_zero hDelNp1_11 hDel22_k
            refine wRatio_sub_ne_zero' ?_
              (div_sub_div_ne_zero'' hB_k1 hB_k fun h ↦ hAB_k1' (by linear_combination h))
              (div_sub_div_ne_zero'' hH_k1 hB_k fun h ↦ hAH_k1' (by linear_combination h))
              (div_sub_div_ne_zero'' hB_k1 hH_k1 fun h ↦ hEB (by linear_combination -h))
            have h1 := minor_ratio_sq_sub_one_ne_zero hB_k hBsq_k
            exact fun h ↦ h1 (by linear_combination -h)
          have hsig_prev' : gxSigmaSeq (k + 1) lam a b (k + 2) =
              (lam (k + 1) *
                (gxMinorA (k + 1) lam a b * gxMinorB (k + 2) (by omega) lam a b -
                  gxMinorA (k + 2) lam a b * gxMinorB (k + 1) (by omega) lam a b) *
                (gxMinorC (k + 2) (by omega) lam a b * gxMinorB (k + 3) (by omega) lam a b -
                  gxMinorA (k + 3) lam a b * gxMinorD (k + 2) (by omega) lam a b)) /
              (lam (k + 2) *
                (gxMinorA (k + 1) lam a b * gxMinorD (k + 2) (by omega) lam a b -
                  gxMinorC (k + 2) (by omega) lam a b * gxMinorB (k + 1) (by omega) lam a b) *
                (gxMinorA (k + 2) lam a b * gxMinorB (k + 3) (by omega) lam a b -
                  gxMinorA (k + 3) lam a b * gxMinorB (k + 2) (by omega) lam a b)) := by
            rw [hsig_prev, gxDetSigma_def,
              mul_comm (gxMinorB (k + 2) _ lam a b) (gxMinorA (k + 3) lam a b)]
          have hsig_next' : gxSigmaSeq (k + 1) lam a b (k + 3) =
              (lam (k + 1) *
                (gxMinorA (k + 1) lam a b * gxMinorB (k + 2) (by omega) lam a b -
                  gxMinorA (k + 2) lam a b * gxMinorB (k + 1) (by omega) lam a b) *
                (gxMinorE (k + 2) (by omega) lam a b * gxMinorD (k + 3) (by omega) lam a b -
                  gxMinorC (k + 3) (by omega) lam a b * gxMinorH (k + 2) (by omega) lam a b)) /
              (lam (k + 3) *
                (gxMinorA (k + 1) lam a b * gxMinorH (k + 2) (by omega) lam a b -
                  gxMinorB (k + 1) (by omega) lam a b * gxMinorE (k + 2) (by omega) lam a b) *
                (gxMinorA (k + 2) lam a b * gxMinorD (k + 3) (by omega) lam a b -
                  gxMinorC (k + 3) (by omega) lam a b * gxMinorB (k + 2) (by omega) lam a b)) := by
            rw [hsig_next, gxDetSigma_substPrefix_succ]
          rw [gxSigmaSeq_step_ratio (k + 1) (k + 3) lam a b hlam_k1 hak1_sq hbk1_ne
            ha12_k ha13_k hsig_den,
            gxASeq_eq_wRatio k lam a b (k + 1) hwk_sq hden_k1',
            gxASeq_eq_wRatio k lam a b (k + 2) hwk_sq hden_k2,
            gxASeq_eq_wRatio k lam a b (k + 3) hwk_sq hden_k3,
            hwk_eq, hwk1_eq, hwk2_eq, hwk3_eq, hsig_prev', hsig_next']
          exact theorem1_step_sigma k lam a b hlam_prod hlam_N hlam_Np1
            hB_k hB_k1 hD_k1 hH_k1 hAB_k1' hAD_k1' hAH_k1' hBsq_k hAD_BC' hAB_BA' hAB_Np1'
            hDel_k hDel_k2 hDelNp1_11 hDel22_k
      have hsig_comm : gxDetSigma M lam a b =
          (lam (M + 1) * (gxMinorA (M + 1) lam a b * gxMinorB (M + 2) (by omega) lam a b -
              gxMinorA (M + 2) lam a b * gxMinorB (M + 1) (by omega) lam a b) *
            (gxMinorC (M + 2) (by omega) lam a b * gxMinorB (M + 3) (by omega) lam a b -
              gxMinorA (M + 3) lam a b * gxMinorD (M + 2) (by omega) lam a b)) /
          (lam (M + 2) * (gxMinorA (M + 1) lam a b * gxMinorD (M + 2) (by omega) lam a b -
              gxMinorB (M + 1) (by omega) lam a b * gxMinorC (M + 2) (by omega) lam a b) *
            (gxMinorA (M + 2) lam a b * gxMinorB (M + 3) (by omega) lam a b -
              gxMinorB (M + 2) (by omega) lam a b * gxMinorA (M + 3) lam a b)) := by
        rw [gxDetSigma_def, mul_comm (gxMinorC (M + 2) _ lam a b) (gxMinorB (M + 1) _ lam a b)]
      have hdenW : lam (M + 2) * gxSigmaSeq (M + 1) lam a b (M + 2) *
            (gxWSeq (M + 1) lam a b (M + 2) - gxWSeq M lam a b M) +
          lam (M + 1) * (gxWSeq M lam a b M - gxWSeq (M + 1) lam a b (M + 1)) ≠ 0 := by
        rw [hw0_eq, hw1_eq, hw2_eq, hsig_eq, hsig_comm]
        exact theorem1_step_w_den_ne_zero M lam a b hlam_N hlam_Np1 hB_Nm1 hB_N hD_N hB_Np1
          hAD_BC' hAB_BA' hAB_Np1' hDel_Np1 hDel22_N
      have hadd_ne := gxASeq_add_gxWSeq_ne_zero_of_rec M (M + 2) lam a b hlam_N hb1_ne hw0_sq
        hw1_sq hden1' hden2 ha12_diff hdenW
      have hw_next : gxWSeq (M + 2) lam a b (M + 2) =
          gxMinorA (M + 3) lam a b / gxMinorB (M + 3) (by omega) lam a b := by
        rw [gxWSeq_recurrence M (M + 2) lam a b hlam_N hb1_ne hw0_sq hw1_sq
          hden1' hden2 ha12_diff, hw0_eq, hw1_eq, hw2_eq, hsig_eq, hsig_comm]
        exact theorem1_step_w M lam a b hlam_N hlam_Np1 hB_Nm1 hB_N hD_N hB_Np1
          hAD_BC' hAB_BA' hAB_Np1' hDel_Np1 hDel22_N
      have hw_sq_next : gxWSeq (M + 2) lam a b (M + 2) ^ 2 - 1 ≠ 0 := by
        rw [hw_next]; exact minor_ratio_sq_sub_one_ne_zero hB_Np1 hBsq_Np1
      have hb_next : gxBSeq (M + 2) lam a b (M + 2) ≠ 0 := by
        have hlam_prodM : (∏ i : Fin (M + 1), lam (i : ℕ) ^ 2) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]; intro i _
          obtain ⟨hlami, _, _, _, _, _, _⟩ := hnd (i : ℕ) id (by omega)
            (fun _ _ h _ ↦ h) (fun _ hi ↦ Nat.le_trans hi (by omega))
          exact hlami |> fun h ↦ pow_ne_zero 2 h
        obtain ⟨_, _, _, _, hDel_Mm1, _, _⟩ := hnd M id (by omega)
          (fun _ _ h _ ↦ h) (fun _ hi ↦ Nat.le_trans hi (by omega))
        simp only [Function.comp_id] at hDel_Mm1
        have hsig_denM : lam (M + 2) - lam (M + 1) * gxSigmaSeq (M + 1) lam a b (M + 2) ≠ 0 := by
          rw [hsig_eq]
          exact theorem1_step_sigma_den_ne_zero M lam a b hlam_prodM hlam_Np1
            (fun h ↦ hAD_BC' (by linear_combination h)) hAB_Np1' hDel_Mm1 hDel_Np1
            hDel22_N hDel22_Np1
        have hnum_eq : lam (M + 2) * gxBSeq (M + 1) lam a b (M + 1) -
            lam (M + 1) * gxBSeq (M + 1) lam a b (M + 2) =
            gxBSeq (M + 1) lam a b (M + 1) *
              (lam (M + 2) - lam (M + 1) * gxSigmaSeq (M + 1) lam a b (M + 2)) := by
          rw [gxSigmaSeq_def]; field_simp [hb1_ne]
        rw [gxBSeq_succ, bianchiB12_def, hnum_eq]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero hb1_ne hsig_denM)
          (gxDarbouxC_ne_zero ha1_sq)) (mul_ne_zero hlam_N ha12_diff)
      have ha_sq_next := gxASeq_sq_sub_one_ne_zero (M + 1) lam a b hw1_sq hw_sq_next hadd_ne
      refine ⟨hw_next, ?_, hb_next, ha_sq_next, ?_⟩
      · intro _; simpa only [Nat.add_sub_cancel] using hadd_ne
      · intro k hk
        obtain rfl : k = M := by omega
        exact hsig_eq

/-- **Theorem 1 (Closed determinant formula for `w_{\widehat{N}}`, `\eqref{wn3}`)**:
for every `N = n + 1 ≥ 1` under `IsGXNBacklundNondeg n lam a b`,
`gxWSeq n lam a b n = A_{n+1} / B_{n+1}`. -/
theorem theorem1_gx_w_closed_form (n : ℕ) (lam a b : ℕ → ℝ)
    (hnd : IsGXNBacklundNondeg n lam a b) :
    gxWSeq n lam a b n = gxMinorA (n + 1) lam a b / gxMinorB (n + 1) (by omega) lam a b :=
  (gxNBacklund_induction n lam a b hnd).1

/-- **Theorem 1 (Closed determinant formula for `\sigma^{N}_{\widehat{N-1}}`, `\eqref{sin3}`)**:
for every `N = k + 3 ≥ 3` under `IsGXNBacklundNondeg (k + 2) lam a b`,
`gxSigmaSeq (k + 1) lam a b (k + 2) = gxDetSigma k lam a b`. -/
theorem theorem1_gx_sigma_closed_form (k : ℕ) (lam a b : ℕ → ℝ)
    (hnd : IsGXNBacklundNondeg (k + 2) lam a b) :
    gxSigmaSeq (k + 1) lam a b (k + 2) = gxDetSigma k lam a b :=
  (gxNBacklund_induction (k + 2) lam a b hnd).2.2.2.2 k rfl

/-- Nonvanishing of `a_{\widehat{n+1}}^2 - 1` under `IsGXNBacklundNondeg n lam a b`. -/
theorem theorem1_gx_a_sq_sub_one_ne_zero (n : ℕ) (lam a b : ℕ → ℝ)
    (hnd : IsGXNBacklundNondeg n lam a b) :
    gxASeq n lam a b n ^ 2 - 1 ≠ 0 :=
  (gxNBacklund_induction n lam a b hnd).2.2.2.1

/-- Nonvanishing of `w_{\widehat{n+1}}^2 - 1` under `IsGXNBacklundNondeg n lam a b`. -/
theorem theorem1_gx_w_sq_sub_one_ne_zero (n : ℕ) (lam a b : ℕ → ℝ)
    (hnd : IsGXNBacklundNondeg n lam a b) :
    gxWSeq n lam a b n ^ 2 - 1 ≠ 0 := by
  obtain ⟨_, _, hB, hBsq, _, _, _⟩ := hnd n id (le_refl n) (fun _ _ h _ ↦ h) (fun _ hi ↦ hi)
  simp only [Function.comp_id] at hB hBsq
  rw [theorem1_gx_w_closed_form n lam a b hnd]
  exact minor_ratio_sq_sub_one_ne_zero hB hBsq

/-- Nonvanishing of `a_{\widehat{n+1}} + w_{\widehat{n}}` for `n ≥ 1` under
`IsGXNBacklundNondeg n lam a b`. -/
theorem theorem1_gx_a_add_w_ne_zero (n : ℕ) (hn : 1 ≤ n) (lam a b : ℕ → ℝ)
    (hnd : IsGXNBacklundNondeg n lam a b) :
    gxASeq n lam a b n + gxWSeq (n - 1) lam a b (n - 1) ≠ 0 :=
  (gxNBacklund_induction n lam a b hnd).2.1 hn

/-- Nonvanishing of `b_{\widehat{n+1}}` under `IsGXNBacklundNondeg n lam a b`. -/
theorem theorem1_gx_b_ne_zero (n : ℕ) (lam a b : ℕ → ℝ)
    (hnd : IsGXNBacklundNondeg n lam a b) :
    gxBSeq n lam a b n ≠ 0 :=
  (gxNBacklund_induction n lam a b hnd).2.2.1

end Theorem1Full

end Papers.arxiv_2301_02495
