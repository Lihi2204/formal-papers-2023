module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruizhong Wei, "Combinatorial Analysis of
   Coded Caching Schemes", arXiv:2311.15178 (v1), https://arxiv.org/abs/2311.15178. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2311_15178.BasicBounds
public import Papers.arxiv_2311_15178.Defs
public import Papers.arxiv_2311_15178.RPDA

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FinCases

/-!
# General Recursive Construction of Restricted Placement Delivery Arrays

Top-bottom (TB) and bottom-top (BT) combination orders, the general binomial-column restricted
placement delivery array $\mathrm{RPDA}(F, \binom{F}{Z}, Z)$, its recursive block decomposition,
the explicit low-$Z$ constructions ($Z = 1, 2, 3$) and small examples, replication and column
deletion for $\mathrm{RPDA}(F, \ell\binom{F}{Z} - x, Z)$, exact packet counts
$s(F, \ell\binom{F}{Z} - x, Z)$, and the transpose
$\mathrm{PDA}(\binom{F}{Z}, F, \binom{F-1}{Z-1})$.

## Main declarations

* `Papers.arxiv_2311_15178.tbOrderEquiv`, `Papers.arxiv_2311_15178.btOrderEquiv`:
  recursive top-bottom (TB) and bottom-top (BT) bijections between `Fin (Nat.choose F r)` and
  `r`-element subsets of `Fin F`.
* `Papers.arxiv_2311_15178.generalRPDA`, `Papers.arxiv_2311_15178.isPDA_generalRPDA`,
  `Papers.arxiv_2311_15178.isRPDA_generalRPDA`, `Papers.arxiv_2311_15178.exists_isRPDA_choose`,
  `Papers.arxiv_2311_15178.minPackets_choose`:
  the general $\mathrm{RPDA}(F, \binom{F}{Z}, Z)$ over $\binom{F}{Z + 1}$ symbols.
* `Papers.arxiv_2311_15178.emptyRows_generalRPDA`,
  `Papers.arxiv_2311_15178.symRows_generalRPDA`,
  `Papers.arxiv_2311_15178.symFreq_generalRPDA`:
  TB empty-cell row sets, BT symbol-occurrence row sets, and uniform symbol frequency $Z + 1$.
* `Papers.arxiv_2311_15178.chooseColLeft`, `Papers.arxiv_2311_15178.chooseColRight`,
  `Papers.arxiv_2311_15178.chooseSymA`, `Papers.arxiv_2311_15178.chooseSymB`,
  `Papers.arxiv_2311_15178.generalRPDA_succ_top_left`,
  `Papers.arxiv_2311_15178.generalRPDA_succ_top_right`,
  `Papers.arxiv_2311_15178.generalRPDA_succ_bottom_left`,
  `Papers.arxiv_2311_15178.generalRPDA_succ_bottom_right`,
  `Papers.arxiv_2311_15178.generalRPDA_succ_of_one_le`:
  recursive block decomposition of `generalRPDA (k + 1) Z` into `generalRPDA k (Z - 1)` and
  `generalRPDA k Z` with top-row inverse-order symbol placement.
* `Papers.arxiv_2311_15178.exists_isRPDA_choose_one`,
  `Papers.arxiv_2311_15178.exists_isRPDA_choose_two`,
  `Papers.arxiv_2311_15178.exists_isRPDA_choose_three`,
  `Papers.arxiv_2311_15178.generalRPDA_two_symRows`,
  `Papers.arxiv_2311_15178.example311`, `Papers.arxiv_2311_15178.isRPDA_example311`,
  `Papers.arxiv_2311_15178.example314`, `Papers.arxiv_2311_15178.isRPDA_example314`,
  `Papers.arxiv_2311_15178.example316`, `Papers.arxiv_2311_15178.isRPDA_example316`:
  explicit constructions for $Z = 1, 2, 3$, row-triple structure for $Z = 2$, and concrete
  $5 \times 5$, $5 \times 10$, and $6 \times 20$ RPDAs.
* `Papers.arxiv_2311_15178.exists_isRPDA_mul_choose_sub`,
  `Papers.arxiv_2311_15178.exists_isRPDA_mul_choose_sub_ceil`,
  `Papers.arxiv_2311_15178.minPackets_mul_choose_sub`,
  `Papers.arxiv_2311_15178.minPackets_mul_choose_sub_ceil`:
  existence of $\mathrm{RPDA}(F, \ell\binom{F}{Z} - x, Z)$ and exact determination of
  $s(F, \ell\binom{F}{Z} - x, Z) = \ell\binom{F}{Z + 1}$ for
  $0 \le x < \lceil (Z + 1)/(F - Z) \rceil$.
* `Papers.arxiv_2311_15178.card_row_empty_generalRPDA`,
  `Papers.arxiv_2311_15178.isPDA_transpose_generalRPDA`:
  uniform row empty-cell count $\binom{F - 1}{Z - 1}$ and the transpose
  $\mathrm{PDA}(\binom{F}{Z}, F, \binom{F - 1}{Z - 1})$.

## Source correspondence

Corresponds to `optimal-4.tex` (`arXiv:2311.15178v1`):
* Construction 3.9 (`\label{c.1}`, lines 586–596):
  `Papers.arxiv_2311_15178.exists_isRPDA_choose_one`,
  `Papers.arxiv_2311_15178.generalRPDA_one_top`,
  `Papers.arxiv_2311_15178.generalRPDA_one_left_col`.
* Example 3.11 (`\label{e.1}`, lines 604–622): `Papers.arxiv_2311_15178.example311`,
  `Papers.arxiv_2311_15178.isPDA_example311`, `Papers.arxiv_2311_15178.isRPDA_example311`.
* Construction 3.12 (`\label{c.2}`, lines 626–664):
  `Papers.arxiv_2311_15178.exists_isRPDA_choose_two`.
* Remark 3.13 (`\label{r.2}`, lines 666–687): `Papers.arxiv_2311_15178.generalRPDA_two_symRows`
  and the explicit row-triple formulas for $Z = 2$.
* Example 3.14 (`\label{e.5-10-2}`, lines 689–708): `Papers.arxiv_2311_15178.example314`,
  `Papers.arxiv_2311_15178.isPDA_example314`, `Papers.arxiv_2311_15178.isRPDA_example314`.
* Construction 3.15 (`\label{c.3}`, lines 715–738):
  `Papers.arxiv_2311_15178.exists_isRPDA_choose_three`.
* Example 3.16 (`\label{e.6-20-3}`, lines 741–764): `Papers.arxiv_2311_15178.example316`,
  `Papers.arxiv_2311_15178.isPDA_example316`, `Papers.arxiv_2311_15178.isRPDA_example316`.
* TB and BT combination orders (lines 767–785): `Papers.arxiv_2311_15178.tbOrderEquiv`,
  `Papers.arxiv_2311_15178.btOrderEquiv`.
* Theorem 3.17 (`\label{t.general}`, lines 787–863): `Papers.arxiv_2311_15178.generalRPDA`,
  `Papers.arxiv_2311_15178.isPDA_generalRPDA`, `Papers.arxiv_2311_15178.isRPDA_generalRPDA`,
  `Papers.arxiv_2311_15178.exists_isRPDA_choose`,
  `Papers.arxiv_2311_15178.emptyRows_generalRPDA`,
  `Papers.arxiv_2311_15178.symRows_generalRPDA`,
  and the recursive block decomposition lemmas.
* Theorem 3.18 (`\label{t.general+}`, lines 869–875):
  `Papers.arxiv_2311_15178.exists_isRPDA_mul_choose_sub`,
  `Papers.arxiv_2311_15178.exists_isRPDA_mul_choose_sub_ceil`.
* Corollary 3.19 (`\label{co.1}`, lines 877–881):
  `Papers.arxiv_2311_15178.minPackets_mul_choose_sub`,
  `Papers.arxiv_2311_15178.minPackets_mul_choose_sub_ceil`.
* Lemma 4.12 (`\label{l.transpose}`, lines 1321–1335):
  `Papers.arxiv_2311_15178.card_row_empty_generalRPDA`,
  `Papers.arxiv_2311_15178.isPDA_transpose_generalRPDA`.

## Formalization Notes

* Remark 3.13 (`\label{r.2}`, line 679 of `optimal-4.tex`,
  `arXiv:2311.15178v1`): the table lists the row positions of symbol `5` (0-based index `4`) as
  `F - 4, F - 1, F - 2` (in 1-based row indexing `{1, ..., F}`). For `F = 5`, that triple is
  `{1, 4, 3} = {1, 3, 4}` (the row set of symbol `7`), whereas in `generalRPDA F 2` (and in
  Example 3.14 for `F = 5`) symbol `5` appears in rows `{F - 4, F - 1, F}` (0-based
  `{F - 5, F - 2, F - 1}`, i.e. `{0, 3, 4}` for `F = 5`).
  `Papers.arxiv_2311_15178.generalRPDA_two_symRows_triples` proves the sharp general formula
  and `Papers.arxiv_2311_15178.symRows_generalRPDA_5_2_four` records the `F = 5` witness.
-/

@[expose] public section

namespace Papers.arxiv_2311_15178

section TBAndBTOrder

/-- Embed a left-block column index `Fin (Nat.choose k z)` into
`Fin (Nat.choose (k + 1) (z + 1))`. -/
def chooseColLeft (k z : ℕ) (c : Fin (Nat.choose k z)) : Fin (Nat.choose (k + 1) (z + 1)) :=
  (Fin.castAdd (Nat.choose k (z + 1)) c).cast (Nat.choose_succ_succ' k z).symm

/-- Embed a right-block column index `Fin (Nat.choose k (z + 1))` into
`Fin (Nat.choose (k + 1) (z + 1))`. -/
def chooseColRight (k z : ℕ) (c : Fin (Nat.choose k (z + 1))) :
    Fin (Nat.choose (k + 1) (z + 1)) :=
  (Fin.natAdd (Nat.choose k z) c).cast (Nat.choose_succ_succ' k z).symm

/-- Embed a right-block symbol index `Fin (Nat.choose k (z + 2))` into the lower block of
`Fin (Nat.choose (k + 1) (z + 2))`. -/
def chooseSymB (k z : ℕ) (t : Fin (Nat.choose k (z + 2))) : Fin (Nat.choose (k + 1) (z + 2)) :=
  Fin.castLE (by rw [Nat.choose_succ_succ']; exact Nat.le_add_left _ _) t

/-- Embed a left-block symbol index `Fin (Nat.choose k (z + 1))` into the upper shifted block of
`Fin (Nat.choose (k + 1) (z + 2))`. -/
def chooseSymA (k z : ℕ) (t : Fin (Nat.choose k (z + 1))) : Fin (Nat.choose (k + 1) (z + 2)) :=
  ⟨Nat.choose k (z + 2) + t.val, by
    have hchoose : Nat.choose (k + 1) (z + 2) = Nat.choose k (z + 2) + Nat.choose k (z + 1) := by
      rw [Nat.choose_succ_succ' k (z + 1), Nat.add_comm]
    rw [hchoose]
    exact Nat.add_lt_add_left t.isLt (Nat.choose k (z + 2))⟩

@[simp]
theorem val_chooseColLeft (k z : ℕ) (c : Fin (Nat.choose k z)) :
    (chooseColLeft k z c).val = c.val :=
  rfl

@[simp]
theorem val_chooseColRight (k z : ℕ) (c : Fin (Nat.choose k (z + 1))) :
    (chooseColRight k z c).val = Nat.choose k z + c.val :=
  rfl

@[simp]
theorem val_chooseSymB (k z : ℕ) (t : Fin (Nat.choose k (z + 2))) :
    (chooseSymB k z t).val = t.val :=
  rfl

@[simp]
theorem val_chooseSymA (k z : ℕ) (t : Fin (Nat.choose k (z + 1))) :
    (chooseSymA k z t).val = Nat.choose k (z + 2) + t.val :=
  rfl

private theorem chooseColLeft_injective (k z : ℕ) : Function.Injective (chooseColLeft k z) := by
  intro a b h
  exact Fin.ext (congrArg (fun x : Fin (Nat.choose (k + 1) (z + 1)) ↦ x.val) h)

private theorem chooseColRight_injective (k z : ℕ) : Function.Injective (chooseColRight k z) := by
  intro a b h
  have hv := congrArg (fun x : Fin (Nat.choose (k + 1) (z + 1)) ↦ x.val) h
  simp only [val_chooseColRight] at hv
  exact Fin.ext (by omega)

private theorem chooseCol_cases (k z : ℕ) (c : Fin (Nat.choose (k + 1) (z + 1))) :
    (∃ u : Fin (Nat.choose k z), c = chooseColLeft k z u) ∨
      (∃ v : Fin (Nat.choose k (z + 1)), c = chooseColRight k z v) := by
  by_cases hlt : c.val < Nat.choose k z
  · exact Or.inl ⟨⟨c.val, hlt⟩, Fin.ext rfl⟩
  · have hc := c.isLt
    have hchoose : (k + 1).choose (z + 1) = k.choose z + k.choose (z + 1) :=
      Nat.choose_succ_succ' k z
    exact Or.inr ⟨⟨c.val - Nat.choose k z, by omega⟩, Fin.ext (by simp; omega)⟩

/-- Top-bottom (TB) order equivalence enumerating all `r`-element subsets of `Fin F`:
subsets containing `0` appear first in TB order of `(r - 1)`-subsets of `Fin (F - 1)`,
followed by subsets not containing `0` in TB order of `r`-subsets of `Fin (F - 1)`. -/
def tbOrderEquiv : (F r : ℕ) → Fin (Nat.choose F r) ≃ {E : Finset (Fin F) // E.card = r}
  | 0, 0 =>
    { toFun := fun _ ↦ ⟨∅, Finset.card_empty⟩
      invFun := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
      left_inv := fun k ↦
        Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq k.isLt (Nat.choose_zero_right 0))).symm
      right_inv := fun ⟨E, hE⟩ ↦ Subtype.ext (Finset.card_eq_zero.mp hE).symm }
  | 0, r + 1 =>
    { toFun := fun k ↦ Fin.elim0 k
      invFun := fun ⟨E, hE⟩ ↦ False.elim (by have := Finset.card_le_univ E; simp [hE] at this)
      left_inv := fun k ↦ Fin.elim0 k
      right_inv := fun ⟨E, hE⟩ ↦ False.elim (by have := Finset.card_le_univ E; simp [hE] at this) }
  | n + 1, 0 =>
    { toFun := fun _ ↦ ⟨∅, Finset.card_empty⟩
      invFun := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
      left_inv := fun k ↦
        Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq k.isLt (Nat.choose_zero_right (n + 1)))).symm
      right_inv := fun ⟨E, hE⟩ ↦ Subtype.ext (Finset.card_eq_zero.mp hE).symm }
  | n + 1, r + 1 =>
    let step :
        {E₁ : Finset (Fin n) // E₁.card = r} ⊕ {E₂ : Finset (Fin n) // E₂.card = r + 1} ≃
          {E : Finset (Fin (n + 1)) // E.card = r + 1} :=
      { toFun := fun
          | Sum.inl ⟨E₁, h₁⟩ =>
            ⟨insert 0 (E₁.map (Fin.succEmb n)), by
              rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, h₁]⟩
          | Sum.inr ⟨E₂, h₂⟩ =>
            ⟨E₂.map (Fin.succEmb n), by rw [Finset.card_map, h₂]⟩
        invFun := fun ⟨E, hE⟩ ↦
          let E' : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.succ ∈ E
          if h0 : (0 : Fin (n + 1)) ∈ E then
            Sum.inl ⟨E', by
              have heq : insert 0 (E'.map (Fin.succEmb n)) = E := by
                ext y
                refine Fin.cases ?_ ?_ y <;> simp [E', h0]
              have hcard := congrArg Finset.card heq
              rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hE] at hcard
              omega⟩
          else
            Sum.inr ⟨E', by
              have heq : E'.map (Fin.succEmb n) = E := by
                ext y
                refine Fin.cases ?_ ?_ y <;> simp [E', h0]
              have hcard := congrArg Finset.card heq
              rw [Finset.card_map, hE] at hcard
              exact hcard⟩
        left_inv := by
          rintro (⟨E₁, h₁⟩ | ⟨E₂, h₂⟩)
          · have h0 : (0 : Fin (n + 1)) ∈ insert 0 (E₁.map (Fin.succEmb n)) :=
              Finset.mem_insert_self _ _
            simp only [dite_eq_left h0]
            congr 1
            apply Subtype.ext
            ext j
            simp
          · have h0 : (0 : Fin (n + 1)) ∉ E₂.map (Fin.succEmb n) := by simp
            simp only [dite_eq_right h0]
            congr 1
            apply Subtype.ext
            ext j
            simp
        right_inv := by
          rintro ⟨E, hE⟩
          dsimp only
          by_cases h0 : (0 : Fin (n + 1)) ∈ E
          · rw [dite_eq_left h0]
            apply Subtype.ext
            ext y
            refine Fin.cases ?_ ?_ y <;> simp [h0]
          · rw [dite_eq_right h0]
            apply Subtype.ext
            ext y
            refine Fin.cases ?_ ?_ y <;> simp [h0] }
    ((finCongr (Nat.choose_succ_succ' n r)).trans finSumFinEquiv.symm).trans
      ((Equiv.sumCongr (tbOrderEquiv n r) (tbOrderEquiv n (r + 1))).trans step)

@[simp]
theorem tbOrderEquiv_zero_right (F : ℕ) (k : Fin (Nat.choose F 0)) :
    (tbOrderEquiv F 0 k).val = ∅ := by
  cases F <;> rfl

@[simp]
theorem tbOrderEquiv_succ_succ_left (n r : ℕ) (u : Fin (Nat.choose n r)) :
    (tbOrderEquiv (n + 1) (r + 1) (chooseColLeft n r u)).val =
      insert 0 ((tbOrderEquiv n r u).val.map (Fin.succEmb n)) := by
  have hcast :
      Fin.cast (Nat.choose_succ_succ' n r) (chooseColLeft n r u) =
        Fin.castAdd (Nat.choose n (r + 1)) u :=
    Fin.ext rfl
  have hsymm :
      finSumFinEquiv.symm (Fin.cast (Nat.choose_succ_succ' n r) (chooseColLeft n r u)) =
        Sum.inl u := by
    rw [hcast]
    exact finSumFinEquiv.symm_apply_apply (Sum.inl u)
  simp only [tbOrderEquiv, Equiv.trans_apply, finCongr_apply, hsymm, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.coe_fn_mk]

@[simp]
theorem tbOrderEquiv_succ_succ_right (n r : ℕ) (v : Fin (Nat.choose n (r + 1))) :
    (tbOrderEquiv (n + 1) (r + 1) (chooseColRight n r v)).val =
      (tbOrderEquiv n (r + 1) v).val.map (Fin.succEmb n) := by
  have hcast :
      Fin.cast (Nat.choose_succ_succ' n r) (chooseColRight n r v) =
        Fin.natAdd (Nat.choose n r) v :=
    Fin.ext rfl
  have hsymm :
      finSumFinEquiv.symm (Fin.cast (Nat.choose_succ_succ' n r) (chooseColRight n r v)) =
        Sum.inr v := by
    rw [hcast]
    exact finSumFinEquiv.symm_apply_apply (Sum.inr v)
  simp only [tbOrderEquiv, Equiv.trans_apply, finCongr_apply, hsymm, Equiv.sumCongr_apply,
    Sum.map_inr, Equiv.coe_fn_mk]

/-- Bottom-top (BT) order equivalence enumerating all `r`-element subsets of `Fin F` in the
reverse of TB order (equivalently, lexicographic order of increasing `r`-tuples under the
reversed ground order `F - 1 > ... > 0`, where subsets omitting `0` precede subsets containing
`0`). -/
def btOrderEquiv (F r : ℕ) : Fin (Nat.choose F r) ≃ {T : Finset (Fin F) // T.card = r} :=
  Fin.revPerm.trans (tbOrderEquiv F r)

/-- Definitional unfolding of `Papers.arxiv_2311_15178.btOrderEquiv`. -/
theorem btOrderEquiv_def (F r : ℕ) :
    btOrderEquiv F r = Fin.revPerm.trans (tbOrderEquiv F r) :=
  rfl

@[simp]
theorem btOrderEquiv_apply (F r : ℕ) (t : Fin (Nat.choose F r)) :
    btOrderEquiv F r t = tbOrderEquiv F r (Fin.rev t) :=
  rfl

@[simp]
theorem btOrderEquiv_symm_apply (F r : ℕ) (T : {T : Finset (Fin F) // T.card = r}) :
    (btOrderEquiv F r).symm T = Fin.rev ((tbOrderEquiv F r).symm T) :=
  rfl

/-- Lower-block recursion for `btOrderEquiv`: indices below `Nat.choose n (r + 1)` correspond to
subsets avoiding `0`. -/
theorem btOrderEquiv_succ_succ_castLE (n r : ℕ) (u : Fin (Nat.choose n (r + 1))) :
    (btOrderEquiv (n + 1) (r + 1)
      (Fin.castLE (by rw [Nat.choose_succ_succ']; exact Nat.le_add_left _ _) u)).val =
      (btOrderEquiv n (r + 1) u).val.map (Fin.succEmb n) := by
  have hrev :
      Fin.rev (Fin.castLE (by rw [Nat.choose_succ_succ']; exact Nat.le_add_left _ _) u) =
        chooseColRight n r (Fin.rev u) := by
    apply Fin.ext
    dsimp only [Fin.castLE]
    simp only [Fin.val_rev, val_chooseColRight, Nat.choose_succ_succ']
    have hu := u.isLt
    omega
  rw [btOrderEquiv_apply, hrev, tbOrderEquiv_succ_succ_right, btOrderEquiv_apply]

/-- Upper-block recursion for `btOrderEquiv`: shifted indices correspond to subsets containing
`0`. -/
theorem btOrderEquiv_succ_succ_add (n r : ℕ) (v : Fin (Nat.choose n r)) :
    (btOrderEquiv (n + 1) (r + 1)
      ⟨Nat.choose n (r + 1) + v.val, by
        have hch : (n + 1).choose (r + 1) = n.choose (r + 1) + n.choose r := by
          rw [Nat.choose_succ_succ', Nat.add_comm]
        rw [hch]
        exact Nat.add_lt_add_left v.isLt (n.choose (r + 1))⟩).val =
      insert 0 ((btOrderEquiv n r v).val.map (Fin.succEmb n)) := by
  have hrev :
      Fin.rev (⟨Nat.choose n (r + 1) + v.val, by
        have hch : (n + 1).choose (r + 1) = n.choose (r + 1) + n.choose r := by
          rw [Nat.choose_succ_succ', Nat.add_comm]
        rw [hch]
        exact Nat.add_lt_add_left v.isLt (n.choose (r + 1))⟩ :
          Fin (Nat.choose (n + 1) (r + 1))) =
        chooseColLeft n r (Fin.rev v) := by
    apply Fin.ext
    simp only [Fin.val_rev, val_chooseColLeft, Nat.choose_succ_succ']
    have hv := v.isLt
    omega
  rw [btOrderEquiv_apply, hrev, tbOrderEquiv_succ_succ_left, btOrderEquiv_apply]

end TBAndBTOrder

section GeneralConstruction

/-- The general `F × Nat.choose F Z` placement delivery array over `Fin (Nat.choose F (Z + 1))`:
cell `(j, k)` is empty (`none`) when `j` lies in the `k`-th `Z`-subset in TB order, and otherwise
holds the BT-order index of `insert j (tbOrderEquiv F Z k).val`. -/
def generalRPDA (F Z : ℕ) : Fin F → Fin (Nat.choose F Z) → Option (Fin (Nat.choose F (Z + 1))) :=
  fun j k ↦
    if h : j ∈ (tbOrderEquiv F Z k).val then
      none
    else
      some ((btOrderEquiv F (Z + 1)).symm
        ⟨insert j (tbOrderEquiv F Z k).val, by
          rw [Finset.card_insert_of_notMem h, (tbOrderEquiv F Z k).prop]⟩)

/-- Definitional unfolding of `Papers.arxiv_2311_15178.generalRPDA`. -/
theorem generalRPDA_def (F Z : ℕ) (j : Fin F) (k : Fin (Nat.choose F Z)) :
    generalRPDA F Z j k =
      if h : j ∈ (tbOrderEquiv F Z k).val then
        none
      else
        some ((btOrderEquiv F (Z + 1)).symm
          ⟨insert j (tbOrderEquiv F Z k).val, by
            rw [Finset.card_insert_of_notMem h, (tbOrderEquiv F Z k).prop]⟩) :=
  rfl

/-- Cell `(j, k)` of `generalRPDA F Z` is empty if and only if `j` belongs to the `k`-th
`Z`-subset in TB order. -/
theorem generalRPDA_eq_none_iff (F Z : ℕ) (j : Fin F) (k : Fin (Nat.choose F Z)) :
    generalRPDA F Z j k = none ↔ j ∈ (tbOrderEquiv F Z k).val := by
  rw [generalRPDA_def]
  by_cases h : j ∈ (tbOrderEquiv F Z k).val
  · rw [dite_eq_left h]
    simp [h]
  · rw [dite_eq_right h]
    simp [h]

/-- Cell `(j, k)` of `generalRPDA F Z` holds symbol `t` if and only if `j` is outside the `k`-th
`Z`-subset `E` in TB order and `insert j E` equals the `t`-th `(Z + 1)`-subset in BT order. -/
theorem generalRPDA_eq_some_iff (F Z : ℕ) (j : Fin F) (k : Fin (Nat.choose F Z))
    (t : Fin (Nat.choose F (Z + 1))) :
    generalRPDA F Z j k = some t ↔
      j ∉ (tbOrderEquiv F Z k).val ∧
        insert j (tbOrderEquiv F Z k).val = (btOrderEquiv F (Z + 1) t).val := by
  rw [generalRPDA_def]
  by_cases h : j ∈ (tbOrderEquiv F Z k).val
  · rw [dite_eq_left h]
    simp [h]
  · rw [dite_eq_right h, Option.some.injEq]
    constructor
    · intro ht
      have hsymm := congrArg (btOrderEquiv F (Z + 1)) ht
      rw [(btOrderEquiv F (Z + 1)).apply_symm_apply] at hsymm
      exact ⟨h, congrArg Subtype.val hsymm⟩
    · rintro ⟨_, hins⟩
      exact (btOrderEquiv F (Z + 1)).symm_apply_eq.mpr (Subtype.ext hins)

/-- `generalRPDA F Z` is a valid `PDA(F, Nat.choose F Z, Z)` over `Fin (Nat.choose F (Z + 1))`. -/
theorem isPDA_generalRPDA (F Z : ℕ) :
    IsPDA F (Nat.choose F Z) Z (generalRPDA F Z) := by
  have hrow_inj : ∀ (j : Fin F) (k₁ k₂ : Fin (Nat.choose F Z)) (t : Fin (Nat.choose F (Z + 1))),
      generalRPDA F Z j k₁ = some t → generalRPDA F Z j k₂ = some t → k₁ = k₂ := by
    intro j k₁ k₂ t h₁ h₂
    obtain ⟨hj₁, heq₁⟩ := (generalRPDA_eq_some_iff F Z j k₁ t).mp h₁
    obtain ⟨hj₂, heq₂⟩ := (generalRPDA_eq_some_iff F Z j k₂ t).mp h₂
    have herase : (tbOrderEquiv F Z k₁).val = (tbOrderEquiv F Z k₂).val := by
      calc
        (tbOrderEquiv F Z k₁).val = (insert j (tbOrderEquiv F Z k₁).val).erase j :=
          (Finset.erase_insert hj₁).symm
        _ = (btOrderEquiv F (Z + 1) t).val.erase j := by rw [heq₁]
        _ = (insert j (tbOrderEquiv F Z k₂).val).erase j := by rw [← heq₂]
        _ = (tbOrderEquiv F Z k₂).val := Finset.erase_insert hj₂
    exact (tbOrderEquiv F Z).injective (Subtype.ext herase)
  refine ⟨?_, hrow_inj, ?_, ?_⟩
  · intro k
    have hfilt :
        (Finset.univ.filter fun j : Fin F ↦ (generalRPDA F Z j k).isNone) =
          (tbOrderEquiv F Z k).val := by
      ext j
      simp [Option.isNone_iff_eq_none, generalRPDA_eq_none_iff]
    rw [hfilt, (tbOrderEquiv F Z k).prop]
  · intro k j₁ j₂ t h₁ h₂
    obtain ⟨hj₁, heq₁⟩ := (generalRPDA_eq_some_iff F Z j₁ k t).mp h₁
    obtain ⟨_, heq₂⟩ := (generalRPDA_eq_some_iff F Z j₂ k t).mp h₂
    have hmem : j₁ ∈ insert j₂ (tbOrderEquiv F Z k).val := by
      rw [heq₂, ← heq₁]
      exact Finset.mem_insert_self j₁ _
    rcases Finset.mem_insert.mp hmem with rfl | hin
    · rfl
    · exact False.elim (hj₁ hin)
  · intro j₁ j₂ k₁ k₂ t hne h₁ h₂
    obtain ⟨_, heq₁⟩ := (generalRPDA_eq_some_iff F Z j₁ k₁ t).mp h₁
    obtain ⟨_, heq₂⟩ := (generalRPDA_eq_some_iff F Z j₂ k₂ t).mp h₂
    have hj_ne : j₁ ≠ j₂ := fun hj_eq ↦
      hne (Prod.ext hj_eq (hrow_inj j₂ k₁ k₂ t (hj_eq ▸ h₁) h₂))
    have hmem_of : ∀ {a b : Fin F} {E₁ E₂ : Finset (Fin F)},
        a ≠ b → insert a E₁ = insert b E₂ → a ∈ E₂ := by
      intro a b E₁ E₂ hab hins
      have hm : a ∈ insert b E₂ := hins ▸ Finset.mem_insert_self a E₁
      rcases Finset.mem_insert.mp hm with rfl | hin
      · exact False.elim (hab rfl)
      · exact hin
    exact ⟨(generalRPDA_eq_none_iff F Z j₁ k₂).mpr (hmem_of hj_ne (heq₁.trans heq₂.symm)),
      (generalRPDA_eq_none_iff F Z j₂ k₁).mpr (hmem_of hj_ne.symm (heq₂.trans heq₁.symm))⟩

/-- `generalRPDA F Z` is a restricted PDA (`RPDA(F, Nat.choose F Z, Z)`). -/
theorem isRPDA_generalRPDA (F Z : ℕ) :
    IsRPDA F (Nat.choose F Z) Z (generalRPDA F Z) := by
  refine isRPDA_def.mpr ⟨isPDA_generalRPDA F Z, ?_⟩
  rw [Fintype.card_fin]
  by_cases hZF : Z < F
  · have hmul : Nat.choose F Z * (F - Z) = (Z + 1) * Nat.choose F (Z + 1) := by
      rw [Nat.mul_comm (Z + 1), ← Nat.choose_succ_right_eq F Z]
    rw [hmul, Nat.mul_add_div (Nat.succ_pos Z), Nat.div_eq_of_lt (Nat.lt_succ_self Z)]
    omega
  · have hle : F ≤ Z := Nat.not_lt.mp hZF
    rw [Nat.sub_eq_zero_of_le hle, Nat.mul_zero, Nat.zero_add,
      Nat.div_eq_of_lt (Nat.lt_succ_self Z),
      Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hle)]

/-- For all `F, Z : ℕ`, there exists an `RPDA(F, Nat.choose F Z, Z)` over
`Fin (Nat.choose F (Z + 1))`. -/
theorem exists_isRPDA_choose (F Z : ℕ) :
    ∃ R : Fin F → Fin (Nat.choose F Z) → Option (Fin (Nat.choose F (Z + 1))),
      IsRPDA F (Nat.choose F Z) Z R :=
  ⟨generalRPDA F Z, isRPDA_generalRPDA F Z⟩

/-- For all `Z ≤ F`, the minimum number of delivery packets for `Nat.choose F Z` columns is
`Nat.choose F (Z + 1)`. -/
theorem minPackets_choose (F Z : ℕ) (hZ : Z ≤ F) :
    minPackets F (Nat.choose F Z) Z hZ = Nat.choose F (Z + 1) := by
  have hopt := (isOptimalPDA_def.mp (isOptimalPDA_of_isRPDA hZ (isRPDA_generalRPDA F Z))).2
  rw [Fintype.card_fin] at hopt
  exact hopt.symm

/-- The empty rows in column `k` of `generalRPDA F Z` form the `k`-th `Z`-subset in TB order. -/
theorem emptyRows_generalRPDA (F Z : ℕ) (k : Fin (Nat.choose F Z)) :
    emptyRows (generalRPDA F Z) k = (tbOrderEquiv F Z k).val := by
  ext j
  rw [mem_emptyRows, generalRPDA_eq_none_iff]

/-- The rows containing symbol `t` in `generalRPDA F Z` form the `t`-th `(Z + 1)`-subset in BT
order. -/
theorem symRows_generalRPDA (F Z : ℕ) (t : Fin (Nat.choose F (Z + 1))) :
    symRows (generalRPDA F Z) t = (btOrderEquiv F (Z + 1) t).val := by
  ext j
  rw [mem_symRows]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨_, heq⟩ := (generalRPDA_eq_some_iff F Z j k t).mp hk
    rw [← heq]
    exact Finset.mem_insert_self j _
  · intro hj
    let E : Finset (Fin F) := (btOrderEquiv F (Z + 1) t).val.erase j
    have hE : E.card = Z := by
      have hc := Finset.card_erase_of_mem hj
      rw [(btOrderEquiv F (Z + 1) t).prop] at hc
      exact hc
    let k : Fin (Nat.choose F Z) := (tbOrderEquiv F Z).symm ⟨E, hE⟩
    refine ⟨k, (generalRPDA_eq_some_iff F Z j k t).mpr ⟨?_, ?_⟩⟩
    · have hkE : (tbOrderEquiv F Z k).val = E :=
        congrArg Subtype.val ((tbOrderEquiv F Z).apply_symm_apply ⟨E, hE⟩)
      rw [hkE]
      exact Finset.notMem_erase j _
    · have hkE : (tbOrderEquiv F Z k).val = E :=
        congrArg Subtype.val ((tbOrderEquiv F Z).apply_symm_apply ⟨E, hE⟩)
      rw [hkE]
      exact Finset.insert_erase hj

/-- Every symbol `t` appears in `Z + 1` rows of `generalRPDA F Z`. -/
theorem card_symRows_generalRPDA (F Z : ℕ) (t : Fin (Nat.choose F (Z + 1))) :
    (symRows (generalRPDA F Z) t).card = Z + 1 := by
  rw [symRows_generalRPDA, (btOrderEquiv F (Z + 1) t).prop]

/-- Every symbol `t` appears with frequency `Z + 1` in `generalRPDA F Z`. -/
theorem symFreq_generalRPDA (F Z : ℕ) (t : Fin (Nat.choose F (Z + 1))) :
    symFreq (generalRPDA F Z) t = Z + 1 := by
  rw [← card_symRows_eq_symFreq (isPDA_generalRPDA F Z), card_symRows_generalRPDA]

/-- Top-left block of `generalRPDA (k + 1) (z + 1)`: the first `Nat.choose k z` entries of row
`0` are empty. -/
theorem generalRPDA_succ_top_left (k z : ℕ) (c : Fin (Nat.choose k z)) :
    generalRPDA (k + 1) (z + 1) 0 (chooseColLeft k z c) = none := by
  rw [generalRPDA_eq_none_iff, tbOrderEquiv_succ_succ_left]
  exact Finset.mem_insert_self 0 _

/-- Top-right block of `generalRPDA (k + 1) (z + 1)`: the last `Nat.choose k (z + 1)` entries of
row `0` hold the shifted symbols of `generalRPDA k z` in inverse order. -/
theorem generalRPDA_succ_top_right (k z : ℕ) (c : Fin (Nat.choose k (z + 1))) :
    generalRPDA (k + 1) (z + 1) 0 (chooseColRight k z c) =
      some (chooseSymA k z (Fin.rev c)) := by
  rw [generalRPDA_eq_some_iff, tbOrderEquiv_succ_succ_right]
  refine ⟨by simp, ?_⟩
  change insert 0 ((tbOrderEquiv k (z + 1) c).val.map (Fin.succEmb k)) =
    (btOrderEquiv (k + 1) (z + 2)
      ⟨Nat.choose k (z + 2) + (Fin.rev c).val, by
        have hch : (k + 1).choose (z + 2) = k.choose (z + 2) + k.choose (z + 1) := by
          rw [Nat.choose_succ_succ' k (z + 1), Nat.add_comm]
        rw [hch]
        exact Nat.add_lt_add_left (Fin.rev c).isLt (k.choose (z + 2))⟩).val
  rw [btOrderEquiv_succ_succ_add]
  simp [btOrderEquiv_apply]

/-- Bottom-left block of `generalRPDA (k + 1) (z + 1)`: rows `1 .. k` and columns
`0 .. Nat.choose k z - 1` form `generalRPDA k z` with symbols shifted via `chooseSymA k z`. -/
theorem generalRPDA_succ_bottom_left (k z : ℕ) (j : Fin k) (c : Fin (Nat.choose k z)) :
    generalRPDA (k + 1) (z + 1) j.succ (chooseColLeft k z c) =
      (generalRPDA k z j c).map (chooseSymA k z) := by
  by_cases hj : j ∈ (tbOrderEquiv k z c).val
  · have hleft : generalRPDA k z j c = none := (generalRPDA_eq_none_iff k z j c).mpr hj
    rw [hleft, Option.map_none, generalRPDA_eq_none_iff, tbOrderEquiv_succ_succ_left]
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
  · obtain ⟨t, ht⟩ : ∃ t, generalRPDA k z j c = some t :=
      Option.ne_none_iff_exists'.mp fun hnone ↦ hj ((generalRPDA_eq_none_iff k z j c).mp hnone)
    obtain ⟨_, heq⟩ := (generalRPDA_eq_some_iff k z j c t).mp ht
    rw [ht, Option.map_some, generalRPDA_eq_some_iff, tbOrderEquiv_succ_succ_left]
    refine ⟨by simp [hj], ?_⟩
    change insert j.succ (insert 0 ((tbOrderEquiv k z c).val.map (Fin.succEmb k))) =
      (btOrderEquiv (k + 1) (z + 2)
        ⟨Nat.choose k (z + 2) + t.val, by
          have hch : (k + 1).choose (z + 2) = k.choose (z + 2) + k.choose (z + 1) := by
            rw [Nat.choose_succ_succ' k (z + 1), Nat.add_comm]
          rw [hch]
          exact Nat.add_lt_add_left t.isLt (k.choose (z + 2))⟩).val
    rw [btOrderEquiv_succ_succ_add, ← heq, Finset.map_insert, Fin.coe_succEmb, Finset.insert_comm]

/-- Bottom-right block of `generalRPDA (k + 1) (z + 1)`: rows `1 .. k` and the last
`Nat.choose k (z + 1)` columns form `generalRPDA k (z + 1)` with symbols embedded via
`chooseSymB k z`. -/
theorem generalRPDA_succ_bottom_right (k z : ℕ) (j : Fin k) (c : Fin (Nat.choose k (z + 1))) :
    generalRPDA (k + 1) (z + 1) j.succ (chooseColRight k z c) =
      (generalRPDA k (z + 1) j c).map (chooseSymB k z) := by
  by_cases hj : j ∈ (tbOrderEquiv k (z + 1) c).val
  · have hright : generalRPDA k (z + 1) j c = none :=
      (generalRPDA_eq_none_iff k (z + 1) j c).mpr hj
    rw [hright, Option.map_none, generalRPDA_eq_none_iff, tbOrderEquiv_succ_succ_right]
    exact Finset.mem_map.mpr ⟨j, hj, rfl⟩
  · obtain ⟨t, ht⟩ : ∃ t, generalRPDA k (z + 1) j c = some t :=
      Option.ne_none_iff_exists'.mp fun hnone ↦
        hj ((generalRPDA_eq_none_iff k (z + 1) j c).mp hnone)
    obtain ⟨_, heq⟩ := (generalRPDA_eq_some_iff k (z + 1) j c t).mp ht
    rw [ht, Option.map_some, generalRPDA_eq_some_iff, tbOrderEquiv_succ_succ_right]
    refine ⟨by simp [hj], ?_⟩
    change insert j.succ ((tbOrderEquiv k (z + 1) c).val.map (Fin.succEmb k)) =
      (btOrderEquiv (k + 1) (z + 2)
        (Fin.castLE (by rw [Nat.choose_succ_succ']; exact Nat.le_add_left _ _) t)).val
    rw [btOrderEquiv_succ_succ_castLE, ← heq, Finset.map_insert, Fin.coe_succEmb]

/-- Unified recursive block decomposition of `generalRPDA (k + 1) Z` for any `1 ≤ Z`:
the left `Nat.choose k (Z - 1)` columns have empty top row and shifted symbols of
`generalRPDA k (Z - 1)`, while the right `Nat.choose k Z` columns have `generalRPDA k Z` below
and the `Nat.choose k Z` symbols of the left block in inverse order in the top row. -/
theorem generalRPDA_succ_of_one_le (k Z : ℕ) (hZ : 1 ≤ Z) :
    (∀ c : Fin (Nat.choose k (Z - 1)),
      generalRPDA (k + 1) Z 0
        ⟨c.val, by rw [Nat.choose_succ_left k Z hZ]; exact Nat.lt_add_right _ c.isLt⟩ = none) ∧
    (∀ c : Fin (Nat.choose k Z),
      generalRPDA (k + 1) Z 0
        ⟨Nat.choose k (Z - 1) + c.val, by
          rw [Nat.choose_succ_left k Z hZ]
          exact Nat.add_lt_add_left c.isLt _⟩ =
        some ⟨Nat.choose k (Z + 1) + (Fin.rev c).val, by
          have hchoose : Nat.choose (k + 1) (Z + 1) = Nat.choose k (Z + 1) + Nat.choose k Z := by
            rw [Nat.choose_succ_succ', Nat.add_comm]
          rw [hchoose]
          exact Nat.add_lt_add_left (Fin.rev c).isLt _⟩) ∧
    (∀ (j : Fin k) (c : Fin (Nat.choose k (Z - 1))),
      generalRPDA (k + 1) Z j.succ
        ⟨c.val, by rw [Nat.choose_succ_left k Z hZ]; exact Nat.lt_add_right _ c.isLt⟩ =
        (generalRPDA k (Z - 1) j c).map fun t ↦
          ⟨Nat.choose k (Z + 1) + t.val, by
            have hchoose : Nat.choose (k + 1) (Z + 1) = Nat.choose k (Z + 1) + Nat.choose k Z := by
              rw [Nat.choose_succ_succ', Nat.add_comm]
            have ht : t.val < Nat.choose k Z := by
              simpa [Nat.sub_add_cancel hZ] using t.isLt
            rw [hchoose]
            exact Nat.add_lt_add_left ht _⟩) ∧
    (∀ (j : Fin k) (c : Fin (Nat.choose k Z)),
      generalRPDA (k + 1) Z j.succ
        ⟨Nat.choose k (Z - 1) + c.val, by
          rw [Nat.choose_succ_left k Z hZ]
          exact Nat.add_lt_add_left c.isLt _⟩ =
        (generalRPDA k Z j c).map fun t ↦
          ⟨t.val, by
            have hchoose : Nat.choose (k + 1) (Z + 1) = Nat.choose k (Z + 1) + Nat.choose k Z := by
              rw [Nat.choose_succ_succ', Nat.add_comm]
            rw [hchoose]
            exact Nat.lt_add_right _ t.isLt⟩) := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hZ
  simp only [Nat.add_sub_cancel]
  exact ⟨generalRPDA_succ_top_left k z, generalRPDA_succ_top_right k z,
    generalRPDA_succ_bottom_left k z, generalRPDA_succ_bottom_right k z⟩

private theorem tbOrderEquiv_succ_self (Z : ℕ) (k : Fin (Nat.choose (Z + 1) Z)) :
    (tbOrderEquiv (Z + 1) Z k).val =
      Finset.univ.erase (Fin.rev (k.cast (Nat.choose_succ_self_right Z))) := by
  induction Z with
  | zero =>
    have hk : k = ⟨0, by simp⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq k.isLt (Nat.choose_zero_right 1)))
    rw [hk]
    ext j
    fin_cases j
    simp
  | succ n ih =>
    rcases chooseCol_cases (n + 1) n k with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · rw [tbOrderEquiv_succ_succ_left, ih u]
      have hrev :
          Fin.rev ((chooseColLeft (n + 1) n u).cast (Nat.choose_succ_self_right (n + 1))) =
            (Fin.rev (u.cast (Nat.choose_succ_self_right n))).succ := by
        apply Fin.ext
        simp only [Fin.val_rev, Fin.val_cast, val_chooseColLeft, Fin.val_succ]
        have hu := u.isLt
        have hch : (n + 1).choose n = n + 1 := Nat.choose_succ_self_right n
        omega
      rw [hrev]
      ext y
      refine Fin.cases ?_ ?_ y
      · simp [(Fin.succ_ne_zero _).symm]
      · intro i
        simp
    · have hv0 : v = ⟨0, by simp⟩ := Fin.ext (by have := v.isLt; simp at this; omega)
      subst hv0
      rw [tbOrderEquiv_succ_succ_right]
      have hfull : (tbOrderEquiv (n + 1) (n + 1) ⟨0, by simp⟩).val = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [(tbOrderEquiv (n + 1) (n + 1) ⟨0, by simp⟩).prop, Fintype.card_fin]
      have hrev :
          Fin.rev ((chooseColRight (n + 1) n ⟨0, by simp⟩).cast
            (Nat.choose_succ_self_right (n + 1))) = 0 := by
        apply Fin.ext
        simp [Nat.choose_succ_self_right]
      rw [hfull, hrev]
      ext y
      refine Fin.cases ?_ ?_ y <;> simp

/-- Base case `F = Z + 1`: `generalRPDA (Z + 1) Z` is a `(Z + 1) × (Z + 1)` array with symbol
`0` along its anti-diagonal `j = Fin.rev k` and empty cells elsewhere. -/
theorem generalRPDA_diag_base (Z : ℕ) (j k : Fin (Z + 1)) :
    generalRPDA (Z + 1) Z j (k.cast (Nat.choose_succ_self_right Z).symm) =
      if j = Fin.rev k then
        some ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩
      else
        none := by
  let k' : Fin (Nat.choose (Z + 1) Z) := k.cast (Nat.choose_succ_self_right Z).symm
  have hk'_cast : k'.cast (Nat.choose_succ_self_right Z) = k := by
    ext
    rfl
  by_cases hjk : j = Fin.rev k
  · rw [ite_eq_left hjk, generalRPDA_eq_some_iff]
    have hj_not : j ∉ (tbOrderEquiv (Z + 1) Z k').val := by
      rw [tbOrderEquiv_succ_self, hk'_cast, Finset.mem_erase]
      exact fun h ↦ h.1 hjk
    refine ⟨hj_not, ?_⟩
    have h1 : insert j (tbOrderEquiv (Z + 1) Z k').val = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem hj_not, (tbOrderEquiv (Z + 1) Z k').prop, Fintype.card_fin]
    have h2 :
        (btOrderEquiv (Z + 1) (Z + 1) ⟨0, by rw [Nat.choose_self]; exact Nat.zero_lt_one⟩).val =
          Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [(btOrderEquiv (Z + 1) (Z + 1) _).prop, Fintype.card_fin]
    exact h1.trans h2.symm
  · rw [ite_eq_right hjk, generalRPDA_eq_none_iff, tbOrderEquiv_succ_self, hk'_cast]
    exact Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩

end GeneralConstruction

section ConstructionsAndExamples

private def tbContains : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | _ + 1, 0, _, _ => false
  | n + 1, r + 1, k, j =>
    if k < Nat.choose n r then
      match j with
      | 0 => true
      | j' + 1 => tbContains n r k j'
    else
      match j with
      | 0 => false
      | j' + 1 => tbContains n (r + 1) (k - Nat.choose n r) j'

private theorem mem_tbOrderEquiv_iff :
    ∀ (F r : ℕ) (k : Fin (Nat.choose F r)) (j : Fin F),
      j ∈ (tbOrderEquiv F r k).val ↔ tbContains F r k.val j.val = true
  | 0, _, _, j => Fin.elim0 j
  | _ + 1, 0, _, j => by
    simp [tbContains]
  | n + 1, r + 1, k, j => by
    rcases chooseCol_cases n r k with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · rw [tbOrderEquiv_succ_succ_left]
      have hlt : (chooseColLeft n r u).val < Nat.choose n r := u.isLt
      refine Fin.cases ?_ ?_ j
      · simp [tbContains]
      · intro i
        simp [tbContains, mem_tbOrderEquiv_iff n r u i]
    · rw [tbOrderEquiv_succ_succ_right]
      have hnot : ¬((chooseColRight n r v).val < Nat.choose n r) := by simp
      refine Fin.cases ?_ ?_ j
      · simp [tbContains]
      · intro i
        simp [tbContains, mem_tbOrderEquiv_iff n (r + 1) v i]

private theorem mem_btOrderEquiv_iff (F r : ℕ) (t : Fin (Nat.choose F r)) (j : Fin F) :
    j ∈ (btOrderEquiv F r t).val ↔
      tbContains F r (Nat.choose F r - 1 - t.val) j.val = true := by
  have hidx : Nat.choose F r - (t.val + 1) = Nat.choose F r - 1 - t.val := by omega
  rw [btOrderEquiv_apply, mem_tbOrderEquiv_iff, Fin.val_rev, hidx]

private def checkCell (F Z : ℕ) (j : Fin F) (k : Fin (Nat.choose F Z)) :
    Option (Fin (Nat.choose F (Z + 1))) → Bool
  | none => tbContains F Z k.val j.val
  | some t =>
    !tbContains F Z k.val j.val &&
      (List.finRange F).all fun i ↦
        (decide (i = j) || tbContains F Z k.val i.val) ==
          tbContains F (Z + 1) (Nat.choose F (Z + 1) - 1 - t.val) i.val

private theorem eq_generalRPDA_of_check (F Z : ℕ)
    (R : Fin F → Fin (Nat.choose F Z) → Option (Fin (Nat.choose F (Z + 1))))
    (h : ((List.finRange F).all fun j ↦
      (List.finRange (Nat.choose F Z)).all fun k ↦ checkCell F Z j k (R j k)) = true) :
    R = generalRPDA F Z := by
  rw [List.all_eq_true] at h
  funext j k
  have hk := List.all_eq_true.mp (h j (List.mem_finRange j)) k (List.mem_finRange k)
  rcases hR : R j k with _ | t
  · rw [hR] at hk
    exact ((generalRPDA_eq_none_iff F Z j k).mpr ((mem_tbOrderEquiv_iff F Z k j).mpr hk)).symm
  · rw [hR] at hk
    simp only [checkCell, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.mem_finRange, true_implies, beq_iff_eq] at hk
    symm
    rw [generalRPDA_eq_some_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_tbOrderEquiv_iff]
      simp [hk.1]
    · ext i
      rw [Finset.mem_insert, mem_tbOrderEquiv_iff, mem_btOrderEquiv_iff]
      have hi : (decide (i = j) || tbContains F Z k.val i.val) = true ↔
          tbContains F (Z + 1) (Nat.choose F (Z + 1) - 1 - t.val) i.val = true := by
        rw [hk.2 i]
      simpa only [Bool.or_eq_true, decide_eq_true_eq] using hi

/-- Existence of an `RPDA(F, Nat.choose F 1, 1)` for every `F : ℕ`. -/
theorem exists_isRPDA_choose_one (F : ℕ) :
    ∃ R : Fin F → Fin (Nat.choose F 1) → Option (Fin (Nat.choose F 2)),
      IsRPDA F (Nat.choose F 1) 1 R :=
  ⟨generalRPDA F 1, isRPDA_generalRPDA F 1⟩

/-- Top row of `generalRPDA (k + 1) 1`: column `0` is empty and columns `1 .. k` contain
`k * (k - 1) / 2 + k - 1` down to `k * (k - 1) / 2`. -/
theorem generalRPDA_one_top (k : ℕ) (c : Fin k) :
    generalRPDA (k + 1) 1 0 (chooseColRight k 0 (c.cast (Nat.choose_one_right k).symm)) =
      some (chooseSymA k 0 (Fin.rev (c.cast (Nat.choose_one_right k).symm))) :=
  generalRPDA_succ_top_right k 0 (c.cast (Nat.choose_one_right k).symm)

/-- First column of `generalRPDA (k + 1) 1`: row `0` is empty and rows `1 .. k` contain
`k * (k - 1) / 2 + k - 1` down to `k * (k - 1) / 2` from top to bottom. -/
theorem generalRPDA_one_left_col (k : ℕ) (j : Fin k) :
    generalRPDA (k + 1) 1 j.succ (chooseColLeft k 0 ⟨0, by simp⟩) =
      some (chooseSymA k 0
        ⟨(Fin.rev j).val, by rw [Nat.choose_one_right]; exact (Fin.rev j).isLt⟩) := by
  rw [generalRPDA_succ_bottom_left k 0 j ⟨0, by simp⟩]
  have h1 : ∀ (n : ℕ) (i : Fin n),
      (tbOrderEquiv n 1 ⟨i.val, by rw [Nat.choose_one_right]; exact i.isLt⟩).val = {i} := by
    intro n
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ m ih =>
      intro i
      refine Fin.cases ?_ ?_ i
      · have hcast :
            (⟨(0 : Fin (m + 1)).val, by rw [Nat.choose_one_right]; exact (0 : Fin (m + 1)).isLt⟩ :
              Fin (Nat.choose (m + 1) 1)) = chooseColLeft m 0 ⟨0, by simp⟩ :=
          Fin.ext rfl
        rw [hcast, tbOrderEquiv_succ_succ_left]
        ext y
        refine Fin.cases ?_ ?_ y <;> simp
      · intro r
        have hcast :
            (⟨r.succ.val, by rw [Nat.choose_one_right]; exact r.succ.isLt⟩ :
              Fin (Nat.choose (m + 1) 1)) =
              chooseColRight m 0 ⟨r.val, by rw [Nat.choose_one_right]; exact r.isLt⟩ := by
          apply Fin.ext
          simp [Nat.add_comm]
        rw [hcast, tbOrderEquiv_succ_succ_right, ih r]
        simp
  have h0 :
      generalRPDA k 0 j ⟨0, by simp⟩ =
        some ⟨(Fin.rev j).val, by rw [Nat.choose_one_right]; exact (Fin.rev j).isLt⟩ := by
    rw [generalRPDA_eq_some_iff]
    refine ⟨by simp, ?_⟩
    ext y
    rw [btOrderEquiv_apply]
    have hrev_eq :
        Fin.rev (⟨(Fin.rev j).val, by rw [Nat.choose_one_right]; exact (Fin.rev j).isLt⟩ :
          Fin (Nat.choose k 1)) =
          ⟨j.val, by rw [Nat.choose_one_right]; exact j.isLt⟩ := by
      apply Fin.ext
      simp only [Fin.val_rev, Nat.choose_one_right]
      have hj := j.isLt
      omega
    rw [hrev_eq, h1 k j]
    simp [eq_comm]
  rw [h0, Option.map_some]

private def example311Grid (j k : Fin 5) : ℕ :=
  match j.val, k.val with
  | 0, 1 => 10 | 0, 2 => 9 | 0, 3 => 8 | 0, 4 => 7
  | 1, 0 => 10 | 1, 2 => 6 | 1, 3 => 5 | 1, 4 => 4
  | 2, 0 => 9  | 2, 1 => 6 | 2, 3 => 3 | 2, 4 => 2
  | 3, 0 => 8  | 3, 1 => 5 | 3, 2 => 3 | 3, 4 => 1
  | 4, 0 => 7  | 4, 1 => 4 | 4, 2 => 2 | 4, 3 => 1
  | _, _ => 0

private def example311RectRow (j₁ : Fin 5) : Prop :=
  ∀ k₁ : Fin 5, example311Grid j₁ k₁ ≠ 0 →
    ∀ j₂ : Fin 5, ∀ k₂ : Fin 5, example311Grid j₁ k₁ = example311Grid j₂ k₂ →
      (j₁, k₁) ≠ (j₂, k₂) → example311Grid j₁ k₂ = 0 ∧ example311Grid j₂ k₁ = 0

private theorem example311RectRow_0 : example311RectRow 0 := by dsimp [example311RectRow]; decide
private theorem example311RectRow_1 : example311RectRow 1 := by dsimp [example311RectRow]; decide
private theorem example311RectRow_2 : example311RectRow 2 := by dsimp [example311RectRow]; decide
private theorem example311RectRow_3 : example311RectRow 3 := by dsimp [example311RectRow]; decide
private theorem example311RectRow_4 : example311RectRow 4 := by dsimp [example311RectRow]; decide

/-- Concrete `5 × 5` placement delivery array with `Z = 1` over `10` symbols. -/
def example311 : Fin 5 → Fin 5 → Option (Fin 10) :=
  ofNatGrid (s := 10) fun j k ↦
    match j.val, k.val with
    | 0, 1 => 10 | 0, 2 => 9 | 0, 3 => 8 | 0, 4 => 7
    | 1, 0 => 10 | 1, 2 => 6 | 1, 3 => 5 | 1, 4 => 4
    | 2, 0 => 9  | 2, 1 => 6 | 2, 3 => 3 | 2, 4 => 2
    | 3, 0 => 8  | 3, 1 => 5 | 3, 2 => 3 | 3, 4 => 1
    | 4, 0 => 7  | 4, 1 => 4 | 4, 2 => 2 | 4, 3 => 1
    | _, _ => 0

private theorem example311_eq_grid : example311 = ofNatGrid (s := 10) example311Grid := rfl

/-- `example311` is a valid `PDA(5, 5, 1)` over `Fin 10`. -/
theorem isPDA_example311 : IsPDA 5 5 1 example311 := by
  have hg : ∀ j k : Fin 5, example311Grid j k ≤ 10 := by decide
  rw [example311_eq_grid, isPDA_ofNatGrid_iff hg]
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro j₁
  rcases j₁ with ⟨_ | _ | _ | _ | _ | _, hj₁⟩
  · exact example311RectRow_0
  · exact example311RectRow_1
  · exact example311RectRow_2
  · exact example311RectRow_3
  · exact example311RectRow_4
  · omega

/-- `example311` is a restricted PDA (`RPDA(5, 5, 1)`). -/
theorem isRPDA_example311 : IsRPDA 5 5 1 example311 :=
  isRPDA_def.mpr ⟨isPDA_example311, by decide⟩

/-- `example311` coincides entrywise with `generalRPDA 5 1`. -/
theorem example311_eq_generalRPDA : example311 = generalRPDA 5 1 :=
  eq_generalRPDA_of_check 5 1 example311 rfl

/-- Existence of an `RPDA(F, Nat.choose F 2, 2)` for every `F : ℕ`. -/
theorem exists_isRPDA_choose_two (F : ℕ) :
    ∃ R : Fin F → Fin (Nat.choose F 2) → Option (Fin (Nat.choose F 3)),
      IsRPDA F (Nat.choose F 2) 2 R :=
  ⟨generalRPDA F 2, isRPDA_generalRPDA F 2⟩

/-- Row-triple characterization for `generalRPDA F 2`: symbol `t` appears in the `t`-th `3`-subset
of `Fin F` in BT order. -/
theorem generalRPDA_two_symRows (F : ℕ) (t : Fin (Nat.choose F 3)) :
    symRows (generalRPDA F 2) t = (btOrderEquiv F 3 t).val :=
  symRows_generalRPDA F 2 t

private theorem tbOrderEquiv_zero_eq_Iio :
    ∀ (r F : ℕ) (h : r ≤ F),
      (tbOrderEquiv F r ⟨0, Nat.choose_pos h⟩).val =
        Finset.univ.filter fun j : Fin F ↦ j.val < r
  | 0, F, _ => by
    rcases F with _ | n
    · ext j; exact Fin.elim0 j
    · ext j; simp
  | r + 1, 0, h => by omega
  | r + 1, n + 1, h => by
    have hcast :
        (⟨0, Nat.choose_pos h⟩ : Fin (Nat.choose (n + 1) (r + 1))) =
          chooseColLeft n r ⟨0, Nat.choose_pos (by omega)⟩ :=
      Fin.ext rfl
    rw [hcast, tbOrderEquiv_succ_succ_left, tbOrderEquiv_zero_eq_Iio r n (by omega)]
    ext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro i
      simp

private def shiftFinEmb (m F : ℕ) (h : m ≤ F) : Fin m ↪ Fin F :=
  ⟨fun j ↦ ⟨F - m + j.val, by omega⟩, fun a b hab ↦
    Fin.ext (by have hv := congrArg (fun x : Fin F ↦ x.val) hab; dsimp at hv; omega)⟩

@[simp]
private theorem val_shiftFinEmb (m F : ℕ) (h : m ≤ F) (j : Fin m) :
    (shiftFinEmb m F h j).val = F - m + j.val :=
  rfl

private theorem btOrderEquiv_three_medium_eq :
    ∀ (F : ℕ) (hF : 5 ≤ F) (i : ℕ) (hi : i < 10),
      (btOrderEquiv F 3 ⟨i, lt_of_lt_of_le hi (by
        have h5 : Nat.choose 5 3 = 10 := by decide
        exact h5 ▸ Nat.choose_le_choose 3 hF)⟩).val =
        (btOrderEquiv 5 3 ⟨i, hi⟩).val.map (shiftFinEmb 5 F hF)
  | 0, hF, _, _ => by omega
  | 1, hF, _, _ => by omega
  | 2, hF, _, _ => by omega
  | 3, hF, _, _ => by omega
  | 4, hF, _, _ => by omega
  | 5, _, i, hi => by
    ext j
    simp only [Finset.mem_map]
    constructor
    · intro hj
      exact ⟨j, hj, Fin.ext (by simp)⟩
    · rintro ⟨x, hx, rfl⟩
      convert hx using 1
      ext
      simp
  | n + 6, hF, i, hi => by
    have hn5 : 5 ≤ n + 5 := by omega
    have hi_n5 : i < Nat.choose (n + 5) 3 :=
      lt_of_lt_of_le hi (by
        have h5 : Nat.choose 5 3 = 10 := by decide
        exact h5 ▸ Nat.choose_le_choose 3 hn5)
    have hcast :
        (⟨i, lt_of_lt_of_le hi (by
          have h5 : Nat.choose 5 3 = 10 := by decide
          exact h5 ▸ Nat.choose_le_choose 3 hF)⟩ : Fin (Nat.choose (n + 6) 3)) =
          Fin.castLE (by rw [Nat.choose_succ_succ']; exact Nat.le_add_left _ _) ⟨i, hi_n5⟩ :=
      Fin.ext rfl
    rw [hcast, btOrderEquiv_succ_succ_castLE, btOrderEquiv_three_medium_eq (n + 5) hn5 i hi]
    ext y
    simp only [Finset.mem_map, Fin.coe_succEmb]
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, Fin.ext (by simp; omega)⟩
    · rintro ⟨z, hz, heq⟩
      refine ⟨⟨n + 5 - 5 + z.val, by omega⟩, ⟨z, hz, rfl⟩, Fin.ext ?_⟩
      have hv := congrArg (fun w : Fin (n + 6) ↦ w.val) heq
      simp only [Fin.val_succ, val_shiftFinEmb] at hv ⊢
      omega

private theorem btOrderEquiv_5_3_eq_of_decide (t : Fin (Nat.choose 5 3)) (S : Finset (Fin 5))
    (h : ((List.finRange 5).all fun j ↦
      tbContains 5 3 (Nat.choose 5 3 - 1 - t.val) j.val == decide (j ∈ S)) = true) :
    (btOrderEquiv 5 3 t).val = S := by
  rw [List.all_eq_true] at h
  ext j
  rw [mem_btOrderEquiv_iff]
  have hj := beq_iff_eq.mp (h j (List.mem_finRange j))
  have hj' : tbContains 5 3 (Nat.choose 5 3 - 1 - t.val) j.val = true ↔ decide (j ∈ S) = true := by
    rw [hj]
  simpa only [decide_eq_true_eq] using hj'

private theorem symRows_two_triple_of_five (F : ℕ) (hF : 5 ≤ F) (i : ℕ) (hi : i < 10)
    (a b c : Fin 5) (h5 : (btOrderEquiv 5 3 ⟨i, hi⟩).val = {a, b, c})
    (ja jb jc : Fin F) (ha : ja.val = F - 5 + a.val)
    (hb : jb.val = F - 5 + b.val) (hc : jc.val = F - 5 + c.val) :
    symRows (generalRPDA F 2)
      ⟨i, lt_of_lt_of_le hi (by
        have h5c : Nat.choose 5 3 = 10 := by decide
        exact h5c ▸ Nat.choose_le_choose 3 hF)⟩ = {ja, jb, jc} := by
  rw [symRows_generalRPDA, btOrderEquiv_three_medium_eq F hF i hi, h5]
  ext j
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (Fin.ext (by simp [ha]))
    · exact Or.inr (Or.inl (Fin.ext (by simp [hb])))
    · exact Or.inr (Or.inr (Fin.ext (by simp [hc])))
  · rintro (rfl | rfl | rfl)
    · exact ⟨a, Or.inl rfl, Fin.ext (by simp [ha])⟩
    · exact ⟨b, Or.inr (Or.inl rfl), Fin.ext (by simp [hb])⟩
    · exact ⟨c, Or.inr (Or.inr rfl), Fin.ext (by simp [hc])⟩

/-- Explicit row triples in `generalRPDA F 2` for the first four symbols (`t = 0, 1, 2, 3`),
the fifth and tenth symbols (`t = 4, 9`), and the last symbol (`t = Nat.choose F 3 - 1`). -/
theorem generalRPDA_two_symRows_triples (F : ℕ) (hF : 5 ≤ F) :
    symRows (generalRPDA F 2) ⟨0, lt_of_lt_of_le (by decide : 0 < 10) (by
        have h5 : Nat.choose 5 3 = 10 := by decide
        exact h5 ▸ Nat.choose_le_choose 3 hF)⟩ =
      {⟨F - 3, by omega⟩, ⟨F - 2, by omega⟩, ⟨F - 1, by omega⟩} ∧
    symRows (generalRPDA F 2) ⟨1, lt_of_lt_of_le (by decide : 1 < 10) (by
        have h5 : Nat.choose 5 3 = 10 := by decide
        exact h5 ▸ Nat.choose_le_choose 3 hF)⟩ =
      {⟨F - 4, by omega⟩, ⟨F - 2, by omega⟩, ⟨F - 1, by omega⟩} ∧
    symRows (generalRPDA F 2) ⟨2, lt_of_lt_of_le (by decide : 2 < 10) (by
        have h5 : Nat.choose 5 3 = 10 := by decide
        exact h5 ▸ Nat.choose_le_choose 3 hF)⟩ =
      {⟨F - 4, by omega⟩, ⟨F - 3, by omega⟩, ⟨F - 1, by omega⟩} ∧
    symRows (generalRPDA F 2) ⟨3, lt_of_lt_of_le (by decide : 3 < 10) (by
        have h5 : Nat.choose 5 3 = 10 := by decide
        exact h5 ▸ Nat.choose_le_choose 3 hF)⟩ =
      {⟨F - 4, by omega⟩, ⟨F - 3, by omega⟩, ⟨F - 2, by omega⟩} ∧
    symRows (generalRPDA F 2) ⟨4, lt_of_lt_of_le (by decide : 4 < 10) (by
        have h5 : Nat.choose 5 3 = 10 := by decide
        exact h5 ▸ Nat.choose_le_choose 3 hF)⟩ =
      {⟨F - 5, by omega⟩, ⟨F - 2, by omega⟩, ⟨F - 1, by omega⟩} ∧
    symRows (generalRPDA F 2) ⟨9, lt_of_lt_of_le (by decide : 9 < 10) (by
        have h5 : Nat.choose 5 3 = 10 := by decide
        exact h5 ▸ Nat.choose_le_choose 3 hF)⟩ =
      {⟨F - 5, by omega⟩, ⟨F - 4, by omega⟩, ⟨F - 3, by omega⟩} ∧
    symRows (generalRPDA F 2) ⟨Nat.choose F 3 - 1, Nat.sub_lt (Nat.choose_pos (by omega))
        Nat.zero_lt_one⟩ =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
  have h5_0 : (btOrderEquiv 5 3 ⟨0, by decide⟩).val = {2, 3, 4} :=
    btOrderEquiv_5_3_eq_of_decide _ _ rfl
  have h5_1 : (btOrderEquiv 5 3 ⟨1, by decide⟩).val = {1, 3, 4} :=
    btOrderEquiv_5_3_eq_of_decide _ _ rfl
  have h5_2 : (btOrderEquiv 5 3 ⟨2, by decide⟩).val = {1, 2, 4} :=
    btOrderEquiv_5_3_eq_of_decide _ _ rfl
  have h5_3 : (btOrderEquiv 5 3 ⟨3, by decide⟩).val = {1, 2, 3} :=
    btOrderEquiv_5_3_eq_of_decide _ _ rfl
  have h5_4 : (btOrderEquiv 5 3 ⟨4, by decide⟩).val = {0, 3, 4} :=
    btOrderEquiv_5_3_eq_of_decide _ _ rfl
  have h5_9 : (btOrderEquiv 5 3 ⟨9, by decide⟩).val = {0, 1, 2} :=
    btOrderEquiv_5_3_eq_of_decide _ _ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact symRows_two_triple_of_five F hF 0 (by decide) 2 3 4 h5_0 _ _ _
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  · exact symRows_two_triple_of_five F hF 1 (by decide) 1 3 4 h5_1 _ _ _
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  · exact symRows_two_triple_of_five F hF 2 (by decide) 1 2 4 h5_2 _ _ _
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  · exact symRows_two_triple_of_five F hF 3 (by decide) 1 2 3 h5_3 _ _ _
      (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  · exact symRows_two_triple_of_five F hF 4 (by decide) 0 3 4 h5_4 _ _ _
      (by dsimp) (by dsimp; omega) (by dsimp; omega)
  · exact symRows_two_triple_of_five F hF 9 (by decide) 0 1 2 h5_9 _ _ _
      (by dsimp) (by dsimp; omega) (by dsimp; omega)
  · rw [symRows_generalRPDA, btOrderEquiv_apply]
    have hrev :
        Fin.rev (⟨Nat.choose F 3 - 1, Nat.sub_lt (Nat.choose_pos (by omega)) Nat.zero_lt_one⟩ :
          Fin (Nat.choose F 3)) = ⟨0, Nat.choose_pos (by omega)⟩ := by
      apply Fin.ext
      simp only [Fin.val_rev]
      have hpos : 1 ≤ Nat.choose F 3 := Nat.choose_pos (by omega)
      omega
    rw [hrev, tbOrderEquiv_zero_eq_Iio 3 F (by omega)]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    omega

/-- For `F = 5`, symbol `4` (1-based element `5`) in `generalRPDA 5 2` appears in rows
`{0, 3, 4}` (1-based `{1, 4, 5}`), rather than `{0, 2, 3}` (1-based `{1, 3, 4}`). -/
theorem symRows_generalRPDA_5_2_four :
    symRows (generalRPDA 5 2) ⟨4, by decide⟩ = {0, 3, 4} ∧
      symRows (generalRPDA 5 2) ⟨4, by decide⟩ ≠ {0, 2, 3} := by
  have h4 : symRows (generalRPDA 5 2) ⟨4, by decide⟩ = {0, 3, 4} := by
    rw [symRows_generalRPDA]
    exact btOrderEquiv_5_3_eq_of_decide _ _ rfl
  refine ⟨h4, ?_⟩
  rw [h4]
  decide

private def example314Grid (j : Fin 5) (k : Fin 10) : ℕ :=
  match j.val, k.val with
  | 0, 4 => 10 | 0, 5 => 9 | 0, 6 => 8 | 0, 7 => 7 | 0, 8 => 6 | 0, 9 => 5
  | 1, 1 => 10 | 1, 2 => 9 | 1, 3 => 8 | 1, 7 => 4 | 1, 8 => 3 | 1, 9 => 2
  | 2, 0 => 10 | 2, 2 => 7 | 2, 3 => 6 | 2, 5 => 4 | 2, 6 => 3 | 2, 9 => 1
  | 3, 0 => 9  | 3, 1 => 7 | 3, 3 => 5 | 3, 4 => 4 | 3, 6 => 2 | 3, 8 => 1
  | 4, 0 => 8  | 4, 1 => 6 | 4, 2 => 5 | 4, 4 => 3 | 4, 5 => 2 | 4, 7 => 1
  | _, _ => 0

private def example314RectRow (j₁ : Fin 5) : Prop :=
  ∀ k₁ : Fin 10, example314Grid j₁ k₁ ≠ 0 →
    ∀ j₂ : Fin 5, ∀ k₂ : Fin 10, example314Grid j₁ k₁ = example314Grid j₂ k₂ →
      (j₁, k₁) ≠ (j₂, k₂) → example314Grid j₁ k₂ = 0 ∧ example314Grid j₂ k₁ = 0

private theorem example314RectRow_0 : example314RectRow 0 := by dsimp [example314RectRow]; decide
private theorem example314RectRow_1 : example314RectRow 1 := by dsimp [example314RectRow]; decide
private theorem example314RectRow_2 : example314RectRow 2 := by dsimp [example314RectRow]; decide
private theorem example314RectRow_3 : example314RectRow 3 := by dsimp [example314RectRow]; decide
private theorem example314RectRow_4 : example314RectRow 4 := by dsimp [example314RectRow]; decide

/-- Concrete `5 × 10` placement delivery array with `Z = 2` over `10` symbols. -/
def example314 : Fin 5 → Fin 10 → Option (Fin 10) :=
  ofNatGrid (s := 10) fun j k ↦
    match j.val, k.val with
    | 0, 4 => 10 | 0, 5 => 9 | 0, 6 => 8 | 0, 7 => 7 | 0, 8 => 6 | 0, 9 => 5
    | 1, 1 => 10 | 1, 2 => 9 | 1, 3 => 8 | 1, 7 => 4 | 1, 8 => 3 | 1, 9 => 2
    | 2, 0 => 10 | 2, 2 => 7 | 2, 3 => 6 | 2, 5 => 4 | 2, 6 => 3 | 2, 9 => 1
    | 3, 0 => 9  | 3, 1 => 7 | 3, 3 => 5 | 3, 4 => 4 | 3, 6 => 2 | 3, 8 => 1
    | 4, 0 => 8  | 4, 1 => 6 | 4, 2 => 5 | 4, 4 => 3 | 4, 5 => 2 | 4, 7 => 1
    | _, _ => 0

private theorem example314_eq_grid : example314 = ofNatGrid (s := 10) example314Grid := rfl

/-- `example314` is a valid `PDA(5, 10, 2)` over `Fin 10`. -/
theorem isPDA_example314 : IsPDA 5 10 2 example314 := by
  have hg : ∀ (j : Fin 5) (k : Fin 10), example314Grid j k ≤ 10 := by decide
  rw [example314_eq_grid, isPDA_ofNatGrid_iff hg]
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro j₁
  rcases j₁ with ⟨_ | _ | _ | _ | _ | _, hj₁⟩
  · exact example314RectRow_0
  · exact example314RectRow_1
  · exact example314RectRow_2
  · exact example314RectRow_3
  · exact example314RectRow_4
  · omega

/-- `example314` is a restricted PDA (`RPDA(5, 10, 2)`). -/
theorem isRPDA_example314 : IsRPDA 5 10 2 example314 :=
  isRPDA_def.mpr ⟨isPDA_example314, by decide⟩

/-- `example314` coincides entrywise with `generalRPDA 5 2`. -/
theorem example314_eq_generalRPDA : example314 = generalRPDA 5 2 :=
  eq_generalRPDA_of_check 5 2 example314 rfl

/-- Existence of an `RPDA(F, Nat.choose F 3, 3)` for every `F : ℕ`. -/
theorem exists_isRPDA_choose_three (F : ℕ) :
    ∃ R : Fin F → Fin (Nat.choose F 3) → Option (Fin (Nat.choose F 4)),
      IsRPDA F (Nat.choose F 3) 3 R :=
  ⟨generalRPDA F 3, isRPDA_generalRPDA F 3⟩

private def example316Grid (j : Fin 6) (k : Fin 20) : ℕ :=
  match j.val, k.val with
  | 0, 10 => 15 | 0, 11 => 14 | 0, 12 => 13 | 0, 13 => 12 | 0, 14 => 11
  | 0, 15 => 10 | 0, 16 => 9  | 0, 17 => 8  | 0, 18 => 7  | 0, 19 => 6
  | 1, 4 => 15  | 1, 5 => 14  | 1, 6 => 13  | 1, 7 => 12  | 1, 8 => 11
  | 1, 9 => 10  | 1, 16 => 5  | 1, 17 => 4  | 1, 18 => 3  | 1, 19 => 2
  | 2, 1 => 15  | 2, 2 => 14  | 2, 3 => 13  | 2, 7 => 9   | 2, 8 => 8
  | 2, 9 => 7   | 2, 13 => 5  | 2, 14 => 4  | 2, 15 => 3  | 2, 19 => 1
  | 3, 0 => 15  | 3, 2 => 12  | 3, 3 => 11  | 3, 5 => 9   | 3, 6 => 8
  | 3, 9 => 6   | 3, 11 => 5  | 3, 12 => 4  | 3, 15 => 2  | 3, 18 => 1
  | 4, 0 => 14  | 4, 1 => 12  | 4, 3 => 10  | 4, 4 => 9   | 4, 6 => 7
  | 4, 8 => 6   | 4, 10 => 5  | 4, 12 => 3  | 4, 14 => 2  | 4, 17 => 1
  | 5, 0 => 13  | 5, 1 => 11  | 5, 2 => 10  | 5, 4 => 8   | 5, 5 => 7
  | 5, 7 => 6   | 5, 10 => 4  | 5, 11 => 3  | 5, 13 => 2  | 5, 16 => 1
  | _, _ => 0

private def example316RectRow (j₁ : Fin 6) : Prop :=
  ∀ k₁ : Fin 20, example316Grid j₁ k₁ ≠ 0 →
    ∀ j₂ : Fin 6, ∀ k₂ : Fin 20, example316Grid j₁ k₁ = example316Grid j₂ k₂ →
      (j₁, k₁) ≠ (j₂, k₂) → example316Grid j₁ k₂ = 0 ∧ example316Grid j₂ k₁ = 0

private theorem example316RectRow_0 : example316RectRow 0 := by dsimp [example316RectRow]; decide
private theorem example316RectRow_1 : example316RectRow 1 := by dsimp [example316RectRow]; decide
private theorem example316RectRow_2 : example316RectRow 2 := by dsimp [example316RectRow]; decide
private theorem example316RectRow_3 : example316RectRow 3 := by dsimp [example316RectRow]; decide
private theorem example316RectRow_4 : example316RectRow 4 := by dsimp [example316RectRow]; decide
private theorem example316RectRow_5 : example316RectRow 5 := by dsimp [example316RectRow]; decide

/-- Concrete `6 × 20` placement delivery array with `Z = 3` over `15` symbols. -/
def example316 : Fin 6 → Fin 20 → Option (Fin 15) :=
  ofNatGrid (s := 15) fun j k ↦
    match j.val, k.val with
    | 0, 10 => 15 | 0, 11 => 14 | 0, 12 => 13 | 0, 13 => 12 | 0, 14 => 11
    | 0, 15 => 10 | 0, 16 => 9  | 0, 17 => 8  | 0, 18 => 7  | 0, 19 => 6
    | 1, 4 => 15  | 1, 5 => 14  | 1, 6 => 13  | 1, 7 => 12  | 1, 8 => 11
    | 1, 9 => 10  | 1, 16 => 5  | 1, 17 => 4  | 1, 18 => 3  | 1, 19 => 2
    | 2, 1 => 15  | 2, 2 => 14  | 2, 3 => 13  | 2, 7 => 9   | 2, 8 => 8
    | 2, 9 => 7   | 2, 13 => 5  | 2, 14 => 4  | 2, 15 => 3  | 2, 19 => 1
    | 3, 0 => 15  | 3, 2 => 12  | 3, 3 => 11  | 3, 5 => 9   | 3, 6 => 8
    | 3, 9 => 6   | 3, 11 => 5  | 3, 12 => 4  | 3, 15 => 2  | 3, 18 => 1
    | 4, 0 => 14  | 4, 1 => 12  | 4, 3 => 10  | 4, 4 => 9   | 4, 6 => 7
    | 4, 8 => 6   | 4, 10 => 5  | 4, 12 => 3  | 4, 14 => 2  | 4, 17 => 1
    | 5, 0 => 13  | 5, 1 => 11  | 5, 2 => 10  | 5, 4 => 8   | 5, 5 => 7
    | 5, 7 => 6   | 5, 10 => 4  | 5, 11 => 3  | 5, 13 => 2  | 5, 16 => 1
    | _, _ => 0

private theorem example316_eq_grid : example316 = ofNatGrid (s := 15) example316Grid := rfl

/-- `example316` is a valid `PDA(6, 20, 3)` over `Fin 15`. -/
theorem isPDA_example316 : IsPDA 6 20 3 example316 := by
  have hg : ∀ (j : Fin 6) (k : Fin 20), example316Grid j k ≤ 15 := by decide
  rw [example316_eq_grid, isPDA_ofNatGrid_iff hg]
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro j₁
  rcases j₁ with ⟨_ | _ | _ | _ | _ | _ | _, hj₁⟩
  · exact example316RectRow_0
  · exact example316RectRow_1
  · exact example316RectRow_2
  · exact example316RectRow_3
  · exact example316RectRow_4
  · exact example316RectRow_5
  · omega

/-- `example316` is a restricted PDA (`RPDA(6, 20, 3)`). -/
theorem isRPDA_example316 : IsRPDA 6 20 3 example316 :=
  isRPDA_def.mpr ⟨isPDA_example316, by decide⟩

/-- `example316` coincides entrywise with `generalRPDA 6 3`. -/
theorem example316_eq_generalRPDA : example316 = generalRPDA 6 3 :=
  eq_generalRPDA_of_check 6 3 example316 rfl

end ConstructionsAndExamples

section ReplicationDeletionAndTranspose

private theorem mul_choose_dvd (F Z l : ℕ) :
    (Z + 1) ∣ (l * Nat.choose F Z) * (F - Z) := by
  refine ⟨l * Nat.choose F (Z + 1), ?_⟩
  calc
    (l * Nat.choose F Z) * (F - Z) = l * (Nat.choose F Z * (F - Z)) := Nat.mul_assoc _ _ _
    _ = l * (Nat.choose F (Z + 1) * (Z + 1)) := by rw [← Nat.choose_succ_right_eq F Z]
    _ = (Z + 1) * (l * Nat.choose F (Z + 1)) := by
      rw [Nat.mul_comm (Nat.choose F (Z + 1)) (Z + 1), ← Nat.mul_assoc,
        Nat.mul_comm l (Z + 1), Nat.mul_assoc]

private theorem sub_le_mul_choose_of_mul_lt {F Z l x : ℕ} (hZF : Z + 1 ≤ F) (hl : 1 ≤ l)
    (hx : x * (F - Z) < Z + 1) : x ≤ l * Nat.choose F Z := by
  have hxZ : x ≤ Z := by
    have h1 : 1 ≤ F - Z := by omega
    have hmul : x * 1 ≤ x * (F - Z) := Nat.mul_le_mul_left x h1
    omega
  rcases Nat.eq_zero_or_pos Z with rfl | hZpos
  · have hx0 : x = 0 := by omega
    rw [hx0]
    exact Nat.zero_le _
  · have hchoose_ge : Z + 1 ≤ Nat.choose F Z := by
      have h1 : Nat.choose (Z + 1) Z = Z + 1 := Nat.choose_succ_self_right Z
      exact h1 ▸ Nat.choose_le_choose Z hZF
    have hmul : 1 * (Z + 1) ≤ l * Nat.choose F Z := Nat.mul_le_mul hl hchoose_ge
    omega

private theorem mul_sub_lt_succ_iff_lt_ceil {F Z x : ℕ} (hZF : Z + 1 ≤ F) :
    x * (F - Z) < Z + 1 ↔ x < Nat.ceil ((Z + 1 : ℚ) / (F - Z : ℚ)) := by
  have hZ : Z ≤ F := by omega
  have hpos : (0 : ℚ) < (F : ℚ) - (Z : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  rw [lt_iff_not_ge (a := x), Nat.ceil_le, not_le, lt_div_iff₀ hpos]
  have hcast :
      (x : ℚ) * ((F : ℚ) - (Z : ℚ)) < (Z : ℚ) + 1 ↔
        ((x * (F - Z) : ℕ) : ℚ) < ((Z + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub hZ, Nat.cast_add, Nat.cast_one]
  rw [hcast, Nat.cast_lt]

/-- For `F ≥ Z + 1`, `l ≥ 1`, and `x * (F - Z) < Z + 1`, there exists an
`RPDA(F, l * Nat.choose F Z - x, Z)` over `Fin (l * Nat.choose F (Z + 1))`. -/
theorem exists_isRPDA_mul_choose_sub (F Z l x : ℕ) (hZF : Z + 1 ≤ F) (hl : 1 ≤ l)
    (hx : x * (F - Z) < Z + 1) :
    ∃ R : Fin F → Fin (l * Nat.choose F Z - x) → Option (Fin (l * Nat.choose F (Z + 1))),
      IsRPDA F (l * Nat.choose F Z - x) Z R := by
  have hZ : Z ≤ F := by omega
  have hdvd₁ : (Z + 1) ∣ Nat.choose F Z * (F - Z) := by
    simpa using mul_choose_dvd F Z 1
  obtain ⟨R₁, hR₁⟩ := exists_isRPDA_mul hZ hdvd₁ (isRPDA_generalRPDA F Z) l hl
  exact exists_isRPDA_sub hZ (mul_choose_dvd F Z l) hR₁
    (sub_le_mul_choose_of_mul_lt hZF hl hx) hx

/-- Ceiling-condition form of `exists_isRPDA_mul_choose_sub`: for `F ≥ Z + 1`, `l ≥ 1`, and
`x < Nat.ceil ((Z + 1 : ℚ) / (F - Z : ℚ))`, there exists an
`RPDA(F, l * Nat.choose F Z - x, Z)`. -/
theorem exists_isRPDA_mul_choose_sub_ceil (F Z l x : ℕ) (hZF : Z + 1 ≤ F) (hl : 1 ≤ l)
    (hx : x < Nat.ceil ((Z + 1 : ℚ) / (F - Z : ℚ))) :
    ∃ R : Fin F → Fin (l * Nat.choose F Z - x) → Option (Fin (l * Nat.choose F (Z + 1))),
      IsRPDA F (l * Nat.choose F Z - x) Z R :=
  exists_isRPDA_mul_choose_sub F Z l x hZF hl ((mul_sub_lt_succ_iff_lt_ceil hZF).mpr hx)

/-- Exact delivery-packet formula
`(l * Nat.choose F Z * (F - Z)) / (Z + 1) = l * Nat.choose F (Z + 1)`. -/
theorem mul_choose_sub_div_eq (F Z l : ℕ) :
    (l * Nat.choose F Z * (F - Z)) / (Z + 1) = l * Nat.choose F (Z + 1) := by
  rw [Nat.mul_assoc, ← Nat.choose_succ_right_eq F Z, ← Nat.mul_assoc,
    Nat.mul_div_cancel _ (Nat.succ_pos Z)]

/-- For `F ≥ Z + 1`, `l ≥ 1`, and `x * (F - Z) < Z + 1`, the minimum number of delivery packets
is `s(F, l * Nat.choose F Z - x, Z) = l * Nat.choose F (Z + 1)`. -/
theorem minPackets_mul_choose_sub (F Z l x : ℕ) (hZF : Z + 1 ≤ F) (hl : 1 ≤ l)
    (hx : x * (F - Z) < Z + 1) :
    minPackets F (l * Nat.choose F Z - x) Z (by omega) = l * Nat.choose F (Z + 1) := by
  obtain ⟨R, hR⟩ := exists_isRPDA_mul_choose_sub F Z l x hZF hl hx
  have hopt := (isOptimalPDA_def.mp (isOptimalPDA_of_isRPDA (by omega) hR)).2
  rw [Fintype.card_fin] at hopt
  exact hopt.symm

/-- Ceiling-condition form of `minPackets_mul_choose_sub`: for `F ≥ Z + 1`, `l ≥ 1`, and
`x < Nat.ceil ((Z + 1 : ℚ) / (F - Z : ℚ))`,
`minPackets F (l * Nat.choose F Z - x) Z _ = l * Nat.choose F (Z + 1)`. -/
theorem minPackets_mul_choose_sub_ceil (F Z l x : ℕ) (hZF : Z + 1 ≤ F) (hl : 1 ≤ l)
    (hx : x < Nat.ceil ((Z + 1 : ℚ) / (F - Z : ℚ))) :
    minPackets F (l * Nat.choose F Z - x) Z (by omega) = l * Nat.choose F (Z + 1) :=
  minPackets_mul_choose_sub F Z l x hZF hl ((mul_sub_lt_succ_iff_lt_ceil hZF).mpr hx)

private theorem card_row_empty_generalRPDA_aux :
    ∀ (F z : ℕ) (j : Fin F),
      (Finset.univ.filter fun k : Fin (Nat.choose F (z + 1)) ↦
        (generalRPDA F (z + 1) j k).isNone).card = Nat.choose (F - 1) z
  | 0, _, j => Fin.elim0 j
  | 1, z, j => by
    have hj0 : j = 0 := Subsingleton.elim _ _
    subst hj0
    rcases z with _ | z'
    · have hfilt :
          (Finset.univ.filter fun k : Fin (Nat.choose 1 1) ↦
            (generalRPDA 1 1 0 k).isNone) = Finset.univ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          Option.isNone_iff_eq_none, generalRPDA_eq_none_iff]
        have hk0 : k = ⟨0, by simp⟩ :=
          Fin.ext (by have := k.isLt; simp at this; omega)
        rw [hk0]
        have hfull : (tbOrderEquiv 1 1 ⟨0, by simp⟩).val = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [(tbOrderEquiv 1 1 ⟨0, by simp⟩).prop, Fintype.card_fin]
        rw [hfull]
        exact Finset.mem_univ 0
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
      simp
    · have h0 : Nat.choose 1 (z' + 2) = 0 := by simp [Nat.choose]
      have hfilt :
          (Finset.univ.filter fun k : Fin (Nat.choose 1 (z' + 2)) ↦
            (generalRPDA 1 (z' + 2) 0 k).isNone) = ∅ := by
        ext k
        exact Fin.elim0 (h0 ▸ k)
      rw [hfilt, Finset.card_empty]
      simp
  | m + 2, z, j => by
    let embL : Fin (Nat.choose (m + 1) z) ↪ Fin (Nat.choose (m + 2) (z + 1)) :=
      ⟨chooseColLeft (m + 1) z, chooseColLeft_injective (m + 1) z⟩
    let embR : Fin (Nat.choose (m + 1) (z + 1)) ↪ Fin (Nat.choose (m + 2) (z + 1)) :=
      ⟨chooseColRight (m + 1) z, chooseColRight_injective (m + 1) z⟩
    have hLR : ∀ u v, chooseColLeft (m + 1) z u ≠ chooseColRight (m + 1) z v := fun u v h ↦
      absurd (congrArg Fin.val h) (by have := u.isLt; simp; omega)
    refine Fin.cases ?_ ?_ j
    · have hmap :
          (Finset.univ.filter fun k : Fin (Nat.choose (m + 2) (z + 1)) ↦
            (generalRPDA (m + 2) (z + 1) 0 k).isNone) = Finset.univ.map embL := by
        ext k
        rw [Finset.mem_map]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isNone_iff_eq_none]
        rcases chooseCol_cases (m + 1) z k with ⟨u, rfl⟩ | ⟨v, rfl⟩
        · simp only [generalRPDA_succ_top_left (m + 1) z u, true_iff]
          exact ⟨u, rfl⟩
        · simp only [generalRPDA_succ_top_right (m + 1) z v]
          refine ⟨fun h ↦ (by cases h), ?_⟩
          rintro ⟨u, heq⟩
          exact absurd heq (hLR u v)
      rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      simp
    · intro i
      let LeftSet : Finset (Fin (Nat.choose (m + 2) (z + 1))) :=
        (Finset.univ.filter fun c : Fin (Nat.choose (m + 1) z) ↦
          (generalRPDA (m + 1) z i c).isNone).map embL
      let RightSet : Finset (Fin (Nat.choose (m + 2) (z + 1))) :=
        (Finset.univ.filter fun c : Fin (Nat.choose (m + 1) (z + 1)) ↦
          (generalRPDA (m + 1) (z + 1) i c).isNone).map embR
      have hdisj : Disjoint LeftSet RightSet := by
        rw [Finset.disjoint_left]
        intro k hkL hkR
        rcases Finset.mem_map.mp hkL with ⟨u, _, rfl⟩
        rcases Finset.mem_map.mp hkR with ⟨v, _, heq⟩
        exact hLR u v heq.symm
      have hunion :
          (Finset.univ.filter fun k : Fin (Nat.choose (m + 2) (z + 1)) ↦
            (generalRPDA (m + 2) (z + 1) i.succ k).isNone) = LeftSet ∪ RightSet := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          LeftSet, RightSet, Finset.mem_map, Option.isNone_iff_eq_none]
        rcases chooseCol_cases (m + 1) z k with ⟨u, rfl⟩ | ⟨v, rfl⟩
        · simp only [generalRPDA_succ_bottom_left (m + 1) z i u, Option.map_eq_none_iff]
          refine ⟨fun hu ↦ Or.inl ⟨u, hu, rfl⟩, ?_⟩
          rintro (⟨u', hu', heq⟩ | ⟨v', _, heq⟩)
          · exact (chooseColLeft_injective (m + 1) z heq) ▸ hu'
          · exact absurd heq.symm (hLR u v')
        · simp only [generalRPDA_succ_bottom_right (m + 1) z i v, Option.map_eq_none_iff]
          refine ⟨fun hv ↦ Or.inr ⟨v, hv, rfl⟩, ?_⟩
          rintro (⟨u', _, heq⟩ | ⟨v', hv', heq⟩)
          · exact absurd heq (hLR u' v)
          · exact (chooseColRight_injective (m + 1) z heq) ▸ hv'
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hRight : RightSet.card = Nat.choose m z := by
        rw [Finset.card_map]; simpa using card_row_empty_generalRPDA_aux (m + 1) z i
      rcases z with _ | z'
      · have hLeft : LeftSet.card = 0 := by
          rw [Finset.card_map, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro c _ hnone
          rw [Option.isNone_iff_eq_none, generalRPDA_eq_none_iff] at hnone
          simp at hnone
        rw [hLeft, hRight, Nat.zero_add]; simp
      · have hLeft : LeftSet.card = Nat.choose m z' := by
          rw [Finset.card_map]; simpa using card_row_empty_generalRPDA_aux (m + 1) z' i
        rw [hLeft, hRight]; rfl

/-- For `1 ≤ Z`, every row of `generalRPDA F Z` contains `Nat.choose (F - 1) (Z - 1)` empty
cells. -/
theorem card_row_empty_generalRPDA (F Z : ℕ) (hZ : 1 ≤ Z) (j : Fin F) :
    (Finset.univ.filter fun k : Fin (Nat.choose F Z) ↦
      (generalRPDA F Z j k).isNone).card = Nat.choose (F - 1) (Z - 1) := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hZ
  simpa using card_row_empty_generalRPDA_aux F z j

/-- For `1 ≤ Z`, the transpose of `generalRPDA F Z` is a
`PDA(Nat.choose F Z, F, Nat.choose (F - 1) (Z - 1))` over `Fin (Nat.choose F (Z + 1))`. -/
theorem isPDA_transpose_generalRPDA (F Z : ℕ) (hZ : 1 ≤ Z) :
    IsPDA (Nat.choose F Z) F (Nat.choose (F - 1) (Z - 1)) (transposePDA (generalRPDA F Z)) :=
  (isPDA_generalRPDA F Z).transposePDA (card_row_empty_generalRPDA F Z hZ)

end ReplicationDeletionAndTranspose

end Papers.arxiv_2311_15178
