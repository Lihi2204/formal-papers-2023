module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Bao, Giulio Cerbai, Yunseo
   Choi, Katelyn Gan, Owen Zhang, "On a conjecture on pattern-avoiding machines",
   arXiv:2308.09344 (v1), https://arxiv.org/abs/2308.09344. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09344.Machine132And321
public import PaperLib.Combinatorics.Enumerative.Krattenthaler
public import PaperLib.Combinatorics.PermutationPattern.MeshPattern
public import PaperLib.Combinatorics.PermutationPattern.StackSorting

import Mathlib.Data.Finset.Sort

/-!
# Left-to-Right Minima Grid Decomposition

Constructs the left-to-right minima grid decomposition of a permutation and proves its cell-size
and northeast-emptiness properties for `123`- and `132*`-avoiding permutations, following
Section 3.1 of Bao, Cerbai, Choi, Gan, and Zhang, *On a conjecture on pattern-avoiding machines*
(`arXiv:2308.09344v1`), under standard Lean axioms.

## Main declarations

- `lrMinList`: strictly increasing list of left-to-right minimum indices of a permutation.
- `horizontalStrip`, `verticalStrip`, `gridCell`: horizontal strips `H_i`, vertical strips `B_j`,
  and cells `C_{i, j} = {x ∈ B_j | ω x ∈ H_i}` of the left-to-right minimum grid decomposition.
- `avoidsMeshPattern_perm132Star_iff_no_adj_not_isLRMin`: a permutation avoids `132*` if and only
  if no two adjacent positions both fail to be left-to-right minima while having consecutive
  decreasing values.
- `gridCell_eq_empty_of_gt`: every cell strictly below the main anti-diagonal (`j < i`) is empty.
- `card_gridCell_le_one_of_avoidsMeshPattern_perm132Star` and
  `avoidsMeshPattern_perm132Star_iff_gridCell`: for a `123`-avoiding permutation `ω`, `ω` avoids
  `132*` if and only if every grid cell has cardinality at most `1`.
- `gridCell_eq_empty_of_nonempty_of_lt`: if `ω` avoids `123` and `gridCell ω i j` is nonempty,
  then every cell strictly northeast (`u < i` and `j < v`) is empty.

## Source correspondence

Corresponds to the grid-decomposition part of Section 3.1 (`\label{Dyck}`, lines 629–655) of
`arXiv:2308.09344v1`:

- Grid decomposition definitions and sub-anti-diagonal emptiness (`\label{Dyck}`, lines 629–637):
  `lrMinList`, `horizontalStrip`, `verticalStrip`, `gridCell`, `gridCell_eq_empty_of_gt`.
- Proposition 3.21 (`\label{ltrmin dec}`, lines 639–649):
  `avoidsMeshPattern_perm132Star_iff_no_adj_not_isLRMin`,
  `card_gridCell_le_one_of_avoidsMeshPattern_perm132Star`,
  `avoidsMeshPattern_perm132Star_iff_gridCell`.
- Grid-cell properties of `Av_n(123, 132*)` (lines 651–655):
  `gridCell_eq_empty_of_nonempty_of_lt` (proved for all `123`-avoiding permutations without
  requiring `132*`-avoidance).
-/

public section

namespace Papers.arxiv_2308_09344

open Equiv (Perm)
open Equiv.Perm PatternPerm MeshPattern Finset

private theorem avoids123_iff_avoidsPattern_perm123 {n : ℕ} (ω : Perm (Fin n)) :
    ω.Avoids123 ↔ ω.AvoidsPattern perm123 := by
  rw [avoids123_def, avoidsPattern_perm123_iff]
  exact ⟨fun h i j k hij hjk ⟨h1, h2⟩ ↦ h ⟨i, j, k, hij, hjk, h1, h2⟩,
    fun h ⟨i, j, k, hij, hjk, h1, h2⟩ ↦ h i j k hij hjk ⟨h1, h2⟩⟩

/-! ### Left-to-right minima grid decomposition -/

section GridDecomposition

/-- The strictly increasing list of left-to-right minimum indices of `ω`. -/
def lrMinList {n : ℕ} (ω : Perm (Fin n)) : List (Fin n) :=
  (lrMinFinset ω).sort (· ≤ ·)

theorem lrMinList_def {n : ℕ} (ω : Perm (Fin n)) :
    lrMinList ω = (lrMinFinset ω).sort (· ≤ ·) := by rfl

@[simp, grind =]
theorem mem_lrMinList_iff {n : ℕ} (ω : Perm (Fin n)) (x : Fin n) :
    x ∈ lrMinList ω ↔ ω.IsLRMin x := by
  simp [lrMinList]

private theorem lrMinList_pairwise_lt {n : ℕ} (ω : Perm (Fin n)) :
    (lrMinList ω).Pairwise (· < ·) :=
  (lrMinFinset ω).sortedLT_sort.pairwise

private theorem lrMinList_getElem_isLRMin {n : ℕ} (ω : Perm (Fin n)) {i : ℕ}
    (hi : i < (lrMinList ω).length) : ω.IsLRMin ((lrMinList ω)[i]) :=
  (mem_lrMinList_iff ω _).mp (List.getElem_mem hi)

private theorem lrMinList_getElem_lt {n : ℕ} (ω : Perm (Fin n)) {i j : ℕ}
    (hij : i < j) (hj : j < (lrMinList ω).length) :
    (lrMinList ω)[i]'(hij.trans hj) < (lrMinList ω)[j] :=
  (List.pairwise_iff_getElem.mp (lrMinList_pairwise_lt ω)) i j (hij.trans hj) hj hij

private theorem apply_lrMinList_getElem_lt {n : ℕ} (ω : Perm (Fin n)) {i j : ℕ}
    (hij : i < j) (hj : j < (lrMinList ω).length) :
    ω ((lrMinList ω)[j]) < ω ((lrMinList ω)[i]'(hij.trans hj)) :=
  strictAntiOn_lrMinFinset ω ((mem_lrMinFinset ω _).mpr (lrMinList_getElem_isLRMin ω _))
    ((mem_lrMinFinset ω _).mpr (lrMinList_getElem_isLRMin ω hj)) (lrMinList_getElem_lt ω hij hj)

private theorem lrMinList_getElem_zero {n : ℕ} (ω : Perm (Fin n)) (hn : 0 < n)
    (hlen : 0 < (lrMinList ω).length) : (lrMinList ω)[0] = ⟨0, hn⟩ := by
  have hmem : (⟨0, hn⟩ : Fin n) ∈ lrMinList ω := (mem_lrMinList_iff ω _).mpr (isLRMin_zero ω hn)
  obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmem
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · exact hget
  · have hlt := lrMinList_getElem_lt ω hrpos hr
    rw [hget] at hlt
    exact absurd (Fin.lt_def.mp hlt) (Nat.not_lt_zero _)

private theorem apply_lrMinList_getElem_last {n : ℕ} (ω : Perm (Fin n)) (hn : 0 < n)
    (hlen : 0 < (lrMinList ω).length) :
    ω ((lrMinList ω)[(lrMinList ω).length - 1]'(by omega)) = ⟨0, hn⟩ := by
  have hmem : ω.symm ⟨0, hn⟩ ∈ lrMinList ω :=
    (mem_lrMinList_iff ω _).mpr (isLRMin_inv_zero ω hn)
  obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmem
  by_cases hlast : r = (lrMinList ω).length - 1
  · subst hlast; rw [hget, Equiv.apply_symm_apply]
  · have hlt := apply_lrMinList_getElem_lt ω (show r < (lrMinList ω).length - 1 by omega)
      (by omega)
    rw [hget, Equiv.apply_symm_apply] at hlt
    exact absurd (Fin.lt_def.mp hlt) (Nat.not_lt_zero _)

/-- The `i`-th horizontal strip `{y : Fin n | ω m_i < y < ω m_{i-1}}` (with upper bound `n` when
`i = 0`, and empty when `i ≥ (lrMinList ω).length`) in the left-to-right minimum grid decomposition
of `ω`. -/
def horizontalStrip {n : ℕ} (ω : Perm (Fin n)) (i : ℕ) : Finset (Fin n) :=
  if hi : i < (lrMinList ω).length then
    Finset.univ.filter fun y : Fin n ↦
      (ω ((lrMinList ω)[i])).val < y.val ∧
        y.val < if hi0 : 0 < i then (ω ((lrMinList ω)[i - 1]'(by omega))).val else n
  else ∅

/-- The `j`-th vertical strip `{x : Fin n | m_j < x < m_{j+1}}` (with upper bound `n` when
`j + 1 ≥ (lrMinList ω).length`, and empty when `j ≥ (lrMinList ω).length`) in the left-to-right
minimum grid decomposition of `ω`. -/
def verticalStrip {n : ℕ} (ω : Perm (Fin n)) (j : ℕ) : Finset (Fin n) :=
  if hj : j < (lrMinList ω).length then
    Finset.univ.filter fun x : Fin n ↦
      ((lrMinList ω)[j]).val < x.val ∧
        x.val < if hj1 : j + 1 < (lrMinList ω).length then ((lrMinList ω)[j + 1]).val else n
  else ∅

/-- The `(i, j)`-th cell `{x ∈ verticalStrip ω j | ω x ∈ horizontalStrip ω i}` in the left-to-right
minimum grid decomposition of `ω`. -/
def gridCell {n : ℕ} (ω : Perm (Fin n)) (i j : ℕ) : Finset (Fin n) :=
  (verticalStrip ω j).filter fun x ↦ ω x ∈ horizontalStrip ω i

theorem gridCell_def {n : ℕ} (ω : Perm (Fin n)) (i j : ℕ) :
    gridCell ω i j = (verticalStrip ω j).filter fun x ↦ ω x ∈ horizontalStrip ω i := by rfl

@[simp, grind =]
theorem mem_gridCell_iff {n : ℕ} (ω : Perm (Fin n)) (i j : ℕ) (x : Fin n) :
    x ∈ gridCell ω i j ↔ x ∈ verticalStrip ω j ∧ ω x ∈ horizontalStrip ω i := by
  exact Finset.mem_filter

theorem mem_horizontalStrip_iff {n : ℕ} (ω : Perm (Fin n)) (i : ℕ) (y : Fin n) :
    y ∈ horizontalStrip ω i ↔ ∃ hi : i < (lrMinList ω).length,
      (ω ((lrMinList ω)[i])).val < y.val ∧
        y.val < if hi0 : 0 < i then (ω ((lrMinList ω)[i - 1]'(by omega))).val else n := by
  by_cases hi : i < (lrMinList ω).length <;> simp [horizontalStrip, hi]

theorem mem_verticalStrip_iff {n : ℕ} (ω : Perm (Fin n)) (j : ℕ) (x : Fin n) :
    x ∈ verticalStrip ω j ↔ ∃ hj : j < (lrMinList ω).length,
      ((lrMinList ω)[j]).val < x.val ∧
        x.val < if hj1 : j + 1 < (lrMinList ω).length then ((lrMinList ω)[j + 1]).val else n := by
  by_cases hj : j < (lrMinList ω).length <;> simp [verticalStrip, hj]

private theorem not_isLRMin_of_mem_verticalStrip {n : ℕ} {ω : Perm (Fin n)} {j : ℕ} {x : Fin n}
    (hx : x ∈ verticalStrip ω j) : ¬ ω.IsLRMin x := by
  obtain ⟨hj, hlo, hhi⟩ := (mem_verticalStrip_iff ω j x).mp hx
  intro hlr
  obtain ⟨r, hr, hget⟩ := List.getElem_of_mem ((mem_lrMinList_iff ω x).mpr hlr)
  have hjr : j < r := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [hget] at hlo; omega
    · have := Fin.lt_def.mp (lrMinList_getElem_lt ω hlt hj); rw [hget] at this; omega
  have hj1 : j + 1 < (lrMinList ω).length := by omega
  simp only [hj1, ↓reduceDIte] at hhi
  rcases eq_or_lt_of_le (show j + 1 ≤ r by omega) with rfl | hlt
  · rw [hget] at hhi; omega
  · have := Fin.lt_def.mp (lrMinList_getElem_lt ω hlt hr); rw [hget] at this; omega

private theorem not_isLRMin_of_mem_horizontalStrip {n : ℕ} {ω : Perm (Fin n)} {i : ℕ} {x : Fin n}
    (hx : ω x ∈ horizontalStrip ω i) : ¬ ω.IsLRMin x := by
  obtain ⟨hi, hlo, hhi⟩ := (mem_horizontalStrip_iff ω i (ω x)).mp hx
  intro hlr
  obtain ⟨r, hr, hget⟩ := List.getElem_of_mem ((mem_lrMinList_iff ω x).mpr hlr)
  have hri : r < i := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [hget] at hlo; omega
    · have := Fin.lt_def.mp (apply_lrMinList_getElem_lt ω hlt hr); rw [hget] at this; omega
  have hi0 : 0 < i := by omega
  simp only [hi0, ↓reduceDIte] at hhi
  rcases eq_or_lt_of_le (show r ≤ i - 1 by omega) with rfl | hlt
  · rw [hget] at hhi; omega
  · have := Fin.lt_def.mp (apply_lrMinList_getElem_lt ω hlt (by omega)); rw [hget] at this; omega

private theorem exists_mem_verticalStrip {n : ℕ} (ω : Perm (Fin n)) {x : Fin n}
    (hx : ¬ ω.IsLRMin x) : ∃ j, x ∈ verticalStrip ω j := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 x
  have hlen : 0 < (lrMinList ω).length := List.length_pos_of_mem
    ((mem_lrMinList_iff ω _).mpr (isLRMin_zero ω hn))
  let S := (Finset.range (lrMinList ω).length).filter fun j ↦
    ∃ hj : j < (lrMinList ω).length, ((lrMinList ω)[j]).val < x.val
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen, hlen, by
    rw [lrMinList_getElem_zero ω hn hlen]
    exact Nat.pos_of_ne_zero fun h0 ↦ hx (by convert isLRMin_zero ω hn)⟩⟩
  set j := S.max' hSne
  have hjmem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
  obtain ⟨hj, hlo⟩ := hjmem.2
  refine ⟨j, (mem_verticalStrip_iff ω j x).mpr ⟨hj, hlo, ?_⟩⟩
  split_ifs with hj1
  · by_contra! hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · exact hx (by convert lrMinList_getElem_isLRMin ω hj1; exact Fin.ext heq.symm)
    · have hle := Finset.le_max' S (j + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hj1, hj1, hlt⟩)
      omega
  · exact x.isLt

private theorem exists_mem_horizontalStrip {n : ℕ} (ω : Perm (Fin n)) {x : Fin n}
    (hx : ¬ ω.IsLRMin x) : ∃ i, ω x ∈ horizontalStrip ω i := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 x
  have hlen : 0 < (lrMinList ω).length := List.length_pos_of_mem
    ((mem_lrMinList_iff ω _).mpr (isLRMin_zero ω hn))
  let S := (Finset.range (lrMinList ω).length).filter fun i ↦
    ∃ hi : i < (lrMinList ω).length, (ω ((lrMinList ω)[i])).val < (ω x).val
  have hSne : S.Nonempty := ⟨(lrMinList ω).length - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by omega, by
      rw [apply_lrMinList_getElem_last ω hn hlen]
      exact Nat.pos_of_ne_zero fun h0 ↦ hx (by
        have hwx : ω x = ⟨0, hn⟩ := Fin.ext h0
        have hinv : x = ω.symm ⟨0, hn⟩ := ω.injective (by simp [hwx])
        rw [hinv]; exact isLRMin_inv_zero ω hn)⟩⟩
  set i := S.min' hSne
  have himem := Finset.mem_filter.mp (Finset.min'_mem S hSne)
  obtain ⟨hi, hlo⟩ := himem.2
  refine ⟨i, (mem_horizontalStrip_iff ω i (ω x)).mpr ⟨hi, hlo, ?_⟩⟩
  split_ifs with hi0
  · by_contra! hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · have hinv : x = (lrMinList ω)[i - 1]'(by omega) := ω.injective (Fin.ext heq.symm)
      exact hx (hinv ▸ lrMinList_getElem_isLRMin ω (by omega))
    · have hle := Finset.min'_le S (i - 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, hlt⟩)
      omega
  · exact (ω x).isLt

private theorem mem_compl_lrMinFinset_iff {n : ℕ} (ω : Perm (Fin n)) (x : Fin n) :
    x ∈ (lrMinFinset ω : Set (Fin n))ᶜ ↔ ¬ ω.IsLRMin x := by
  simp [mem_lrMinFinset]

/-- A permutation avoids `132*` if and only if no two adjacent positions both fail to be
left-to-right minima while having consecutive decreasing values. -/
theorem avoidsMeshPattern_perm132Star_iff_no_adj_not_isLRMin {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsMeshPattern perm132Star ↔
      ∀ (j : ℕ) (hj : j + 1 < n),
        ω.IsLRMin ⟨j, by omega⟩ ∨ ω.IsLRMin ⟨j + 1, hj⟩ ∨
          (ω ⟨j, by omega⟩).val ≠ (ω ⟨j + 1, hj⟩).val + 1 := by
  rw [avoidsMeshPattern_perm132Star_iff]
  constructor
  · intro h132s j hj
    by_contra! hnot
    obtain ⟨_, hnot_b, hadj⟩ := hnot
    let a : Fin n := ⟨j, by omega⟩
    let b : Fin n := ⟨j + 1, hj⟩
    have hωba : ω b < ω a := Fin.lt_def.mpr (by dsimp [a, b] at hadj ⊢; omega)
    have hex : ∃ p < b, ω p < ω b := by
      by_contra! hall
      exact hnot_b ((isLRMin_def ω b).mpr fun p hpb ↦
        lt_of_le_of_ne (hall p hpb) fun heq ↦ hpb.ne (ω.injective heq.symm))
    obtain ⟨p, hpb, hωpb⟩ := hex
    have hpa : p < a := by
      have hpb' : p.val < j + 1 := Fin.lt_def.mp hpb
      rcases lt_or_eq_of_le (show p.val ≤ a.val by dsimp [a]; omega) with hlt | heq
      · exact Fin.lt_def.mpr hlt
      · have hpa_eq : p = a := Fin.ext heq
        exact absurd (hpa_eq ▸ hωpb) hωba.asymm
    exact h132s p a hj hpa hωpb hadj
  · intro hno p a ha hpa hωpb hadj
    let b : Fin n := ⟨a.val + 1, ha⟩
    have hab : a < b := Fin.lt_def.mpr (by dsimp [b]; omega)
    have hωba : ω b < ω a := Fin.lt_def.mpr (by dsimp [b] at hadj ⊢; omega)
    rcases hno a.val ha with hlr_a | hlr_b | hne
    · exact (hωpb.trans hωba).not_gt ((isLRMin_def ω a).mp hlr_a p hpa)
    · exact hωpb.not_gt ((isLRMin_def ω b).mp hlr_b p (hpa.trans hab))
    · exact hne hadj

/-- Every grid cell `gridCell ω i j` strictly below the main anti-diagonal (`j < i`) is empty. -/
theorem gridCell_eq_empty_of_gt {n : ℕ} (ω : Perm (Fin n)) {i j : ℕ} (hij : j < i) :
    gridCell ω i j = ∅ := by
  ext x
  simp only [gridCell, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hB hH
  obtain ⟨hj, _, hBhi⟩ := (mem_verticalStrip_iff ω j x).mp hB
  obtain ⟨hi, _, hHhi⟩ := (mem_horizontalStrip_iff ω i (ω x)).mp hH
  have hi0 : 0 < i := by omega
  simp only [hi0, ↓reduceDIte] at hHhi
  obtain ⟨m, hm, hmx, hωmx⟩ := exists_lrMin_le_and_apply_le ω x
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ((mem_lrMinList_iff ω m).mpr
    ((mem_lrMinFinset ω m).mp hm))
  have hrj : r ≤ j := by
    by_contra! hgt
    have hj1 : j + 1 < (lrMinList ω).length := by omega
    simp only [hj1, ↓reduceDIte] at hBhi
    rcases eq_or_lt_of_le (show j + 1 ≤ r by omega) with rfl | hlt
    · exact absurd (Fin.le_def.mp hmx) (by omega)
    · have := Fin.lt_def.mp (lrMinList_getElem_lt ω hlt hr)
      exact absurd (Fin.le_def.mp hmx) (by omega)
  have hωmj : (ω ((lrMinList ω)[j])).val ≤ (ω x).val := by
    rcases eq_or_lt_of_le hrj with rfl | hlt
    · exact Fin.le_def.mp hωmx
    · exact (Fin.lt_def.mp (apply_lrMinList_getElem_lt ω hlt hj)).le.trans (Fin.le_def.mp hωmx)
  have hωmi : (ω ((lrMinList ω)[i - 1]'(by omega))).val ≤ (ω ((lrMinList ω)[j])).val := by
    rcases eq_or_lt_of_le (show j ≤ i - 1 by omega) with heq | hlt
    · have hfin : (lrMinList ω)[i - 1]'(by omega) = (lrMinList ω)[j] := by
        congr 1; exact heq.symm
      rw [hfin]
    · exact (Fin.lt_def.mp (apply_lrMinList_getElem_lt ω hlt (by omega))).le
  omega

/-- If `ω` avoids `123` and `132*`, then every grid cell `gridCell ω i j` contains at most one
element. -/
theorem card_gridCell_le_one_of_avoidsMeshPattern_perm132Star {n : ℕ} {ω : Perm (Fin n)}
    (h123 : ω.AvoidsPattern perm123) (h132s : ω.AvoidsMeshPattern perm132Star) (i j : ℕ) :
    (gridCell ω i j).card ≤ 1 := by
  have hw123 : ω.Avoids123 := (avoids123_iff_avoidsPattern_perm123 ω).mpr h123
  have hanti := (avoids123_iff_strictAntiOn_compl_lrMinFinset ω).mp hw123
  rw [avoidsMeshPattern_perm132Star_iff] at h132s
  by_contra! hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
  wlog hlt : a < b generalizing a b
  · exact this b hb a ha hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  let I := (gridCell ω i j).filter fun c : Fin n ↦ a < c ∧ c ≤ b
  have hIne : I.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, hlt, le_rfl⟩⟩
  set c := I.min' hIne
  have hcmem := Finset.mem_filter.mp (Finset.min'_mem I hIne)
  have hc : c ∈ gridCell ω i j := hcmem.1
  have hac : a < c := hcmem.2.1
  have hcb : c ≤ b := hcmem.2.2
  have hnotlr_a : ¬ ω.IsLRMin a :=
    not_isLRMin_of_mem_verticalStrip (Finset.mem_filter.mp ha).1
  have hnotlr_c : ¬ ω.IsLRMin c :=
    not_isLRMin_of_mem_verticalStrip (Finset.mem_filter.mp hc).1
  have hca_val : c.val = a.val + 1 := by
    by_contra hne
    let d : Fin n := ⟨a.val + 1, by omega⟩
    have had : a < d := Fin.lt_def.mpr (by dsimp [d]; omega)
    have hdc : d < c := Fin.lt_def.mpr (by dsimp [d]; omega)
    obtain ⟨hj, hBlo, _⟩ := (mem_verticalStrip_iff ω j a).mp (Finset.mem_filter.mp ha).1
    obtain ⟨_, _, hBhi_c⟩ := (mem_verticalStrip_iff ω j c).mp (Finset.mem_filter.mp hc).1
    have hdB : d ∈ verticalStrip ω j :=
      (mem_verticalStrip_iff ω j d).mpr ⟨hj, by dsimp [d]; omega, by dsimp [d]; omega⟩
    have hnotlr_d : ¬ ω.IsLRMin d := not_isLRMin_of_mem_verticalStrip hdB
    have hωdc : ω c < ω d := hanti ((mem_compl_lrMinFinset_iff ω d).mpr hnotlr_d)
      ((mem_compl_lrMinFinset_iff ω c).mpr hnotlr_c) hdc
    have hωad : ω d < ω a := hanti ((mem_compl_lrMinFinset_iff ω a).mpr hnotlr_a)
      ((mem_compl_lrMinFinset_iff ω d).mpr hnotlr_d) had
    obtain ⟨hi, hHlo_c, _⟩ := (mem_horizontalStrip_iff ω i (ω c)).mp (Finset.mem_filter.mp hc).2
    obtain ⟨_, _, hHhi_a⟩ := (mem_horizontalStrip_iff ω i (ω a)).mp (Finset.mem_filter.mp ha).2
    have hdH : ω d ∈ horizontalStrip ω i := (mem_horizontalStrip_iff ω i (ω d)).mpr
      ⟨hi, (Fin.lt_def.mp hHlo_c).trans hωdc, (Fin.lt_def.mp hωad).trans hHhi_a⟩
    have hd_le := Finset.min'_le I d (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hdB, hdH⟩, had, hdc.le.trans hcb⟩)
    exact hdc.not_ge hd_le
  have hωac_val : (ω a).val = (ω c).val + 1 := by
    have hωca : ω c < ω a := hanti ((mem_compl_lrMinFinset_iff ω a).mpr hnotlr_a)
      ((mem_compl_lrMinFinset_iff ω c).mpr hnotlr_c) hac
    by_contra hne
    let y : Fin n := ⟨(ω c).val + 1, by omega⟩
    let d : Fin n := ω.symm y
    have hωd : ω d = y := ω.apply_symm_apply y
    have hωcd : ω c < ω d := Fin.lt_def.mpr (by rw [hωd]; dsimp [y]; omega)
    have hωda : ω d < ω a := Fin.lt_def.mpr (by rw [hωd]; dsimp [y]; omega)
    obtain ⟨hi, hHlo_c, _⟩ := (mem_horizontalStrip_iff ω i (ω c)).mp (Finset.mem_filter.mp hc).2
    obtain ⟨_, _, hHhi_a⟩ := (mem_horizontalStrip_iff ω i (ω a)).mp (Finset.mem_filter.mp ha).2
    have hdH : ω d ∈ horizontalStrip ω i := (mem_horizontalStrip_iff ω i (ω d)).mpr
      ⟨hi, (Fin.lt_def.mp hHlo_c).trans hωcd, (Fin.lt_def.mp hωda).trans hHhi_a⟩
    have hnotlr_d : ¬ ω.IsLRMin d := not_isLRMin_of_mem_horizontalStrip hdH
    have had : a < d := (hanti.lt_iff_gt ((mem_compl_lrMinFinset_iff ω d).mpr hnotlr_d)
      ((mem_compl_lrMinFinset_iff ω a).mpr hnotlr_a)).mp hωda
    have hdc : d < c := (hanti.lt_iff_gt ((mem_compl_lrMinFinset_iff ω c).mpr hnotlr_c)
      ((mem_compl_lrMinFinset_iff ω d).mpr hnotlr_d)).mp hωcd
    omega
  have hij_le : i ≤ j := by
    by_contra! hgt_ij
    rw [gridCell_eq_empty_of_gt ω hgt_ij] at ha
    simp at ha
  obtain ⟨hj, hBlo, _⟩ := (mem_verticalStrip_iff ω j a).mp (Finset.mem_filter.mp ha).1
  obtain ⟨hi, hHlo_c, _⟩ := (mem_horizontalStrip_iff ω i (ω c)).mp (Finset.mem_filter.mp hc).2
  let mi := (lrMinList ω)[i]
  have hmia : mi < a := by
    rcases eq_or_lt_of_le hij_le with rfl | hlt_ij
    · exact hBlo
    · exact (lrMinList_getElem_lt ω hlt_ij hj).trans hBlo
  have hc_eq : c = ⟨a.val + 1, by omega⟩ := Fin.ext hca_val
  exact h132s mi a (by omega) hmia (hc_eq ▸ hHlo_c) (hc_eq ▸ hωac_val)

/-- A `123`-avoiding permutation `ω` avoids `132*` if and only if every grid cell `gridCell ω i j`
has cardinality at most `1`. -/
theorem avoidsMeshPattern_perm132Star_iff_gridCell {n : ℕ} {ω : Perm (Fin n)}
    (h123 : ω.AvoidsPattern perm123) :
    ω.AvoidsMeshPattern perm132Star ↔ ∀ i j, (gridCell ω i j).card ≤ 1 := by
  constructor
  · exact card_gridCell_le_one_of_avoidsMeshPattern_perm132Star h123
  · intro hcard
    rw [avoidsMeshPattern_perm132Star_iff_no_adj_not_isLRMin ω]
    intro m hm
    by_cases hlr_a : ω.IsLRMin ⟨m, by omega⟩
    · exact Or.inl hlr_a
    by_cases hlr_b : ω.IsLRMin ⟨m + 1, hm⟩
    · exact Or.inr (Or.inl hlr_b)
    refine Or.inr (Or.inr fun hadj ↦ ?_)
    let a : Fin n := ⟨m, by omega⟩
    let b : Fin n := ⟨m + 1, hm⟩
    have hab : a < b := Fin.lt_def.mpr (by dsimp [a, b]; omega)
    have hωba : ω b < ω a := Fin.lt_def.mpr (by dsimp [a, b] at hadj ⊢; omega)
    obtain ⟨j, haB⟩ := exists_mem_verticalStrip ω hlr_a
    obtain ⟨hj, hBlo, hBhi⟩ := (mem_verticalStrip_iff ω j a).mp haB
    have hbB : b ∈ verticalStrip ω j := by
      refine (mem_verticalStrip_iff ω j b).mpr ⟨hj, ?_, ?_⟩
      · dsimp [a, b] at hBlo ⊢; omega
      · split_ifs with hj1
        · simp only [hj1, ↓reduceDIte] at hBhi
          by_contra! hge
          rcases eq_or_lt_of_le hge with heq | hlt
          · have hb_eq : (⟨m + 1, hm⟩ : Fin n) = (lrMinList ω)[j + 1] := Fin.ext heq.symm
            exact hlr_b (hb_eq ▸ lrMinList_getElem_isLRMin ω hj1)
          · dsimp [a, b] at hBhi hlt; omega
        · exact b.isLt
    obtain ⟨i₁, haH⟩ := exists_mem_horizontalStrip ω hlr_a
    obtain ⟨i₂, hbH⟩ := exists_mem_horizontalStrip ω hlr_b
    have haC : a ∈ gridCell ω i₁ j := Finset.mem_filter.mpr ⟨haB, haH⟩
    have hbC : b ∈ gridCell ω i₂ j := Finset.mem_filter.mpr ⟨hbB, hbH⟩
    have hi_ne : i₁ ≠ i₂ := by
      rintro rfl
      exact absurd ((Finset.one_lt_card.mpr ⟨a, haC, b, hbC, hab.ne⟩).trans_le (hcard i₁ j))
        (lt_irrefl 1)
    obtain ⟨hi₁, hHlo₁, _⟩ := (mem_horizontalStrip_iff ω i₁ (ω a)).mp haH
    obtain ⟨hi₂, _, hHhi₂⟩ := (mem_horizontalStrip_iff ω i₂ (ω b)).mp hbH
    have hi₁₂ : i₁ < i₂ := by
      by_contra! hle
      have hlt : i₂ < i₁ := lt_of_le_of_ne hle hi_ne.symm
      have hi₁0 : 0 < i₁ := by omega
      obtain ⟨_, _, hHhi₁⟩ := (mem_horizontalStrip_iff ω i₁ (ω a)).mp haH
      simp only [hi₁0, ↓reduceDIte] at hHhi₁
      have hmi : (ω ((lrMinList ω)[i₁ - 1]'(by omega))).val ≤ (ω ((lrMinList ω)[i₂])).val := by
        rcases eq_or_lt_of_le (show i₂ ≤ i₁ - 1 by omega) with heq | hlt'
        · have hfin : (lrMinList ω)[i₁ - 1]'(by omega) = (lrMinList ω)[i₂] := by
            congr 1; exact heq.symm
          rw [hfin]
        · exact (Fin.lt_def.mp (apply_lrMinList_getElem_lt ω hlt' (by omega))).le
      have hωba' : (ω b).val < (ω a).val := hωba
      omega
    have hi₂0 : 0 < i₂ := by omega
    simp only [hi₂0, ↓reduceDIte] at hHhi₂
    have hmi : (ω ((lrMinList ω)[i₂ - 1]'(by omega))).val ≤ (ω ((lrMinList ω)[i₁])).val := by
      rcases eq_or_lt_of_le (show i₁ ≤ i₂ - 1 by omega) with heq | hlt'
      · have hfin : (lrMinList ω)[i₂ - 1]'(by omega) = (lrMinList ω)[i₁] := by
          congr 1; exact heq.symm
        rw [hfin]
      · exact (Fin.lt_def.mp (apply_lrMinList_getElem_lt ω hlt' (by omega))).le
    dsimp [a, b] at hHlo₁ hHhi₂
    omega

/-- If `ω` avoids `123` and the grid cell `gridCell ω i j` is nonempty, then every grid cell
`gridCell ω u v` strictly to its northeast (`u < i` and `j < v`) is empty. -/
theorem gridCell_eq_empty_of_nonempty_of_lt {n : ℕ} {ω : Perm (Fin n)}
    (h123 : ω.AvoidsPattern perm123) {i j u v : ℕ} (hne : (gridCell ω i j).Nonempty)
    (hui : u < i) (hjv : j < v) :
    gridCell ω u v = ∅ := by
  have hw123 : ω.Avoids123 := (avoids123_iff_avoidsPattern_perm123 ω).mpr h123
  obtain ⟨x, hxC⟩ := hne
  have hij_le : i ≤ j := by
    by_contra! hgt
    rw [gridCell_eq_empty_of_gt ω hgt] at hxC
    simp at hxC
  ext y
  simp only [gridCell, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hyB hyH
  obtain ⟨hj, hBlo_x, hBhi_x⟩ := (mem_verticalStrip_iff ω j x).mp (Finset.mem_filter.mp hxC).1
  obtain ⟨hi, hHlo_x, hHhi_x⟩ := (mem_horizontalStrip_iff ω i (ω x)).mp (Finset.mem_filter.mp hxC).2
  obtain ⟨hv, hBlo_y, _⟩ := (mem_verticalStrip_iff ω v y).mp hyB
  obtain ⟨hu, hHlo_y, _⟩ := (mem_horizontalStrip_iff ω u (ω y)).mp hyH
  have hi0 : 0 < i := by omega
  simp only [hi0, ↓reduceDIte] at hHhi_x
  have hj1 : j + 1 < (lrMinList ω).length := by omega
  simp only [hj1, ↓reduceDIte] at hBhi_x
  let mi := (lrMinList ω)[i]
  have hmix : mi < x := by
    rcases eq_or_lt_of_le hij_le with rfl | hlt_ij
    · exact hBlo_x
    · exact (lrMinList_getElem_lt ω hlt_ij hj).trans hBlo_x
  have hxy : x < y := by
    rcases eq_or_lt_of_le (show j + 1 ≤ v by omega) with rfl | hlt
    · exact (Fin.lt_def.mp hBhi_x).trans hBlo_y
    · exact (Fin.lt_def.mp hBhi_x).trans ((lrMinList_getElem_lt ω hlt hv).trans hBlo_y)
  have hωxy : ω x < ω y := by
    rcases eq_or_lt_of_le (show u ≤ i - 1 by omega) with heq | hlt
    · have hfin : (lrMinList ω)[u] = (lrMinList ω)[i - 1]'(by omega) := by congr 1
      rw [← hfin] at hHhi_x
      exact (Fin.lt_def.mp hHhi_x).trans hHlo_y
    · exact ((Fin.lt_def.mp hHhi_x).trans (apply_lrMinList_getElem_lt ω hlt (by omega))).trans
        hHlo_y
  rw [avoids123_def] at hw123
  exact hw123 ⟨mi, x, y, hmix, hxy, hHlo_x, hωxy⟩

end GridDecomposition

end Papers.arxiv_2308_09344
