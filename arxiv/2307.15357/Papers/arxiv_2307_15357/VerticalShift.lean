module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Guoce Xin, Yingrui Zhang,
   "Inverting the General Order Sweep Map", arXiv:2307.15357v1, https://arxiv.org/abs/2307.15357v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15357.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertical Shift Algorithm ($\mathrm{VIB}$) for Path Diagrams

Formalization of Section 3 of Ying Wang, Guoce Xin, and Yingrui Zhang,
*"Inverting the General Order Sweep Map"* (`arXiv:2307.15357v1`), proving correctness and
termination of Algorithm $\mathrm{VIB}$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_15357.PathDiagram.shiftArrowUp`: shifts a single arrow $A_i$ up by $1$
  level, and `PathDiagram.rowCount_shiftArrowUp` records the resulting change in every row count.
- `Papers.arxiv_2307_15357.vibUpper`, `redSegTotal`, `lowestPosRow?`, `vibStep`: upper level
  bound $U$, total red segment count, lowest positive row finder, and one step of Algorithm
  $\mathrm{VIB}$.
- `vibStep_rowCount_nonneg`, `vibIter_rowCount_nonneg_of_ge`: Lemma 13, nonnegativity
  preservation of row counts.
- `Papers.arxiv_2307_15357.exists_rank_eq_of_lowestPosRow`, `vibStep_isIncreasing`,
  `vibStep_isPositiveDiagram`, `isBalanced_of_forall_rowCount_nonpos`: Lemma 14, basic
  structural invariants of $\mathrm{VIB}$.
- `Papers.arxiv_2307_15357.rowCount_eq_zero_below_empty_row`: Lemma 15,
  vanishing of nonnegative row counts below an empty row.
- `Papers.arxiv_2307_15357.lowestPosRow_le_of_iter`, `vib`, `vib_isBalanced`,
  `vib_vibStep_eq`: termination bound and total output of Algorithm $\mathrm{VIB}$.

## Source correspondence

- `arXiv:2307.15357v1` (`1_OrderSweepGeneral.tex`, Section 3, lines 463--583; Figure 7
  `EmptyRow.pdf`).
-/

public section

namespace Papers.arxiv_2307_15357

/-! ### 1. Vertical Shift of a Single Arrow -/

namespace PathDiagram

variable {N : ℕ}

/-- Shift arrow $i$ of a path diagram $T$ vertically upward by one unit, keeping all path steps
and all other starting ranks unchanged. -/
def shiftArrowUp (T : PathDiagram N) (i : Fin N) : PathDiagram N where
  path := T.path
  rank := fun j ↦ if j = i then T.rank i + 1 else T.rank j

@[simp]
theorem shiftArrowUp_path (T : PathDiagram N) (i : Fin N) :
    (T.shiftArrowUp i).path = T.path := by rfl

@[simp]
theorem shiftArrowUp_vpath (T : PathDiagram N) (i : Fin N) :
    (T.shiftArrowUp i).vpath = T.vpath := by
  rw [vpath_def, vpath_def, shiftArrowUp_path]

theorem shiftArrowUp_rank_def (T : PathDiagram N) (i : Fin N) :
    (T.shiftArrowUp i).rank = fun j ↦ if j = i then T.rank i + 1 else T.rank j := by rfl

theorem shiftArrowUp_rank_apply (T : PathDiagram N) (i j : Fin N) :
    (T.shiftArrowUp i).rank j = if j = i then T.rank i + 1 else T.rank j := by rfl

@[simp]
theorem shiftArrowUp_rank_self (T : PathDiagram N) (i : Fin N) :
    (T.shiftArrowUp i).rank i = T.rank i + 1 := by
  simp [shiftArrowUp_rank_apply]

@[simp]
theorem shiftArrowUp_rank_of_ne (T : PathDiagram N) {i j : Fin N} (h : j ≠ i) :
    (T.shiftArrowUp i).rank j = T.rank j := by
  simp [shiftArrowUp_rank_apply, h]

theorem shiftArrowUp_endRank_apply (T : PathDiagram N) (i j : Fin N) :
    (T.shiftArrowUp i).endRank j = if j = i then T.endRank i + 1 else T.endRank j := by
  simp only [endRank_apply, shiftArrowUp_rank_apply, shiftArrowUp_path]
  split_ifs with h
  · rw [h]; ring
  · rfl

theorem rank_le_shiftArrowUp (T : PathDiagram N) (i j : Fin N) :
    T.rank j ≤ (T.shiftArrowUp i).rank j := by
  rw [shiftArrowUp_rank_apply]
  split_ifs with h
  · rw [h]; omega
  · exact le_rfl

theorem endRank_le_shiftArrowUp (T : PathDiagram N) (i j : Fin N) :
    T.endRank j ≤ (T.shiftArrowUp i).endRank j := by
  rw [shiftArrowUp_endRank_apply]
  split_ifs with h
  · rw [h]; omega
  · exact le_rfl

private lemma arrowRowContrib_shiftArrowUp_self (T : PathDiagram N) (i : Fin N) (k : ℤ) :
    (T.shiftArrowUp i).arrowRowContrib i k =
      T.arrowRowContrib i k - (if k = T.rank i then 1 else 0) +
        (if k = T.endRank i then 1 else 0) := by
  simp only [arrowRowContrib_def, hasRedSeg_iff, hasBlueSeg_iff, shiftArrowUp_rank_self,
    shiftArrowUp_path, endRank_apply]
  split_ifs <;> omega

private lemma arrowRowContrib_shiftArrowUp_of_ne (T : PathDiagram N) {i j : Fin N} (h : j ≠ i)
    (k : ℤ) :
    (T.shiftArrowUp i).arrowRowContrib j k = T.arrowRowContrib j k := by
  simp [arrowRowContrib_def, hasRedSeg_iff, hasBlueSeg_iff, shiftArrowUp_rank_of_ne T h]

/-- Shifting arrow $i$ up by one level decreases $c(r_i)$ by $1$ and increases $c(r_i + b_i)$ by
$1$ (cancelling when $b_i = 0$). -/
theorem rowCount_shiftArrowUp (T : PathDiagram N) (i : Fin N) (k : ℤ) :
    (T.shiftArrowUp i).rowCount k =
      T.rowCount k - (if k = T.rank i then 1 else 0) + (if k = T.endRank i then 1 else 0) := by
  rw [rowCount_eq_sum_arrowRowContrib, rowCount_eq_sum_arrowRowContrib]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ T.arrowRowContrib j k) (Finset.mem_univ i)]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, (T.shiftArrowUp i).arrowRowContrib j k =
        ∑ j ∈ Finset.univ.erase i, T.arrowRowContrib j k := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact arrowRowContrib_shiftArrowUp_of_ne T (Finset.ne_of_mem_erase hj) k
  rw [hrest, arrowRowContrib_shiftArrowUp_self]
  omega

end PathDiagram

/-! ### 2. Upper Bounds, Red Segment Count, and Algorithm VIB -/

/-- Nonnegative upper bound $U \ge 0$ on the highest level reached by all non-level arrows of $T$,
matching $U = \max(\{r_i + b_i \mid b_i > 0\} \cup \{r_j \mid b_j < 0\} \cup \{0\})$. -/
def vibUpper {N : ℕ} (T : PathDiagram N) : ℤ :=
  ((Finset.univ.sup fun i : Fin N ↦
    if 0 < T.path i then (T.endRank i).toNat
    else if T.path i < 0 then (T.rank i).toNat
    else 0 : ℕ) : ℤ)

theorem vibUpper_def {N : ℕ} (T : PathDiagram N) :
    vibUpper T =
      ((Finset.univ.sup fun i : Fin N ↦
        if 0 < T.path i then (T.endRank i).toNat
        else if T.path i < 0 then (T.rank i).toNat
        else 0 : ℕ) : ℤ) := by rfl

theorem vibUpper_nonneg {N : ℕ} (T : PathDiagram N) : 0 ≤ vibUpper T := by
  rw [vibUpper_def]
  exact Int.natCast_nonneg _

theorem endRank_le_vibUpper_of_pos {N : ℕ} {T : PathDiagram N} {i : Fin N} (hi : 0 < T.path i) :
    T.endRank i ≤ vibUpper T := by
  rw [vibUpper_def]
  have hle : (T.endRank i).toNat ≤ Finset.univ.sup fun j : Fin N ↦
      if 0 < T.path j then (T.endRank j).toNat
      else if T.path j < 0 then (T.rank j).toNat
      else 0 := by
    have hmem := Finset.le_sup (f := fun j : Fin N ↦
      if 0 < T.path j then (T.endRank j).toNat
      else if T.path j < 0 then (T.rank j).toNat
      else 0) (Finset.mem_univ i)
    simpa [hi] using hmem
  have hcast : ((T.endRank i).toNat : ℤ) ≤ _ := Int.ofNat_le.mpr hle
  exact le_trans (Int.self_le_toNat _) hcast

theorem rank_le_vibUpper_of_neg {N : ℕ} {T : PathDiagram N} {i : Fin N} (hi : T.path i < 0) :
    T.rank i ≤ vibUpper T := by
  rw [vibUpper_def]
  have hnot : ¬ (0 < T.path i) := not_lt.mpr (le_of_lt hi)
  have hle : (T.rank i).toNat ≤ Finset.univ.sup fun j : Fin N ↦
      if 0 < T.path j then (T.endRank j).toNat
      else if T.path j < 0 then (T.rank j).toNat
      else 0 := by
    have hmem := Finset.le_sup (f := fun j : Fin N ↦
      if 0 < T.path j then (T.endRank j).toNat
      else if T.path j < 0 then (T.rank j).toNat
      else 0) (Finset.mem_univ i)
    simpa [hnot, hi] using hmem
  have hcast : ((T.rank i).toNat : ℤ) ≤ _ := Int.ofNat_le.mpr hle
  exact le_trans (Int.self_le_toNat _) hcast

theorem rowCount_eq_zero_of_ge_vibUpper {N : ℕ} (T : PathDiagram N) {k : ℤ}
    (hk : vibUpper T ≤ k) : T.rowCount k = 0 := by
  rw [PathDiagram.rowCount_eq_sum_arrowRowContrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [PathDiagram.arrowRowContrib_def]
  have hnot_red : ¬ T.HasRedSeg i k := by
    intro hred
    rw [PathDiagram.hasRedSeg_iff] at hred
    have hpos : 0 < T.path i := by omega
    have hup := endRank_le_vibUpper_of_pos hpos
    rw [PathDiagram.endRank_apply] at hup
    omega
  have hnot_blue : ¬ T.HasBlueSeg i k := by
    intro hblue
    rw [PathDiagram.hasBlueSeg_iff] at hblue
    have hneg : T.path i < 0 := by omega
    have hup := rank_le_vibUpper_of_neg hneg
    omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_red,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot_blue, sub_self]

/-- Total number of red (upward) segments in a path sequence $P$, namely
$\sum_{b_i > 0} b_i$. -/
def redSegTotal {N : ℕ} (P : Fin N → ℤ) : ℕ :=
  ∑ i : Fin N, if 0 < P i then (P i).toNat else 0

theorem redSegTotal_def {N : ℕ} (P : Fin N → ℤ) :
    redSegTotal P = ∑ i : Fin N, if 0 < P i then (P i).toNat else 0 := by rfl

/-- Over any finite set of rows $S$, the sum of red segment counts $c^r(j)$ is at most the total
number of red segments in $T$. -/
theorem sum_redCount_le_redSegTotal {N : ℕ} (T : PathDiagram N) (S : Finset ℤ) :
    ∑ j ∈ S, T.redCount j ≤ redSegTotal T.path := by
  simp_rw [PathDiagram.redCount_def, Finset.card_eq_sum_ones]
  have hrewrite :
      ∑ j ∈ S, ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ T.HasRedSeg i j), 1 =
        ∑ j ∈ S, ∑ i : Fin N, if T.HasRedSeg i j then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Finset.sum_boole]
  rw [hrewrite, Finset.sum_comm, redSegTotal_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsum_card : (∑ j ∈ S, if T.HasRedSeg i j then 1 else 0) =
      (S.filter fun j ↦ T.HasRedSeg i j).card := by
    simp [Finset.sum_boole]
  rw [hsum_card]
  split_ifs with hi
  · have hsub : S.filter (fun j ↦ T.HasRedSeg i j) ⊆ Finset.Ico (T.rank i) (T.endRank i) := by
      intro j hj
      simp only [Finset.mem_filter, PathDiagram.hasRedSeg_iff, ← PathDiagram.endRank_apply] at hj
      exact Finset.mem_Ico.mpr hj.2
    have hle := Finset.card_le_card hsub
    rw [Int.card_Ico, PathDiagram.endRank_apply] at hle
    have heq : T.rank i + T.path i - T.rank i = T.path i := by ring
    rwa [heq] at hle
  · have hempty : S.filter (fun j ↦ T.HasRedSeg i j) = ∅ := by
      ext j
      simp only [Finset.mem_filter, PathDiagram.hasRedSeg_iff, Finset.notMem_empty, iff_false,
        not_and]
      intro _ hlt
      omega
    rw [hempty, Finset.card_empty]

/-- Finite set of rows $j$ with strictly positive row count $c(j) > 0$. -/
private def posRows {N : ℕ} (T : PathDiagram N) : Finset ℤ :=
  (Finset.univ.biUnion fun i : Fin N ↦ Finset.Ico (T.rank i) (T.endRank i)).filter
    fun j ↦ 0 < T.rowCount j

private lemma mem_posRows_iff {N : ℕ} (T : PathDiagram N) (j : ℤ) :
    j ∈ posRows T ↔ 0 < T.rowCount j := by
  simp only [posRows, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_Ico,
    true_and, and_iff_right_iff_imp]
  intro hpos
  have hred : 0 < T.redCount j := by
    rw [PathDiagram.rowCount_def] at hpos
    omega
  rw [PathDiagram.redCount_def, Finset.card_pos] at hred
  obtain ⟨i, hi⟩ := hred
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, PathDiagram.hasRedSeg_iff,
    ← PathDiagram.endRank_apply] at hi
  exact ⟨i, hi⟩

/-- The lowest row $j$ with strictly positive row count $c(j) > 0$, or `none` if all row counts
are $\le 0$. -/
def lowestPosRow? {N : ℕ} (T : PathDiagram N) : Option ℤ :=
  if h : (posRows T).Nonempty then some ((posRows T).min' h) else none

theorem lowestPosRow?_eq_none_iff {N : ℕ} (T : PathDiagram N) :
    lowestPosRow? T = none ↔ ∀ j : ℤ, T.rowCount j ≤ 0 := by
  rw [lowestPosRow?]
  split_ifs with h
  · simp only [false_iff, not_forall, not_le]
    obtain ⟨j, hj⟩ := h
    exact ⟨j, (mem_posRows_iff T j).mp hj⟩
  · simp only [true_iff]
    intro j
    by_contra hj
    have hjpos : 0 < T.rowCount j := lt_of_not_ge hj
    exact h ⟨j, (mem_posRows_iff T j).mpr hjpos⟩

theorem lowestPosRow?_eq_some_iff {N : ℕ} (T : PathDiagram N) (k : ℤ) :
    lowestPosRow? T = some k ↔ 0 < T.rowCount k ∧ ∀ j < k, T.rowCount j ≤ 0 := by
  rw [lowestPosRow?]
  split_ifs with h
  · constructor
    · intro heq
      have hk : (posRows T).min' h = k := Option.some.inj heq
      refine ⟨(mem_posRows_iff T k).mp (hk ▸ Finset.min'_mem _ h), fun j hj ↦ ?_⟩
      by_contra hjpos
      have hmem : j ∈ posRows T := (mem_posRows_iff T j).mpr (lt_of_not_ge hjpos)
      have hmin := Finset.min'_le _ j hmem
      omega
    · rintro ⟨hk, hmin⟩
      have hmem : k ∈ posRows T := (mem_posRows_iff T k).mpr hk
      have hle : (posRows T).min' h ≤ k := Finset.min'_le _ k hmem
      have hge : k ≤ (posRows T).min' h := by
        by_contra hlt
        have hm := (mem_posRows_iff T ((posRows T).min' h)).mp (Finset.min'_mem _ h)
        have hle0 := hmin _ (lt_of_not_ge hlt)
        omega
      exact congrArg some (le_antisymm hle hge)
  · constructor
    · intro heq; cases heq
    · rintro ⟨hk, _⟩
      exact absurd ⟨k, (mem_posRows_iff T k).mpr hk⟩ h

theorem lowestPosRow?_isSome_iff {N : ℕ} (T : PathDiagram N) :
    (lowestPosRow? T).isSome ↔ ∃ j : ℤ, 0 < T.rowCount j := by
  cases h : lowestPosRow? T with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_lt]
    exact (lowestPosRow?_eq_none_iff T).mp h
  | some k =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨k, ((lowestPosRow?_eq_some_iff T k).mp h).1⟩

/-- If row $j$ is the lowest row with $c(j) > 0$, then there is at least one arrow starting at
level $j$. -/
theorem exists_rank_eq_of_lowestPosRow {N : ℕ} {T : PathDiagram N} {j : ℤ}
    (hj : 0 < T.rowCount j) (hmin : ∀ i < j, T.rowCount i ≤ 0) :
    ∃ a : Fin N, T.rank a = j := by
  have hpred : T.rowCount (j - 1) ≤ 0 := hmin (j - 1) (by omega)
  have hdiff := T.rowCount_sub_rowCount_pred j
  have hstart : 0 < T.startCount j := by omega
  rw [PathDiagram.startCount_def, Finset.card_pos] at hstart
  obtain ⟨a, ha⟩ := hstart
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact ⟨a, ha⟩

/-- One step of Algorithm $\mathrm{VIB}$: find the lowest row $k$ with $c(k) > 0$ and shift the
rightmost arrow starting at level $k$ up by $1$ level, or leave $T$ unchanged if all row counts
are $\le 0$. -/
def vibStep {N : ℕ} (T : PathDiagram N) : PathDiagram N :=
  match lowestPosRow? T with
  | none => T
  | some k =>
    let S := Finset.univ.filter fun i : Fin N ↦ T.rank i = k
    if h : S.Nonempty then T.shiftArrowUp (S.max' h) else T

theorem vibStep_def {N : ℕ} (T : PathDiagram N) :
    vibStep T =
      match lowestPosRow? T with
      | none => T
      | some k =>
        let S := Finset.univ.filter fun i : Fin N ↦ T.rank i = k
        if h : S.Nonempty then T.shiftArrowUp (S.max' h) else T := by rfl

@[simp]
theorem vibStep_path {N : ℕ} (T : PathDiagram N) : (vibStep T).path = T.path := by
  rw [vibStep_def]
  cases lowestPosRow? T with
  | none => rfl
  | some k =>
    dsimp only
    split_ifs <;> rfl

@[simp]
theorem vibStep_vpath {N : ℕ} (T : PathDiagram N) : (vibStep T).vpath = T.vpath := by
  rw [PathDiagram.vpath_def, PathDiagram.vpath_def, vibStep_path]

theorem rank_le_vibStep {N : ℕ} (T : PathDiagram N) (j : Fin N) :
    T.rank j ≤ (vibStep T).rank j := by
  rw [vibStep_def]
  cases lowestPosRow? T with
  | none => exact le_rfl
  | some k =>
    dsimp only
    split_ifs
    · exact T.rank_le_shiftArrowUp _ j
    · exact le_rfl

theorem endRank_le_vibStep {N : ℕ} (T : PathDiagram N) (j : Fin N) :
    T.endRank j ≤ (vibStep T).endRank j := by
  rw [PathDiagram.endRank_apply, PathDiagram.endRank_apply, vibStep_path]
  have := rank_le_vibStep T j
  omega

theorem vibStep_eq_self_of_forall_rowCount_nonpos {N : ℕ} {T : PathDiagram N}
    (h : ∀ j : ℤ, T.rowCount j ≤ 0) : vibStep T = T := by
  rw [vibStep_def, (lowestPosRow?_eq_none_iff T).mpr h]

theorem vibStep_eq_shiftArrowUp {N : ℕ} {T : PathDiagram N} {k : ℤ}
    (hk : lowestPosRow? T = some k) :
    ∃ i : Fin N, T.rank i = k ∧ (∀ j : Fin N, T.rank j = k → j ≤ i) ∧
      vibStep T = T.shiftArrowUp i := by
  have ⟨hkpos, hkmin⟩ := (lowestPosRow?_eq_some_iff T k).mp hk
  obtain ⟨a, ha⟩ := exists_rank_eq_of_lowestPosRow hkpos hkmin
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ T.rank j = k
  have hS : S.Nonempty := ⟨a, by simp [S, ha]⟩
  refine ⟨S.max' hS, ?_, fun j hj ↦ ?_, ?_⟩
  · have hmem := Finset.max'_mem S hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  · exact Finset.le_max' S j (by simp [S, hj])
  · rw [vibStep_def, hk]
    dsimp only
    exact dite_eq_left hS

theorem vibStep_eq_shiftArrowUp_of_lowest {N : ℕ} {T : PathDiagram N} {k : ℤ}
    (hk : 0 < T.rowCount k) (hmin : ∀ j < k, T.rowCount j ≤ 0) :
    ∃ i : Fin N, T.rank i = k ∧ (∀ j : Fin N, T.rank j = k → j ≤ i) ∧
      vibStep T = T.shiftArrowUp i :=
  vibStep_eq_shiftArrowUp ((lowestPosRow?_eq_some_iff T k).mpr ⟨hk, hmin⟩)

theorem vibStep_eq_self_iff {N : ℕ} (T : PathDiagram N) :
    vibStep T = T ↔ ∀ j : ℤ, T.rowCount j ≤ 0 := by
  refine ⟨fun h ↦ ?_, vibStep_eq_self_of_forall_rowCount_nonpos⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ((lowestPosRow?_isSome_iff T).mpr ⟨j, hj⟩)
  obtain ⟨i, _, _, hstep⟩ := vibStep_eq_shiftArrowUp hk
  have hrank := congrArg (fun D : PathDiagram N ↦ D.rank i) h
  rw [hstep, PathDiagram.shiftArrowUp_rank_self] at hrank
  omega

theorem sum_rank_vibStep_of_lowestPosRow {N : ℕ} {T : PathDiagram N} {k : ℤ}
    (hk : lowestPosRow? T = some k) :
    ∑ j : Fin N, (vibStep T).rank j = (∑ j : Fin N, T.rank j) + 1 := by
  obtain ⟨i, _, _, hstep⟩ := vibStep_eq_shiftArrowUp hk
  rw [hstep, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase Finset.univ T.rank (Finset.mem_univ i)]
  rw [PathDiagram.shiftArrowUp_rank_self]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, (T.shiftArrowUp i).rank j =
        ∑ j ∈ Finset.univ.erase i, T.rank j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact PathDiagram.shiftArrowUp_rank_of_ne T (Finset.ne_of_mem_erase hj)
  rw [hrest]
  omega

/-! ### 3. Nonnegativity and Structural Invariants of VIB -/

/-- Once a row count $c(k)$ is nonnegative, one step of Algorithm $\mathrm{VIB}$ keeps it
nonnegative. -/
theorem vibStep_rowCount_nonneg {N : ℕ} {T : PathDiagram N} {k : ℤ} (hk : 0 ≤ T.rowCount k) :
    0 ≤ (vibStep T).rowCount k := by
  cases hrow : lowestPosRow? T with
  | none =>
    rw [vibStep_eq_self_of_forall_rowCount_nonpos ((lowestPosRow?_eq_none_iff T).mp hrow)]
    exact hk
  | some r =>
    have hr_pos := ((lowestPosRow?_eq_some_iff T r).mp hrow).1
    obtain ⟨i, hi_rank, _, hstep⟩ := vibStep_eq_shiftArrowUp hrow
    rw [hstep, PathDiagram.rowCount_shiftArrowUp, hi_rank]
    split_ifs with h1 h2
    · subst h1
      omega
    · subst h1
      omega
    · omega
    · omega

/-- For any $k \ge \mathrm{vibUpper}(T_0)$ and any iteration count $s$, the row count $c(k)$ of
$\mathrm{VIB}^s(T_0)$ remains nonnegative. -/
theorem vibIter_rowCount_nonneg_of_ge {N : ℕ} (T₀ : PathDiagram N) (s : ℕ) {k : ℤ}
    (hk : vibUpper T₀ ≤ k) : 0 ≤ (vibStep^[s] T₀).rowCount k := by
  induction s with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rw [rowCount_eq_zero_of_ge_vibUpper T₀ hk]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact vibStep_rowCount_nonneg ih

/-- One step of Algorithm $\mathrm{VIB}$ preserves weak monotonicity of the starting rank
sequence. -/
theorem vibStep_isIncreasing {N : ℕ} {T : PathDiagram N} (hinc : T.IsIncreasing) :
    (vibStep T).IsIncreasing := by
  cases hrow : lowestPosRow? T with
  | none =>
    rw [vibStep_eq_self_of_forall_rowCount_nonpos ((lowestPosRow?_eq_none_iff T).mp hrow)]
    exact hinc
  | some k =>
    obtain ⟨i, hi_rank, hi_right, hstep⟩ := vibStep_eq_shiftArrowUp hrow
    rw [hstep, PathDiagram.isIncreasing_iff]
    rw [PathDiagram.isIncreasing_iff] at hinc
    intro a b hab
    rw [PathDiagram.shiftArrowUp_rank_apply, PathDiagram.shiftArrowUp_rank_apply]
    split_ifs with ha hb hb
    · exact le_rfl
    · have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
      have hlt : i < b := lt_of_le_of_ne (ha ▸ hab) (fun h ↦ hne (ha ▸ h))
      have hle : T.rank i ≤ T.rank b := hinc (le_of_lt hlt)
      have hneq : T.rank b ≠ k := by
        intro hbk
        exact absurd (hi_right b hbk) (not_le.mpr hlt)
      omega
    · have hle : T.rank a ≤ T.rank i := hinc (hb ▸ hab)
      omega
    · exact hinc hab

/-- One step of Algorithm $\mathrm{VIB}$ preserves positivity of a path diagram. -/
theorem vibStep_isPositiveDiagram {N : ℕ} {T : PathDiagram N} (hpos : T.IsPositiveDiagram) :
    (vibStep T).IsPositiveDiagram := by
  rw [PathDiagram.isPositiveDiagram_iff] at hpos ⊢
  refine ⟨vibStep_isIncreasing hpos.1, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact le_trans (hpos.2.1 i) (rank_le_vibStep T i)
  · exact le_trans (hpos.2.2 i) (endRank_le_vibStep T i)

theorem vibIter_path {N : ℕ} (T : PathDiagram N) (s : ℕ) :
    (vibStep^[s] T).path = T.path := by
  induction s with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', vibStep_path, ih]

theorem vibIter_vpath {N : ℕ} (T : PathDiagram N) (s : ℕ) :
    (vibStep^[s] T).vpath = T.vpath := by
  rw [PathDiagram.vpath_def, PathDiagram.vpath_def, vibIter_path]

theorem rank_le_vibIter {N : ℕ} (T : PathDiagram N) (s : ℕ) (i : Fin N) :
    T.rank i ≤ (vibStep^[s] T).rank i := by
  induction s with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (rank_le_vibStep _ i)

theorem vibIter_rank_mono {N : ℕ} (T : PathDiagram N) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (i : Fin N) :
    (vibStep^[s₁] T).rank i ≤ (vibStep^[s₂] T).rank i := by
  have heq : s₂ = (s₂ - s₁) + s₁ := by omega
  rw [heq, Function.iterate_add_apply]
  exact rank_le_vibIter _ (s₂ - s₁) i

theorem vibIter_isIncreasing {N : ℕ} {T : PathDiagram N} (hinc : T.IsIncreasing) (s : ℕ) :
    (vibStep^[s] T).IsIncreasing := by
  induction s with
  | zero => exact hinc
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact vibStep_isIncreasing ih

theorem vibIter_isPositiveDiagram {N : ℕ} {T : PathDiagram N} (hpos : T.IsPositiveDiagram)
    (s : ℕ) : (vibStep^[s] T).IsPositiveDiagram := by
  induction s with
  | zero => exact hpos
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact vibStep_isPositiveDiagram ih

/-- If a path diagram has zero total path sum and no positive row counts, then every row count
is zero (it is balanced). -/
theorem isBalanced_of_forall_rowCount_nonpos {N : ℕ} {T : PathDiagram N}
    (hsum : ∑ i : Fin N, T.path i = 0) (hnonpos : ∀ j : ℤ, T.rowCount j ≤ 0) :
    T.IsBalanced := by
  obtain ⟨B, hB⟩ := T.exists_bot_bound
  obtain ⟨U, hU⟩ := T.exists_top_bound
  have hico : ∑ j ∈ Finset.Ico B U, T.rowCount j = 0 := by
    rw [T.sum_rowCount_Ico hB hU, hsum]
  have hzero_ico : ∀ j ∈ Finset.Ico B U, T.rowCount j = 0 := by
    have hsum_neg : ∑ j ∈ Finset.Ico B U, -T.rowCount j = 0 := by
      simp [Finset.sum_neg_distrib, hico]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by linarith [hnonpos j]] at hsum_neg
    intro j hj
    linarith [hsum_neg j hj]
  rw [PathDiagram.isBalanced_iff]
  intro j
  by_cases hjB : j < B
  · exact T.rowCount_eq_zero_of_lt_bot hB hjB
  · by_cases hjU : U ≤ j
    · exact T.rowCount_eq_zero_of_ge_top hU hjU
    · exact hzero_ico j (Finset.mem_Ico.mpr ⟨not_lt.mp hjB, not_le.mp hjU⟩)

/-! ### 4. Empty Row Vanishing and Termination of VIB -/

/-- When working with row $k$ (the lowest positive row) on a positive path diagram of a general
Dyck path, if some row $\ell < k$ has no segments at all, then every row count $c(j)$ for
$0 \le j < \ell$ vanishes. -/
theorem rowCount_eq_zero_below_empty_row {N : ℕ} {T : PathDiagram N} {k ℓ : ℤ}
    (hDyck : IsDyckPath T.path) (hpos : T.IsPositiveDiagram)
    (hk : 0 < T.rowCount k) (hmin : ∀ i < k, T.rowCount i ≤ 0)
    (hℓk : ℓ < k) (hempty : ∀ a : Fin N, ¬ T.HasSeg a ℓ) :
    ∀ j : ℤ, 0 ≤ j → j < ℓ → T.rowCount j = 0 := by
  let belowArrows : Finset (Fin N) :=
    Finset.univ.filter fun a : Fin N ↦ T.rank a < ℓ ∨ T.endRank a < ℓ
  have hnot_seg_of_not_mem : ∀ {a : Fin N}, a ∉ belowArrows → ∀ j < ℓ, ¬ T.HasSeg a j := by
    intro a ha j hj hseg
    apply ha
    simp only [belowArrows, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [PathDiagram.hasSeg_iff] at hseg
    rcases hseg with hred | hblue
    · left
      rw [PathDiagram.hasRedSeg_iff] at hred
      omega
    · right
      rw [PathDiagram.hasBlueSeg_iff] at hblue
      rw [PathDiagram.endRank_apply]
      omega
  by_cases hne : belowArrows.Nonempty
  · let i : Fin N := belowArrows.max' hne
    have hi_mem : i ∈ belowArrows := Finset.max'_mem belowArrows hne
    have hi_below : T.rank i < ℓ ∨ T.endRank i < ℓ := by
      simp only [belowArrows, Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
      exact hi_mem
    have hsplit : ∀ a : Fin N,
        (T.rank a ≤ ℓ ∧ T.endRank a ≤ ℓ) ∨ (ℓ + 1 ≤ T.rank a ∧ ℓ + 1 ≤ T.endRank a) := by
      intro a
      by_cases hr : T.rank a ≤ ℓ
      · left
        refine ⟨hr, ?_⟩
        by_contra he
        apply hempty a
        rw [PathDiagram.hasSeg_iff, PathDiagram.hasRedSeg_iff, ← PathDiagram.endRank_apply]
        left
        omega
      · right
        refine ⟨by omega, ?_⟩
        by_contra he
        apply hempty a
        rw [PathDiagram.hasSeg_iff, PathDiagram.hasBlueSeg_iff, ← PathDiagram.endRank_apply]
        right
        omega
    have hi_le : T.rank i ≤ ℓ ∧ T.endRank i ≤ ℓ := by
      rcases hsplit i with h1 | h2
      · exact h1
      · omega
    rw [PathDiagram.isPositiveDiagram_iff, PathDiagram.isIncreasing_iff] at hpos
    obtain ⟨ak, hak⟩ := exists_rank_eq_of_lowestPosRow hk hmin
    have hi_lt_ak : i < ak := by
      by_contra hge
      have hrank_le : T.rank ak ≤ T.rank i := hpos.1 (not_lt.mp hge)
      omega
    have hi_succ_lt : (i : ℕ) + 1 < N := lt_of_le_of_lt hi_lt_ak ak.isLt
    have hsum_row : ∑ j ∈ Finset.Ico 0 ℓ, T.rowCount j = prefixSum T.path (i.1 + 1) := by
      simp_rw [PathDiagram.rowCount_eq_sum_arrowRowContrib]
      rw [Finset.sum_comm]
      have hterm : ∀ a : Fin N,
          (∑ j ∈ Finset.Ico 0 ℓ, T.arrowRowContrib a j) =
            if a ≤ i then T.path a else 0 := by
        intro a
        split_ifs with ha
        · have ha_rank : T.rank a ≤ ℓ := le_trans (hpos.1 ha) hi_le.1
          have ha_le : T.rank a ≤ ℓ ∧ T.endRank a ≤ ℓ := by
            rcases hsplit a with h1 | h2
            · exact h1
            · omega
          exact T.sum_arrowRowContrib_Ico a ⟨hpos.2.1 a, hpos.2.2 a⟩ ha_le
        · have ha_not_mem : a ∉ belowArrows := by
            intro hmem
            exact ha (Finset.le_max' belowArrows a hmem)
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hno := hnot_seg_of_not_mem ha_not_mem j (Finset.mem_Ico.mp hj).2
          rw [PathDiagram.hasSeg_iff, not_or] at hno
          rw [PathDiagram.arrowRowContrib_def, ite_eq_right_iff.mpr fun h ↦ absurd h hno.1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hno.2, sub_self]
      simp_rw [hterm, ← Finset.sum_filter, prefixSum_def]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      omega
    have hnonneg : 0 ≤ ∑ j ∈ Finset.Ico 0 ℓ, T.rowCount j := by
      rw [hsum_row]
      exact ((isDyckPath_iff T.path).mp hDyck).2 ⟨i.1 + 1, hi_succ_lt⟩
    have hle_ℓ : ∀ j < ℓ, T.rowCount j ≤ 0 := fun j hj ↦ hmin j (lt_trans hj hℓk)
    have hnonpos : ∑ j ∈ Finset.Ico 0 ℓ, T.rowCount j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hle_ℓ j (Finset.mem_Ico.mp hj).2
    have hzero : ∑ j ∈ Finset.Ico 0 ℓ, T.rowCount j = 0 := le_antisymm hnonpos hnonneg
    have hsum_neg : ∑ j ∈ Finset.Ico 0 ℓ, -T.rowCount j = 0 := by
      simp [Finset.sum_neg_distrib, hzero]
    have hneg_nonneg : ∀ j ∈ Finset.Ico 0 ℓ, 0 ≤ -T.rowCount j := fun j hj ↦ by
      linarith [hle_ℓ j (Finset.mem_Ico.mp hj).2]
    rw [Finset.sum_eq_zero_iff_of_nonneg hneg_nonneg] at hsum_neg
    intro j hj0 hjℓ
    linarith [hsum_neg j (Finset.mem_Ico.mpr ⟨hj0, hjℓ⟩)]
  · intro j _ hjℓ
    rw [PathDiagram.rowCount_eq_sum_arrowRowContrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have ha_not_mem : a ∉ belowArrows := fun hmem ↦ hne ⟨a, hmem⟩
    have hno := hnot_seg_of_not_mem ha_not_mem j hjℓ
    rw [PathDiagram.hasSeg_iff, not_or] at hno
    rw [PathDiagram.arrowRowContrib_def, ite_eq_right_iff.mpr fun h ↦ absurd h hno.1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hno.2, sub_self]

/-- At any iteration $s$ of Algorithm $\mathrm{VIB}$ starting from a positive diagram $T_0$ with
Dyck path $D$, the lowest positive row $k$ satisfies
$k \le \mathrm{vibUpper}(T_0) + \mathrm{redSegTotal}(D)$. -/
theorem lowestPosRow_le_of_iter {N : ℕ} {T₀ : PathDiagram N}
    (hDyck : IsDyckPath T₀.path) (hpos : T₀.IsPositiveDiagram) (s : ℕ) {k : ℤ}
    (hk : 0 < (vibStep^[s] T₀).rowCount k)
    (hmin : ∀ i < k, (vibStep^[s] T₀).rowCount i ≤ 0) :
    k ≤ vibUpper T₀ + (redSegTotal T₀.path : ℤ) := by
  by_contra hgt
  push Not at hgt
  let T := vibStep^[s] T₀
  have hT_dyck : IsDyckPath T.path := by simpa [T, vibIter_path] using hDyck
  have hT_pos : T.IsPositiveDiagram := vibIter_isPositiveDiagram hpos s
  let U := vibUpper T₀
  have hU_nonneg : 0 ≤ U := vibUpper_nonneg T₀
  have hU_lt_k : U ≤ k := by omega
  have hcard : redSegTotal T.path < (Finset.Ico U k).card := by
    rw [Int.card_Ico]
    have hpath : T.path = T₀.path := vibIter_path T₀ s
    rw [hpath]
    omega
  have hex_empty_red : ∃ ℓ ∈ Finset.Ico U k, T.redCount ℓ = 0 := by
    by_contra hno
    push Not at hno
    have hge1 : ∀ ℓ ∈ Finset.Ico U k, 1 ≤ T.redCount ℓ := fun ℓ hℓ ↦ Nat.pos_of_ne_zero (hno ℓ hℓ)
    have hsum1 : (Finset.Ico U k).card ≤ ∑ ℓ ∈ Finset.Ico U k, T.redCount ℓ := by
      simpa using Finset.sum_le_sum hge1
    have hsum2 := sum_redCount_le_redSegTotal T (Finset.Ico U k)
    omega
  obtain ⟨ℓ, hℓ_mem, hℓ_red⟩ := hex_empty_red
  obtain ⟨hUℓ, hℓk⟩ := Finset.mem_Ico.mp hℓ_mem
  have hℓ_nonneg : 0 ≤ T.rowCount ℓ := vibIter_rowCount_nonneg_of_ge T₀ s hUℓ
  have hℓ_nonpos : T.rowCount ℓ ≤ 0 := hmin ℓ hℓk
  have hℓ_zero : T.rowCount ℓ = 0 := le_antisymm hℓ_nonpos hℓ_nonneg
  have hℓ_blue : T.blueCount ℓ = 0 := by
    rw [PathDiagram.rowCount_def, hℓ_red] at hℓ_zero
    omega
  have hempty : ∀ a : Fin N, ¬ T.HasSeg a ℓ := by
    intro a hseg
    rw [PathDiagram.hasSeg_iff] at hseg
    rcases hseg with hred | hblue
    · have hc : 0 < T.redCount ℓ := by
        rw [PathDiagram.redCount_def, Finset.card_pos]
        exact ⟨a, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hred⟩
      omega
    · have hc : 0 < T.blueCount ℓ := by
        rw [PathDiagram.blueCount_def, Finset.card_pos]
        exact ⟨a, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hblue⟩
      omega
  have hbelow := rowCount_eq_zero_below_empty_row hT_dyck hT_pos hk hmin hℓk hempty
  obtain ⟨U', hU'⟩ := T.exists_top_bound
  let M' : ℤ := max U' (k + 1)
  have hB0 : ∀ a : Fin N, 0 ≤ T.rank a ∧ 0 ≤ T.endRank a := by
    rw [PathDiagram.isPositiveDiagram_iff] at hT_pos
    exact fun a ↦ ⟨hT_pos.2.1 a, hT_pos.2.2 a⟩
  have hM' : ∀ a : Fin N, T.rank a ≤ M' ∧ T.endRank a ≤ M' := fun a ↦
    ⟨le_trans (hU' a).1 (le_max_left _ _), le_trans (hU' a).2 (le_max_left _ _)⟩
  have htotal : ∑ j ∈ Finset.Ico 0 M', T.rowCount j = 0 := by
    rw [T.sum_rowCount_Ico hB0 hM', hT_dyck.sum_eq_zero]
  have hnonneg_all : ∀ j ∈ Finset.Ico 0 M', 0 ≤ T.rowCount j := by
    intro j hj
    have hj0 := (Finset.mem_Ico.mp hj).1
    by_cases hjℓ : j < ℓ
    · exact le_of_eq (hbelow j hj0 hjℓ).symm
    · exact vibIter_rowCount_nonneg_of_ge T₀ s (le_trans hUℓ (not_lt.mp hjℓ))
  have hk_mem : k ∈ Finset.Ico 0 M' := by
    refine Finset.mem_Ico.mpr ⟨by omega, ?_⟩
    exact lt_of_lt_of_le (by omega : k < k + 1) (le_max_right U' (k + 1))
  have hsingle : T.rowCount k ≤ ∑ j ∈ Finset.Ico 0 M', T.rowCount j :=
    Finset.single_le_sum (fun j hj ↦ hnonneg_all j hj) hk_mem
  change 0 < T.rowCount k at hk
  omega

/-- Explicit fuel bound for Algorithm $\mathrm{VIB}$: total slack between $T$'s initial ranks and
the upper level $\max(r_i, \mathrm{vibUpper}(T) + \mathrm{redSegTotal}(T.\mathrm{path}) + 1)$. -/
def vibFuel {N : ℕ} (T : PathDiagram N) : ℕ :=
  let M : ℤ := vibUpper T + (redSegTotal T.path : ℤ) + 1
  ∑ i : Fin N, (max (T.rank i) M - T.rank i).toNat

theorem vibFuel_def {N : ℕ} (T : PathDiagram N) :
    vibFuel T =
      ∑ i : Fin N,
        (max (T.rank i) (vibUpper T + (redSegTotal T.path : ℤ) + 1) - T.rank i).toNat := by
  rfl

private lemma vibIter_rank_le_bound {N : ℕ} {T₀ : PathDiagram N}
    (hDyck : IsDyckPath T₀.path) (hpos : T₀.IsPositiveDiagram) (s : ℕ) (a : Fin N) :
    (vibStep^[s] T₀).rank a ≤
      max (T₀.rank a) (vibUpper T₀ + (redSegTotal T₀.path : ℤ) + 1) := by
  induction s with
  | zero => exact le_max_left _ _
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    cases hrow : lowestPosRow? (vibStep^[m] T₀) with
    | none =>
      rw [vibStep_eq_self_of_forall_rowCount_nonpos ((lowestPosRow?_eq_none_iff _).mp hrow)]
      exact ih
    | some k =>
      have ⟨hkpos, hkmin⟩ := (lowestPosRow?_eq_some_iff _ k).mp hrow
      have hkle := lowestPosRow_le_of_iter hDyck hpos m hkpos hkmin
      obtain ⟨i, hi_rank, _, hstep⟩ := vibStep_eq_shiftArrowUp hrow
      rw [hstep, PathDiagram.shiftArrowUp_rank_apply]
      split_ifs with ha
      · rw [hi_rank]
        exact le_trans (by omega) (le_max_right _ _)
      · exact ih

private lemma sum_rank_sub_le_vibFuel {N : ℕ} {T₀ : PathDiagram N}
    (hDyck : IsDyckPath T₀.path) (hpos : T₀.IsPositiveDiagram) (s : ℕ) :
    ∑ i : Fin N, ((vibStep^[s] T₀).rank i - T₀.rank i) ≤ (vibFuel T₀ : ℤ) := by
  rw [vibFuel_def, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle := vibIter_rank_le_bound hDyck hpos s i
  have hge := rank_le_vibIter T₀ s i
  omega

private lemma vibStep_iter_eq_of_nonpos {N : ℕ} {T : PathDiagram N}
    (h : ∀ j : ℤ, T.rowCount j ≤ 0) (m : ℕ) : vibStep^[m] T = T := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, vibStep_eq_self_of_forall_rowCount_nonpos h]

private lemma vibStep_iter_nonpos_at_vibFuel {N : ℕ} {T : PathDiagram N}
    (hDyck : IsDyckPath T.path) (hpos : T.IsPositiveDiagram) :
    ∀ j : ℤ, (vibStep^[vibFuel T] T).rowCount j ≤ 0 := by
  by_contra hnot
  push Not at hnot
  have hex_lt : ∀ t : ℕ, t ≤ vibFuel T → ∃ j : ℤ, 0 < (vibStep^[t] T).rowCount j := by
    intro t ht
    by_contra hnone
    push Not at hnone
    have heq : vibStep^[vibFuel T] T = vibStep^[t] T := by
      have hm : vibFuel T = (vibFuel T - t) + t := by omega
      rw [hm, Function.iterate_add_apply, vibStep_iter_eq_of_nonpos hnone]
    obtain ⟨j, hj⟩ := hnot
    rw [heq] at hj
    exact absurd hj (not_lt.mpr (hnone j))
  have hsum_step : ∀ t : ℕ, t ≤ vibFuel T + 1 →
      ∑ i : Fin N, ((vibStep^[t] T).rank i - T.rank i) = (t : ℤ) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      obtain ⟨j, hj⟩ := hex_lt m (by omega)
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ((lowestPosRow?_isSome_iff _).mpr ⟨j, hj⟩)
      have hsucc : ∑ i : Fin N, ((vibStep^[m + 1] T).rank i - T.rank i) =
          (∑ i : Fin N, ((vibStep^[m] T).rank i - T.rank i)) + 1 := by
        simp only [Finset.sum_sub_distrib, Function.iterate_succ_apply',
          sum_rank_vibStep_of_lowestPosRow hk]
        omega
      rw [hsucc, ih (by omega)]
      omega
  have hbad := hsum_step (vibFuel T + 1) le_rfl
  have hbound := sum_rank_sub_le_vibFuel hDyck hpos (vibFuel T + 1)
  omega

/-- Output $T(D, \overline{R})$ of Algorithm $\mathrm{VIB}$ on input $T$, iterating `vibStep` for
`vibFuel T` steps. -/
def vib {N : ℕ} (T : PathDiagram N) : PathDiagram N :=
  vibStep^[vibFuel T] T

theorem vib_def {N : ℕ} (T : PathDiagram N) : vib T = vibStep^[vibFuel T] T := by rfl

@[simp]
theorem vib_path {N : ℕ} (T : PathDiagram N) : (vib T).path = T.path := by
  rw [vib_def, vibIter_path]

@[simp]
theorem vib_vpath {N : ℕ} (T : PathDiagram N) : (vib T).vpath = T.vpath := by
  rw [PathDiagram.vpath_def, PathDiagram.vpath_def, vib_path]

theorem rank_le_vib {N : ℕ} (T : PathDiagram N) (i : Fin N) : T.rank i ≤ (vib T).rank i := by
  rw [vib_def]
  exact rank_le_vibIter T (vibFuel T) i

theorem vib_isIncreasing {N : ℕ} {T : PathDiagram N} (hinc : T.IsIncreasing) :
    (vib T).IsIncreasing := by
  rw [vib_def]
  exact vibIter_isIncreasing hinc (vibFuel T)

theorem vib_isPositiveDiagram {N : ℕ} {T : PathDiagram N} (hpos : T.IsPositiveDiagram) :
    (vib T).IsPositiveDiagram := by
  rw [vib_def]
  exact vibIter_isPositiveDiagram hpos (vibFuel T)

/-- Starting from any positive path diagram $T$ whose V-path is a general Dyck path, `vib T` is
a balanced increasing positive path diagram with the same V-path. -/
theorem vib_isBalanced {N : ℕ} {T : PathDiagram N}
    (hDyck : IsDyckPath T.path) (hpos : T.IsPositiveDiagram) : (vib T).IsBalanced := by
  refine isBalanced_of_forall_rowCount_nonpos ?_ (vibStep_iter_nonpos_at_vibFuel hDyck hpos)
  rw [vib_path]
  exact hDyck.sum_eq_zero

theorem vib_eq_self_of_isBalanced {N : ℕ} {T : PathDiagram N} (hbal : T.IsBalanced) :
    vib T = T := by
  rw [vib_def]
  exact vibStep_iter_eq_of_nonpos (fun j ↦ le_of_eq ((PathDiagram.isBalanced_iff T).mp hbal j)) _

theorem vibStep_iter_eq_vib_of_le {N : ℕ} {T : PathDiagram N}
    (hDyck : IsDyckPath T.path) (hpos : T.IsPositiveDiagram) {s : ℕ} (hs : vibFuel T ≤ s) :
    vibStep^[s] T = vib T := by
  have hm : s = (s - vibFuel T) + vibFuel T := by omega
  rw [hm, Function.iterate_add_apply, vib_def]
  exact vibStep_iter_eq_of_nonpos (vibStep_iter_nonpos_at_vibFuel hDyck hpos) (s - vibFuel T)

/-- One step of Algorithm $\mathrm{VIB}$ leaves the eventual output `vib` unchanged. -/
theorem vib_vibStep_eq {N : ℕ} {T : PathDiagram N}
    (hDyck : IsDyckPath T.path) (hpos : T.IsPositiveDiagram) :
    vib (vibStep T) = vib T := by
  have hDyck' : IsDyckPath (vibStep T).path := by simpa [vibStep_path] using hDyck
  have hpos' : (vibStep T).IsPositiveDiagram := vibStep_isPositiveDiagram hpos
  let s : ℕ := max (vibFuel T) (vibFuel (vibStep T) + 1)
  have h1 : vibStep^[s] T = vib T := vibStep_iter_eq_vib_of_le hDyck hpos (le_max_left _ _)
  have h2 : vibStep^[s] T = vib (vibStep T) := by
    have hs1 : s = (s - 1) + 1 := by
      have : 1 ≤ s := le_trans (Nat.le_add_left 1 _) (le_max_right _ _)
      omega
    rw [hs1, Function.iterate_add_apply, Function.iterate_one]
    exact vibStep_iter_eq_vib_of_le hDyck' hpos' (by omega)
  exact h2.symm.trans h1

end Papers.arxiv_2307_15357
