module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Guoce Xin, Yingrui Zhang,
   "Inverting the General Order Sweep Map", arXiv:2307.15357v2, https://arxiv.org/abs/2307.15357v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15357.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Step 2 Trace Construction and Flow Invariants for Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$

Definitions of subdiagrams, rank-`0` arrow enumerations, Step 2 state transitions, Step 3
unlabeled shifts, trace invariants, and flow conservation for Section 2 of Ying Wang, Guoce Xin,
and Yingrui Zhang, *"Inverting the General Order Sweep Map"* (`arXiv:2307.15357v2`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2307_15357.PathDiagram.subdiagram`: restriction of a path diagram to a subset
  of columns, together with row-count decomposition `PathDiagram.rowCount_eq_subdiagram_add_compl`.
- `Papers.arxiv_2307_15357.zeroStartSet`, `zeroStartCard`, `zeroStartEnum`: rank-`0` starting
  arrows of a path diagram.
- `Papers.arxiv_2307_15357.HPathState`, `hpathStep2Next`, `hpathStep2Step`, `hpathStep2Run`,
  `hpathStep2`, `IsStableDiagram`, `hpathLabeledPath`, `hpathStep3`: Step 2 and Step 3 of
  Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$.
- `Papers.arxiv_2307_15357.HPathInv`, `hpathStep2_inv`, `hpathStep2_flow_eq`: trace invariants
  and flow-conservation identities for Step 2.

## Source correspondence

- `arXiv:2307.15357v2` (`1_OrderSweepGeneral.tex`), Section 2 (lines 357--383).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_15357

/-! ### 1. Subdiagrams and Rank-`0` Arrows -/

/-- Subdiagram obtained by restricting `T` to the column subset `S` in increasing order. -/
def PathDiagram.subdiagram {N : ℕ} (T : PathDiagram N) (S : Finset (Fin N)) :
    PathDiagram S.card where
  path i := T.path (S.orderIsoOfFin rfl i).1
  rank i := T.rank (S.orderIsoOfFin rfl i).1

@[simp]
theorem PathDiagram.subdiagram_path {N : ℕ} (T : PathDiagram N) (S : Finset (Fin N))
    (i : Fin S.card) :
    (T.subdiagram S).path i = T.path (S.orderIsoOfFin rfl i).1 := by rfl

@[simp]
theorem PathDiagram.subdiagram_rank {N : ℕ} (T : PathDiagram N) (S : Finset (Fin N))
    (i : Fin S.card) :
    (T.subdiagram S).rank i = T.rank (S.orderIsoOfFin rfl i).1 := by rfl

theorem PathDiagram.subdiagram_endRank {N : ℕ} (T : PathDiagram N) (S : Finset (Fin N))
    (i : Fin S.card) :
    (T.subdiagram S).endRank i = T.endRank (S.orderIsoOfFin rfl i).1 := by
  rw [PathDiagram.endRank_apply, PathDiagram.endRank_apply,
    PathDiagram.subdiagram_rank, PathDiagram.subdiagram_path]

/-- Row count of a subdiagram equals the sum of arrow contributions over `S`. -/
theorem PathDiagram.subdiagram_rowCount {N : ℕ} (T : PathDiagram N) (S : Finset (Fin N))
    (j : ℤ) :
    (T.subdiagram S).rowCount j = ∑ i ∈ S, T.arrowRowContrib i j := by
  rw [PathDiagram.rowCount_eq_sum_arrowRowContrib]
  let e := S.orderIsoOfFin (rfl : S.card = S.card)
  refine Finset.sum_bij (fun i _ ↦ (e i).1) (fun i _ ↦ (e i).2)
    (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
    (fun b hb ↦ ⟨e.symm ⟨b, hb⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩)
    fun i _ ↦ ?_
  rw [PathDiagram.arrowRowContrib_def, PathDiagram.arrowRowContrib_def]
  simp only [PathDiagram.hasRedSeg_iff, PathDiagram.hasBlueSeg_iff,
    PathDiagram.subdiagram_rank, PathDiagram.subdiagram_path]
  rfl

/-- Decomposition of `T.rowCount j` into a subdiagram `S` and its complement `Sᶜ`. -/
theorem PathDiagram.rowCount_eq_subdiagram_add_compl {N : ℕ} (T : PathDiagram N)
    (S : Finset (Fin N)) (j : ℤ) :
    T.rowCount j = (T.subdiagram S).rowCount j + (T.subdiagram Sᶜ).rowCount j := by
  rw [T.rowCount_eq_sum_arrowRowContrib, T.subdiagram_rowCount S j, T.subdiagram_rowCount Sᶜ j]
  exact (Finset.sum_add_sum_compl S (fun i ↦ T.arrowRowContrib i j)).symm

/-- Set of column indices whose arrow in `T` starts at level `0`. -/
def zeroStartSet {N : ℕ} (T : PathDiagram N) : Finset (Fin N) :=
  {i : Fin N | T.rank i = 0}

@[simp]
theorem mem_zeroStartSet {N : ℕ} (T : PathDiagram N) (i : Fin N) :
    i ∈ zeroStartSet T ↔ T.rank i = 0 := by simp [zeroStartSet]

/-- Number of arrows starting at level `0` in `T`. -/
def zeroStartCard {N : ℕ} (T : PathDiagram N) : ℕ :=
  (zeroStartSet T).card

theorem zeroStartCard_def {N : ℕ} (T : PathDiagram N) :
    zeroStartCard T = (zeroStartSet T).card := by rfl

/-- Order isomorphism enumerating the rank-`0` arrow indices of `T` from left to right. -/
def zeroStartEnum {N : ℕ} (T : PathDiagram N) : Fin (zeroStartCard T) ≃o zeroStartSet T :=
  (zeroStartSet T).orderIsoOfFin (zeroStartCard_def T).symm

@[simp]
theorem zeroStartEnum_rank {N : ℕ} (T : PathDiagram N) (k : Fin (zeroStartCard T)) :
    T.rank (zeroStartEnum T k).1 = 0 :=
  (mem_zeroStartSet T _).mp (zeroStartEnum T k).2

/-! ### 2. Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$ Step 2 and Step 3 Definitions -/

/-- Execution state of Step 2 of Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$. -/
@[ext]
structure HPathState (N : ℕ) where
  /-- Current active level reached by the partial labeled path. -/
  currLevel : ℤ
  /-- Number of rank-`0` arrows labeled so far. -/
  nZero : ℕ
  /-- Sequence of arrow column indices labeled so far, in order of labeling. -/
  seq : List (Fin N)
  deriving DecidableEq

/-- Single selection rule of Step 2 of Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$. -/
def hpathStep2Next {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) (st : HPathState N) :
    Option (Fin N) :=
  if st.currLevel = 0 then
    if h : st.nZero < zeroStartCard T then
      some (zeroStartEnum T (φInv (zeroStartCard T) ⟨st.nZero, h⟩)).1
    else none
  else
    let cand := Finset.univ.filter fun j : Fin N ↦ j ∉ st.seq ∧ T.rank j = st.currLevel
    if hc : cand.Nonempty then some (cand.max' hc) else none

theorem hpathStep2Next_def {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) (st : HPathState N) :
    hpathStep2Next φInv T st = if st.currLevel = 0 then
        if h : st.nZero < zeroStartCard T then
          some (zeroStartEnum T (φInv (zeroStartCard T) ⟨st.nZero, h⟩)).1
        else none
      else
        let cand := Finset.univ.filter fun j : Fin N ↦ j ∉ st.seq ∧ T.rank j = st.currLevel
        if hc : cand.Nonempty then some (cand.max' hc) else none := by rfl

/-- Single transition step of Step 2 of Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$. -/
def hpathStep2Step {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) (st : HPathState N) :
    HPathState N :=
  match hpathStep2Next φInv T st with
  | none => st
  | some j =>
    { currLevel := T.endRank j
      nZero := if st.currLevel = 0 then st.nZero + 1 else st.nZero
      seq := st.seq ++ [j] }

theorem hpathStep2Step_def {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) (st : HPathState N) :
    hpathStep2Step φInv T st = match hpathStep2Next φInv T st with
      | none => st
      | some j =>
        { currLevel := T.endRank j
          nZero := if st.currLevel = 0 then st.nZero + 1 else st.nZero
          seq := st.seq ++ [j] } := by rfl

/-- Prefix trace of Step 2 of Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$ after `m` iterations. -/
def hpathStep2Run {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) (m : ℕ) : HPathState N :=
  (hpathStep2Step φInv T)^[m] { currLevel := 0, nZero := 0, seq := [] }

theorem hpathStep2Run_zero {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) :
    hpathStep2Run φInv T 0 = { currLevel := 0, nZero := 0, seq := [] } := by rfl

theorem hpathStep2Run_succ {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) (m : ℕ) :
    hpathStep2Run φInv T (m + 1) = hpathStep2Step φInv T (hpathStep2Run φInv T m) :=
  Function.iterate_succ_apply' _ _ _

/-- Complete Step 2 trace of Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$ on `T` (`N` iterations). -/
def hpathStep2 {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) : HPathState N :=
  hpathStep2Run φInv T N

theorem hpathStep2_def {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) :
    hpathStep2 φInv T = hpathStep2Run φInv T N := by rfl

/-- Predicate that `T` is stable for `φInv`, i.e., Step 2 labels all `N` arrows. -/
def IsStableDiagram {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) : Prop :=
  (hpathStep2 φInv T).seq.length = N

@[simp]
theorem isStableDiagram_iff {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) :
    IsStableDiagram φInv T ↔ (hpathStep2 φInv T).seq.length = N := by rfl

instance instDecidableIsStableDiagram {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) :
    Decidable (IsStableDiagram φInv T) :=
  decidable_of_iff _ (isStableDiagram_iff φInv T).symm

/-- Sequence of vertical displacements of the arrows labeled in `st`. -/
def hpathLabeledPath {N : ℕ} (st : HPathState N) (T : PathDiagram N) :
    Fin st.seq.length → ℤ :=
  fun i ↦ T.path (st.seq[i.1])

@[simp]
theorem hpathLabeledPath_apply {N : ℕ} (st : HPathState N) (T : PathDiagram N)
    (i : Fin st.seq.length) :
    hpathLabeledPath st T i = T.path (st.seq[i.1]) := by rfl

/-- Step 3 of Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$: shift all unlabeled arrows down by `1`. -/
def hpathStep3 {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) : PathDiagram N where
  path := T.path
  rank i := if i ∈ (hpathStep2 φInv T).seq then T.rank i else T.rank i - 1

@[simp]
theorem hpathStep3_path {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) :
    (hpathStep3 φInv T).path = T.path := by rfl

@[simp]
theorem hpathStep3_vpath {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) :
    (hpathStep3 φInv T).vpath = T.vpath := by
  rw [PathDiagram.vpath_def, PathDiagram.vpath_def, hpathStep3_path]

@[simp]
theorem hpathStep3_rank {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) (i : Fin N) :
    (hpathStep3 φInv T).rank i =
      if i ∈ (hpathStep2 φInv T).seq then T.rank i else T.rank i - 1 := by rfl

theorem hpathStep3_endRank {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) (i : Fin N) :
    (hpathStep3 φInv T).endRank i =
      if i ∈ (hpathStep2 φInv T).seq then T.endRank i else T.endRank i - 1 := by
  rw [PathDiagram.endRank_apply, hpathStep3_rank, hpathStep3_path, PathDiagram.endRank_apply]
  split_ifs <;> ring

/-! ### 3. Step 2 Trace Invariants and Flow Conservation -/

/-- Structural invariants satisfied by every state reached during Step 2 of
Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$. -/
structure HPathInv {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) (st : HPathState N) : Prop where
  /-- Labeled arrow column indices are pairwise distinct. -/
  nodup : st.seq.Nodup
  /-- `st.nZero` counts the labeled arrows starting at level `0`. -/
  nZero_eq : st.nZero = (st.seq.filter fun x ↦ decide (T.rank x = 0)).length
  /-- `st.nZero` never exceeds the total number of rank-`0` arrows in `T`. -/
  nZero_le : st.nZero ≤ zeroStartCard T
  /-- When nonempty, the labeled path starts at level `0`. -/
  rank_head : ∀ h0 : 0 < st.seq.length, T.rank (st.seq[0]) = 0
  /-- Adjacent labeled arrows connect end-to-start. -/
  rank_succ : ∀ q : ℕ, (hq : q + 1 < st.seq.length) →
    T.rank (st.seq[q + 1]) = T.endRank (st.seq[q])
  /-- `st.currLevel` tracks the current end rank (or `0` initially). -/
  currLevel_eq : st.currLevel =
    if h0 : 0 < st.seq.length then T.endRank (st.seq[st.seq.length - 1]) else 0
  /-- Each rank-`0` arrow was selected in order `φInv (zeroStartCard T)`. -/
  zero_pick : ∀ (i : ℕ) (hi : i < st.seq.length), T.rank (st.seq[i]) = 0 →
    ∃ hlt : ((st.seq.take i).filter fun x ↦ decide (T.rank x = 0)).length < zeroStartCard T,
      st.seq[i] = (zeroStartEnum T (φInv (zeroStartCard T)
        ⟨((st.seq.take i).filter fun x ↦ decide (T.rank x = 0)).length, hlt⟩)).1
  /-- Each nonzero-rank arrow was the rightmost available arrow at its rank. -/
  step_max : ∀ (i : ℕ) (hi : i < st.seq.length), T.rank (st.seq[i]) ≠ 0 →
    ∀ b : Fin N, st.seq[i] < b → T.rank b = T.rank (st.seq[i]) → b ∈ st.seq.take i

private lemma filter_take_length_lt {α : Type*} (p : α → Bool) (l : List α) {i : ℕ}
    (hi : i < l.length) (hpi : p l[i] = true) :
    ((l.take i).filter p).length < (l.filter p).length := by
  have hsplit : l = l.take i ++ l[i] :: l.drop (i + 1) := by simp
  conv_rhs => rw [hsplit, List.filter_append, List.filter_cons, hpi]
  simp [List.length_append]

/-- Specification of a successful `hpathStep2Next` step under `HPathInv`. -/
theorem hpathStep2Next_spec {N : ℕ} (φInv : PermSeq) (T : PathDiagram N)
    {st : HPathState N} (hinv : HPathInv φInv T st) {j : Fin N}
    (hnext : hpathStep2Next φInv T st = some j) :
    j ∉ st.seq ∧ T.rank j = st.currLevel ∧
      (st.currLevel ≠ 0 → ∀ b : Fin N, j < b → T.rank b = st.currLevel → b ∈ st.seq) := by
  rw [hpathStep2Next_def] at hnext
  by_cases hc : st.currLevel = 0
  · rw [ite_eq_left hc] at hnext; split_ifs at hnext with hn
    simp only [Option.some.injEq] at hnext
    have hj_rank : T.rank j = 0 := by rw [← hnext]; exact zeroStartEnum_rank T _
    refine ⟨fun hj_mem ↦ ?_, by rw [hj_rank, hc], fun hne ↦ absurd hc hne⟩
    obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.mp hj_mem
    obtain ⟨hlt, hpick⟩ := hinv.zero_pick i hi (by rw [hieq]; exact hj_rank)
    rw [hieq, ← hnext] at hpick
    have heq := (φInv (zeroStartCard T)).injective ((zeroStartEnum T).injective (Subtype.ext hpick))
    have hlen : ((st.seq.take i).filter fun x ↦ decide (T.rank x = 0)).length = st.nZero :=
      Fin.mk.inj heq.symm
    have hlt' := filter_take_length_lt (fun x ↦ decide (T.rank x = 0)) st.seq hi
      (by simp [hieq, hj_rank])
    rw [← hinv.nZero_eq] at hlt'; omega
  · rw [ite_eq_right hc] at hnext; dsimp only at hnext; split_ifs at hnext with hne
    simp only [Option.some.injEq] at hnext; subst hnext
    have hmax := Finset.max'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmax
    exact ⟨hmax.1, hmax.2, fun _ b hlt hrb ↦ by
      by_contra hb; exact absurd (Finset.le_max' _ b (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hb, hrb⟩)) (not_le_of_gt hlt)⟩

private lemma hpathStep2Step_inv {N : ℕ} (φInv : PermSeq) (T : PathDiagram N)
    {st : HPathState N} (hinv : HPathInv φInv T st) :
    HPathInv φInv T (hpathStep2Step φInv T st) := by
  rw [hpathStep2Step_def]
  cases hnext : hpathStep2Next φInv T st with
  | none => exact hinv
  | some j =>
    obtain ⟨hj_not, hj_rank, hj_max⟩ := hpathStep2Next_spec φInv T hinv hnext
    refine ⟨List.nodup_append.mpr ⟨hinv.nodup, List.nodup_singleton j, fun _ ha _ hb ↦ by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h ↦ hj_not (h ▸ ha)⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.filter_append, List.length_append, ← hinv.nZero_eq]
      by_cases hc : st.currLevel = 0
      · simp [hc, hj_rank.trans hc]
      · have hr0 : T.rank j ≠ 0 := by rw [hj_rank]; exact hc
        simp [hc, hr0]
    · by_cases hc : st.currLevel = 0
      · rw [ite_eq_left hc]; rw [hpathStep2Next_def, ite_eq_left hc] at hnext
        split_ifs at hnext with hlt; exact hlt
      · rw [ite_eq_right hc]; exact hinv.nZero_le
    · intro h0
      cases hlen : st.seq.length with
      | zero =>
        have hnil := List.eq_nil_of_length_eq_zero hlen
        have hc0 : st.currLevel = 0 := by simpa [hnil] using hinv.currLevel_eq
        simp [hnil, hj_rank, hc0]
      | succ p =>
        have hp : 0 < st.seq.length := by omega
        simpa [List.getElem_append_left hp] using hinv.rank_head hp
    · intro q hq
      rw [List.length_append, List.length_singleton] at hq
      by_cases hq' : q + 1 < st.seq.length
      · rw [List.getElem_append_left hq', List.getElem_append_left (by omega)]
        exact hinv.rank_succ q hq'
      · have hqeq : q + 1 = st.seq.length := by omega
        rw [List.getElem_append_right (by omega)]
        simp only [hqeq, Nat.sub_self, List.getElem_singleton]
        rw [List.getElem_append_left (by omega), hj_rank, hinv.currLevel_eq]
        have hpos : 0 < st.seq.length := by omega
        simp [hpos, show st.seq.length - 1 = q by omega]
    · rw [dite_eq_left (by simp)]; simp
    · intro i hi hi0
      rw [List.length_append, List.length_singleton] at hi
      by_cases hi' : i < st.seq.length
      · rw [List.getElem_append_left hi'] at hi0 ⊢
        rw [List.take_append_of_le_length hi'.le]; exact hinv.zero_pick i hi' hi0
      · obtain rfl : i = st.seq.length := by omega
        have hget : (st.seq ++ [j])[st.seq.length] = j := by
          rw [List.getElem_append_right le_rfl]; simp
        rw [hget] at hi0 ⊢
        rw [List.take_append_of_le_length le_rfl, List.take_length, ← hinv.nZero_eq]
        have hc0 : st.currLevel = 0 := by rw [← hj_rank]; exact hi0
        rw [hpathStep2Next_def, ite_eq_left hc0] at hnext
        split_ifs at hnext with hlt
        simp only [Option.some.injEq] at hnext; exact ⟨hlt, hnext.symm⟩
    · intro i hi hine b hlt hrb
      rw [List.length_append, List.length_singleton] at hi
      by_cases hi' : i < st.seq.length
      · rw [List.getElem_append_left hi'] at hine hlt hrb
        rw [List.take_append_of_le_length hi'.le]; exact hinv.step_max i hi' hine b hlt hrb
      · obtain rfl : i = st.seq.length := by omega
        have hget : (st.seq ++ [j])[st.seq.length] = j := by
          rw [List.getElem_append_right le_rfl]; simp
        rw [hget] at hine hlt hrb
        rw [List.take_append_of_le_length le_rfl, List.take_length]
        exact hj_max (by rw [← hj_rank]; exact hine) b hlt (by rw [hrb, hj_rank])

/-- Every prefix state `hpathStep2Run φInv T m` satisfies `HPathInv`. -/
theorem hpathStep2Run_inv {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) (m : ℕ) :
    HPathInv φInv T (hpathStep2Run φInv T m) := by
  induction m with
  | zero =>
    rw [hpathStep2Run_zero]
    exact {
      nodup := List.nodup_nil
      nZero_eq := rfl
      nZero_le := Nat.zero_le _
      rank_head := fun h ↦ absurd h (by simp)
      rank_succ := fun _ h ↦ absurd h (by simp)
      currLevel_eq := rfl
      zero_pick := fun _ h ↦ absurd h (by simp)
      step_max := fun _ h ↦ absurd h (by simp) }
  | succ m ih => rw [hpathStep2Run_succ]; exact hpathStep2Step_inv φInv T ih

/-- The completed Step 2 state `hpathStep2 φInv T` satisfies `HPathInv`. -/
theorem hpathStep2_inv {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) :
    HPathInv φInv T (hpathStep2 φInv T) :=
  hpathStep2Run_inv φInv T N

theorem hpathStep2Run_seq_length_le {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) (m : ℕ) :
    (hpathStep2Run φInv T m).seq.length ≤ N := by
  rw [← List.toFinset_card_of_nodup (hpathStep2Run_inv φInv T m).nodup]
  exact (hpathStep2Run φInv T m).seq.toFinset.card_le_univ.trans (by simp)

private lemma hpathStep2Run_eq_of_next_eq_none {N : ℕ} (φInv : PermSeq) (T : PathDiagram N)
    {m : ℕ} (hnone : hpathStep2Next φInv T (hpathStep2Run φInv T m) = none) :
    ∀ k : ℕ, m ≤ k → hpathStep2Run φInv T k = hpathStep2Run φInv T m := by
  intro k hmk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, hpathStep2Run_succ, ih (Nat.le_add_right m d),
      hpathStep2Step_def, hnone]

theorem hpathStep2Next_eq_none_of_length_lt {N : ℕ} (φInv : PermSeq) (T : PathDiagram N)
    (m : ℕ) (hlt : (hpathStep2Run φInv T m).seq.length < m) :
    hpathStep2Next φInv T (hpathStep2Run φInv T m) = none := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [hpathStep2Run_succ] at hlt ⊢
    cases hnext : hpathStep2Next φInv T (hpathStep2Run φInv T m) with
    | none => rw [hpathStep2Step_def, hnext]; exact hnext
    | some j =>
      have hst : hpathStep2Step φInv T (hpathStep2Run φInv T m) =
          { currLevel := T.endRank j
            nZero := if (hpathStep2Run φInv T m).currLevel = 0
              then (hpathStep2Run φInv T m).nZero + 1 else (hpathStep2Run φInv T m).nZero
            seq := (hpathStep2Run φInv T m).seq ++ [j] } := by rw [hpathStep2Step_def, hnext]
      rw [hst, List.length_append, List.length_singleton] at hlt
      have := ih (by omega); rw [this] at hnext; cases hnext

private lemma hpathStep2Run_step_some {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) (m : ℕ)
    (hm : m < (hpathStep2 φInv T).seq.length) :
    ∃ j, hpathStep2Next φInv T (hpathStep2Run φInv T m) = some j := by
  by_contra hnot
  have hnone : hpathStep2Next φInv T (hpathStep2Run φInv T m) = none := by
    cases h : hpathStep2Next φInv T (hpathStep2Run φInv T m) with
    | none => rfl
    | some j => exact False.elim (hnot ⟨j, h⟩)
  have heq := hpathStep2Run_eq_of_next_eq_none φInv T hnone N
    (lt_of_lt_of_le hm (hpathStep2Run_seq_length_le φInv T N)).le
  have hlen_le : ∀ t : ℕ, (hpathStep2Run φInv T t).seq.length ≤ t := fun t ↦ by
    induction t with
    | zero => rw [hpathStep2Run_zero]; simp
    | succ t iht =>
      rw [hpathStep2Run_succ, hpathStep2Step_def]
      cases hpathStep2Next φInv T (hpathStep2Run φInv T t) with
      | none => exact iht.trans (Nat.le_succ t)
      | some _ => simp; omega
  rw [← hpathStep2_def] at heq; have := hlen_le m; rw [← heq] at this; omega

private lemma hpathStep2Run_len_of_le {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) :
    ∀ p : ℕ, p ≤ (hpathStep2 φInv T).seq.length → (hpathStep2Run φInv T p).seq.length = p
  | 0, _ => by rw [hpathStep2Run_zero]; simp
  | p + 1, hp => by
    rw [hpathStep2Run_succ, hpathStep2Step_def]
    obtain ⟨j, hj⟩ := hpathStep2Run_step_some φInv T p (by omega)
    simp [hj, hpathStep2Run_len_of_le φInv T p (by omega)]

theorem hpathStep2Run_take_eq {N : ℕ} (φInv : PermSeq) (T : PathDiagram N)
    {r k : ℕ} (hr : r ≤ (hpathStep2 φInv T).seq.length) (hrk : r ≤ k) :
    (hpathStep2Run φInv T k).seq.take r = (hpathStep2Run φInv T r).seq := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrk
  have hlen_r := hpathStep2Run_len_of_le φInv T r hr
  induction d with
  | zero => simp [hlen_r]
  | succ d ihd =>
    rw [← Nat.add_assoc, hpathStep2Run_succ, hpathStep2Step_def]
    cases hpathStep2Next φInv T (hpathStep2Run φInv T (r + d)) with
    | none => exact ihd (Nat.le_add_right r d)
    | some j =>
      have hlen_ge : r ≤ (hpathStep2Run φInv T (r + d)).seq.length := by
        have h1 := congrArg List.length (ihd (Nat.le_add_right r d))
        rw [List.length_take, hlen_r] at h1; omega
      rw [List.take_append_of_le_length hlen_ge]; exact ihd (Nat.le_add_right r d)

theorem hpathStep2Run_next_at_lt {N : ℕ} (φInv : PermSeq) (T : PathDiagram N)
    {p : ℕ} (hlt : p < (hpathStep2 φInv T).seq.length) :
    hpathStep2Next φInv T (hpathStep2Run φInv T p) = some ((hpathStep2 φInv T).seq[p]'hlt) := by
  have hpN : p + 1 ≤ N := hlt.trans_le (hpathStep2Run_seq_length_le φInv T N)
  obtain ⟨j, hj⟩ := hpathStep2Run_step_some φInv T p hlt
  have htake_succ : (hpathStep2Run φInv T (p + 1)).seq = (hpathStep2Run φInv T p).seq ++ [j] := by
    rw [hpathStep2Run_succ, hpathStep2Step_def, hj]
  have hget : (hpathStep2 φInv T).seq.take (p + 1) = (hpathStep2Run φInv T (p + 1)).seq := by
    rw [hpathStep2_def]; exact hpathStep2Run_take_eq φInv T hlt hpN
  have hgetp : ((hpathStep2 φInv T).seq.take (p + 1))[p]? =
      ((hpathStep2Run φInv T (p + 1)).seq)[p]? := congrArg (fun L : List (Fin N) ↦ L[p]?) hget
  have hL : ((hpathStep2 φInv T).seq.take (p + 1))[p]? =
      some ((hpathStep2 φInv T).seq[p]'hlt) := by
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self p)]; simp [hlt]
  have hlen_p : (hpathStep2Run φInv T p).seq.length = p :=
    hpathStep2Run_len_of_le φInv T p hlt.le
  have hR : (hpathStep2Run φInv T (p + 1)).seq[p]? = some j := by
    rw [htake_succ, List.getElem?_append_right (by omega), hlen_p, Nat.sub_self]; simp
  rw [hL, hR] at hgetp; rw [← Option.some.inj hgetp] at hj; exact hj

/-- Telescoping flow conservation along a connected prefix `L` starting at level `0`. -/
theorem hpath_prefix_flow_sum {N : ℕ} (T : PathDiagram N) (L : List (Fin N))
    (hhead : ∀ h0 : 0 < L.length, T.rank (L[0]) = 0)
    (hsucc : ∀ q : ℕ, (hq : q + 1 < L.length) → T.rank (L[q + 1]) = T.endRank (L[q]))
    (c : ℤ) (k : ℕ) (hk : k ≤ L.length) :
    (∑ q : Fin k, ((if T.rank (L[q.1]'(lt_of_lt_of_le q.2 hk)) = c then (1 : ℤ) else 0) -
      (if T.endRank (L[q.1]'(lt_of_lt_of_le q.2 hk)) = c then 1 else 0))) =
      (if 0 = c then 1 else 0) -
        (if (if h0 : 0 < k then T.endRank (L[k - 1]'(by omega)) else 0) = c then 1 else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : (∑ i : Fin k,
        ((if T.rank (L[(i.castSucc : Fin (k + 1)).1]'(lt_of_lt_of_le i.castSucc.2 hk)) = c then
          (1 : ℤ) else 0) -
        (if T.endRank (L[(i.castSucc : Fin (k + 1)).1]'(lt_of_lt_of_le i.castSucc.2 hk)) = c then
          1 else 0))) =
        (if 0 = c then 1 else 0) -
          (if (if h0 : 0 < k then T.endRank (L[k - 1]'(by omega)) else 0) = c then 1 else 0) :=
      ih (Nat.le_of_succ_le hk)
    dsimp only [Fin.val_last]; rw [hcast]
    cases k with
    | zero => simp [hhead hk]
    | succ p =>
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
      have hite : (if T.rank (L[p + 1]'hk) = c then (1 : ℤ) else 0) =
          if T.endRank (L[p]'(by omega)) = c then 1 else 0 := by rw [hsucc p hk]
      rw [hite]; ring

/-- Prefix path sum along a connected arrow sequence recovers the starting rank of `L[k]`. -/
theorem hpath_prefix_path_sum {N : ℕ} (T : PathDiagram N) (L : List (Fin N))
    (hhead : ∀ h0 : 0 < L.length, T.rank (L[0]) = 0)
    (hsucc : ∀ q : ℕ, (hq : q + 1 < L.length) → T.rank (L[q + 1]) = T.endRank (L[q]))
    (k : ℕ) (hk : k < L.length) :
    (∑ q : Fin k, T.path (L[q.1]'(lt_trans q.2 hk))) = T.rank (L[k]'hk) := by
  induction k with
  | zero => simp [hhead (Nat.zero_lt_of_lt hk)]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : (∑ i : Fin k,
        T.path (L[(i.castSucc : Fin (k + 1)).1]'(lt_trans i.castSucc.2 hk))) =
        T.rank (L[k]'(Nat.lt_of_succ_lt hk)) := ih (Nat.lt_of_succ_lt hk)
    dsimp only [Fin.val_last]; rw [hcast, hsucc k hk, PathDiagram.endRank_apply]

/-- Total path sum along a connected arrow sequence equals the final end rank (or `0`). -/
theorem hpath_total_path_sum {N : ℕ} (T : PathDiagram N) (L : List (Fin N))
    (hhead : ∀ h0 : 0 < L.length, T.rank (L[0]) = 0)
    (hsucc : ∀ q : ℕ, (hq : q + 1 < L.length) → T.rank (L[q + 1]) = T.endRank (L[q])) :
    (∑ q : Fin L.length, T.path (L[q.1])) =
      if h0 : 0 < L.length then T.endRank (L[L.length - 1]) else 0 := by
  cases L with
  | nil => simp
  | cons a t =>
    simp only [List.length_cons, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    have hsum : (∑ q : Fin (t.length + 1), T.path ((a :: t)[q.1])) =
        (∑ q : Fin t.length, T.path ((a :: t)[q.1]'(Nat.lt_succ_of_lt q.2))) +
          T.path ((a :: t)[t.length]'(by simp)) := by rw [Fin.sum_univ_castSucc]; rfl
    rw [hsum, hpath_prefix_path_sum T (a :: t) hhead hsucc t.length (by simp)]
    simp [PathDiagram.endRank_apply]

/-- Flow conservation at level `c` for the arrows labeled by Step 2 of
Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$. -/
theorem hpathStep2_flow_eq {N : ℕ} (φInv : PermSeq) (T : PathDiagram N) (c : ℤ) :
    ((Finset.univ.filter fun x : Fin N ↦
        x ∈ (hpathStep2 φInv T).seq ∧ T.rank x = c).card : ℤ) -
      ((Finset.univ.filter fun x : Fin N ↦
        x ∈ (hpathStep2 φInv T).seq ∧ T.endRank x = c).card : ℤ) =
      (if 0 = c then 1 else 0) -
        (if (hpathStep2 φInv T).currLevel = c then 1 else 0) := by
  set st := hpathStep2 φInv T
  have hinv := hpathStep2_inv φInv T
  have hbij : ∀ (f : Fin N → ℤ),
      ((Finset.univ.filter fun x : Fin N ↦ x ∈ st.seq ∧ f x = c).card : ℤ) =
        ∑ q : Fin st.seq.length, if f (st.seq[q.1]) = c then (1 : ℤ) else 0 := by
    intro f
    rw [Finset.sum_boole]; congr 1; symm
    refine Finset.card_bij (fun (q : Fin st.seq.length) _ ↦ st.seq[q.1]) ?_
      (fun _ _ _ _ hq ↦ Fin.ext (hinv.nodup.getElem_inj_iff.mp hq)) ?_
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact ⟨List.getElem_mem _, hq⟩
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx.1
      exact ⟨⟨i, hi⟩, by simpa using hx.2, rfl⟩
  rw [hbij T.rank, hbij T.endRank, ← Finset.sum_sub_distrib,
    hpath_prefix_flow_sum T st.seq hinv.rank_head hinv.rank_succ c st.seq.length le_rfl,
    ← hinv.currLevel_eq]

/-- Any nodup list of length `N` over `Fin N` contains every element of `Fin N`. -/
theorem mem_seq_of_length_eq {N : ℕ} {L : List (Fin N)}
    (hnodup : L.Nodup) (hlen : L.length = N) (x : Fin N) : x ∈ L := by
  have hfinset : L.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnodup, hlen, Fintype.card_fin])
  exact List.mem_toFinset.mp (hfinset ▸ Finset.mem_univ x)

end Papers.arxiv_2307_15357
