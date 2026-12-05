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

public import Papers.arxiv_2307_15357.HPathStep2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemmas for Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$ Steps 2 and 3

Formalization of Lemmas 8, 9, and 11 in Section 2 of Ying Wang, Guoce Xin, and Yingrui Zhang,
*"Inverting the General Order Sweep Map"* (`arXiv:2307.15357v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2307_15357.hpathStep2_currLevel_eq_zero_of_isBalanced`,
  `mem_hpathStep2_seq_of_rank_zero`, `hpathStep2_early_stop_balanced`: Lemma 8.
- `Papers.arxiv_2307_15357.hpathStep3_isIncreasing`, `hpathStep3_isBalanced`,
  `hpathStep3_rank_zero`, `hpathStep3_rank_nonneg`, `hpathStep3_rank_sum_lt`: Lemma 9 and
  termination rank-sum descent.
- `Papers.arxiv_2307_15357.hpathStep2_labeled_eq_of_permSeq`,
  `isStableDiagram_iff_of_permSeq`: Lemma 11 (stability independence of $\phi_k^{-1}$).

## Source correspondence

- `arXiv:2307.15357v1` (`1_OrderSweepGeneral.tex`), Section 2 (lines 397--438).

## Formalization Notes

None. (Tacit nonnegative starting-rank / $r_1 = 0$ assumptions from Algorithm $\mathrm{HPath}$
Step 1 are carried explicitly as hypotheses.)
-/

public section

namespace Papers.arxiv_2307_15357

/-! ### 1. Balanced Step 2 Subdiagrams -/

/-- For any balanced path diagram `T`, Step 2 ends at `currLevel = 0`. -/
theorem hpathStep2_currLevel_eq_zero_of_isBalanced {N : ℕ} (φInv : PermSeq)
    {T : PathDiagram N} (hbal : T.IsBalanced) :
    (hpathStep2 φInv T).currLevel = 0 := by
  set st := hpathStep2 φInv T; have hinv := hpathStep2_inv φInv T
  by_contra hc
  have hflow := hpathStep2_flow_eq φInv T st.currLevel
  rw [ite_eq_right (Ne.symm hc), ite_eq_left (rfl : st.currLevel = st.currLevel)] at hflow
  have hbal_c := T.startCount_eq_endCount_of_isBalanced hbal st.currLevel
  have hstart_of : (∀ x : Fin N, T.rank x = st.currLevel → x ∈ st.seq) →
      (Finset.univ.filter fun x : Fin N ↦ x ∈ st.seq ∧ T.rank x = st.currLevel).card =
        T.startCount st.currLevel := fun hall ↦ by
    rw [T.startCount_def]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hall x h, h⟩⟩
  change (Finset.univ.filter fun x : Fin N ↦ x ∈ st.seq ∧ T.rank x = st.currLevel).card -
    (Finset.univ.filter fun x : Fin N ↦ x ∈ st.seq ∧ T.endRank x = st.currLevel).card =
    (0 : ℤ) - 1 at hflow
  by_cases hlen : st.seq.length < N
  · have hlen_run : (hpathStep2Run φInv T N).seq.length < N := by
      simpa [st, hpathStep2_def] using hlen
    have hnone := hpathStep2Next_eq_none_of_length_lt φInv T N hlen_run
    rw [← hpathStep2_def, hpathStep2Next_def, ite_eq_right hc] at hnone
    dsimp only at hnone; rw [dite_eq_right_iff] at hnone
    have hall : ∀ x : Fin N, T.rank x = st.currLevel → x ∈ st.seq := fun x hrx ↦ by
      by_contra hxnot; cases hnone ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxnot, hrx⟩⟩
    have hend_le : (Finset.univ.filter fun x : Fin N ↦
        x ∈ st.seq ∧ T.endRank x = st.currLevel).card ≤ T.endCount st.currLevel := by
      rw [T.endCount_def]; exact Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
    rw [hstart_of hall] at hflow; omega
  · have hlen_run : (hpathStep2Run φInv T N).seq.length ≤ N :=
      hpathStep2Run_seq_length_le φInv T N
    rw [← hpathStep2_def] at hlen_run
    have hlen_eq : st.seq.length = N := le_antisymm hlen_run (by omega)
    have hall := mem_seq_of_length_eq hinv.nodup hlen_eq
    have hend_eq : (Finset.univ.filter fun x : Fin N ↦
        x ∈ st.seq ∧ T.endRank x = st.currLevel).card = T.endCount st.currLevel := by
      rw [T.endCount_def]; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hall x, h⟩⟩
    rw [hstart_of (fun x _ ↦ hall x), hend_eq] at hflow; omega

/-- For any balanced path diagram `T`, every rank-`0` arrow of `T` is labeled in Step 2. -/
theorem mem_hpathStep2_seq_of_rank_zero {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hbal : T.IsBalanced) {a : Fin N} (hr0 : T.rank a = 0) :
    a ∈ (hpathStep2 φInv T).seq := by
  set st := hpathStep2 φInv T; have hinv := hpathStep2_inv φInv T
  by_cases hlen : st.seq.length < N
  · have hlen_run : (hpathStep2Run φInv T N).seq.length < N := by
      simpa [st, hpathStep2_def] using hlen
    have hnone := hpathStep2Next_eq_none_of_length_lt φInv T N hlen_run
    rw [← hpathStep2_def, hpathStep2Next_def,
      ite_eq_left (hpathStep2_currLevel_eq_zero_of_isBalanced φInv hbal)] at hnone
    have hnot : ¬ st.nZero < zeroStartCard T := fun hlt ↦ by
      rw [dite_eq_left hlt] at hnone; cases hnone
    have hnZero_eq : st.nZero = zeroStartCard T := le_antisymm hinv.nZero_le (by omega)
    have hcard_eq : (Finset.univ.filter fun x : Fin N ↦ x ∈ st.seq ∧ T.rank x = 0).card =
        zeroStartCard T := by
      rw [← hnZero_eq, hinv.nZero_eq,
        ← List.toFinset_card_of_nodup (hinv.nodup.filter (fun x ↦ decide (T.rank x = 0)))]
      congr 1; ext x; simp [st]
    have hsub : Finset.univ.filter (fun x : Fin N ↦ x ∈ st.seq ∧ T.rank x = 0) ⊆
        zeroStartSet T := fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_zeroStartSet] at hx ⊢
      exact hx.2
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, zeroStartCard_def])
    have ha_mem : a ∈ Finset.univ.filter (fun x : Fin N ↦ x ∈ st.seq ∧ T.rank x = 0) := by
      rw [heq]; exact (mem_zeroStartSet T a).mpr hr0
    exact (Finset.mem_filter.mp ha_mem).2.1
  · have hlen_run : (hpathStep2Run φInv T N).seq.length ≤ N :=
      hpathStep2Run_seq_length_le φInv T N
    rw [← hpathStep2_def] at hlen_run
    have hlen_eq : st.seq.length = N := le_antisymm hlen_run (by omega)
    exact mem_seq_of_length_eq hinv.nodup hlen_eq a

/-- For any balanced `T`, the labeled path `hpathLabeledPath (hpathStep2 φInv T) T` is a general
Free path. -/
theorem isFreePath_hpathLabeledPath {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hbal : T.IsBalanced) :
    IsFreePath (hpathLabeledPath (hpathStep2 φInv T) T) := by
  rw [isFreePath_iff]; simp only [hpathLabeledPath_apply]
  have hinv := hpathStep2_inv φInv T
  rw [hpath_total_path_sum T _ hinv.rank_head hinv.rank_succ, ← hinv.currLevel_eq]
  exact hpathStep2_currLevel_eq_zero_of_isBalanced φInv hbal

/-- The path sequence of `ofPath (hpathLabeledPath (hpathStep2 φInv T) T)` matches `T.path` on
labeled arrows. -/
theorem ofPath_hpathLabeledPath_path {N : ℕ} (φInv : PermSeq) (T : PathDiagram N)
    (i : Fin (hpathStep2 φInv T).seq.length) :
    (ofPath (hpathLabeledPath (hpathStep2 φInv T) T)).path i =
      T.path ((hpathStep2 φInv T).seq[i.1]) := by
  simp

/-- When `T` is balanced, the starting ranks of `ofPath (hpathLabeledPath (hpathStep2 φInv T) T)`
match `T.rank` on labeled arrows. -/
theorem ofPath_hpathLabeledPath_rank {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hbal : T.IsBalanced) (idx : Fin (hpathStep2 φInv T).seq.length) :
    (ofPath (hpathLabeledPath (hpathStep2 φInv T) T)).rank idx =
      T.rank ((hpathStep2 φInv T).seq[idx.1]) := by
  let st := hpathStep2 φInv T; have hinv := hpathStep2_inv φInv T
  have hfree := isFreePath_hpathLabeledPath φInv hbal
  rw [ofPath_rank, pathRank_def, startLevel_def, (isFreePath_iff _).mp hfree, neg_zero, zero_add,
    prefixSum_def]
  have hsum : (∑ q ∈ Finset.univ.filter (fun q : Fin st.seq.length ↦ (q : ℕ) < (idx : ℕ)),
      hpathLabeledPath st T q) =
      ∑ q : Fin idx.1, T.path (st.seq[q.1]'(lt_trans q.2 idx.2)) :=
    Finset.sum_bij (fun q hq ↦ ⟨q.1, (Finset.mem_filter.mp hq).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun q _ ↦ ⟨⟨q.1, lt_trans q.2 idx.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩)
      (fun _ _ ↦ hpathLabeledPath_apply _ _ _)
  change (∑ q ∈ Finset.univ.filter (fun q : Fin st.seq.length ↦ (q : ℕ) < (idx : ℕ)),
    hpathLabeledPath st T q) = _ at hsum
  exact hsum.trans (hpath_prefix_path_sum T st.seq hinv.rank_head hinv.rank_succ idx.1 idx.2)

/-- When `T` is balanced, the subdiagram of arrows labeled in Step 2 is balanced. -/
theorem isBalanced_subdiagram_hpathStep2 {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hbal : T.IsBalanced) :
    (T.subdiagram (hpathStep2 φInv T).seq.toFinset).IsBalanced := by
  set st := hpathStep2 φInv T; set P := hpathLabeledPath st T; have hinv := hpathStep2_inv φInv T
  have hPbal : (ofPath P).IsBalanced :=
    isBalanced_ofPath ((isFreePath_iff _).mp (isFreePath_hpathLabeledPath φInv hbal))
  rw [PathDiagram.isBalanced_iff]; intro j
  rw [T.subdiagram_rowCount st.seq.toFinset j, ← (PathDiagram.isBalanced_iff _).mp hPbal j,
    PathDiagram.rowCount_eq_sum_arrowRowContrib]
  symm
  refine Finset.sum_bij (fun q _ ↦ st.seq[q.1])
    (fun _ _ ↦ List.mem_toFinset.mpr (List.getElem_mem _))
    (fun _ _ _ _ hq ↦ Fin.ext (hinv.nodup.getElem_inj_iff.mp hq)) (fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩) fun q _ ↦ ?_
  rw [PathDiagram.arrowRowContrib_def, PathDiagram.arrowRowContrib_def]
  have hr : (ofPath P).HasRedSeg q j ↔ T.HasRedSeg (st.seq[q.1]) j := by
    rw [PathDiagram.hasRedSeg_iff, PathDiagram.hasRedSeg_iff,
      ofPath_hpathLabeledPath_path φInv T q, ofPath_hpathLabeledPath_rank φInv hbal q]
  have hb : (ofPath P).HasBlueSeg q j ↔ T.HasBlueSeg (st.seq[q.1]) j := by
    rw [PathDiagram.hasBlueSeg_iff, PathDiagram.hasBlueSeg_iff,
      ofPath_hpathLabeledPath_path φInv T q, ofPath_hpathLabeledPath_rank φInv hbal q]
  simp only [hr, hb]

/-- When `T` is balanced, the subdiagram of arrows left unlabeled in Step 2 is balanced. -/
theorem isBalanced_compl_subdiagram_hpathStep2 {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hbal : T.IsBalanced) :
    (T.subdiagram (hpathStep2 φInv T).seq.toFinsetᶜ).IsBalanced := by
  rw [PathDiagram.isBalanced_iff]; intro j
  have hsplit := T.rowCount_eq_subdiagram_add_compl (hpathStep2 φInv T).seq.toFinset j
  have hlab := (PathDiagram.isBalanced_iff _).mp (isBalanced_subdiagram_hpathStep2 φInv hbal) j
  have htot := (PathDiagram.isBalanced_iff _).mp hbal j
  omega

/-- When `T` is balanced and all starting ranks are nonnegative, the labeled path from Step 2 is
a general Dyck path. -/
theorem isDyckPath_hpathLabeledPath {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hbal : T.IsBalanced) (hnonneg : ∀ a : Fin N, 0 ≤ T.rank a) :
    IsDyckPath (hpathLabeledPath (hpathStep2 φInv T) T) := by
  have hfree := isFreePath_hpathLabeledPath φInv hbal
  rw [isDyckPath_iff]; refine ⟨(isFreePath_iff _).mp hfree, fun i ↦ ?_⟩
  have hrank := ofPath_hpathLabeledPath_rank φInv hbal i
  rw [ofPath_rank, pathRank_def, startLevel_def, (isFreePath_iff _).mp hfree,
    neg_zero, zero_add] at hrank
  rw [hrank]; exact hnonneg _

/-- When `T` is balanced and Step 2 of Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$ stops early, it
ends at level `0`, labels all rank-`0` arrows, produces a balanced Free path `P` whose `ofPath P`
matches `T` on labeled arrows, leaves a nonempty balanced unlabeled subdiagram, and yields a
general Dyck path whenever `∀ a, 0 ≤ T.rank a`. -/
theorem hpathStep2_early_stop_balanced {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hbal : T.IsBalanced) (hstop : (hpathStep2 φInv T).seq.length < N) :
    let st := hpathStep2 φInv T
    let P := hpathLabeledPath st T
    st.currLevel = 0 ∧
      (∀ a : Fin N, T.rank a = 0 → a ∈ st.seq) ∧
      IsFreePath P ∧
      (∀ i : Fin st.seq.length,
        (ofPath P).path i = T.path (st.seq[i.1]) ∧
        (ofPath P).rank i = T.rank (st.seq[i.1])) ∧
      (ofPath P).IsBalanced ∧
      (T.subdiagram st.seq.toFinset).IsBalanced ∧
      (T.subdiagram st.seq.toFinsetᶜ).IsBalanced ∧
      st.seq.toFinsetᶜ.Nonempty ∧
      ((∀ a : Fin N, 0 ≤ T.rank a) → IsDyckPath P) := by
  refine ⟨hpathStep2_currLevel_eq_zero_of_isBalanced φInv hbal,
    fun _ hr0 ↦ mem_hpathStep2_seq_of_rank_zero φInv hbal hr0,
    isFreePath_hpathLabeledPath φInv hbal,
    fun i ↦ ⟨ofPath_hpathLabeledPath_path φInv T i, ofPath_hpathLabeledPath_rank φInv hbal i⟩,
    isBalanced_ofPath ((isFreePath_iff _).mp (isFreePath_hpathLabeledPath φInv hbal)),
    isBalanced_subdiagram_hpathStep2 φInv hbal,
    isBalanced_compl_subdiagram_hpathStep2 φInv hbal,
    ?_,
    fun hnonneg ↦ isDyckPath_hpathLabeledPath φInv hbal hnonneg⟩
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have huniv : (hpathStep2 φInv T).seq.toFinset = Finset.univ := by
    simpa [Finset.compl_eq_univ_sdiff, Finset.sdiff_eq_empty_iff_subset, Finset.eq_univ_iff_forall]
      using hemp
  have hcard_univ : (hpathStep2 φInv T).seq.toFinset.card = N := by
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hcard_le : (hpathStep2 φInv T).seq.toFinset.card ≤ (hpathStep2 φInv T).seq.length :=
    List.toFinset_card_le _
  omega

/-! ### 2. Step 3 Preserves Increasing, Balanced, and Rank-`0` Properties -/

/-- Step 3 of Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$ preserves `IsIncreasing` for any
increasing balanced path diagram `T`. -/
theorem hpathStep3_isIncreasing {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hinc : T.IsIncreasing) (hbal : T.IsBalanced) :
    (hpathStep3 φInv T).IsIncreasing := by
  rw [PathDiagram.isIncreasing_iff]; intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hrab := (T.isIncreasing_iff.mp hinc) hab
    simp only [hpathStep3_rank]; split_ifs with ha hb hb
    · exact hrab
    · have hne : T.rank a ≠ T.rank b := fun hreq ↦ by
        by_cases ha0 : T.rank a = 0
        · exact hb (mem_hpathStep2_seq_of_rank_zero φInv hbal (hreq ▸ ha0))
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
          exact hb (List.mem_of_mem_take
            ((hpathStep2_inv φInv T).step_max i hi ha0 b hlt hreq.symm))
      omega
    · omega
    · omega

/-- Step 3 of Algorithm $\mathrm{HPath}^{\phi_k^{-1}}$ preserves `IsBalanced` for any balanced
path diagram `T`. -/
theorem hpathStep3_isBalanced {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hbal : T.IsBalanced) :
    (hpathStep3 φInv T).IsBalanced := by
  set st := hpathStep2 φInv T; rw [PathDiagram.isBalanced_iff]; intro j
  rw [PathDiagram.rowCount_eq_sum_arrowRowContrib, ← Finset.sum_add_sum_compl st.seq.toFinset]
  have hlab_sum : ∑ i ∈ st.seq.toFinset, (hpathStep3 φInv T).arrowRowContrib i j =
      (T.subdiagram st.seq.toFinset).rowCount j := by
    rw [T.subdiagram_rowCount st.seq.toFinset j]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him := List.mem_toFinset.mp hi
    rw [PathDiagram.arrowRowContrib_def, PathDiagram.arrowRowContrib_def]
    have hr : (hpathStep3 φInv T).HasRedSeg i j ↔ T.HasRedSeg i j := by
      rw [PathDiagram.hasRedSeg_iff, PathDiagram.hasRedSeg_iff,
        hpathStep3_rank, hpathStep3_path, ite_eq_left him]
    have hb : (hpathStep3 φInv T).HasBlueSeg i j ↔ T.HasBlueSeg i j := by
      rw [PathDiagram.hasBlueSeg_iff, PathDiagram.hasBlueSeg_iff,
        hpathStep3_rank, hpathStep3_path, ite_eq_left him]
    simp only [hr, hb]
  have hunlab_sum : ∑ i ∈ st.seq.toFinsetᶜ, (hpathStep3 φInv T).arrowRowContrib i j =
      (T.subdiagram st.seq.toFinsetᶜ).rowCount (j + 1) := by
    rw [T.subdiagram_rowCount st.seq.toFinsetᶜ (j + 1)]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ∉ st.seq := by rw [Finset.mem_compl, List.mem_toFinset] at hi; exact hi
    rw [PathDiagram.arrowRowContrib_def, PathDiagram.arrowRowContrib_def]
    have hr : (hpathStep3 φInv T).HasRedSeg i j ↔ T.HasRedSeg i (j + 1) := by
      rw [PathDiagram.hasRedSeg_iff, PathDiagram.hasRedSeg_iff,
        hpathStep3_rank, hpathStep3_path, ite_eq_right him]; omega
    have hb : (hpathStep3 φInv T).HasBlueSeg i j ↔ T.HasBlueSeg i (j + 1) := by
      rw [PathDiagram.hasBlueSeg_iff, PathDiagram.hasBlueSeg_iff,
        hpathStep3_rank, hpathStep3_path, ite_eq_right him]; omega
    simp only [hr, hb]
  rw [hlab_sum, hunlab_sum,
    (PathDiagram.isBalanced_iff _).mp (isBalanced_subdiagram_hpathStep2 φInv hbal) j,
    (PathDiagram.isBalanced_iff _).mp (isBalanced_compl_subdiagram_hpathStep2 φInv hbal) (j + 1),
    add_zero]

/-- If `T` is balanced, `0 < N`, and `T.rank ⟨0, hN⟩ = 0`, then Step 3 preserves rank `0` at
index `0`. -/
theorem hpathStep3_rank_zero {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hbal : T.IsBalanced) (hN : 0 < N) (h0 : T.rank ⟨0, hN⟩ = 0) :
    (hpathStep3 φInv T).rank ⟨0, hN⟩ = 0 := by
  simp [mem_hpathStep2_seq_of_rank_zero φInv hbal h0, h0]

/-- Step 3 preserves nonnegativity of starting ranks when `T` is balanced. -/
theorem hpathStep3_rank_nonneg {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hbal : T.IsBalanced) (hnonneg : ∀ a : Fin N, 0 ≤ T.rank a) (a : Fin N) :
    0 ≤ (hpathStep3 φInv T).rank a := by
  rw [hpathStep3_rank]; split_ifs with ha
  · exact hnonneg a
  · have hne : T.rank a ≠ 0 := fun hr0 ↦ ha (mem_hpathStep2_seq_of_rank_zero φInv hbal hr0)
    have := hnonneg a; omega

/-- Any balanced path diagram with nonnegative starting ranks automatically has nonnegative end
ranks and hence is a positive path diagram when increasing. -/
theorem isPositiveDiagram_of_isIncreasing_of_isBalanced {N : ℕ} {T : PathDiagram N}
    (hinc : T.IsIncreasing) (hbal : T.IsBalanced) (hnonneg : ∀ a : Fin N, 0 ≤ T.rank a) :
    T.IsPositiveDiagram := by
  rw [PathDiagram.isPositiveDiagram_iff]; refine ⟨hinc, hnonneg, fun a ↦ ?_⟩
  by_contra hneg
  have hpos_end : 0 < T.endCount (T.endRank a) := by
    rw [T.endCount_def, Finset.card_pos]; exact ⟨a, by simp⟩
  rw [← T.startCount_eq_endCount_of_isBalanced hbal, T.startCount_def, Finset.card_pos] at hpos_end
  obtain ⟨b, hb⟩ := hpos_end
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; have := hnonneg b; omega

/-- If `T` is already stable for `φInv`, Step 3 returns `T` unchanged. -/
theorem hpathStep3_eq_self_of_isStableDiagram {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hstable : IsStableDiagram φInv T) :
    hpathStep3 φInv T = T := by
  ext i
  · rw [hpathStep3_path]
  · simp [mem_seq_of_length_eq (hpathStep2_inv φInv T).nodup
      ((isStableDiagram_iff φInv T).mp hstable) i]

/-- When `T` is balanced with nonnegative ranks and is not stable, Step 3 strictly decreases the
rank sum `∑ i, (T.rank i).toNat`. -/
theorem hpathStep3_rank_sum_lt {N : ℕ} (φInv : PermSeq) {T : PathDiagram N}
    (hbal : T.IsBalanced) (hnonneg : ∀ a : Fin N, 0 ≤ T.rank a)
    (hnot : ¬ IsStableDiagram φInv T) :
    (∑ i : Fin N, ((hpathStep3 φInv T).rank i).toNat) < ∑ i : Fin N, (T.rank i).toNat := by
  set st := hpathStep2 φInv T; have hinv := hpathStep2_inv φInv T
  have hlen_run : (hpathStep2Run φInv T N).seq.length ≤ N :=
    hpathStep2Run_seq_length_le φInv T N
  rw [← hpathStep2_def] at hlen_run
  have hlen_lt : st.seq.length < N :=
    lt_of_le_of_ne hlen_run (by simpa [isStableDiagram_iff] using hnot)
  have hne : (Finset.univ \ st.seq.toFinset).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [List.toFinset_card_of_nodup hinv.nodup, Finset.card_fin] at hle
    change N ≤ st.seq.length at hle
    omega
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀_not : i₀ ∉ st.seq := by
    rw [Finset.mem_sdiff] at hi₀; exact List.mem_toFinset.not.mp hi₀.2
  refine Finset.sum_lt_sum (fun i _ ↦ by rw [hpathStep3_rank]; split_ifs <;> omega)
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  have hr0 : T.rank i₀ ≠ 0 := fun h0 ↦ hi₀_not (mem_hpathStep2_seq_of_rank_zero φInv hbal h0)
  have := hnonneg i₀; rw [hpathStep3_rank, ite_eq_right hi₀_not]; omega

/-! ### 3. Independence of $\phi_k^{-1}$ -/

private lemma hpathStep2_labeled_subset_of_isBalanced {N : ℕ} (φInv₁ φInv₂ : PermSeq)
    {T : PathDiagram N} (hbal : T.IsBalanced) :
    (hpathStep2 φInv₁ T).seq.toFinset ⊆ (hpathStep2 φInv₂ T).seq.toFinset := by
  set st₁ := hpathStep2 φInv₁ T; set st₂ := hpathStep2 φInv₂ T
  have hinv₁ := hpathStep2_inv φInv₁ T; have hinv₂ := hpathStep2_inv φInv₂ T
  intro x hx; rw [List.mem_toFinset] at hx ⊢; by_contra hxnot; classical
  let P : ℕ → Prop := fun p ↦ ∃ hp : p < st₁.seq.length, st₁.seq[p] ∉ st₂.seq
  have hexP : ∃ p, P p := by
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hx; exact ⟨p, hp, hxnot⟩
  let p := Nat.find hexP; obtain ⟨hp, hp_not⟩ := Nat.find_spec hexP
  have hmin : ∀ q < p, ∀ hq : q < st₁.seq.length, st₁.seq[q] ∈ st₂.seq := fun q hqp hq ↦ by
    by_contra hqnot; exact Nat.find_min hexP hqp ⟨hq, hqnot⟩
  set a := st₁.seq[p]; set c := T.rank a
  have hc0 : c ≠ 0 := fun h0 ↦ hp_not (mem_hpathStep2_seq_of_rank_zero φInv₂ hbal h0)
  have hp0 : 0 < p := by
    by_contra hpz
    have hpeq : p = 0 := by omega
    have hr0 := hinv₁.rank_head (by omega : 0 < st₁.seq.length)
    have hget0 : st₁.seq[p] = st₁.seq[0] := by simp [hpeq]
    exact hc0 (by change T.rank (st₁.seq[p]) = 0; rw [hget0, hr0])
  have hend_prev : T.endRank (st₁.seq[p - 1]'(by omega)) = c := by
    have hp_eq : p - 1 + 1 = p := Nat.sub_add_cancel hp0
    have hsucc := hinv₁.rank_succ (p - 1) (hp_eq.symm ▸ hp)
    have hget : st₁.seq[p - 1 + 1]'(hp_eq.symm ▸ hp) = a := by simp [a, hp_eq]
    exact (hget ▸ hsucc).symm
  let J := Finset.univ.filter fun q : Fin p ↦ T.rank (st₁.seq[q.1]'(lt_trans q.2 hp)) = c
  let K := Finset.univ.filter fun q : Fin p ↦ T.endRank (st₁.seq[q.1]'(lt_trans q.2 hp)) = c
  have hJK : J.card + 1 = K.card := by
    have hsub_sum : (J.card : ℤ) - (K.card : ℤ) = -1 := by
      have hJ : (J.card : ℤ) =
          ∑ q : Fin p, if T.rank (st₁.seq[q.1]'(lt_trans q.2 hp)) = c then (1 : ℤ) else 0 := by
        simp [J, Finset.sum_boole]
      have hK : (K.card : ℤ) =
          ∑ q : Fin p, if T.endRank (st₁.seq[q.1]'(lt_trans q.2 hp)) = c then (1 : ℤ) else 0 := by
        simp [K, Finset.sum_boole]
      rw [hJ, hK, ← Finset.sum_sub_distrib,
        hpath_prefix_flow_sum T st₁.seq hinv₁.rank_head hinv₁.rank_succ c p hp.le,
        dite_eq_left hp0, ite_eq_right hc0.symm, ite_eq_left hend_prev]
      ring
    omega
  have hK_le : K.card ≤ (Finset.univ.filter fun y : Fin N ↦ y ∈ st₂.seq ∧ T.endRank y = c).card :=
    Finset.card_le_card_of_injOn (fun q ↦ st₁.seq[q.1]'(lt_trans q.2 hp))
      (fun q hq ↦ by simp only [K, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hq ⊢; exact ⟨hmin q.1 q.2 (lt_trans q.2 hp), hq⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (hinv₁.nodup.getElem_inj_iff.mp heq))
  have hflow₂ := hpathStep2_flow_eq φInv₂ T c
  rw [hpathStep2_currLevel_eq_zero_of_isBalanced φInv₂ hbal] at hflow₂
  have hbal₂ : (Finset.univ.filter fun y : Fin N ↦ y ∈ st₂.seq ∧ T.endRank y = c).card =
      (Finset.univ.filter fun y : Fin N ↦ y ∈ st₂.seq ∧ T.rank y = c).card := by
    change ((Finset.univ.filter fun y : Fin N ↦ y ∈ st₂.seq ∧ T.rank y = c).card : ℤ) -
      ((Finset.univ.filter fun y : Fin N ↦ y ∈ st₂.seq ∧ T.endRank y = c).card : ℤ) =
        (if 0 = c then 1 else 0) - (if 0 = c then 1 else 0) at hflow₂
    rw [sub_self] at hflow₂; omega
  have hnext_p := hpathStep2Next_spec φInv₁ T (hpathStep2Run_inv φInv₁ T p)
    (hpathStep2Run_next_at_lt φInv₁ T hp)
  have hsub₂ : (Finset.univ.filter fun y : Fin N ↦ y ∈ st₂.seq ∧ T.rank y = c) ⊆
      J.image (fun q : Fin p ↦ st₁.seq[q.1]'(lt_trans q.2 hp)) := fun y hy ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hya : a < y := by
      rcases lt_trichotomy a y with hlt | rfl | hgt
      · exact hlt
      · exact False.elim (hp_not hy.1)
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy.1
        exact False.elim (hp_not (List.mem_of_mem_take
          (hinv₂.step_max i hi (by rw [hy.2]; exact hc0) a hgt (by rw [hy.2]))))
    have hcurr_eq : (hpathStep2Run φInv₁ T p).currLevel = c := hnext_p.2.1.symm
    have hy_in := hnext_p.2.2 (hcurr_eq ▸ hc0) y hya (hy.2.trans hcurr_eq.symm)
    have hlen_run : (hpathStep2Run φInv₁ T N).seq.length ≤ N :=
      hpathStep2Run_seq_length_le φInv₁ T N
    rw [← hpathStep2_def] at hlen_run
    have htake_eq := hpathStep2Run_take_eq φInv₁ T hp.le (hp.le.trans hlen_run)
    rw [htake_eq.symm, ← hpathStep2_def] at hy_in
    obtain ⟨q, hq, hqeq⟩ := List.mem_iff_getElem.mp hy_in
    have hq_lt : q < p := by
      rw [List.length_take] at hq; exact lt_of_lt_of_le hq (Nat.min_le_left _ _)
    have htake_get : (st₁.seq.take p)[q] = st₁.seq[q] := List.getElem_take
    rw [htake_get] at hqeq
    refine Finset.mem_image.mpr ⟨⟨q, hq_lt⟩, ?_, hqeq⟩
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hqeq]; exact hy.2
  have hle_J : (Finset.univ.filter fun y : Fin N ↦ y ∈ st₂.seq ∧ T.rank y = c).card ≤ J.card :=
    (Finset.card_le_card hsub₂).trans Finset.card_image_le
  omega

/-- For any balanced path diagram `T`, the set of arrow indices labeled in Step 2 is independent
of `φInv`. -/
theorem hpathStep2_labeled_eq_of_permSeq {N : ℕ} (φInv₁ φInv₂ : PermSeq) {T : PathDiagram N}
    (hbal : T.IsBalanced) :
    (hpathStep2 φInv₁ T).seq.toFinset = (hpathStep2 φInv₂ T).seq.toFinset :=
  Finset.Subset.antisymm (hpathStep2_labeled_subset_of_isBalanced φInv₁ φInv₂ hbal)
    (hpathStep2_labeled_subset_of_isBalanced φInv₂ φInv₁ hbal)

/-- For any balanced path diagram `T`, stability in Step 2 is independent of the choice of
permutation sequence `φInv`. -/
theorem isStableDiagram_iff_of_permSeq {N : ℕ} (φInv₁ φInv₂ : PermSeq) {T : PathDiagram N}
    (hbal : T.IsBalanced) :
    IsStableDiagram φInv₁ T ↔ IsStableDiagram φInv₂ T := by
  have h1 := List.toFinset_card_of_nodup (hpathStep2_inv φInv₁ T).nodup
  have h2 := List.toFinset_card_of_nodup (hpathStep2_inv φInv₂ T).nodup
  have heq := congrArg Finset.card (hpathStep2_labeled_eq_of_permSeq φInv₁ φInv₂ hbal)
  rw [isStableDiagram_iff, isStableDiagram_iff]; omega

end Papers.arxiv_2307_15357
