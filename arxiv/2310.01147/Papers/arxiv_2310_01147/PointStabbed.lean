module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Vishwas Kalani, Meghana M.
   Reddy, Wouter Meulemans, Bettina Speckmann, Miloš Stojaković, "Optimizing Symbol Visibility
   through Displacement", arXiv:2310.01147, https://arxiv.org/abs/2310.01147, DOI:
   https://doi.org/10.1016/j.amc.2025.129529. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01147.Visibility

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 3.1: Squares Stabbed by a Point — Reasonable Layouts and Tight Upper Bound

This module formalizes Section 3.1 (`sec:reasonable`, `main.tex:206-265`) of `arXiv:2310.01147`,
where `1 < w ≤ 2` and `1 < h ≤ 2` so that all unit squares are stabbed by a common point.

## Main results

- `bottom_not_contained_in_boundingBox` (Proposition `prop:bottom_must_be_leftright`,
  `main.tex:214-216`): in a reasonable layout, the bottom square is not contained in the
  bounding box of the remaining squares.
- `Layout.deltaX`, `Layout.deltaY`, `Layout.squareGap_le_deltaX_add_deltaY`,
  `Layout.sum_deltaX_le`, `Layout.sum_deltaY_le`: bounding-box protrusion decomposition
  along the stacking order.
- `gap_le_of_pointStabbed` (Lemma `lem:staircase_value`, `main.tex:229-231`): every layout
  of `n ≥ 2` squares has gap at most `(w + h - 2) / (n - 1)`.
- `exists_staircase_gap_eq_bound` (Lemma `obs:staircase_value`, `main.tex:259-261`): for every
  `1 < w ≤ 2`, `1 < h ≤ 2`, and `n ≥ 2`, there exists an instance and a staircase achieving
  exact gap `(w + h - 2) / (n - 1)`.
-/

public section

namespace Papers.arxiv_2310_01147

section PointStabbedCore

variable {n : ℕ} {inst : StripInstance n}

/-- When `h ≤ 2`, any two squares lie within vertical distance `1`. -/
theorem StripInstance.y_sub_le_one (hh : inst.h ≤ 2) (i j : Fin n) :
    inst.y i - inst.y j ≤ 1 := by
  linarith [inst.hy_hi i, inst.hy_lo j]

/-- Key local lemma: if `hh : inst.h ≤ 2`, `S` is a nonempty set of squares all strictly in front
of `i`, and `i` is contained in the bounding box of `S`, then `L.visiblePerimeter i ≤ 2`. -/
theorem Layout.visPerim_le_two_of_contained_inFront (L : Layout inst) (hh : inst.h ≤ 2)
    {i : Fin n} {S : Finset (Fin n)} (hS : S.Nonempty)
    (hfront : ∀ j ∈ S, L.behind i j)
    (hcont : L.containedInBoundingBox i S hS) :
    L.visiblePerimeter i ≤ 2 := by
  have ⟨hxlo, hxhi, hylo, hyhi⟩ := (L.containedInBoundingBox_iff i S hS).mp hcont
  obtain ⟨sL, hsL_mem, hsL_eq⟩ := Finset.exists_mem_eq_inf' hS L.x
  obtain ⟨sR, hsR_mem, hsR_eq⟩ := Finset.exists_mem_eq_sup' hS L.x
  obtain ⟨sD, hsD_mem, hsD_eq⟩ := Finset.exists_mem_eq_inf' hS inst.y
  obtain ⟨sU, hsU_mem, hsU_eq⟩ := Finset.exists_mem_eq_sup' hS inst.y
  have hxL : L.x sL ≤ L.x i := hsL_eq ▸ hxlo
  have hxR : L.x i ≤ L.x sR := hsR_eq ▸ hxhi
  have hyD_ne : inst.y sD ≠ inst.y i :=
    inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hfront sD hsD_mem)
  have hyU_ne : inst.y sU ≠ inst.y i :=
    inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hfront sU hsU_mem)
  have hyL_ne : inst.y sL ≠ inst.y i :=
    inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hfront sL hsL_mem)
  have hyR_ne : inst.y sR ≠ inst.y i :=
    inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hfront sR hsR_mem)
  have hyD : inst.y sD < inst.y i := lt_of_le_of_ne (hsD_eq ▸ hylo) hyD_ne
  have hyU : inst.y i < inst.y sU := lt_of_le_of_ne (hsU_eq ▸ hyhi) hyU_ne.symm
  rcases lt_or_gt_of_ne hyL_ne with hyL_lt | hyL_gt
  · rcases lt_or_gt_of_ne hyR_ne with hyR_lt | hyR_gt
    · -- Both sL and sR are below i; use sU (above i).
      rcases le_total (L.x sU) (L.x i) with hxU | hxU
      · exact L.visPerim_le_two_of_bracketed_ul_dr (hfront sU hsU_mem) (hfront sR hsR_mem)
          hxU hxR hyU hyR_lt (inst.y_sub_le_one hh sU sR)
      · exact L.visPerim_le_two_of_bracketed_dl_ur (hfront sL hsL_mem) (hfront sU hsU_mem)
          hxL hxU hyL_lt hyU (inst.y_sub_le_one hh sU sL)
    · exact L.visPerim_le_two_of_bracketed_dl_ur (hfront sL hsL_mem) (hfront sR hsR_mem)
        hxL hxR hyL_lt hyR_gt (inst.y_sub_le_one hh sR sL)
  · rcases lt_or_gt_of_ne hyR_ne with hyR_lt | hyR_gt
    · exact L.visPerim_le_two_of_bracketed_ul_dr (hfront sL hsL_mem) (hfront sR hsR_mem)
        hxL hxR hyL_gt hyR_lt (inst.y_sub_le_one hh sL sR)
    · -- Both sL and sR are above i; use sD (below i).
      rcases le_total (L.x sD) (L.x i) with hxD | hxD
      · exact L.visPerim_le_two_of_bracketed_dl_ur (hfront sD hsD_mem) (hfront sR hsR_mem)
          hxD hxR hyD hyR_gt (inst.y_sub_le_one hh sR sD)
      · exact L.visPerim_le_two_of_bracketed_ul_dr (hfront sL hsL_mem) (hfront sD hsD_mem)
          hxL hxD hyL_gt hyD (inst.y_sub_le_one hh sL sD)

/-- Proposition 1 (`prop:bottom_must_be_leftright`, `main.tex:214-216`):
In a reasonable layout of `n ≥ 2` squares inside a strip with `h ≤ 2`, the bottom square is not
contained in the bounding box of the remaining squares. -/
theorem bottom_not_contained_in_boundingBox (hh : inst.h ≤ 2) (hn : 2 ≤ n)
    (L : Layout inst) (hreas : L.IsReasonable (by omega))
    (hS : (Finset.univ.erase (L.bottom (by omega))).Nonempty := by
      have hcard : 1 < (Finset.univ : Finset (Fin n)).card := by simp; omega
      exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; omega)) :
    ¬ L.containedInBoundingBox (L.bottom (by omega))
      (Finset.univ.erase (L.bottom (by omega))) hS := by
  intro hcont
  have hfront : ∀ j ∈ Finset.univ.erase (L.bottom (by omega)), L.behind (L.bottom (by omega)) j :=
    fun j hj ↦ L.behind_bottom_of_ne (by omega) (Finset.ne_of_mem_erase hj)
  have hperim := L.visPerim_le_two_of_contained_inFront hh hS hfront hcont
  have hgap := L.gap_le (by omega) (L.bottom (by omega))
  have hpos := (L.isReasonable_iff (by omega)).mp hreas
  rw [L.squareGap_eq_sub] at hgap
  linarith

end PointStabbedCore

section BoundingBoxProtrusions

variable {n : ℕ} {inst : StripInstance n}

/-- The set of squares at or above rank `k` in the stacking order. -/
def Layout.suffixSet (L : Layout inst) (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ k ≤ L.rank j

/-- `L.rank.symm k` belongs to `L.suffixSet k`. -/
theorem Layout.mem_suffixSet_self (L : Layout inst) (k : Fin n) :
    L.rank.symm k ∈ L.suffixSet k := by
  simp [Layout.suffixSet]

/-- `L.suffixSet k` is nonempty. -/
theorem Layout.suffixSet_nonempty (L : Layout inst) (k : Fin n) : (L.suffixSet k).Nonempty :=
  ⟨L.rank.symm k, L.mem_suffixSet_self k⟩

/-- Membership characterization for `Layout.suffixSet`. -/
theorem Layout.mem_suffixSet_iff (L : Layout inst) {k j : Fin n} :
    j ∈ L.suffixSet k ↔ k ≤ L.rank j := by
  simp [Layout.suffixSet]

/-- `suffixSet k` equals `insert (L.rank.symm k) (suffixSet (k + 1))`. -/
theorem Layout.suffixSet_eq_insert (L : Layout inst) {k : ℕ} (hk : k + 1 < n) :
    L.suffixSet ⟨k, by omega⟩ =
      insert (L.rank.symm ⟨k, by omega⟩) (L.suffixSet ⟨k + 1, hk⟩) := by
  ext j
  simp only [Layout.mem_suffixSet_iff, Finset.mem_insert]
  constructor
  · intro h
    by_cases heq : L.rank j = ⟨k, by omega⟩
    · left; exact L.rank.injective (by simpa using heq)
    · right
      have hne : (L.rank j).1 ≠ k := fun h' ↦ heq (Fin.ext h')
      have hle : k ≤ (L.rank j).1 := Fin.le_def.mp h
      exact Fin.le_def.mpr (by dsimp only; omega)
  · rintro (rfl | h)
    · simp
    · have hle : k + 1 ≤ (L.rank j).1 := Fin.le_def.mp h
      exact Fin.le_def.mpr (by dsimp only; omega)

/-- Span of `x`-coordinates in `L.suffixSet k`. -/
noncomputable def Layout.suffixXSpan (L : Layout inst) (k : Fin n) : ℝ :=
  (L.suffixSet k).sup' (L.suffixSet_nonempty k) L.x -
    (L.suffixSet k).inf' (L.suffixSet_nonempty k) L.x

/-- Span of `y`-coordinates in `L.suffixSet k`. -/
noncomputable def Layout.suffixYSpan (L : Layout inst) (k : Fin n) : ℝ :=
  (L.suffixSet k).sup' (L.suffixSet_nonempty k) inst.y -
    (L.suffixSet k).inf' (L.suffixSet_nonempty k) inst.y

/-- Definitional unfolding of `Layout.suffixYSpan`. -/
theorem Layout.suffixYSpan_eq (L : Layout inst) (k : Fin n) :
    L.suffixYSpan k =
      (L.suffixSet k).sup' (L.suffixSet_nonempty k) inst.y -
        (L.suffixSet k).inf' (L.suffixSet_nonempty k) inst.y := by
  rfl

/-- Horizontal protrusion `ΔX_k` of the `k`-th square in stacking order beyond the bounding box
of the squares in front of it (`main.tex:239`). -/
noncomputable def Layout.deltaX (L : Layout inst) (k : Fin (n - 1)) : ℝ :=
  L.suffixXSpan ⟨k.1, by omega⟩ - L.suffixXSpan ⟨k.1 + 1, by omega⟩

/-- Vertical protrusion `ΔY_k` of the `k`-th square in stacking order beyond the bounding box
of the squares in front of it (`main.tex:239`). -/
noncomputable def Layout.deltaY (L : Layout inst) (k : Fin (n - 1)) : ℝ :=
  L.suffixYSpan ⟨k.1, by omega⟩ - L.suffixYSpan ⟨k.1 + 1, by omega⟩

/-- Definitional unfolding of `Layout.deltaY` as the difference of consecutive `y`-spans. -/
theorem Layout.deltaY_eq_sub (L : Layout inst) (k : Fin (n - 1)) :
    L.deltaY k = L.suffixYSpan ⟨k.1, by omega⟩ - L.suffixYSpan ⟨k.1 + 1, by omega⟩ := by
  rfl

/-- `deltaX` is nonnegative. -/
theorem Layout.deltaX_nonneg (L : Layout inst) (k : Fin (n - 1)) : 0 ≤ L.deltaX k := by
  have hk : k.1 + 1 < n := by omega
  have hsub : L.suffixSet ⟨k.1 + 1, hk⟩ ⊆ L.suffixSet ⟨k.1, by omega⟩ := by
    rw [L.suffixSet_eq_insert hk]
    exact Finset.subset_insert _ _
  have hsup : (L.suffixSet ⟨k.1 + 1, hk⟩).sup' (L.suffixSet_nonempty _) L.x ≤
      (L.suffixSet ⟨k.1, by omega⟩).sup' (L.suffixSet_nonempty _) L.x :=
    Finset.sup'_mono L.x hsub _
  have hinf : (L.suffixSet ⟨k.1, by omega⟩).inf' (L.suffixSet_nonempty _) L.x ≤
      (L.suffixSet ⟨k.1 + 1, hk⟩).inf' (L.suffixSet_nonempty _) L.x :=
    Finset.inf'_mono L.x hsub _
  unfold Layout.deltaX Layout.suffixXSpan
  linarith

/-- `deltaY` is nonnegative. -/
theorem Layout.deltaY_nonneg (L : Layout inst) (k : Fin (n - 1)) : 0 ≤ L.deltaY k := by
  have hk : k.1 + 1 < n := by omega
  have hsub : L.suffixSet ⟨k.1 + 1, hk⟩ ⊆ L.suffixSet ⟨k.1, by omega⟩ := by
    rw [L.suffixSet_eq_insert hk]
    exact Finset.subset_insert _ _
  have hsup : (L.suffixSet ⟨k.1 + 1, hk⟩).sup' (L.suffixSet_nonempty _) inst.y ≤
      (L.suffixSet ⟨k.1, by omega⟩).sup' (L.suffixSet_nonempty _) inst.y :=
    Finset.sup'_mono inst.y hsub _
  have hinf : (L.suffixSet ⟨k.1, by omega⟩).inf' (L.suffixSet_nonempty _) inst.y ≤
      (L.suffixSet ⟨k.1 + 1, hk⟩).inf' (L.suffixSet_nonempty _) inst.y :=
    Finset.inf'_mono inst.y hsub _
  unfold Layout.deltaY Layout.suffixYSpan
  linarith

/-- The last suffix set `suffixSet (n - 1)` is a singleton `{L.top hn}`. -/
theorem Layout.suffixSet_last (L : Layout inst) (hn : 0 < n) :
    L.suffixSet ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = {L.top hn} := by
  ext j
  rw [L.mem_suffixSet_iff, Finset.mem_singleton, L.eq_top_iff hn]
  constructor
  · intro h
    ext
    have h1 : n - 1 ≤ (L.rank j).1 := Fin.le_def.mp h
    have h2 : (L.rank j).1 < n := (L.rank j).2
    dsimp only
    omega
  · rintro h; rw [h]

/-- `suffixXSpan` at the top square is `0`. -/
theorem Layout.suffixXSpan_last (L : Layout inst) (hn : 0 < n) :
    L.suffixXSpan ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 := by
  unfold Layout.suffixXSpan
  have heq := L.suffixSet_last hn
  simp [heq]

/-- `suffixYSpan` at the top square is `0`. -/
theorem Layout.suffixYSpan_last (L : Layout inst) (hn : 0 < n) :
    L.suffixYSpan ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 := by
  unfold Layout.suffixYSpan
  have heq := L.suffixSet_last hn
  simp [heq]

private theorem fin_telescope_sub {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ k : Fin m, (f k.castSucc - f k.succ) = f 0 - f (Fin.last m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun j ↦ f j.castSucc)
    have hterm : ∑ k : Fin m, (f k.castSucc.castSucc - f k.castSucc.succ) =
        ∑ k : Fin m, (f k.castSucc.castSucc - f k.succ.castSucc) :=
      Finset.sum_congr rfl fun k _ ↦ by congr 2
    rw [hterm, hih, Fin.castSucc_zero, Fin.succ_last]
    ring

/-- Sum of `deltaX` over all `n - 1` non-top squares is at most `w - 1`. -/
theorem Layout.sum_deltaX_le (L : Layout inst) (hn : 1 ≤ n) :
    ∑ k : Fin (n - 1), L.deltaX k ≤ inst.w - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have htel : ∑ k : Fin m, L.deltaX k =
      L.suffixXSpan ⟨0, by omega⟩ - L.suffixXSpan ⟨m, by omega⟩ := by
    have h := fin_telescope_sub (fun j : Fin (m + 1) ↦ L.suffixXSpan j)
    have hsum : ∑ k : Fin m, L.deltaX k =
        ∑ k : Fin m, (L.suffixXSpan k.castSucc - L.suffixXSpan k.succ) :=
      Finset.sum_congr rfl fun k _ ↦ rfl
    rw [hsum, h]
    rfl
  change ∑ k : Fin m, L.deltaX k ≤ inst.w - 1
  have hlast := L.suffixXSpan_last (by omega)
  simp only [Nat.add_sub_cancel] at hlast
  rw [htel, hlast, sub_zero]
  unfold Layout.suffixXSpan
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (L.suffixSet_nonempty ⟨0, by omega⟩) L.x
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' (L.suffixSet_nonempty ⟨0, by omega⟩) L.x
  rw [ha, hb]
  exact L.x_sub_le_w_sub_one a b

/-- Sum of `deltaY` over all `n - 1` non-top squares is at most `h - 1`. -/
theorem Layout.sum_deltaY_le (L : Layout inst) (hn : 1 ≤ n) :
    ∑ k : Fin (n - 1), L.deltaY k ≤ inst.h - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have htel : ∑ k : Fin m, L.deltaY k =
      L.suffixYSpan ⟨0, by omega⟩ - L.suffixYSpan ⟨m, by omega⟩ := by
    have h := fin_telescope_sub (fun j : Fin (m + 1) ↦ L.suffixYSpan j)
    have hsum : ∑ k : Fin m, L.deltaY k =
        ∑ k : Fin m, (L.suffixYSpan k.castSucc - L.suffixYSpan k.succ) :=
      Finset.sum_congr rfl fun k _ ↦ rfl
    rw [hsum, h]
    rfl
  change ∑ k : Fin m, L.deltaY k ≤ inst.h - 1
  have hlast := L.suffixYSpan_last (by omega)
  simp only [Nat.add_sub_cancel] at hlast
  rw [htel, hlast, sub_zero]
  unfold Layout.suffixYSpan
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' (L.suffixSet_nonempty ⟨0, by omega⟩) inst.y
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' (L.suffixSet_nonempty ⟨0, by omega⟩) inst.y
  rw [ha, hb]
  linarith [inst.hy_hi a, inst.hy_lo b]

/-- Explicit formula for `deltaX k` in terms of `x (t k)` and the next suffix box `[L, R]`. -/
theorem Layout.deltaX_eq (L : Layout inst) (k : Fin (n - 1)) :
    let i := L.rank.symm ⟨k.1, by omega⟩
    let S := L.suffixSet ⟨k.1 + 1, by omega⟩
    let hS := L.suffixSet_nonempty ⟨k.1 + 1, by omega⟩
    L.deltaX k = max (L.x i) (S.sup' hS L.x) - min (L.x i) (S.inf' hS L.x) -
      (S.sup' hS L.x - S.inf' hS L.x) := by
  have hk : k.1 + 1 < n := by omega
  unfold Layout.deltaX Layout.suffixXSpan
  have heq := L.suffixSet_eq_insert hk
  have hsup : (L.suffixSet ⟨k.1, by omega⟩).sup' (L.suffixSet_nonempty _) L.x =
      max (L.x (L.rank.symm ⟨k.1, by omega⟩))
        ((L.suffixSet ⟨k.1 + 1, hk⟩).sup' (L.suffixSet_nonempty _) L.x) := by
    calc (L.suffixSet ⟨k.1, by omega⟩).sup' (L.suffixSet_nonempty _) L.x
        = (insert (L.rank.symm ⟨k.1, by omega⟩) (L.suffixSet ⟨k.1 + 1, hk⟩)).sup'
            (Finset.insert_nonempty _ _) L.x := by
          congr 1
      _ = max (L.x (L.rank.symm ⟨k.1, by omega⟩))
            ((L.suffixSet ⟨k.1 + 1, hk⟩).sup' (L.suffixSet_nonempty _) L.x) :=
          Finset.sup'_insert (L.suffixSet_nonempty _) L.x
  have hinf : (L.suffixSet ⟨k.1, by omega⟩).inf' (L.suffixSet_nonempty _) L.x =
      min (L.x (L.rank.symm ⟨k.1, by omega⟩))
        ((L.suffixSet ⟨k.1 + 1, hk⟩).inf' (L.suffixSet_nonempty _) L.x) := by
    calc (L.suffixSet ⟨k.1, by omega⟩).inf' (L.suffixSet_nonempty _) L.x
        = (insert (L.rank.symm ⟨k.1, by omega⟩) (L.suffixSet ⟨k.1 + 1, hk⟩)).inf'
            (Finset.insert_nonempty _ _) L.x := by
          congr 1
      _ = min (L.x (L.rank.symm ⟨k.1, by omega⟩))
            ((L.suffixSet ⟨k.1 + 1, hk⟩).inf' (L.suffixSet_nonempty _) L.x) :=
          Finset.inf'_insert (L.suffixSet_nonempty _) L.x
  rw [hsup, hinf]

/-- Explicit formula for `deltaY k` in terms of `y (t k)` and the next suffix box `[D, U]`. -/
theorem Layout.deltaY_eq (L : Layout inst) (k : Fin (n - 1)) :
    let i := L.rank.symm ⟨k.1, by omega⟩
    let S := L.suffixSet ⟨k.1 + 1, by omega⟩
    let hS := L.suffixSet_nonempty ⟨k.1 + 1, by omega⟩
    L.deltaY k = max (inst.y i) (S.sup' hS inst.y) - min (inst.y i) (S.inf' hS inst.y) -
      (S.sup' hS inst.y - S.inf' hS inst.y) := by
  have hk : k.1 + 1 < n := by omega
  unfold Layout.deltaY Layout.suffixYSpan
  have heq := L.suffixSet_eq_insert hk
  have hsup : (L.suffixSet ⟨k.1, by omega⟩).sup' (L.suffixSet_nonempty _) inst.y =
      max (inst.y (L.rank.symm ⟨k.1, by omega⟩))
        ((L.suffixSet ⟨k.1 + 1, hk⟩).sup' (L.suffixSet_nonempty _) inst.y) := by
    calc (L.suffixSet ⟨k.1, by omega⟩).sup' (L.suffixSet_nonempty _) inst.y
        = (insert (L.rank.symm ⟨k.1, by omega⟩) (L.suffixSet ⟨k.1 + 1, hk⟩)).sup'
            (Finset.insert_nonempty _ _) inst.y := by
          congr 1
      _ = max (inst.y (L.rank.symm ⟨k.1, by omega⟩))
            ((L.suffixSet ⟨k.1 + 1, hk⟩).sup' (L.suffixSet_nonempty _) inst.y) :=
          Finset.sup'_insert (L.suffixSet_nonempty _) inst.y
  have hinf : (L.suffixSet ⟨k.1, by omega⟩).inf' (L.suffixSet_nonempty _) inst.y =
      min (inst.y (L.rank.symm ⟨k.1, by omega⟩))
        ((L.suffixSet ⟨k.1 + 1, hk⟩).inf' (L.suffixSet_nonempty _) inst.y) := by
    calc (L.suffixSet ⟨k.1, by omega⟩).inf' (L.suffixSet_nonempty _) inst.y
        = (insert (L.rank.symm ⟨k.1, by omega⟩) (L.suffixSet ⟨k.1 + 1, hk⟩)).inf'
            (Finset.insert_nonempty _ _) inst.y := by
          congr 1
      _ = min (inst.y (L.rank.symm ⟨k.1, by omega⟩))
            ((L.suffixSet ⟨k.1 + 1, hk⟩).inf' (L.suffixSet_nonempty _) inst.y) :=
          Finset.inf'_insert (L.suffixSet_nonempty _) inst.y
  rw [hsup, hinf]

/-- Key geometric bound (`main.tex:239-241`): when `h ≤ 2`, for every non-top square `t_k` in
the stacking order, `squareGap (t_k) ≤ deltaX k + deltaY k`. -/
theorem Layout.squareGap_le_deltaX_add_deltaY (L : Layout inst) (hh : inst.h ≤ 2)
    (k : Fin (n - 1)) :
    L.squareGap (L.rank.symm ⟨k.1, by omega⟩) ≤ L.deltaX k + L.deltaY k := by
  let i := L.rank.symm ⟨k.1, by omega⟩
  let S := L.suffixSet ⟨k.1 + 1, by omega⟩
  have hS : S.Nonempty := L.suffixSet_nonempty ⟨k.1 + 1, by omega⟩
  have hfront : ∀ j ∈ S, L.behind i j := fun j hj ↦ by
    rw [L.behind_iff]
    have h1 : L.rank i = ⟨k.1, by omega⟩ := L.rank.apply_symm_apply _
    have h2 : k.1 + 1 ≤ (L.rank j).1 := Fin.le_def.mp ((L.mem_suffixSet_iff).mp hj)
    rw [h1]
    exact Fin.lt_def.mpr (by dsimp only; omega)
  obtain ⟨sL, hsL_mem, hsL_eq⟩ := Finset.exists_mem_eq_inf' hS L.x
  obtain ⟨sR, hsR_mem, hsR_eq⟩ := Finset.exists_mem_eq_sup' hS L.x
  obtain ⟨sD, hsD_mem, hsD_eq⟩ := Finset.exists_mem_eq_inf' hS inst.y
  obtain ⟨sU, hsU_mem, hsU_eq⟩ := Finset.exists_mem_eq_sup' hS inst.y
  set loX := S.inf' hS L.x
  set hiX := S.sup' hS L.x
  set loY := S.inf' hS inst.y
  set hiY := S.sup' hS inst.y
  have hLR : loX ≤ hiX := le_trans (Finset.inf'_le L.x hsL_mem) (Finset.le_sup' L.x hsL_mem)
  have hDU : loY ≤ hiY := le_trans (Finset.inf'_le inst.y hsD_mem) (Finset.le_sup' inst.y hsD_mem)
  have hdX : L.deltaX k = max (L.x i) hiX - min (L.x i) loX - (hiX - loX) := L.deltaX_eq k
  have hdY : L.deltaY k = max (inst.y i) hiY - min (inst.y i) loY - (hiY - loY) := L.deltaY_eq k
  have hgap_sub : L.squareGap i = L.visiblePerimeter i - 2 := L.squareGap_eq_sub i
  have hperim_sum : L.visiblePerimeter i =
      L.visibleLeftLen i + L.visibleRightLen i + L.visibleBottomLen i + L.visibleTopLen i :=
    L.visiblePerimeter_eq_sum i
  -- Split on position of (x i, y i) relative to [loX, hiX] × [loY, hiY].
  by_cases hx_lt : L.x i < loX
  · -- x i < loX: deltaX = loX - x i.
    have hdX_val : L.deltaX k = loX - L.x i := by
      rw [hdX, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    by_cases hy_lt : inst.y i < loY
    · -- Bottom-left corner: deltaY = loY - y i.
      have hdY_val : L.deltaY k = loY - inst.y i := by
        rw [hdY, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
      have hT := L.visibleTopLen_le_sub_of_right (hfront sL hsL_mem) (by linarith)
        (by linarith [Finset.inf'_le inst.y hsL_mem]) (by linarith [inst.y_sub_le_one hh sL i])
      have hR := L.visibleRightLen_le_sub_of_above (hfront sD hsD_mem)
        (by linarith [Finset.inf'_le L.x hsD_mem]) (by linarith)
      linarith [L.visibleLeftLen_le_one i, L.visibleBottomLen_le_one i]
    · push Not at hy_lt
      by_cases hy_gt : hiY < inst.y i
      · -- Top-left corner: deltaY = y i - hiY.
        have hdY_val : L.deltaY k = inst.y i - hiY := by
          rw [hdY, max_eq_left (by linarith), min_eq_right (by linarith)]; ring
        have hB := L.visibleBottomLen_le_sub_of_right (hfront sL hsL_mem) (by linarith)
          (by linarith [Finset.le_sup' inst.y hsL_mem]) (by linarith [inst.y_sub_le_one hh i sL])
        have hR := L.visibleRightLen_le_sub_of_below (hfront sU hsU_mem)
          (by linarith [Finset.inf'_le L.x hsU_mem]) (by linarith)
        linarith [L.visibleLeftLen_le_one i, L.visibleTopLen_le_one i]
      · -- Left vertical side: loY ≤ y i ≤ hiY, deltaY = 0.
        push Not at hy_gt
        have hdY_val : L.deltaY k = 0 := by
          rw [hdY, max_eq_right hy_gt, min_eq_right hy_lt]; ring
        have hyD_lt : inst.y sD < inst.y i :=
          lt_of_le_of_ne (hsD_eq ▸ hy_lt)
            (inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hfront sD hsD_mem))
        have hyU_gt : inst.y i < inst.y sU :=
          lt_of_le_of_ne (hsU_eq ▸ hy_gt)
            (Ne.symm (inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hfront sU hsU_mem)))
        have hR := L.visibleRightLen_eq_zero_of_covered (L.rightSideCovered_of_pair
          (hfront sD hsD_mem) (hfront sU hsU_mem)
          (by linarith [Finset.inf'_le L.x hsD_mem]) (by linarith [Finset.inf'_le L.x hsU_mem])
          hyD_lt hyU_gt (inst.y_sub_le_one hh sU sD))
        have hyL_ne : inst.y sL ≠ inst.y i :=
          inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hfront sL hsL_mem)
        rcases lt_or_gt_of_ne hyL_ne with hyL_lt | hyL_gt
        · have hB := L.visibleBottomLen_le_sub_of_right (hfront sL hsL_mem) (by linarith)
            hyL_lt (by linarith [inst.y_sub_le_one hh i sL])
          linarith [L.visibleLeftLen_le_one i, L.visibleTopLen_le_one i]
        · have hT := L.visibleTopLen_le_sub_of_right (hfront sL hsL_mem) (by linarith)
            hyL_gt (by linarith [inst.y_sub_le_one hh sL i])
          linarith [L.visibleLeftLen_le_one i, L.visibleBottomLen_le_one i]
  · push Not at hx_lt
    by_cases hx_gt : hiX < L.x i
    · -- hiX < x i: deltaX = x i - hiX.
      have hdX_val : L.deltaX k = L.x i - hiX := by
        rw [hdX, max_eq_left (by linarith), min_eq_right (by linarith)]; ring
      by_cases hy_lt : inst.y i < loY
      · -- Bottom-right corner: deltaY = loY - y i.
        have hdY_val : L.deltaY k = loY - inst.y i := by
          rw [hdY, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
        have hT := L.visibleTopLen_le_sub_of_left (hfront sR hsR_mem) (by linarith)
          (by linarith [Finset.inf'_le inst.y hsR_mem]) (by linarith [inst.y_sub_le_one hh sR i])
        have hL := L.visibleLeftLen_le_sub_of_above (hfront sD hsD_mem)
          (by linarith [Finset.le_sup' L.x hsD_mem]) (by linarith)
        linarith [L.visibleRightLen_le_one i, L.visibleBottomLen_le_one i]
      · push Not at hy_lt
        by_cases hy_gt : hiY < inst.y i
        · -- Top-right corner: deltaY = y i - hiY.
          have hdY_val : L.deltaY k = inst.y i - hiY := by
            rw [hdY, max_eq_left (by linarith), min_eq_right (by linarith)]; ring
          have hB := L.visibleBottomLen_le_sub_of_left (hfront sR hsR_mem) (by linarith)
            (by linarith [Finset.le_sup' inst.y hsR_mem]) (by linarith [inst.y_sub_le_one hh i sR])
          have hL := L.visibleLeftLen_le_sub_of_below (hfront sU hsU_mem)
            (by linarith [Finset.le_sup' L.x hsU_mem]) (by linarith)
          linarith [L.visibleRightLen_le_one i, L.visibleTopLen_le_one i]
        · -- Right vertical side: loY ≤ y i ≤ hiY, deltaY = 0.
          push Not at hy_gt
          have hdY_val : L.deltaY k = 0 := by
            rw [hdY, max_eq_right hy_gt, min_eq_right hy_lt]; ring
          have hyD_lt : inst.y sD < inst.y i :=
            lt_of_le_of_ne (hsD_eq ▸ hy_lt)
              (inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hfront sD hsD_mem))
          have hyU_gt : inst.y i < inst.y sU :=
            lt_of_le_of_ne (hsU_eq ▸ hy_gt)
              (Ne.symm (inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hfront sU hsU_mem)))
          have hL := L.visibleLeftLen_eq_zero_of_covered (L.leftSideCovered_of_pair
            (hfront sD hsD_mem) (hfront sU hsU_mem)
            (by linarith [Finset.le_sup' L.x hsD_mem]) (by linarith [Finset.le_sup' L.x hsU_mem])
            hyD_lt hyU_gt (inst.y_sub_le_one hh sU sD))
          have hyR_ne : inst.y sR ≠ inst.y i :=
            inst.y_ne_of_ne fun h ↦ L.behind_irrefl i (h ▸ hfront sR hsR_mem)
          rcases lt_or_gt_of_ne hyR_ne with hyR_lt | hyR_gt
          · have hB := L.visibleBottomLen_le_sub_of_left (hfront sR hsR_mem) (by linarith)
              hyR_lt (by linarith [inst.y_sub_le_one hh i sR])
            linarith [L.visibleRightLen_le_one i, L.visibleTopLen_le_one i]
          · have hT := L.visibleTopLen_le_sub_of_left (hfront sR hsR_mem) (by linarith)
              hyR_gt (by linarith [inst.y_sub_le_one hh sR i])
            linarith [L.visibleRightLen_le_one i, L.visibleBottomLen_le_one i]
    · -- loX ≤ x i ≤ hiX: deltaX = 0.
      push Not at hx_gt
      have hdX_val : L.deltaX k = 0 := by
        rw [hdX, max_eq_right hx_gt, min_eq_right hx_lt]; ring
      by_cases hy_lt : inst.y i < loY
      · -- Bottom horizontal side: deltaY = loY - y i.
        have hdY_val : L.deltaY k = loY - inst.y i := by
          rw [hdY, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
        have hT := L.visibleTopLen_eq_zero_of_pair (hfront sL hsL_mem) (hfront sR hsR_mem)
          (by linarith) (by linarith)
          (by linarith [Finset.inf'_le inst.y hsL_mem]) (by linarith [inst.y_sub_le_one hh sL i])
          (by linarith [Finset.inf'_le inst.y hsR_mem]) (by linarith [inst.y_sub_le_one hh sR i])
        rcases le_total (L.x sD) (L.x i) with hxD | hxD
        · have hL := L.visibleLeftLen_le_sub_of_above (hfront sD hsD_mem) hxD (by linarith)
          linarith [L.visibleRightLen_le_one i, L.visibleBottomLen_le_one i]
        · have hR := L.visibleRightLen_le_sub_of_above (hfront sD hsD_mem) hxD (by linarith)
          linarith [L.visibleLeftLen_le_one i, L.visibleBottomLen_le_one i]
      · push Not at hy_lt
        by_cases hy_gt : hiY < inst.y i
        · -- Top horizontal side: deltaY = y i - hiY.
          have hdY_val : L.deltaY k = inst.y i - hiY := by
            rw [hdY, max_eq_left (by linarith), min_eq_right (by linarith)]; ring
          have hB := L.visibleBottomLen_eq_zero_of_pair (hfront sL hsL_mem) (hfront sR hsR_mem)
            (by linarith) (by linarith)
            (by linarith [Finset.le_sup' inst.y hsL_mem]) (by linarith [inst.y_sub_le_one hh i sL])
            (by linarith [Finset.le_sup' inst.y hsR_mem]) (by linarith [inst.y_sub_le_one hh i sR])
          rcases le_total (L.x sU) (L.x i) with hxU | hxU
          · have hL := L.visibleLeftLen_le_sub_of_below (hfront sU hsU_mem) hxU (by linarith)
            linarith [L.visibleRightLen_le_one i, L.visibleTopLen_le_one i]
          · have hR := L.visibleRightLen_le_sub_of_below (hfront sU hsU_mem) hxU (by linarith)
            linarith [L.visibleLeftLen_le_one i, L.visibleTopLen_le_one i]
        · -- Inside bounding box: visPerim ≤ 2, deltaX = deltaY = 0.
          push Not at hy_gt
          have hdY_val : L.deltaY k = 0 := by
            rw [hdY, max_eq_right hy_gt, min_eq_right hy_lt]; ring
          have hcont : L.containedInBoundingBox i S hS :=
            (L.containedInBoundingBox_iff i S hS).mpr ⟨hx_lt, hx_gt, hy_lt, hy_gt⟩
          have hP := L.visPerim_le_two_of_contained_inFront hh hS hfront hcont
          linarith

/-- Lemma 2 (`lem:staircase_value`, `main.tex:229-231`):
When `h ≤ 2`, every layout of `n ≥ 2` squares has gap at most `(w + h - 2) / (n - 1)`. -/
theorem gap_le_of_pointStabbed (hh : inst.h ≤ 2) (hn : 2 ≤ n) (L : Layout inst) :
    L.gap (by omega) ≤ (inst.w + inst.h - 2) / ((n - 1 : ℕ) : ℝ) := by
  have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hden]
  have hsum_le : ∑ k : Fin (n - 1), L.gap (by omega) ≤
      ∑ k : Fin (n - 1), (L.deltaX k + L.deltaY k) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact le_trans (L.gap_le (by omega) (L.rank.symm ⟨k.1, by omega⟩))
      (L.squareGap_le_deltaX_add_deltaY hh k)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_add_distrib] at hsum_le
  have hX := L.sum_deltaX_le (by omega)
  have hY := L.sum_deltaY_le (by omega)
  linarith

end BoundingBoxProtrusions

section Tightness

/-- Uniformly spaced instance in a strip `[0, w] × [0, h]` (`n ≥ 2`) achieving the upper bound
of Lemma `lem:staircase_value`. -/
noncomputable def uniformPointStabbedInstance (w h : ℝ) (hw1 : 1 < w) (hw2 : w ≤ 2)
    (hh1 : 1 < h) (n : ℕ) (hn : 2 ≤ n) : StripInstance n where
  w := w
  h := h
  y i := 1 / 2 + (h - 1) * (i.1 : ℝ) / ((n - 1 : ℕ) : ℝ)
  hw_gt := hw1
  hw_le := hw2
  hh_gt := hh1
  hy_strictMono := fun a b hab ↦ by
    have hh : 0 < h - 1 := by linarith
    have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hh) hden]
  hy_lo i := by
    have hnum : 0 ≤ (h - 1) * (i.1 : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith [div_nonneg hnum (Nat.cast_nonneg (n - 1))]
  hy_hi i := by
    have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : (i.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hfrac : (h - 1) * (i.1 : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ h - 1 := by
      rw [div_le_iff₀ hden]; nlinarith
    linarith

/-- Uniformly spaced proper up-right staircase for `uniformPointStabbedInstance`. -/
noncomputable def uniformPointStabbedStaircase (w h : ℝ) (hw1 : 1 < w) (hw2 : w ≤ 2)
    (hh1 : 1 < h) (n : ℕ) (hn : 2 ≤ n) :
    Layout (uniformPointStabbedInstance w h hw1 hw2 hh1 n hn) where
  x i := 1 / 2 + (w - 1) * (i.1 : ℝ) / ((n - 1 : ℕ) : ℝ)
  rank := Equiv.refl (Fin n)
  hx_lo i := by
    have hnum : 0 ≤ (w - 1) * (i.1 : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith [div_nonneg hnum (Nat.cast_nonneg (n - 1))]
  hx_hi i := by
    simp only [uniformPointStabbedInstance]
    have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : (i.1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hfrac : (w - 1) * (i.1 : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ w - 1 := by
      rw [div_le_iff₀ hden]; nlinarith
    linarith

/-- Lemma 3 (`obs:staircase_value`, `main.tex:259-261`):
For every `1 < w ≤ 2`, `1 < h ≤ 2`, and `n ≥ 2`, there is an instance of `n` squares in
`[0, w] × [0, h]` admitting a staircase layout with gap `(w + h - 2) / (n - 1)`. -/
theorem exists_staircase_gap_eq_bound {w h : ℝ} (hw1 : 1 < w) (hw2 : w ≤ 2)
    (hh1 : 1 < h) (hh2 : h ≤ 2) {n : ℕ} (hn : 2 ≤ n) :
    ∃ (inst : StripInstance n) (L : Layout inst),
      inst.w = w ∧ inst.h = h ∧ L.IsStaircase ∧
        L.gap (by omega) = (w + h - 2) / ((n - 1 : ℕ) : ℝ) := by
  let inst := uniformPointStabbedInstance w h hw1 hw2 hh1 n hn
  let L := uniformPointStabbedStaircase w h hw1 hw2 hh1 n hn
  have hprop : L.IsProperStaircaseUpRight := by
    rw [L.isProperStaircaseUpRight_iff]
    refine ⟨fun a b hab ↦ ?_, fun _ ↦ rfl⟩
    simp only [L, uniformPointStabbedStaircase]
    have hw : 0 < w - 1 := by linarith
    have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (a.1 : ℝ) < (b.1 : ℝ) := Nat.cast_lt.mpr hab
    linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hw) hden]
  refine ⟨inst, L, rfl, rfl, hprop.isProperStaircase.isStaircase, ?_⟩
  apply le_antisymm
  · exact gap_le_of_pointStabbed hh2 hn L
  · rw [L.le_gap_iff (by omega)]
    intro i
    by_cases hi : i.1 + 1 < n
    · have hdy : inst.y ⟨i.1 + 1, hi⟩ ≤ inst.y i + 1 := by
        linarith [inst.y_sub_le_one hh2 ⟨i.1 + 1, hi⟩ i]
      rw [L.squareGap_properStaircaseUpRight hprop hi hdy]
      have hden : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdx : L.x ⟨i.1 + 1, hi⟩ - L.x i = (w - 1) / ((n - 1 : ℕ) : ℝ) := by
        simp only [L, uniformPointStabbedStaircase, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
      have hdy_eq : inst.y ⟨i.1 + 1, hi⟩ - inst.y i = (h - 1) / ((n - 1 : ℕ) : ℝ) := by
        simp only [inst, uniformPointStabbedInstance, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
      rw [hdx, hdy_eq]
      field_simp
      linarith
    · have htop : i = L.top (by omega) := by
        rw [L.eq_top_iff (by omega)]
        ext
        simp only [L, uniformPointStabbedStaircase, Equiv.refl_apply]
        omega
      rw [htop, L.squareGap_top (by omega)]
      have hden : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
      rw [div_le_iff₀ (by linarith)]
      linarith

end Tightness

end Papers.arxiv_2310_01147
