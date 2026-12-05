module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Dhannya, N. S. Narayanaswamy, K. K.
   Nisha, "Exactly Hittable Interval Graphs", arXiv:2301.00387,
   https://arxiv.org/abs/2301.00387, DOI: https://doi.org/10.46298/dmtcs.10762. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00387.Preliminaries

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Canonical Interval Representation $H_G$ (`arXiv:2301.00387`, Section 2)

This module formalizes Section 2 (`sec:canonRep`) of S. M. Dhannya, N. S. Narayanaswamy, and
K. K. Nisha, *Exactly Hittable Interval Graphs* (`arXiv:2301.00387`):

* **Gadget construction (`canonicalIntervalModel`)**: From any linear ordering `Q` of the maximal
  cliques of a finite interval graph `G`, construct the gadget-based canonical interval
  representation `H_G` (`main.tex:178-188`), stretching intervals starting at `Q i` to the left
  of the zero point `z_i` in descending order of right endpoints, stretching intervals ending at
  `Q i` to the right of `z_i` in ascending order of left endpoints, and placing one bridge point
  between consecutive gadgets `D_i` and `D_{i+1}`.
* **Lemma (`lem:canonEqIntGraph`, `main.tex:190-196`)**: `G` is isomorphic to the intersection
  graph of `H_G` (`lem_canonical_intersectionGraph_iso`), and on twin-free graphs (`obs:imp1`)
  all stretched left endpoints and all stretched right endpoints are pairwise distinct
  (`canonical_left_injective`, `canonical_right_injective`).
* **Exact hit-set characterizations**: `hitSet_zeroPt`, `hitSet_bridgePt`, `hitSet_leftWingPt`,
  and `hitSet_rightWingPt` describe precisely which vertices of `G` contain each of the four
  point types in `H_G`.
-/

public section

namespace Papers.arxiv_2301_00387

open SimpleGraph

/-! ### 1. Gadget Construction of the Canonical Interval Representation $H_G$ -/

section CanonicalConstruction

variable {V : Type*} [Finite V] {G : SimpleGraph V} {t : ℕ} {Q : Fin t → Set V}

/-- Distinct right clique endpoints among vertices starting at maximal clique `i`. -/
noncomputable def startRightSet (hQ : IsCliqueOrdering G t Q) (i : Fin t) : Finset (Fin t) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact (Finset.univ.filter (fun v : V ↦ leftCliqueIdx hQ v = i)).image (rightCliqueIdx hQ)

/-- Distinct left clique endpoints among vertices ending at maximal clique `i`. -/
noncomputable def endLeftSet (hQ : IsCliqueOrdering G t Q) (i : Fin t) : Finset (Fin t) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact (Finset.univ.filter (fun v : V ↦ rightCliqueIdx hQ v = i)).image (leftCliqueIdx hQ)

/-- Left wing radius of gadget `D_i`: `|startRightSet i| - 1`. -/
noncomputable def leftWingRadius (hQ : IsCliqueOrdering G t Q) (i : Fin t) : ℕ :=
  (startRightSet hQ i).card - 1

/-- Right wing radius of gadget `D_i`: `|endLeftSet i| - 1`. -/
noncomputable def rightWingRadius (hQ : IsCliqueOrdering G t Q) (i : Fin t) : ℕ :=
  (endLeftSet hQ i).card - 1

/-- Width of gadget `D_i` plus the bridge point immediately following it (when `i + 1 < t`). -/
noncomputable def gadgetSpan (hQ : IsCliqueOrdering G t Q) (i : Fin t) : ℕ :=
  leftWingRadius hQ i + rightWingRadius hQ i + 2

/-- Starting coordinate of gadget `D_i` on the integer line. -/
noncomputable def gadgetStart (hQ : IsCliqueOrdering G t Q) (i : Fin t) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), gadgetSpan hQ j

/-- Zero point coordinate `z_i` of gadget `D_i` (`main.tex:178`). -/
noncomputable def gadgetZeroNat (hQ : IsCliqueOrdering G t Q) (i : Fin t) : ℕ :=
  gadgetStart hQ i + leftWingRadius hQ i

/-- Total number of points in the canonical interval representation `H_G`. -/
noncomputable def canonicalNumPts (hQ : IsCliqueOrdering G t Q) : ℕ :=
  ∑ j : Fin t, gadgetSpan hQ j

/-- Left stretch offset of a vertex `v` inside its starting gadget `D_{l(v)}`: the number of
distinct strictly larger right endpoints among intervals starting at `l(v)` (`k - 1` in
`main.tex:188`). -/
noncomputable def leftStretchOffset (hQ : IsCliqueOrdering G t Q) (v : V) : ℕ :=
  ((startRightSet hQ (leftCliqueIdx hQ v)).filter (rightCliqueIdx hQ v < ·)).card

/-- Right stretch offset of a vertex `v` inside its ending gadget `D_{r(v)}`: the number of
distinct strictly smaller left endpoints among intervals ending at `r(v)` (`k - 1` in
`main.tex:188`). -/
noncomputable def rightStretchOffset (hQ : IsCliqueOrdering G t Q) (v : V) : ℕ :=
  ((endLeftSet hQ (rightCliqueIdx hQ v)).filter (· < leftCliqueIdx hQ v)).card

private lemma leftStretchOffset_le (hQ : IsCliqueOrdering G t Q) (v : V) :
    leftStretchOffset hQ v ≤ leftWingRadius hQ (leftCliqueIdx hQ v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hmem : rightCliqueIdx hQ v ∈ startRightSet hQ (leftCliqueIdx hQ v) := by
    simp only [startRightSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v, rfl, rfl⟩
  have hsub : (startRightSet hQ (leftCliqueIdx hQ v)).filter (rightCliqueIdx hQ v < ·) ⊆
      (startRightSet hQ (leftCliqueIdx hQ v)).erase (rightCliqueIdx hQ v) := by
    intro r hr
    simp only [Finset.mem_filter] at hr
    exact Finset.mem_erase.mpr ⟨hr.2.ne', hr.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at hcard
  exact hcard

private lemma rightStretchOffset_le (hQ : IsCliqueOrdering G t Q) (v : V) :
    rightStretchOffset hQ v ≤ rightWingRadius hQ (rightCliqueIdx hQ v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hmem : leftCliqueIdx hQ v ∈ endLeftSet hQ (rightCliqueIdx hQ v) := by
    simp only [endLeftSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v, rfl, rfl⟩
  have hsub : (endLeftSet hQ (rightCliqueIdx hQ v)).filter (· < leftCliqueIdx hQ v) ⊆
      (endLeftSet hQ (rightCliqueIdx hQ v)).erase (leftCliqueIdx hQ v) := by
    intro l hl
    simp only [Finset.mem_filter] at hl
    exact Finset.mem_erase.mpr ⟨hl.2.ne, hl.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at hcard
  exact hcard

private lemma gadgetStart_add_span_le (hQ : IsCliqueOrdering G t Q) {i j : Fin t} (hij : i < j) :
    gadgetStart hQ i + gadgetSpan hQ i ≤ gadgetStart hQ j := by
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with rfl | hlt
    · exact hij
    · exact hlt.trans hij
  have hnotmem : i ∉ Finset.univ.filter (· < i) := by simp
  have hsum := Finset.sum_le_sum_of_subset (f := gadgetSpan hQ) hsub
  rw [Finset.sum_insert hnotmem] at hsum
  simp only [gadgetStart]
  omega

private lemma gadgetStart_add_span_le_numPts (hQ : IsCliqueOrdering G t Q) (i : Fin t) :
    gadgetStart hQ i + gadgetSpan hQ i ≤ canonicalNumPts hQ := by
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ := Finset.subset_univ _
  have hnotmem : i ∉ Finset.univ.filter (· < i) := by simp
  have hsum := Finset.sum_le_sum_of_subset (f := gadgetSpan hQ) hsub
  rw [Finset.sum_insert hnotmem] at hsum
  simp only [gadgetStart, canonicalNumPts]
  omega

private lemma gadgetZeroNat_lt_numPts (hQ : IsCliqueOrdering G t Q) (i : Fin t) :
    gadgetZeroNat hQ i < canonicalNumPts hQ := by
  have h := gadgetStart_add_span_le_numPts hQ i
  simp only [gadgetZeroNat, gadgetSpan] at h ⊢
  omega

private lemma gadgetRightEnd_lt_numPts (hQ : IsCliqueOrdering G t Q) (i : Fin t) :
    gadgetZeroNat hQ i + rightWingRadius hQ i < canonicalNumPts hQ := by
  have h := gadgetStart_add_span_le_numPts hQ i
  simp only [gadgetZeroNat, gadgetSpan] at h ⊢
  omega

private lemma gadgetBridge_lt_numPts (hQ : IsCliqueOrdering G t Q) (i : Fin t) :
    gadgetZeroNat hQ i + rightWingRadius hQ i + 1 < canonicalNumPts hQ := by
  have h := gadgetStart_add_span_le_numPts hQ i
  simp only [gadgetZeroNat, gadgetSpan] at h ⊢
  omega

private lemma gadgetBridge_lt_nextStart (hQ : IsCliqueOrdering G t Q) {i j : Fin t} (hij : i < j) :
    gadgetZeroNat hQ i + rightWingRadius hQ i + 1 < gadgetStart hQ j := by
  have h := gadgetStart_add_span_le hQ hij
  simp only [gadgetZeroNat, gadgetSpan] at h ⊢
  omega

private lemma gadgetZeroNat_mono (hQ : IsCliqueOrdering G t Q) {i j : Fin t} (hij : i ≤ j) :
    gadgetZeroNat hQ i ≤ gadgetZeroNat hQ j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have h := gadgetBridge_lt_nextStart hQ hlt
    have h0 : gadgetStart hQ j ≤ gadgetZeroNat hQ j := Nat.le_add_right _ _
    omega

/-- The zero point `z_i` of gadget `D_i` as a point in `Fin (canonicalNumPts hQ)`. -/
noncomputable def gadgetZeroPt (hQ : IsCliqueOrdering G t Q) (i : Fin t) :
    Fin (canonicalNumPts hQ) :=
  ⟨gadgetZeroNat hQ i, gadgetZeroNat_lt_numPts hQ i⟩

/-- The bridge point `e_i` immediately following gadget `D_i` as a point in
`Fin (canonicalNumPts hQ)`. -/
noncomputable def gadgetBridgePt (hQ : IsCliqueOrdering G t Q) (i : Fin t) :
    Fin (canonicalNumPts hQ) :=
  ⟨gadgetZeroNat hQ i + rightWingRadius hQ i + 1, gadgetBridge_lt_numPts hQ i⟩

/-- Left endpoint natural coordinate of `v` in `H_G`. -/
noncomputable def canonLeftNat (hQ : IsCliqueOrdering G t Q) (v : V) : ℕ :=
  gadgetZeroNat hQ (leftCliqueIdx hQ v) - leftStretchOffset hQ v

/-- Right endpoint natural coordinate of `v` in `H_G`. -/
noncomputable def canonRightNat (hQ : IsCliqueOrdering G t Q) (v : V) : ℕ :=
  gadgetZeroNat hQ (rightCliqueIdx hQ v) + rightStretchOffset hQ v

private lemma gadgetStart_le_canonLeftNat (hQ : IsCliqueOrdering G t Q) (v : V) :
    gadgetStart hQ (leftCliqueIdx hQ v) ≤ canonLeftNat hQ v := by
  have h := leftStretchOffset_le hQ v
  simp only [canonLeftNat, gadgetZeroNat]
  omega

private lemma canonLeftNat_le_zero (hQ : IsCliqueOrdering G t Q) (v : V) :
    canonLeftNat hQ v ≤ gadgetZeroNat hQ (leftCliqueIdx hQ v) :=
  Nat.sub_le _ _

private lemma zero_le_canonRightNat (hQ : IsCliqueOrdering G t Q) (v : V) :
    gadgetZeroNat hQ (rightCliqueIdx hQ v) ≤ canonRightNat hQ v :=
  Nat.le_add_right _ _

private lemma canonRightNat_le_end (hQ : IsCliqueOrdering G t Q) (v : V) :
    canonRightNat hQ v ≤
      gadgetZeroNat hQ (rightCliqueIdx hQ v) + rightWingRadius hQ (rightCliqueIdx hQ v) :=
  Nat.add_le_add_left (rightStretchOffset_le hQ v) _

private lemma canonLeftNat_le_canonRightNat (hQ : IsCliqueOrdering G t Q) (v : V) :
    canonLeftNat hQ v ≤ canonRightNat hQ v :=
  (canonLeftNat_le_zero hQ v).trans
    ((gadgetZeroNat_mono hQ (leftCliqueIdx_le_rightCliqueIdx hQ v)).trans
      (zero_le_canonRightNat hQ v))

private lemma canonRightNat_lt_numPts (hQ : IsCliqueOrdering G t Q) (v : V) :
    canonRightNat hQ v < canonicalNumPts hQ :=
  lt_of_le_of_lt (canonRightNat_le_end hQ v) (gadgetRightEnd_lt_numPts hQ (rightCliqueIdx hQ v))

private lemma canonLeftNat_lt_numPts (hQ : IsCliqueOrdering G t Q) (v : V) :
    canonLeftNat hQ v < canonicalNumPts hQ :=
  lt_of_le_of_lt (canonLeftNat_le_canonRightNat hQ v) (canonRightNat_lt_numPts hQ v)

/-- The canonical interval representation `H_G` of a finite interval graph `G` constructed from a
maximal-clique linear ordering `Q` (`sec:canonRep`, `main.tex:178-196`).
This construction simultaneously proves **Lemma (`lem:canonEqIntGraph`, `main.tex:190-196`)**. -/
noncomputable def canonicalIntervalModel (hQ : IsCliqueOrdering G t Q) :
    IntervalModel G (canonicalNumPts hQ) where
  interval v :=
    ⟨⟨canonLeftNat hQ v, canonLeftNat_lt_numPts hQ v⟩,
     ⟨canonRightNat hQ v, canonRightNat_lt_numPts hQ v⟩,
     canonLeftNat_le_canonRightNat hQ v⟩
  adj_iff u v hne := by
    rw [DiscreteInterval.inter_nonempty_iff, hQ.adj_iff_exists_mem hne]
    change (∃ i : Fin t, u ∈ Q i ∧ v ∈ Q i) ↔
      canonLeftNat hQ u ≤ canonRightNat hQ v ∧ canonLeftNat hQ v ≤ canonRightNat hQ u
    constructor
    · rintro ⟨i, hu, hv⟩
      have hlu : leftCliqueIdx hQ u ≤ i := leftCliqueIdx_le_of_mem hQ hu
      have hru : i ≤ rightCliqueIdx hQ u := le_rightCliqueIdx_of_mem hQ hu
      have hlv : leftCliqueIdx hQ v ≤ i := leftCliqueIdx_le_of_mem hQ hv
      have hrv : i ≤ rightCliqueIdx hQ v := le_rightCliqueIdx_of_mem hQ hv
      refine ⟨?_, ?_⟩
      · exact (canonLeftNat_le_zero hQ u).trans
          ((gadgetZeroNat_mono hQ (hlu.trans hrv)).trans (zero_le_canonRightNat hQ v))
      · exact (canonLeftNat_le_zero hQ v).trans
          ((gadgetZeroNat_mono hQ (hlv.trans hru)).trans (zero_le_canonRightNat hQ u))
    · rintro ⟨h1, h2⟩
      have hlu_rv : leftCliqueIdx hQ u ≤ rightCliqueIdx hQ v := by
        by_contra hgt
        push Not at hgt
        have hbr := gadgetBridge_lt_nextStart hQ hgt
        have hlv_s := gadgetStart_le_canonLeftNat hQ u
        have hrv_e := canonRightNat_le_end hQ v
        omega
      have hlv_ru : leftCliqueIdx hQ v ≤ rightCliqueIdx hQ u := by
        by_contra hgt
        push Not at hgt
        have hbr := gadgetBridge_lt_nextStart hQ hgt
        have hlv_s := gadgetStart_le_canonLeftNat hQ v
        have hru_e := canonRightNat_le_end hQ u
        omega
      refine ⟨max (leftCliqueIdx hQ u) (leftCliqueIdx hQ v), ?_, ?_⟩
      · rw [mem_clique_iff_between_endpoints hQ]
        exact ⟨le_max_left _ _, max_le (leftCliqueIdx_le_rightCliqueIdx hQ u) hlv_ru⟩
      · rw [mem_clique_iff_between_endpoints hQ]
        exact ⟨le_max_right _ _, max_le hlu_rv (leftCliqueIdx_le_rightCliqueIdx hQ v)⟩

/-- **Lemma (`lem:canonEqIntGraph`, `main.tex:190-196`)**: `G` is isomorphic to the intersection
graph of the intervals in its canonical interval representation `H_G`. -/
theorem lem_canonical_intersectionGraph_iso (hQ : IsCliqueOrdering G t Q) :
    Nonempty (G ≃g setFamilyIntersectionGraph
      (fun v ↦ ((canonicalIntervalModel hQ).interval v).toSet)) := by
  refine ⟨{ toEquiv := Equiv.refl V, map_rel_iff' := ?_ }⟩
  intro u v
  rw [setFamilyIntersectionGraph_adj]
  by_cases h : u = v
  · subst h
    simp
  · simp [h, (canonicalIntervalModel hQ).adj_iff h]

/-- Comparing left endpoints of two vertices starting at the same maximal clique in `H_G`. -/
theorem canonLeftNat_lt_iff_of_left_eq (hQ : IsCliqueOrdering G t Q) {u v : V}
    (hl : leftCliqueIdx hQ u = leftCliqueIdx hQ v) :
    canonLeftNat hQ u < canonLeftNat hQ v ↔ rightCliqueIdx hQ u < rightCliqueIdx hQ v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hlu := leftStretchOffset_le hQ u
  have hlv := leftStretchOffset_le hQ v
  simp only [canonLeftNat, hl]
  have hzero : leftWingRadius hQ (leftCliqueIdx hQ v) ≤ gadgetZeroNat hQ (leftCliqueIdx hQ v) := by
    simp only [gadgetZeroNat]; omega
  rw [hl] at hlu
  have hiff : gadgetZeroNat hQ (leftCliqueIdx hQ v) - leftStretchOffset hQ u <
      gadgetZeroNat hQ (leftCliqueIdx hQ v) - leftStretchOffset hQ v ↔
      leftStretchOffset hQ v < leftStretchOffset hQ u := by omega
  rw [hiff]
  simp only [leftStretchOffset, hl]
  have hru_mem : rightCliqueIdx hQ u ∈ startRightSet hQ (leftCliqueIdx hQ v) := by
    simp only [startRightSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u, hl, rfl⟩
  have hrv_mem : rightCliqueIdx hQ v ∈ startRightSet hQ (leftCliqueIdx hQ v) := by
    simp only [startRightSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v, rfl, rfl⟩
  constructor
  · intro hcard
    by_contra hge
    push Not at hge
    have hsub : (startRightSet hQ (leftCliqueIdx hQ v)).filter (rightCliqueIdx hQ u < ·) ⊆
        (startRightSet hQ (leftCliqueIdx hQ v)).filter (rightCliqueIdx hQ v < ·) := by
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_of_le_of_lt hge hx.2⟩
    exact not_le_of_gt hcard (Finset.card_le_card hsub)
  · intro hlt
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hlt.trans hx.2⟩
    · intro hsub
      have hmem : rightCliqueIdx hQ v ∈
          (startRightSet hQ (leftCliqueIdx hQ v)).filter (rightCliqueIdx hQ u < ·) :=
        Finset.mem_filter.mpr ⟨hrv_mem, hlt⟩
      have := (Finset.mem_filter.mp (hsub hmem)).2
      exact lt_irrefl _ this

/-- Comparing right endpoints of two vertices ending at the same maximal clique in `H_G`. -/
theorem canonRightNat_lt_iff_of_right_eq (hQ : IsCliqueOrdering G t Q) {u v : V}
    (hr : rightCliqueIdx hQ u = rightCliqueIdx hQ v) :
    canonRightNat hQ u < canonRightNat hQ v ↔ leftCliqueIdx hQ u < leftCliqueIdx hQ v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  simp only [canonRightNat, hr, Nat.add_lt_add_iff_left, rightStretchOffset]
  have hlu_mem : leftCliqueIdx hQ u ∈ endLeftSet hQ (rightCliqueIdx hQ v) := by
    simp only [endLeftSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u, hr, rfl⟩
  have hlv_mem : leftCliqueIdx hQ v ∈ endLeftSet hQ (rightCliqueIdx hQ v) := by
    simp only [endLeftSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v, rfl, rfl⟩
  constructor
  · intro hcard
    by_contra hge
    push Not at hge
    have hsub : (endLeftSet hQ (rightCliqueIdx hQ v)).filter (· < leftCliqueIdx hQ v) ⊆
        (endLeftSet hQ (rightCliqueIdx hQ v)).filter (· < leftCliqueIdx hQ u) := by
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_of_lt_of_le hx.2 hge⟩
    exact not_le_of_gt hcard (Finset.card_le_card hsub)
  · intro hlt
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans hlt⟩
    · intro hsub
      have hmem : leftCliqueIdx hQ u ∈
          (endLeftSet hQ (rightCliqueIdx hQ v)).filter (· < leftCliqueIdx hQ v) :=
        Finset.mem_filter.mpr ⟨hlu_mem, hlt⟩
      have := (Finset.mem_filter.mp (hsub hmem)).2
      exact lt_irrefl _ this

/-- On a twin-free graph (`obs:imp1`), no two intervals in `H_G` share a left endpoint
(`main.tex:170, 188, 615`). -/
theorem canonical_left_injective (hQ : IsCliqueOrdering G t Q) (htf : IsTwinFree G) :
    Function.Injective (fun v ↦ ((canonicalIntervalModel hQ).interval v).left) := by
  intro u v heq
  have hnat : canonLeftNat hQ u = canonLeftNat hQ v := congrArg Fin.val heq
  have hl : leftCliqueIdx hQ u = leftCliqueIdx hQ v := by
    rcases lt_trichotomy (leftCliqueIdx hQ u) (leftCliqueIdx hQ v) with hlt | hEq | hgt
    · have hbr := gadgetBridge_lt_nextStart hQ hlt
      have h1 := canonLeftNat_le_zero hQ u
      have h2 := gadgetStart_le_canonLeftNat hQ v
      omega
    · exact hEq
    · have hbr := gadgetBridge_lt_nextStart hQ hgt
      have h1 := canonLeftNat_le_zero hQ v
      have h2 := gadgetStart_le_canonLeftNat hQ u
      omega
  have hr : rightCliqueIdx hQ u = rightCliqueIdx hQ v := by
    rcases lt_trichotomy (rightCliqueIdx hQ u) (rightCliqueIdx hQ v) with hlt | hEq | hgt
    · have := (canonLeftNat_lt_iff_of_left_eq hQ hl).mpr hlt; omega
    · exact hEq
    · have := (canonLeftNat_lt_iff_of_left_eq hQ hl.symm).mpr hgt; omega
  exact (isTwinFree_iff_endpoints_injective hQ).mp htf (Prod.ext hl hr)

/-- On a twin-free graph (`obs:imp1`), no two intervals in `H_G` share a right endpoint
(`main.tex:170, 188, 615`). -/
theorem canonical_right_injective (hQ : IsCliqueOrdering G t Q) (htf : IsTwinFree G) :
    Function.Injective (fun v ↦ ((canonicalIntervalModel hQ).interval v).right) := by
  intro u v heq
  have hnat : canonRightNat hQ u = canonRightNat hQ v := congrArg Fin.val heq
  have hr : rightCliqueIdx hQ u = rightCliqueIdx hQ v := by
    rcases lt_trichotomy (rightCliqueIdx hQ u) (rightCliqueIdx hQ v) with hlt | hEq | hgt
    · have hbr := gadgetBridge_lt_nextStart hQ hlt
      have h1 := canonRightNat_le_end hQ u
      have h2 := zero_le_canonRightNat hQ v
      have h0 : gadgetStart hQ (rightCliqueIdx hQ v) ≤ gadgetZeroNat hQ (rightCliqueIdx hQ v) :=
        Nat.le_add_right _ _
      omega
    · exact hEq
    · have hbr := gadgetBridge_lt_nextStart hQ hgt
      have h1 := canonRightNat_le_end hQ v
      have h2 := zero_le_canonRightNat hQ u
      have h0 : gadgetStart hQ (rightCliqueIdx hQ u) ≤ gadgetZeroNat hQ (rightCliqueIdx hQ u) :=
        Nat.le_add_right _ _
      omega
  have hl : leftCliqueIdx hQ u = leftCliqueIdx hQ v := by
    rcases lt_trichotomy (leftCliqueIdx hQ u) (leftCliqueIdx hQ v) with hlt | hEq | hgt
    · have := (canonRightNat_lt_iff_of_right_eq hQ hr).mpr hlt; omega
    · exact hEq
    · have := (canonRightNat_lt_iff_of_right_eq hQ hr.symm).mpr hgt; omega
  exact (isTwinFree_iff_endpoints_injective hQ).mp htf (Prod.ext hl hr)

/-! ### 2. Exact Hit-Sets of Points in `H_G` -/

/-- The zero point `z_i` in `H_G` hits precisely the maximal clique `Q i`. -/
theorem hitSet_zeroPt (hQ : IsCliqueOrdering G t Q) (i : Fin t) (v : V) :
    gadgetZeroPt hQ i ∈ ((canonicalIntervalModel hQ).interval v).toSet ↔ v ∈ Q i := by
  rw [DiscreteInterval.mem_toSet, mem_clique_iff_between_endpoints hQ]
  change (canonLeftNat hQ v ≤ gadgetZeroNat hQ i ∧ gadgetZeroNat hQ i ≤ canonRightNat hQ v) ↔
    leftCliqueIdx hQ v ≤ i ∧ i ≤ rightCliqueIdx hQ v
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hgt
      push Not at hgt
      have hbr := gadgetBridge_lt_nextStart hQ hgt
      have hs := gadgetStart_le_canonLeftNat hQ v
      omega
    · by_contra hgt
      push Not at hgt
      have hbr := gadgetBridge_lt_nextStart hQ hgt
      have he := canonRightNat_le_end hQ v
      have h0 : gadgetStart hQ i ≤ gadgetZeroNat hQ i := Nat.le_add_right _ _
      omega
  · rintro ⟨hl, hr⟩
    exact ⟨(canonLeftNat_le_zero hQ v).trans (gadgetZeroNat_mono hQ hl),
      (gadgetZeroNat_mono hQ hr).trans (zero_le_canonRightNat hQ v)⟩

/-- The bridge point `e_i` between `D_i` and `D_{i+1}` hits precisely `Q i ∩ Q (i + 1)`. -/
theorem hitSet_bridgePt (hQ : IsCliqueOrdering G t Q) (i : Fin t) (hi : (i : ℕ) + 1 < t) (v : V) :
    gadgetBridgePt hQ i ∈ ((canonicalIntervalModel hQ).interval v).toSet ↔
      v ∈ Q i ∧ v ∈ Q ⟨(i : ℕ) + 1, hi⟩ := by
  rw [DiscreteInterval.mem_toSet, mem_clique_iff_between_endpoints hQ,
    mem_clique_iff_between_endpoints hQ]
  let i1 : Fin t := ⟨(i : ℕ) + 1, hi⟩
  change (canonLeftNat hQ v ≤ gadgetZeroNat hQ i + rightWingRadius hQ i + 1 ∧
      gadgetZeroNat hQ i + rightWingRadius hQ i + 1 ≤ canonRightNat hQ v) ↔
    (leftCliqueIdx hQ v ≤ i ∧ i ≤ rightCliqueIdx hQ v) ∧
      (leftCliqueIdx hQ v ≤ i1 ∧ i1 ≤ rightCliqueIdx hQ v)
  have hi_lt : i < i1 := by change (i : ℕ) < (i : ℕ) + 1; omega
  constructor
  · rintro ⟨h1, h2⟩
    have hl : leftCliqueIdx hQ v ≤ i := by
      by_contra hgt
      push Not at hgt
      have hbr := gadgetBridge_lt_nextStart hQ hgt
      have hs := gadgetStart_le_canonLeftNat hQ v
      omega
    have hr : i1 ≤ rightCliqueIdx hQ v := by
      by_contra hlt
      push Not at hlt
      have hle : rightCliqueIdx hQ v ≤ i := by
        change (rightCliqueIdx hQ v : ℕ) ≤ (i : ℕ)
        have : (rightCliqueIdx hQ v : ℕ) < (i : ℕ) + 1 := hlt
        omega
      have he := canonRightNat_le_end hQ v
      rcases eq_or_lt_of_le hle with hEq | hlt'
      · rw [hEq] at he; omega
      · have hbr := gadgetBridge_lt_nextStart hQ hlt'
        have h0 : gadgetStart hQ i ≤ gadgetZeroNat hQ i := Nat.le_add_right _ _
        omega
    exact ⟨⟨hl, hi_lt.le.trans hr⟩, ⟨hl.trans hi_lt.le, hr⟩⟩
  · rintro ⟨⟨hl, _⟩, ⟨_, hr⟩⟩
    have h1 : canonLeftNat hQ v ≤ gadgetZeroNat hQ i + rightWingRadius hQ i + 1 := by
      have := (canonLeftNat_le_zero hQ v).trans (gadgetZeroNat_mono hQ hl)
      omega
    have h2 : gadgetZeroNat hQ i + rightWingRadius hQ i + 1 ≤ canonRightNat hQ v := by
      have hbr := gadgetBridge_lt_nextStart hQ hi_lt
      have hstart : gadgetStart hQ i1 ≤ gadgetZeroNat hQ i1 := Nat.le_add_right _ _
      have hz := gadgetZeroNat_mono hQ hr
      have hrn := zero_le_canonRightNat hQ v
      omega
    exact ⟨h1, h2⟩

/-- The left endpoint of a vertex `v₀` starting at `l(v₀)` hits precisely those vertices
`v ∈ Q (l(v₀))` with `l(v) < l(v₀)` or `r(v) ≤ r(v₀)`. -/
theorem hitSet_leftWingPt (hQ : IsCliqueOrdering G t Q) (v₀ v : V) :
    ((canonicalIntervalModel hQ).interval v₀).left ∈
        ((canonicalIntervalModel hQ).interval v).toSet ↔
      v ∈ Q (leftCliqueIdx hQ v₀) ∧
        (leftCliqueIdx hQ v < leftCliqueIdx hQ v₀ ∨
          rightCliqueIdx hQ v ≤ rightCliqueIdx hQ v₀) := by
  rw [DiscreteInterval.mem_toSet, mem_clique_iff_between_endpoints hQ]
  change (canonLeftNat hQ v ≤ canonLeftNat hQ v₀ ∧ canonLeftNat hQ v₀ ≤ canonRightNat hQ v) ↔
    (leftCliqueIdx hQ v ≤ leftCliqueIdx hQ v₀ ∧ leftCliqueIdx hQ v₀ ≤ rightCliqueIdx hQ v) ∧
      (leftCliqueIdx hQ v < leftCliqueIdx hQ v₀ ∨ rightCliqueIdx hQ v ≤ rightCliqueIdx hQ v₀)
  constructor
  · rintro ⟨h1, h2⟩
    have hl_le : leftCliqueIdx hQ v ≤ leftCliqueIdx hQ v₀ := by
      by_contra hgt
      push Not at hgt
      have hbr := gadgetBridge_lt_nextStart hQ hgt
      have hs := gadgetStart_le_canonLeftNat hQ v
      have hz := canonLeftNat_le_zero hQ v₀
      omega
    have hr_ge : leftCliqueIdx hQ v₀ ≤ rightCliqueIdx hQ v := by
      by_contra hlt
      push Not at hlt
      have hbr := gadgetBridge_lt_nextStart hQ hlt
      have hs := gadgetStart_le_canonLeftNat hQ v₀
      have he := canonRightNat_le_end hQ v
      omega
    refine ⟨⟨hl_le, hr_ge⟩, ?_⟩
    rcases lt_or_eq_of_le hl_le with hlt | heq
    · exact Or.inl hlt
    · right
      by_contra hgt
      push Not at hgt
      have hlt_c := (canonLeftNat_lt_iff_of_left_eq hQ heq.symm).mpr hgt
      omega
  · rintro ⟨⟨hl_le, hr_ge⟩, hcond⟩
    have h2 : canonLeftNat hQ v₀ ≤ canonRightNat hQ v :=
      (canonLeftNat_le_zero hQ v₀).trans
        ((gadgetZeroNat_mono hQ hr_ge).trans (zero_le_canonRightNat hQ v))
    refine ⟨?_, h2⟩
    rcases hcond with hlt | hle_r
    · have hbr := gadgetBridge_lt_nextStart hQ hlt
      have hz := canonLeftNat_le_zero hQ v
      have hs := gadgetStart_le_canonLeftNat hQ v₀
      omega
    · rcases lt_or_eq_of_le hl_le with hlt | heq
      · have hbr := gadgetBridge_lt_nextStart hQ hlt
        have hz := canonLeftNat_le_zero hQ v
        have hs := gadgetStart_le_canonLeftNat hQ v₀
        omega
      · rcases eq_or_lt_of_le hle_r with hreq | hrlt
        · have hne1 : ¬ (canonLeftNat hQ v < canonLeftNat hQ v₀) := by
            rw [canonLeftNat_lt_iff_of_left_eq hQ heq, hreq]; exact lt_irrefl _
          have hne2 : ¬ (canonLeftNat hQ v₀ < canonLeftNat hQ v) := by
            rw [canonLeftNat_lt_iff_of_left_eq hQ heq.symm, hreq]; exact lt_irrefl _
          omega
        · exact ((canonLeftNat_lt_iff_of_left_eq hQ heq).mpr hrlt).le

/-- The right endpoint of a vertex `v₀` ending at `r(v₀)` hits precisely those vertices
`v ∈ Q (r(v₀))` with `r(v₀) < r(v)` or `l(v₀) ≤ l(v)`. -/
theorem hitSet_rightWingPt (hQ : IsCliqueOrdering G t Q) (v₀ v : V) :
    ((canonicalIntervalModel hQ).interval v₀).right ∈
        ((canonicalIntervalModel hQ).interval v).toSet ↔
      v ∈ Q (rightCliqueIdx hQ v₀) ∧
        (rightCliqueIdx hQ v₀ < rightCliqueIdx hQ v ∨
          leftCliqueIdx hQ v₀ ≤ leftCliqueIdx hQ v) := by
  rw [DiscreteInterval.mem_toSet, mem_clique_iff_between_endpoints hQ]
  change (canonLeftNat hQ v ≤ canonRightNat hQ v₀ ∧ canonRightNat hQ v₀ ≤ canonRightNat hQ v) ↔
    (leftCliqueIdx hQ v ≤ rightCliqueIdx hQ v₀ ∧ rightCliqueIdx hQ v₀ ≤ rightCliqueIdx hQ v) ∧
      (rightCliqueIdx hQ v₀ < rightCliqueIdx hQ v ∨ leftCliqueIdx hQ v₀ ≤ leftCliqueIdx hQ v)
  constructor
  · rintro ⟨h1, h2⟩
    have hl_le : leftCliqueIdx hQ v ≤ rightCliqueIdx hQ v₀ := by
      by_contra hgt
      push Not at hgt
      have hbr := gadgetBridge_lt_nextStart hQ hgt
      have hs := gadgetStart_le_canonLeftNat hQ v
      have he := canonRightNat_le_end hQ v₀
      omega
    have hr_ge : rightCliqueIdx hQ v₀ ≤ rightCliqueIdx hQ v := by
      by_contra hlt
      push Not at hlt
      have hbr := gadgetBridge_lt_nextStart hQ hlt
      have h0 : gadgetStart hQ (rightCliqueIdx hQ v₀) ≤ gadgetZeroNat hQ (rightCliqueIdx hQ v₀) :=
        Nat.le_add_right _ _
      have hz := zero_le_canonRightNat hQ v₀
      have he := canonRightNat_le_end hQ v
      omega
    refine ⟨⟨hl_le, hr_ge⟩, ?_⟩
    rcases lt_or_eq_of_le hr_ge with hlt | heq
    · exact Or.inl hlt
    · right
      by_contra hlt_l
      push Not at hlt_l
      have hlt_c := (canonRightNat_lt_iff_of_right_eq hQ heq.symm).mpr hlt_l
      omega
  · rintro ⟨⟨hl_le, hr_ge⟩, hcond⟩
    have h1 : canonLeftNat hQ v ≤ canonRightNat hQ v₀ :=
      (canonLeftNat_le_zero hQ v).trans
        ((gadgetZeroNat_mono hQ hl_le).trans (zero_le_canonRightNat hQ v₀))
    refine ⟨h1, ?_⟩
    rcases hcond with hlt | hle_l
    · have hbr := gadgetBridge_lt_nextStart hQ hlt
      have h0 : gadgetStart hQ (rightCliqueIdx hQ v) ≤ gadgetZeroNat hQ (rightCliqueIdx hQ v) :=
        Nat.le_add_right _ _
      have he := canonRightNat_le_end hQ v₀
      have hz := zero_le_canonRightNat hQ v
      omega
    · rcases lt_or_eq_of_le hr_ge with hlt | heq
      · have hbr := gadgetBridge_lt_nextStart hQ hlt
        have h0 : gadgetStart hQ (rightCliqueIdx hQ v) ≤ gadgetZeroNat hQ (rightCliqueIdx hQ v) :=
          Nat.le_add_right _ _
        have he := canonRightNat_le_end hQ v₀
        have hz := zero_le_canonRightNat hQ v
        omega
      · rcases eq_or_lt_of_le hle_l with hleq | hllt
        · have hne1 : ¬ (canonRightNat hQ v < canonRightNat hQ v₀) := by
            rw [canonRightNat_lt_iff_of_right_eq hQ heq.symm, hleq]; exact lt_irrefl _
          have hne2 : ¬ (canonRightNat hQ v₀ < canonRightNat hQ v) := by
            rw [canonRightNat_lt_iff_of_right_eq hQ heq, hleq]; exact lt_irrefl _
          omega
        · exact ((canonRightNat_lt_iff_of_right_eq hQ heq).mpr hllt).le

end CanonicalConstruction

end Papers.arxiv_2301_00387
