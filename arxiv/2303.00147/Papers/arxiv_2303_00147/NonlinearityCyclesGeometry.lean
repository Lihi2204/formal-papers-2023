module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.NonlinearityPaths

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_00147.ConvexGeometry
import Papers.arxiv_2303_00147.HullArcSeparation
import Papers.arxiv_2303_00147.PolygonGeometry
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.FilledHull

/-!
# Pseudotriangle Geometry and Polygonalization Count (Section 5)

Formalizes the `n`-point pseudotriangle configuration `pseudotriangleSet n` of David Eppstein's
*"Non-crossing Hamiltonian Paths and Cycles in Output-Polynomial Time"* (`arXiv:2303.00147`,
Section 5, lines 610–620):

* `apexPt`, `pseudotriangleSet`: `n - 1` points `(0, 0), ..., (n - 2, (n - 2)^2)` on the unit
  parabola plus an apex below the chain.
* `isSimplePolygonSeq_apex_cons`: every non-crossing Hamiltonian path on a subset of the parabola
  closes with `apexPt n` into a simple polygon sequence.
* `parabolaPt_mem_polygonFilledHull_apex_cons`: every omitted parabola point strictly between the
  two apex neighbors lies in the filled hull of the resulting polygon.
* `numPolygonalizations_pseudotriangleSet`: exact count
  `#poly(pseudotriangleSet n) = (n - 1) * 2 ^ (n - 4)` for `4 ≤ n`.

## Main definitions

* `apexPt`: apex point `((n - 2) / 2, -n^2)` below the parabola chain.
* `pseudotriangleSet`: `n`-point pseudotriangle configuration.

## Main results

* `isSimplePolygonSeq_apex_cons`
* `parabolaPt_mem_polygonFilledHull_apex_cons`
* `numPolygonalizations_pseudotriangleSet`
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Pseudotriangle Geometry and Apex-Chord Separation -/

/-- The apex point `((n - 2) / 2, -n^2)` lying strictly below the parabola chain
`{parabolaPt 0, ..., parabolaPt (n - 2)}`. -/
noncomputable def apexPt (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[((n - 2 : ℕ) : ℝ) / 2, -((n : ℝ) ^ 2)]

/-- First coordinate of `apexPt n`. -/
theorem apexPt_apply_zero (n : ℕ) : apexPt n 0 = ((n - 2 : ℕ) : ℝ) / 2 := by
  unfold apexPt; rfl

/-- Second coordinate of `apexPt n`. -/
theorem apexPt_apply_one (n : ℕ) : apexPt n 1 = -((n : ℝ) ^ 2) := by
  unfold apexPt; rfl

/-- The `n`-point pseudotriangle configuration (`4 ≤ n`): `n - 1` points on the parabola plus
`apexPt n`. -/
noncomputable def pseudotriangleSet (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  insert (apexPt n) (parabolaSet (n - 1))

/-- Explicit `Finset.insert` formula for `pseudotriangleSet n`. -/
theorem pseudotriangleSet_eq (n : ℕ) :
    pseudotriangleSet n = insert (apexPt n) (parabolaSet (n - 1)) := by
  unfold pseudotriangleSet; rfl

/-- For `1 ≤ n`, `apexPt n` is distinct from every `parabolaPt k`. -/
theorem apexPt_ne_parabolaPt {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : apexPt n ≠ parabolaPt k := by
  intro h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  rw [apexPt_apply_one, parabolaPt_apply_one] at h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  nlinarith [sq_nonneg (k : ℝ)]

/-- For `1 ≤ n`, `(pseudotriangleSet n).card = n`. -/
theorem card_pseudotriangleSet {n : ℕ} (hn : 1 ≤ n) : (pseudotriangleSet n).card = n := by
  unfold pseudotriangleSet
  have hnot : apexPt n ∉ parabolaSet (n - 1) := by
    intro hm
    obtain ⟨k, _, hk⟩ := mem_parabolaSet_iff.mp hm
    exact apexPt_ne_parabolaPt hn k hk.symm
  rw [Finset.card_insert_of_notMem hnot, card_parabolaSet]; omega

/-- Strict clockwise orientation `orient2D (apexPt n) (parabolaPt i) (parabolaPt j) < 0` for all
`0 ≤ i < j < n - 1` (`4 ≤ n`). -/
theorem orient2D_apexPt_parabolaPt_neg {n i j : ℕ} (hn : 4 ≤ n) (hij : i < j)
    (hj : j < n - 1) : orient2D (apexPt n) (parabolaPt i) (parabolaPt j) < 0 := by
  rw [orient2D_eq, apexPt_apply_zero, apexPt_apply_one, parabolaPt_apply_zero,
    parabolaPt_apply_zero, parabolaPt_apply_one, parabolaPt_apply_one]
  have hfac : ((i : ℝ) - ((n - 2 : ℕ) : ℝ) / 2) * ((j : ℝ) ^ 2 - -((n : ℝ) ^ 2)) -
      ((i : ℝ) ^ 2 - -((n : ℝ) ^ 2)) * ((j : ℝ) - ((n - 2 : ℕ) : ℝ) / 2) =
      ((j : ℝ) - (i : ℝ)) * ((i : ℝ) * (j : ℝ) -
        (((n - 2 : ℕ) : ℝ) / 2) * ((i : ℝ) + (j : ℝ)) - (n : ℝ) ^ 2) := by ring
  rw [hfac]
  have hji : (0 : ℝ) < (j : ℝ) - (i : ℝ) := sub_pos.mpr (by exact_mod_cast hij)
  have hi_lt : (i : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : i < n)
  have hj_lt : (j : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : j < n)
  have h1 : (i : ℝ) * (j : ℝ) < (n : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have h2 : 0 ≤ (((n - 2 : ℕ) : ℝ) / 2) * ((i : ℝ) + (j : ℝ)) := by positivity
  exact mul_neg_of_pos_of_neg hji (by linarith)

/-- For distinct `i, j < n - 1`, `orient2D (apexPt n) (parabolaPt i) (parabolaPt j) ≠ 0`. -/
theorem orient2D_apexPt_parabolaPt_ne_zero {n i j : ℕ} (hn : 4 ≤ n) (hi : i < n - 1)
    (hj : j < n - 1) (hij : i ≠ j) :
    orient2D (apexPt n) (parabolaPt i) (parabolaPt j) ≠ 0 := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact (orient2D_apexPt_parabolaPt_neg hn h hj).ne
  · rw [orient2D_swap_bc]; exact neg_ne_zero.mpr (orient2D_apexPt_parabolaPt_neg hn h hi).ne

/-- No segment `(apexPt n, parabolaPt u)` ever meets any disjoint parabola chord
`(parabolaPt v, parabolaPt w)`. -/
theorem disjoint_segment_apex_parabola {n u v w : ℕ} (hn : 4 ≤ n) (hu : u < n - 1)
    (hv : v < n - 1) (hw : w < n - 1) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Disjoint (segment ℝ (apexPt n) (parabolaPt u))
      (segment ℝ (parabolaPt v) (parabolaPt w)) := by
  have haux : ∀ (v' w' : ℕ), v' < w' → v' < n - 1 → w' < n - 1 → u ≠ v' → u ≠ w' →
      Disjoint (segment ℝ (apexPt n) (parabolaPt u))
        (segment ℝ (parabolaPt v') (parabolaPt w')) := by
    intro v' w' hlt hv' hw' huv' huw'
    rw [Set.disjoint_left]; intro z hz1 hz2
    by_cases h1 : u < v'
    · have h0 : orient2D (apexPt n) (parabolaPt u) z = 0 := by
        rcases hz1 with ⟨t₁, t₂, _, _, hsum, rfl⟩
        rw [orient2D_combo _ _ _ _ hsum, orient2D_self_outer, orient2D_self_right]; ring
      have hv_neg := orient2D_apexPt_parabolaPt_neg hn h1 hv'
      have hw_neg := orient2D_apexPt_parabolaPt_neg hn (lt_trans h1 hlt) hw'
      rcases hz2 with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
      rw [orient2D_combo _ _ _ _ hsum] at h0
      rcases eq_or_lt_of_le ht₁ with rfl | ht1p
      · have : t₂ = 1 := by linarith
        nlinarith
      · nlinarith
    · by_cases h2 : w' < u
      · have h0 : orient2D (apexPt n) (parabolaPt u) z = 0 := by
          rcases hz1 with ⟨t₁, t₂, _, _, hsum, rfl⟩
          rw [orient2D_combo _ _ _ _ hsum, orient2D_self_outer, orient2D_self_right]; ring
        have hv_pos : 0 < orient2D (apexPt n) (parabolaPt u) (parabolaPt v') := by
          rw [orient2D_swap_bc]; linarith [orient2D_apexPt_parabolaPt_neg hn (lt_trans hlt h2) hu]
        have hw_pos : 0 < orient2D (apexPt n) (parabolaPt u) (parabolaPt w') := by
          rw [orient2D_swap_bc]; linarith [orient2D_apexPt_parabolaPt_neg hn h2 hu]
        rcases hz2 with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
        rw [orient2D_combo _ _ _ _ hsum] at h0
        rcases eq_or_lt_of_le ht₁ with rfl | ht1p
        · have : t₂ = 1 := by linarith
          nlinarith
        · nlinarith
      · have hmid1 : v' < u := by omega
        have hmid2 : u < w' := by omega
        have h0 : orient2D (parabolaPt v') (parabolaPt w') z = 0 := by
          rcases hz2 with ⟨t₁, t₂, _, _, hsum, rfl⟩
          rw [orient2D_combo _ _ _ _ hsum, orient2D_self_outer, orient2D_self_right]; ring
        have hA_neg : orient2D (parabolaPt v') (parabolaPt w') (apexPt n) < 0 := by
          have hcyc : orient2D (parabolaPt v') (parabolaPt w') (apexPt n) =
              orient2D (apexPt n) (parabolaPt v') (parabolaPt w') := by
            rw [orient2D_eq, orient2D_eq]; ring
          rw [hcyc]; exact orient2D_apexPt_parabolaPt_neg hn hlt hw'
        have hu_neg : orient2D (parabolaPt v') (parabolaPt w') (parabolaPt u) < 0 := by
          rw [orient2D_parabolaPt]
          have h1r : (v' : ℝ) < (u : ℝ) := by exact_mod_cast hmid1
          have h2r : (u : ℝ) < (w' : ℝ) := by exact_mod_cast hmid2
          have h3r : (v' : ℝ) < (w' : ℝ) := by exact_mod_cast hlt
          nlinarith [mul_pos (sub_pos.mpr h3r) (sub_pos.mpr h1r)]
        rcases hz1 with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
        rw [orient2D_combo _ _ _ _ hsum] at h0
        rcases eq_or_lt_of_le ht₁ with rfl | ht1p
        · have : t₂ = 1 := by linarith
          nlinarith
        · nlinarith
  rcases lt_or_gt_of_ne hvw with hlt | hgt
  · exact haux v w hlt hv hw huv huw
  · rw [segment_symm ℝ (parabolaPt v) (parabolaPt w)]
    exact haux w v hgt hw hv huw huv

/-- Every apex edge `(apexPt n, parabolaPt u)` is non-crossing with every parabola chord
`(parabolaPt v, parabolaPt w)` (`v ≠ w`). -/
theorem segmentsNoncrossing_apex_parabola {n u v w : ℕ} (hn : 4 ≤ n) (hu : u < n - 1)
    (hv : v < n - 1) (hw : w < n - 1) (hvw : v ≠ w) :
    SegmentsNoncrossing (apexPt n) (parabolaPt u) (parabolaPt v) (parabolaPt w) := by
  by_cases huv : u = v
  · subst huv; rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
    have hz0 : orient2D (apexPt n) (parabolaPt u) z = 0 := by
      rcases hz1 with ⟨t₁, t₂, _, _, hsum, rfl⟩
      rw [orient2D_combo _ _ _ _ hsum, orient2D_self_outer, orient2D_self_right]; ring
    rcases hz2 with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
    rw [orient2D_combo _ _ _ _ hsum, orient2D_self_right, mul_zero, zero_add] at hz0
    have ht2_0 : t₂ = 0 :=
      (mul_eq_zero.mp hz0).resolve_right (orient2D_apexPt_parabolaPt_ne_zero hn hu hw hvw)
    have ht1_1 : t₁ = 1 := by linarith
    simp [ht1_1, ht2_0]
  · by_cases huw : u = w
    · subst huw; rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
      have hz0 : orient2D (apexPt n) (parabolaPt u) z = 0 := by
        rcases hz1 with ⟨t₁, t₂, _, _, hsum, rfl⟩
        rw [orient2D_combo _ _ _ _ hsum, orient2D_self_outer, orient2D_self_right]; ring
      rcases hz2 with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
      rw [orient2D_combo _ _ _ _ hsum, orient2D_self_right, mul_zero, add_zero] at hz0
      have ht1_0 : t₁ = 0 :=
        (mul_eq_zero.mp hz0).resolve_right (orient2D_apexPt_parabolaPt_ne_zero hn hu hv hvw.symm)
      have ht2_1 : t₂ = 1 := by linarith
      simp [ht1_0, ht2_1]
    · rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
      exact False.elim (Set.disjoint_left.mp
        (disjoint_segment_apex_parabola hn hu hv hw huv huw hvw) hz1 hz2)

/-- Every non-crossing Hamiltonian path `p` of `T ⊆ range (n - 1)` (`2 ≤ T.card`) closes with
`apexPt n` into a simple polygon sequence of `pseudotriangleSet n`. -/
theorem isSimplePolygonSeq_apex_cons {n : ℕ} (hn : 4 ≤ n) {T : Finset ℕ}
    (hT_sub : T ⊆ Finset.range (n - 1)) (hT2 : 2 ≤ T.card) {p : List ℕ}
    (hp : isParabolaHamPath T p) :
    IsSimplePolygonSeq (pseudotriangleSet n) (apexPt n :: p.map parabolaPt) := by
  rcases isParabolaHamPath_iff.mp hp with ⟨hp_nd, hp_tf, hp_seg⟩
  have hp_len : p.length = T.card := by rw [← hp_tf, List.toFinset_card_of_nodup hp_nd]
  have hp_lt : ∀ x ∈ p, x < n - 1 := fun x hx ↦
    Finset.mem_range.mp (hT_sub (hp_tf ▸ List.mem_toFinset.mpr hx))
  let L := apexPt n :: p.map parabolaPt
  have hL_len : L.length = p.length + 1 := by simp [L]
  have hL_len3 : 3 ≤ L.length := by omega
  have hL_nd : L.Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun hm ↦ ?_, (List.nodup_map_iff parabolaPt_injective).mpr hp_nd⟩
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hm
    exact apexPt_ne_parabolaPt (by omega) k hk.symm
  have hL_mem : ∀ z ∈ L, z ∈ pseudotriangleSet n := fun z hz ↦ by
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact Finset.mem_insert_self _ _
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hz'
      exact Finset.mem_insert_of_mem (mem_parabolaSet_iff.mpr
        ⟨k, Finset.mem_range.mp (hT_sub (hp_tf ▸ List.mem_toFinset.mpr hk)), rfl⟩)
  have hL_edge : ∀ k : Fin L.length,
      (k.1 = 0 ∧ polyOfList L k = apexPt n ∧
        polyOfList L (finRotate L.length k) = parabolaPt (p[0]'(by omega))) ∨
      (k.1 = p.length ∧ polyOfList L k = parabolaPt (p[p.length - 1]'(by omega)) ∧
        polyOfList L (finRotate L.length k) = apexPt n) ∨
      (∃ (i : ℕ) (hi : i + 1 < p.length), k.1 = i + 1 ∧
        polyOfList L k = parabolaPt (p[i]'(by omega)) ∧
        polyOfList L (finRotate L.length k) = parabolaPt (p[i + 1]'hi)) := by
    intro k
    have hr : (finRotate L.length k).1 = (k.1 + 1) % L.length := finRotate_val_eq k
    by_cases hk0 : k.1 = 0
    · left; refine ⟨hk0, ?_, ?_⟩
      · simp only [polyOfList_apply, hk0, L, List.getElem_cons_zero]
      · simp only [polyOfList_apply, hr, hk0, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : 1 < L.length), L, List.getElem_cons_succ, List.getElem_map]
    · by_cases hklast : k.1 = p.length
      · right; left; refine ⟨hklast, ?_, ?_⟩
        · simp only [polyOfList_apply, L]
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.1 ≠ 0)
          simp only [hm, List.getElem_cons_succ, List.getElem_map]
          congr 2; omega
        · simp only [polyOfList_apply, hr, show k.1 + 1 = L.length by omega, Nat.mod_self, L,
            List.getElem_cons_zero]
      · right; right; refine ⟨k.1 - 1, by omega, by omega, ?_, ?_⟩
        · simp only [polyOfList_apply, L]
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          simp only [hm, List.getElem_cons_succ, List.getElem_map]; congr 2
        · simp only [polyOfList_apply, hr, Nat.mod_eq_of_lt (by omega : k.1 + 1 < L.length), L,
            List.getElem_cons_succ, List.getElem_map]; congr 2; omega
  have hopen_apex : ∀ u < n - 1,
      Disjoint (openSegment ℝ (apexPt n) (parabolaPt u))
        (pseudotriangleSet n : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro u hu; rw [Set.disjoint_left]; intro z hz hzS
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hzS) with rfl | hzP
    · exact left_notMem_openSegment_of_ne (apexPt_ne_parabolaPt (by omega) u) hz
    · obtain ⟨v, hv, rfl⟩ := mem_parabolaSet_iff.mp hzP
      by_cases hvu : v = u
      · subst hvu; exact right_notMem_openSegment_of_ne (apexPt_ne_parabolaPt (by omega) v) hz
      · rcases hz with ⟨t₁, t₂, _, _, hsum, hcomb⟩
        have h0 : orient2D (apexPt n) (parabolaPt u) (parabolaPt v) = 0 := by
          rw [← hcomb, orient2D_combo _ _ _ _ hsum, orient2D_self_outer, orient2D_self_right]; ring
        exact orient2D_apexPt_parabolaPt_ne_zero hn hu hv (Ne.symm hvu) h0
  have hL_open : ∀ k : Fin L.length,
      Disjoint (openSegment ℝ (polyOfList L k) (polyOfList L (finRotate L.length k)))
        (pseudotriangleSet n : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro k
    rcases hL_edge k with ⟨_, ha, hb⟩ | ⟨_, ha, hb⟩ | ⟨i, hi, _, ha, hb⟩
    · rw [ha, hb]; exact hopen_apex _ (hp_lt _ (List.getElem_mem _))
    · rw [ha, hb, openSegment_symm]; exact hopen_apex _ (hp_lt _ (List.getElem_mem _))
    · rw [ha, hb, Set.disjoint_left]; intro z hz hzS
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hzS) with rfl | hzP
      · rcases hz with ⟨t₁, t₂, ht₁, ht₂, _, hcomb⟩
        have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hcomb
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, parabolaPt_apply_one,
          apexPt_apply_one] at h1
        have hnn : 0 ≤ t₁ * ((p[i]'(by omega) : ℕ) : ℝ) ^ 2 +
            t₂ * ((p[i + 1]'hi : ℕ) : ℝ) ^ 2 := by positivity
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        nlinarith
      · obtain ⟨c, _, rfl⟩ := mem_parabolaSet_iff.mp hzP
        have hne : p[i]'(by omega) ≠ p[i + 1]'hi := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hp_nd).mp h; omega
        exact parabolaPt_notMem_openSegment hne hz
  have hL_simp : IsSimplePolygonList L := by
    refine isSimplePolygonList_of_segmentsNoncrossing hL_len3 hL_nd fun k₁ k₂ hk12 ↦ ?_
    have htwo_apex : ∀ {u v : ℕ}, u < n - 1 → v < n - 1 → u ≠ v →
        SegmentsNoncrossing (apexPt n) (parabolaPt u) (apexPt n) (parabolaPt v) := by
      intro u v hu hv huv; rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
      have hz0 : orient2D (apexPt n) (parabolaPt u) z = 0 := by
        rcases hz1 with ⟨t₁, t₂, _, _, hsum, rfl⟩
        rw [orient2D_combo _ _ _ _ hsum, orient2D_self_outer, orient2D_self_right]; ring
      rcases hz2 with ⟨t₁, t₂, _, _, hsum, rfl⟩
      rw [orient2D_combo _ _ _ _ hsum, orient2D_self_outer, mul_zero, zero_add] at hz0
      have ht2_0 : t₂ = 0 :=
        (mul_eq_zero.mp hz0).resolve_right (orient2D_apexPt_parabolaPt_ne_zero hn hu hv huv)
      have ht1_1 : t₁ = 1 := by linarith
      simp [ht1_1, ht2_0]
    have h0_ne_last : p[0]'(by omega) ≠ p[p.length - 1]'(by omega) := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hp_nd).mp h; omega
    rcases hL_edge k₁ with ⟨h1, ha1, hb1⟩ | ⟨h1, ha1, hb1⟩ | ⟨i₁, hi₁, h1, ha1, hb1⟩ <;>
    rcases hL_edge k₂ with ⟨h2, ha2, hb2⟩ | ⟨h2, ha2, hb2⟩ | ⟨i₂, hi₂, h2, ha2, hb2⟩
    · exact False.elim (hk12 (Fin.ext (by omega)))
    · rw [ha1, hb1, ha2, hb2]
      exact (htwo_apex (hp_lt _ (List.getElem_mem _)) (hp_lt _ (List.getElem_mem _))
        h0_ne_last).swap_right
    · rw [ha1, hb1, ha2, hb2]
      exact segmentsNoncrossing_apex_parabola hn (hp_lt _ (List.getElem_mem _))
        (hp_lt _ (List.getElem_mem _)) (hp_lt _ (List.getElem_mem _))
        (fun h ↦ by have := (List.Nodup.getElem_inj_iff hp_nd).mp h; omega)
    · rw [ha1, hb1, ha2, hb2]
      exact (htwo_apex (hp_lt _ (List.getElem_mem _)) (hp_lt _ (List.getElem_mem _))
        h0_ne_last).symm.swap_left
    · exact False.elim (hk12 (Fin.ext (by omega)))
    · rw [ha1, hb1, ha2, hb2]
      exact (segmentsNoncrossing_apex_parabola hn (hp_lt _ (List.getElem_mem _))
        (hp_lt _ (List.getElem_mem _)) (hp_lt _ (List.getElem_mem _))
        (fun h ↦ by have := (List.Nodup.getElem_inj_iff hp_nd).mp h; omega)).swap_left
    · rw [ha1, hb1, ha2, hb2]
      exact (segmentsNoncrossing_apex_parabola hn (hp_lt _ (List.getElem_mem _))
        (hp_lt _ (List.getElem_mem _)) (hp_lt _ (List.getElem_mem _))
        (fun h ↦ by have := (List.Nodup.getElem_inj_iff hp_nd).mp h; omega)).symm
    · rw [ha1, hb1, ha2, hb2]
      exact (segmentsNoncrossing_apex_parabola hn (hp_lt _ (List.getElem_mem _))
        (hp_lt _ (List.getElem_mem _)) (hp_lt _ (List.getElem_mem _))
        (fun h ↦ by have := (List.Nodup.getElem_inj_iff hp_nd).mp h; omega)).symm.swap_right
    · rw [ha1, hb1, ha2, hb2]
      exact hp_seg i₁ i₂ hi₁ hi₂ (by intro he; apply hk12; exact Fin.ext (by omega))
  exact isSimplePolygonSeq_iff.mpr
    ⟨hL_len3, hL_nd, hL_mem, (isSimplePolygonList_iff.mp hL_simp).2.2, hL_open⟩

/-- Any omitted parabola point `parabolaPt k` strictly between the two apex neighbors
`p[0] < k < p[last]` lies in `polygonFilledHull (apexPt n :: p.map parabolaPt)`. -/
theorem parabolaPt_mem_polygonFilledHull_apex_cons {n : ℕ} (hn : 4 ≤ n) {T : Finset ℕ}
    (hT_sub : T ⊆ Finset.range (n - 1)) (hT2 : 2 ≤ T.card) {p : List ℕ}
    (hp : isParabolaHamPath T p)
    (hord_end : p[0]'(by
      have h := isParabolaHamPath_iff.mp hp
      have := List.toFinset_card_of_nodup h.1; rw [h.2.1] at this; omega) <
      p[p.length - 1]'(by
        have h := isParabolaHamPath_iff.mp hp
        have := List.toFinset_card_of_nodup h.1; rw [h.2.1] at this; omega))
    {k : ℕ} (hk_lt : k < n - 1)
    (hk1 : p[0]'(by
      have h := isParabolaHamPath_iff.mp hp
      have := List.toFinset_card_of_nodup h.1; rw [h.2.1] at this; omega) < k)
    (hk2 : k < p[p.length - 1]'(by
      have h := isParabolaHamPath_iff.mp hp
      have := List.toFinset_card_of_nodup h.1; rw [h.2.1] at this; omega)) :
    parabolaPt k ∈ polygonFilledHull (apexPt n :: p.map parabolaPt) := by
  let L := apexPt n :: p.map parabolaPt
  rcases isParabolaHamPath_iff.mp hp with ⟨hp_nd, hp_tf, hp_seg⟩
  have hp_len : p.length = T.card := by rw [← hp_tf, List.toFinset_card_of_nodup hp_nd]
  have hL_simp := isSimplePolygonSeq_apex_cons hn hT_sub hT2 hp
  have hL_list : IsSimplePolygonList L := hL_simp.toSimplePolygonList
  have hL_len : L.length = p.length + 1 := by simp [L]
  let i₁ := p[0]'(by omega)
  let i₂ := p[p.length - 1]'(by omega)
  have hi₁_lt : i₁ < n - 1 :=
    Finset.mem_range.mp (hT_sub (hp_tf ▸ List.mem_toFinset.mpr (List.getElem_mem _)))
  have hi₂_lt : i₂ < n - 1 :=
    Finset.mem_range.mp (hT_sub (hp_tf ▸ List.mem_toFinset.mpr (List.getElem_mem _)))
  by_cases hkT : k ∈ T
  · have hmemL : parabolaPt k ∈ L := List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_toFinset.mp (hp_tf.symm ▸ hkT)))
    obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmemL
    have hbd : parabolaPt k ∈ (polyOfList L).boundary ℝ := by
      simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment]
      exact ⟨⟨idx, hidx⟩, by rw [polyOfList_apply, hidx_eq]; exact left_mem_segment ℝ _ _⟩
    exact mem_polygonFilledHull_iff.mpr (TauCeti.subset_filledHull ⟨_, hbd, rfl⟩)
  · have hbd_neg : ∀ z ∈ (polyOfList L).boundary ℝ, z 1 < 0 →
        z ∈ segment ℝ (apexPt n) (parabolaPt i₁) ∨ z ∈ segment ℝ (apexPt n) (parabolaPt i₂) := by
      intro z hz hz1
      simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment] at hz
      obtain ⟨idx, hseg⟩ := hz
      have hr : (finRotate L.length idx).1 = (idx.1 + 1) % L.length := finRotate_val_eq idx
      by_cases h0 : idx.1 = 0
      · left
        have ha : polyOfList L idx = apexPt n := by
          simp only [polyOfList_apply, h0, L, List.getElem_cons_zero]
        have hb : polyOfList L (finRotate L.length idx) = parabolaPt i₁ := by
          simp only [polyOfList_apply, hr, h0, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : 1 < L.length), L, List.getElem_cons_succ, List.getElem_map]
          rfl
        rwa [ha, hb] at hseg
      · by_cases hlast : idx.1 = p.length
        · right
          have ha : polyOfList L idx = parabolaPt i₂ := by
            simp only [polyOfList_apply, L]
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
            simp only [hm, List.getElem_cons_succ, List.getElem_map]
            congr 2; omega
          have hb : polyOfList L (finRotate L.length idx) = apexPt n := by
            simp only [polyOfList_apply, hr, show idx.1 + 1 = L.length by omega, Nat.mod_self, L,
              List.getElem_cons_zero]
          rw [ha, hb, segment_symm] at hseg; exact hseg
        · exfalso
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
          have hm_lt : m < p.length := by have := idx.isLt; omega
          have hm1_lt : m + 1 < p.length := by have := idx.isLt; omega
          have ha : polyOfList L idx = parabolaPt (p[m]'hm_lt) := by
            simp only [polyOfList_apply, L, hm, List.getElem_cons_succ, List.getElem_map]
          have hr' : (finRotate L.length idx).1 = m + 2 := by
            rw [hr, Nat.mod_eq_of_lt (by omega)]; omega
          have hb : polyOfList L (finRotate L.length idx) = parabolaPt (p[m + 1]'hm1_lt) := by
            simp only [polyOfList_apply, hr', L, List.getElem_cons_succ, List.getElem_map]
          rw [ha, hb] at hseg
          rcases hseg with ⟨t₁, t₂, ht₁, ht₂, _, rfl⟩
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, parabolaPt_apply_one] at hz1
          have hnn : 0 ≤ t₁ * ((p[m]'hm_lt : ℕ) : ℝ) ^ 2 +
              t₂ * ((p[m + 1]'hm1_lt : ℕ) : ℝ) ^ 2 := by positivity
          linarith
    let W : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z | z 1 < 0 ∧ orient2D (apexPt n) (parabolaPt i₁) z < 0 ∧
        0 < orient2D (apexPt n) (parabolaPt i₂) z}
    have hW_conv : Convex ℝ W := by
      intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
      refine ⟨?_, ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le ht₁ with rfl | ht1p
        · have ht2 : t₂ = 1 := by linarith
          subst ht2; simpa using hy.1
        · nlinarith [hx.1, hy.1]
      · rw [orient2D_combo _ _ _ _ hsum]
        rcases eq_or_lt_of_le ht₁ with rfl | ht1p
        · have ht2 : t₂ = 1 := by linarith
          subst ht2; simpa using hy.2.1
        · nlinarith [hx.2.1, hy.2.1]
      · rw [orient2D_combo _ _ _ _ hsum]
        rcases eq_or_lt_of_le ht₁ with rfl | ht1p
        · have ht2 : t₂ = 1 := by linarith
          subst ht2; simpa using hy.2.2
        · nlinarith [hx.2.2, hy.2.2]
    have hW_disj : Disjoint W ((polyOfList L).boundary ℝ) := by
      rw [Set.disjoint_left]; intro z hzW hzB
      rcases hbd_neg z hzB hzW.1 with h1 | h2
      · rcases h1 with ⟨t₁, t₂, _, _, hsum, rfl⟩
        have h0 : orient2D (apexPt n) (parabolaPt i₁) (t₁ • apexPt n + t₂ • parabolaPt i₁) = 0 := by
          rw [orient2D_combo _ _ _ _ hsum, orient2D_self_outer, orient2D_self_right]; ring
        linarith [hzW.2.1]
      · rcases h2 with ⟨t₁, t₂, _, _, hsum, rfl⟩
        have h0 : orient2D (apexPt n) (parabolaPt i₂) (t₁ • apexPt n + t₂ • parabolaPt i₂) = 0 := by
          rw [orient2D_combo _ _ _ _ hsum, orient2D_self_outer, orient2D_self_right]; ring
        linarith [hzW.2.2]
    let q₁ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • apexPt n + (1 / 2 : ℝ) • parabolaPt i₁
    have hq₁_bd : q₁ ∈ (polyOfList L).boundary ℝ := by
      simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment]
      refine ⟨⟨0, by omega⟩, ?_⟩
      have ha : polyOfList L ⟨0, by omega⟩ = apexPt n := by rw [polyOfList_apply]; rfl
      have hb : polyOfList L (finRotate L.length ⟨0, by omega⟩) = parabolaPt i₁ := by
        have hr : (finRotate L.length ⟨0, by omega⟩).1 = 1 := by
          rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
        simp only [polyOfList_apply, hr, L, List.getElem_cons_succ, List.getElem_map]; rfl
      rw [ha, hb]
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    let U_nbhd : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z | z 1 < 0 ∧ 0 < orient2D (apexPt n) (parabolaPt i₂) z}
    have hU_open : IsOpen U_nbhd := by
      have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
        PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
      have hc2 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
          orient2D (apexPt n) (parabolaPt i₂) z) := by
        have heq : (fun z ↦ orient2D (apexPt n) (parabolaPt i₂) z) =
            fun z ↦ (parabolaPt i₂ 0 - apexPt n 0) * (z 1 - apexPt n 1) -
              (parabolaPt i₂ 1 - apexPt n 1) * (z 0 - apexPt n 0) :=
          funext fun z ↦ orient2D_eq _ _ z
        rw [heq]; fun_prop
      exact (isOpen_lt hc1 continuous_const).inter (isOpen_lt continuous_const hc2)
    have hq₁_U : q₁ ∈ U_nbhd := by
      refine ⟨?_, ?_⟩
      · simp only [q₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, apexPt_apply_one,
          parabolaPt_apply_one]
        have hi1r : (i₁ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : i₁ < n)
        nlinarith [Nat.cast_nonneg (α := ℝ) i₁]
      · dsimp only [q₁]
        rw [orient2D_combo _ _ _ _ (by norm_num), orient2D_self_outer, mul_zero, zero_add,
          orient2D_swap_bc]
        linarith [orient2D_apexPt_parabolaPt_neg hn hord_end hi₂_lt]
    have hex_w : ∃ w ∈ U_nbhd, w ∈ polygonInterior L := by
      have hJ := hL_list.isJordanCurve_boundary
      have hfr := hJ.frontier_filledHull_sdiff
      have hq_cl : toComplex q₁ ∈
          closure (TauCeti.filledHull (toComplex '' (polyOfList L).boundary ℝ) \
            (toComplex '' (polyOfList L).boundary ℝ)) :=
        (hfr.symm ▸ Set.mem_image_of_mem toComplex hq₁_bd).1
      rw [← image_toComplex_polygonInterior] at hq_cl
      have hopen_img : IsOpen (toComplex '' U_nbhd) := by
        have heq : toComplex '' U_nbhd = toComplex.symm ⁻¹' U_nbhd := by
          ext z; simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨x, hx, hxz⟩ ↦ by rw [← hxz, toComplex.symm_apply_apply]; exact hx,
            fun hz ↦ ⟨toComplex.symm z, hz, toComplex.apply_symm_apply z⟩⟩
        rw [heq]; exact hU_open.preimage toComplex.symm.continuous
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hq_cl (toComplex '' U_nbhd) hopen_img
        (Set.mem_image_of_mem toComplex hq₁_U)
      obtain ⟨w, hwU, rfl⟩ := hz1
      obtain ⟨w', hwI, heq⟩ := hz2
      exact ⟨w, hwU, toComplex.injective heq ▸ hwI⟩
    obtain ⟨w, hwU, hwI⟩ := hex_w
    rcases mem_polygonInterior_iff.mp hwI with ⟨hwI_fh, hwI_notB⟩
    have hwW : w ∈ W := by
      refine ⟨hwU.1, ?_, hwU.2⟩
      by_contra hge; push Not at hge
      have hray : ∀ t : ℝ, 0 ≤ t →
          (w - t • (!₂[(1 : ℝ), 0])) ∉ (polyOfList L).boundary ℝ := by
        intro t ht hbd
        have hy_neg : (w - t • (!₂[(1 : ℝ), 0])) 1 < 0 := by
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
            Matrix.cons_val_zero, mul_zero, sub_zero]; exact hwU.1
        rcases hbd_neg _ hbd hy_neg with hseg1 | hseg2
        · rcases eq_or_lt_of_le ht with rfl | ht_pos
          · simp only [zero_smul, sub_zero] at hbd; exact hwI_notB hbd
          · have hor_t : orient2D (apexPt n) (parabolaPt i₁) (w - t • (!₂[(1 : ℝ), 0])) =
                orient2D (apexPt n) (parabolaPt i₁) w + t * ((i₁ : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
              rw [orient2D_eq, orient2D_eq, apexPt_apply_zero, apexPt_apply_one,
                parabolaPt_apply_zero, parabolaPt_apply_one]
              simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
                Matrix.cons_val_one]; ring
            have hseg0 : orient2D (apexPt n) (parabolaPt i₁)
                (w - t • (!₂[(1 : ℝ), 0])) = 0 := by
              rcases hseg1 with ⟨a, b, _, _, hsum, hcomb⟩
              rw [← hcomb, orient2D_combo _ _ _ _ hsum, orient2D_self_outer,
                orient2D_self_right]; ring
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hpos_sq : (0 : ℝ) < (i₁ : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
            nlinarith
        · have hor_t : orient2D (apexPt n) (parabolaPt i₂) (w - t • (!₂[(1 : ℝ), 0])) =
              orient2D (apexPt n) (parabolaPt i₂) w + t * ((i₂ : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
            rw [orient2D_eq, orient2D_eq, apexPt_apply_zero, apexPt_apply_one,
              parabolaPt_apply_zero, parabolaPt_apply_one]
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
              Matrix.cons_val_one]; ring
          have hseg0 : orient2D (apexPt n) (parabolaPt i₂)
              (w - t • (!₂[(1 : ℝ), 0])) = 0 := by
            rcases hseg2 with ⟨a, b, _, _, hsum, hcomb⟩
            rw [← hcomb, orient2D_combo _ _ _ _ hsum, orient2D_self_outer,
              orient2D_self_right]; ring
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hpos_sq : (0 : ℝ) < (i₂ : ℝ) ^ 2 + (n : ℝ) ^ 2 := by positivity
          nlinarith [hwU.2]
      let ray : Set ℂ :=
        (fun t : ℝ ↦ toComplex (w - t • (!₂[(1 : ℝ), 0]))) '' Set.Ici (0 : ℝ)
      have hray_pre : IsPreconnected ray :=
        isPreconnected_Ici.image _ (by
          have hc : Continuous (fun t : ℝ ↦ w - t • (!₂[(1 : ℝ), 0])) := by fun_prop
          exact (toComplex.continuous.comp hc).continuousOn)
      have hray_sub : ray ⊆ (toComplex '' (polyOfList L).boundary ℝ)ᶜ := by
        rintro _ ⟨t, ht, rfl⟩ ⟨q, hq, heq⟩; exact hray t ht (toComplex.injective heq ▸ hq)
      have hray_cc : ray ⊆ connectedComponentIn (toComplex '' (polyOfList L).boundary ℝ)ᶜ
          (toComplex w) :=
        hray_pre.subset_connectedComponentIn ⟨0, le_rfl, by simp⟩ hray_sub
      have hbdd : Bornology.IsBounded ray :=
        (TauCeti.mem_filledHull_iff.mp (mem_polygonFilledHull_iff.mp hwI_fh)).subset hray_cc
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall (toComplex w)
      have hmem_R := hR ⟨max R 0 + 1, Set.mem_Ici.mpr (by positivity), rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub] at hmem_R
      have hnorm : ‖toComplex (w - (max R 0 + 1) • (!₂[(1 : ℝ), 0]) - w)‖ =
          max R 0 + 1 := by
        rw [sub_sub_cancel_left, map_neg, norm_neg, toComplex.norm_map, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have he1 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
        rw [he1, mul_one]
      rw [hnorm] at hmem_R; linarith [le_max_left R 0]
    have hW_sub : W ⊆ polygonFilledHull L := by
      have hpre : IsPreconnected (toComplex '' W) :=
        hW_conv.isPreconnected.image _ toComplex.continuous.continuousOn
      have hdisjC : Disjoint (toComplex '' W) (toComplex '' (polyOfList L).boundary ℝ) :=
        Set.disjoint_image_of_injective toComplex.injective hW_disj
      have hne_inter : ((toComplex '' W) ∩
          TauCeti.filledHull (toComplex '' (polyOfList L).boundary ℝ)).Nonempty :=
        ⟨toComplex w, Set.mem_image_of_mem _ hwW, mem_polygonFilledHull_iff.mp hwI_fh⟩
      intro x hxW
      exact mem_polygonFilledHull_iff.mpr
        (hpre.subset_filledHull hdisjC hne_inter (Set.mem_image_of_mem _ hxW))
    let q_k : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • apexPt n + (1 / 2 : ℝ) • parabolaPt k
    have hqk_W : q_k ∈ W := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [q_k, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, apexPt_apply_one,
          parabolaPt_apply_one]
        have hkr : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      · dsimp only [q_k]
        rw [orient2D_combo _ _ _ _ (by norm_num), orient2D_self_outer, mul_zero, zero_add]
        linarith [orient2D_apexPt_parabolaPt_neg hn hk1 hk_lt]
      · dsimp only [q_k]
        rw [orient2D_combo _ _ _ _ (by norm_num), orient2D_self_outer, mul_zero, zero_add,
          orient2D_swap_bc]
        linarith [orient2D_apexPt_parabolaPt_neg hn hk2 hi₂_lt]
    have hop_disj : Disjoint (openSegment ℝ (apexPt n) (parabolaPt k))
        ((polyOfList L).boundary ℝ) := by
      rw [Set.disjoint_left]; intro z hz_op hzB
      simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment] at hzB
      obtain ⟨idx, hseg⟩ := hzB
      have hr : (finRotate L.length idx).1 = (idx.1 + 1) % L.length := finRotate_val_eq idx
      by_cases h0 : idx.1 = 0
      · have ha : polyOfList L idx = apexPt n := by
          simp only [polyOfList_apply, h0, L, List.getElem_cons_zero]
        have hb : polyOfList L (finRotate L.length idx) = parabolaPt i₁ := by
          simp only [polyOfList_apply, hr, h0, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : 1 < L.length), L, List.getElem_cons_succ, List.getElem_map]
          rfl
        rw [ha, hb] at hseg
        have hz0 : orient2D (apexPt n) (parabolaPt i₁) z = 0 := by
          rcases hseg with ⟨a, b, _, _, hsum, rfl⟩
          rw [orient2D_combo _ _ _ _ hsum, orient2D_self_outer, orient2D_self_right]; ring
        rcases hz_op with ⟨a, b, _, hb_pos, hsum, rfl⟩
        rw [orient2D_combo _ _ _ _ hsum, orient2D_self_outer, mul_zero, zero_add] at hz0
        have := orient2D_apexPt_parabolaPt_neg hn hk1 hk_lt; nlinarith
      · by_cases hlast : idx.1 = p.length
        · have ha : polyOfList L idx = parabolaPt i₂ := by
            simp only [polyOfList_apply, L]
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
            simp only [hm, List.getElem_cons_succ, List.getElem_map]; congr 2; omega
          have hb : polyOfList L (finRotate L.length idx) = apexPt n := by
            simp only [polyOfList_apply, hr, show idx.1 + 1 = L.length by omega, Nat.mod_self, L,
              List.getElem_cons_zero]
          rw [ha, hb] at hseg
          have hz0 : orient2D (apexPt n) (parabolaPt i₂) z = 0 := by
            rcases hseg with ⟨a, b, _, _, hsum, rfl⟩
            rw [orient2D_combo _ _ _ _ hsum, orient2D_self_outer, orient2D_self_right]; ring
          rcases hz_op with ⟨a, b, _, hb_pos, hsum, rfl⟩
          rw [orient2D_combo _ _ _ _ hsum, orient2D_self_outer, mul_zero, zero_add,
            orient2D_swap_bc] at hz0
          have := orient2D_apexPt_parabolaPt_neg hn hk2 hi₂_lt; nlinarith
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
          have hm_lt : m < p.length := by have := idx.isLt; omega
          have hm1_lt : m + 1 < p.length := by have := idx.isLt; omega
          have ha : polyOfList L idx = parabolaPt (p[m]'hm_lt) := by
            simp only [polyOfList_apply, L, hm, List.getElem_cons_succ, List.getElem_map]
          have hr' : (finRotate L.length idx).1 = m + 2 := by
            rw [hr, Nat.mod_eq_of_lt (by omega)]; omega
          have hb : polyOfList L (finRotate L.length idx) = parabolaPt (p[m + 1]'hm1_lt) := by
            simp only [polyOfList_apply, hr', L, List.getElem_cons_succ, List.getElem_map]
          rw [ha, hb] at hseg
          have hpm_T : p[m]'hm_lt ∈ T := by
            rw [← hp_tf]; exact List.mem_toFinset.mpr (List.getElem_mem hm_lt)
          have hpm1_T : p[m + 1]'hm1_lt ∈ T := by
            rw [← hp_tf]; exact List.mem_toFinset.mpr (List.getElem_mem hm1_lt)
          have hne_m : p[m]'hm_lt ≠ p[m + 1]'hm1_lt := fun h ↦ by
            have := (List.Nodup.getElem_inj_iff hp_nd).mp h; omega
          exact Set.disjoint_left.mp
            (disjoint_segment_apex_parabola hn hk_lt (Finset.mem_range.mp (hT_sub hpm_T))
              (Finset.mem_range.mp (hT_sub hpm1_T)) (fun h ↦ hkT (h ▸ hpm_T))
              (fun h ↦ hkT (h ▸ hpm1_T)) hne_m)
            (openSegment_subset_segment ℝ _ _ hz_op) hseg
    have hop_sub : openSegment ℝ (apexPt n) (parabolaPt k) ⊆ polygonFilledHull L := by
      have hpre : IsPreconnected (toComplex '' openSegment ℝ (apexPt n) (parabolaPt k)) :=
        (convex_openSegment (apexPt n) (parabolaPt k)).isPreconnected.image _
          toComplex.continuous.continuousOn
      have hdisjC := Set.disjoint_image_of_injective toComplex.injective hop_disj
      have hne_inter : ((toComplex '' openSegment ℝ (apexPt n) (parabolaPt k)) ∩
          TauCeti.filledHull (toComplex '' (polyOfList L).boundary ℝ)).Nonempty :=
        ⟨toComplex q_k, Set.mem_image_of_mem _
          ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩,
          mem_polygonFilledHull_iff.mp (hW_sub hqk_W)⟩
      intro x hx
      exact mem_polygonFilledHull_iff.mpr
        (hpre.subset_filledHull hdisjC hne_inter (Set.mem_image_of_mem _ hx))
    have hclosed : IsClosed (polygonFilledHull L) := by
      have hJ := hL_list.isJordanCurve_boundary
      have hcC : IsClosed (TauCeti.filledHull (toComplex '' (polyOfList L).boundary ℝ)) :=
        hJ.isClosed.isClosed_filledHull
      have heq : polygonFilledHull L =
          toComplex ⁻¹' TauCeti.filledHull (toComplex '' (polyOfList L).boundary ℝ) := by
        ext z; exact mem_polygonFilledHull_iff
      rw [heq]; exact hcC.preimage toComplex.continuous
    have hck_cl : parabolaPt k ∈ closure (openSegment ℝ (apexPt n) (parabolaPt k)) := by
      rw [closure_openSegment]; exact right_mem_segment ℝ _ _
    exact hclosed.closure_subset_iff.mpr hop_sub hck_cl

/-! ### 2. Exact Polygonalization Count of `pseudotriangleSet n` -/

/-- Exact count of polygonalizations of `pseudotriangleSet n` (`4 ≤ n`):
`#poly(pseudotriangleSet n) = (n - 1) * 2 ^ (n - 4)` (Section 5, L610). -/
theorem numPolygonalizations_pseudotriangleSet {n : ℕ} (hn : 4 ≤ n) :
    numPolygonalizations (pseudotriangleSet n) = (n - 1) * 2 ^ (n - 4) := by
  classical
  have hham_eq : numNoncrossingHamPaths (parabolaSet (n - 1)) = (n - 1) * 2 ^ (n - 4) := by
    have h := numNoncrossingHamPaths_parabolaSet (show 3 ≤ n - 1 by omega)
    simpa [show n - 1 - 3 = n - 4 by omega] using h
  rw [← hham_eq, numPolygonalizations_eq, numNoncrossingHamPaths_eq]
  have hrange_ne : (Finset.range (n - 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hham_to_poly : ∀ (L : List (EuclideanSpace ℝ (Fin 2))),
      IsHamiltonianPathSeq (parabolaSet (n - 1)) L →
      IsPolygonalizationSeq (pseudotriangleSet n) (apexPt n :: L) := by
    intro L hL
    have hsub : ∀ p ∈ L, p ∈ parabolaSet (n - 1) :=
      (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp hL).2.1).2.1
    have hex_p : ∃ p : List ℕ, L = p.map parabolaPt := by
      clear hL
      induction L with
      | nil => exact ⟨[], rfl⟩
      | cons q tl ih =>
          obtain ⟨k, _, rfl⟩ := mem_parabolaSet_iff.mp (hsub q (by simp))
          obtain ⟨p', hp'⟩ := ih (fun x hx ↦ hsub x (by simp [hx]))
          exact ⟨k :: p', by simp [hp']⟩
    obtain ⟨p, rfl⟩ := hex_p
    rw [parabolaSet_eq] at hL
    have hp := (isHamiltonianPathSeq_map_parabolaPt_iff hrange_ne p).mp hL
    have hsimp := isSimplePolygonSeq_apex_cons hn Finset.Subset.rfl (by simp; omega) hp
    have hlen : (apexPt n :: p.map parabolaPt).length = (pseudotriangleSet n).card := by
      have hhp := isParabolaHamPath_iff.mp hp
      rw [card_pseudotriangleSet (by omega), List.length_cons, List.length_map,
        ← List.toFinset_card_of_nodup hhp.1, hhp.2.1, Finset.card_range]; omega
    exact isPolygonalizationSeq_of_isSimplePolygonSeq hsimp hlen
  let f : NoncrossingHamPath (parabolaSet (n - 1)) → Polygonalization (pseudotriangleSet n) :=
    fun P ↦
      let h := P.1.exists_rep
      let L := h.choose
      let hne := h.choose_spec.choose
      let hnc := h.choose_spec.choose_spec.choose
      let hP := h.choose_spec.choose_spec.choose_spec
      have hlen : L.length = (parabolaSet (n - 1)).card := by
        have := P.2; rwa [hP, NoncrossingPath.length_mk] at this
      have hpoly := hham_to_poly L (isHamiltonianPathSeq_iff.mpr ⟨hne, hnc, hlen⟩)
      ⟨SurroundingPolygon.mk (apexPt n :: L) (isPolygonalizationSeq_iff.mp hpoly).1,
        (SurroundingPolygon.length_mk _ _).trans (isPolygonalizationSeq_iff.mp hpoly).2⟩
  have hf_inj : Function.Injective f := by
    intro P₁ P₂ hEq
    have h1 := P₁.1.exists_rep
    have h2 := P₂.1.exists_rep
    let L₁ := h1.choose; let L₂ := h2.choose
    have hrot_or := (SurroundingPolygon.mk_eq_mk_iff _ _).mp (congrArg Subtype.val hEq)
    have hA_not1 : apexPt n ∉ L₁ := fun hm ↦ by
      have hsub := (isNoncrossingPathSeq_iff.mp h1.choose_spec.choose_spec.choose).2.1 _ hm
      obtain ⟨k, _, hk⟩ := mem_parabolaSet_iff.mp hsub
      exact apexPt_ne_parabolaPt (by omega) k hk.symm
    have hA_not2 : apexPt n ∉ L₂ := fun hm ↦ by
      have hsub := (isNoncrossingPathSeq_iff.mp h2.choose_spec.choose_spec.choose).2.1 _ hm
      obtain ⟨k, _, hk⟩ := mem_parabolaSet_iff.mp hsub
      exact apexPt_ne_parabolaPt (by omega) k hk.symm
    have hrot_head : ∀ {a b : List (EuclideanSpace ℝ (Fin 2))},
        apexPt n ∉ a → apexPt n ∉ b → (apexPt n :: a).IsRotated (apexPt n :: b) → a = b := by
      intro a b ha hb ⟨d, hd⟩
      have h0 : (apexPt n :: a)[d % (apexPt n :: a).length]'(Nat.mod_lt _ (by simp)) =
          apexPt n := by
        have := congrArg (fun l ↦ l[0]?) hd
        rw [List.getElem?_eq_getElem (by rw [List.length_rotate]; simp),
          List.getElem?_eq_getElem (by simp), List.getElem_rotate, Nat.zero_add,
          List.getElem_cons_zero, Option.some.injEq] at this
        exact this
      have hd0 : d % (apexPt n :: a).length = 0 := by
        by_contra hne
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have hlt : d % (apexPt n :: a).length < (apexPt n :: a).length := Nat.mod_lt _ (by simp)
        have h0' : (apexPt n :: a)[m.succ]'(by omega) = apexPt n := by simpa only [hm] using h0
        simp only [List.getElem_cons_succ] at h0'
        simp only [List.length_cons] at hlt hm
        exact ha (h0' ▸ List.getElem_mem (by omega))
      rw [← List.rotate_mod, hd0, List.rotate_zero] at hd
      exact (List.cons.inj hd).2
    have hrel : L₁ = L₂ ∨ L₁ = L₂.reverse := by
      rcases hrot_or with h | hrev
      · exact Or.inl (hrot_head hA_not1 hA_not2 h)
      · right
        have hrot_rev : (apexPt n :: L₂).reverse.IsRotated (apexPt n :: L₂.reverse) := by
          rw [List.reverse_cons]
          exact ⟨L₂.reverse.length, by rw [List.rotate_append_length_eq]; rfl⟩
        exact hrot_head hA_not1 (by simpa using hA_not2) (hrev.trans hrot_rev)
    apply Subtype.ext
    rw [h1.choose_spec.choose_spec.choose_spec, h2.choose_spec.choose_spec.choose_spec]
    exact (NoncrossingPath.mk_eq_mk_iff _ _ _ _).mpr hrel
  have hf_surj : Function.Surjective f := by
    intro Q
    obtain ⟨L, hL, hQ_eq⟩ := Polygonalization.exists_rep Q
    rcases isPolygonalizationSeq_iff.mp hL with ⟨hsurr, hL_len⟩
    rcases isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hsurr).1 with
      ⟨hL3, hL_nd, hL_mem, hL_sr, hL_open⟩
    have hL_tf : L.toFinset = pseudotriangleSet n := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ hL_mem x (List.mem_toFinset.mp hx))
      (by rw [List.toFinset_card_of_nodup hL_nd, hL_len])
    have hA_mem : apexPt n ∈ L :=
      List.mem_toFinset.mp (hL_tf.symm ▸ Finset.mem_insert_self _ _)
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hA_mem
    let L' := L.rotate k
    have hL'_poly : IsPolygonalizationSeq (pseudotriangleSet n) L' :=
      isPolygonalizationSeq_rotate hL k
    have hL'_head : L'.head? = some (apexPt n) := by
      have hne' : L' ≠ [] := by
        intro h; have := congrArg List.length h
        dsimp only [L'] at this; rw [List.length_rotate, List.length_nil] at this; omega
      rw [List.head?_eq_some_head hne', List.head_eq_getElem, Option.some.injEq]
      simp only [L', List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hk]; exact hkeq
    cases hL'eq : L' with
    | nil => simp [hL'eq] at hL'_head
    | cons a tl =>
        simp only [hL'eq, List.head?_cons, Option.some.injEq] at hL'_head; subst hL'_head
        rw [hL'eq] at hL'_poly
        rcases isPolygonalizationSeq_iff.mp hL'_poly with ⟨hsurr', hlen'⟩
        rcases isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hsurr').1 with
          ⟨hl3', hnd', hmem', hsr', hopen'⟩
        have htl_nd : tl.Nodup := (List.nodup_cons.mp hnd').2
        have hA_not_tl : apexPt n ∉ tl := (List.nodup_cons.mp hnd').1
        have htl_mem : ∀ x ∈ tl, x ∈ parabolaSet (n - 1) := fun x hx ↦
          (Finset.mem_insert.mp (hmem' x (List.mem_cons_of_mem _ hx))).resolve_left
            (fun h ↦ hA_not_tl (h ▸ hx))
        have htl_len : tl.length = (parabolaSet (n - 1)).card := by
          rw [card_pseudotriangleSet (by omega)] at hlen'
          rw [card_parabolaSet]
          simp only [List.length_cons] at hlen'; omega
        have htl_ne : tl ≠ [] := by intro h; simp [h] at hl3'
        have hlist' : IsSimplePolygonList (apexPt n :: tl) :=
          isSimplePolygonList_iff.mpr ⟨hl3', hnd', hsr'⟩
        have htl_ham : IsHamiltonianPathSeq (parabolaSet (n - 1)) tl := by
          refine isHamiltonianPathSeq_iff.mpr ⟨htl_ne, isNoncrossingPathSeq_iff.mpr
            ⟨htl_nd, htl_mem, fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_⟩, htl_len⟩
          · have hrot : (finRotate (apexPt n :: tl).length ⟨i + 1, by simp; omega⟩).1 = i + 2 := by
              rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by simp; omega)
            have ho := hopen' ⟨i + 1, by simp; omega⟩
            simp only [polyOfList_apply, hrot, List.getElem_cons_succ] at ho
            exact ho.mono_right (Finset.coe_subset.mpr (Finset.subset_insert _ _))
          · have hri : (finRotate (apexPt n :: tl).length ⟨i + 1, by simp; omega⟩).1 = i + 2 := by
              rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by simp; omega)
            have hrj : (finRotate (apexPt n :: tl).length ⟨j + 1, by simp; omega⟩).1 = j + 2 := by
              rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by simp; omega)
            have hnc := hlist'.segmentsNoncrossing (i := ⟨i + 1, by simp; omega⟩)
              (j := ⟨j + 1, by simp; omega⟩) (fun h ↦ hij (by
                have := congrArg Fin.val h; dsimp only at this; omega))
            simp only [polyOfList_apply, hri, hrj, List.getElem_cons_succ] at hnc; exact hnc
        let P : NoncrossingHamPath (parabolaSet (n - 1)) :=
          ⟨NoncrossingPath.mk tl htl_ne (isHamiltonianPathSeq_iff.mp htl_ham).2.1,
            (NoncrossingPath.length_mk _ _ _).trans (isHamiltonianPathSeq_iff.mp htl_ham).2.2⟩
        refine ⟨P, ?_⟩
        apply Subtype.ext
        have h1 := P.1.exists_rep
        have hP_eq : P.1 = NoncrossingPath.mk tl htl_ne
            (isHamiltonianPathSeq_iff.mp htl_ham).2.1 := rfl
        have hrel : h1.choose = tl ∨ h1.choose = tl.reverse :=
          (NoncrossingPath.mk_eq_mk_iff _ _ _ _).mp
            (h1.choose_spec.choose_spec.choose_spec.symm.trans hP_eq)
        have hf_val : (f P).1 = SurroundingPolygon.mk (apexPt n :: h1.choose) _ := rfl
        rw [hf_val, hQ_eq]
        refine (SurroundingPolygon.mk_eq_mk_iff _ _).mpr ?_
        have hrot_L : (apexPt n :: tl).IsRotated L := by
          rw [← hL'eq]; exact ⟨L.length - k % L.length, by
            dsimp only [L']; rw [List.rotate_rotate, ← List.rotate_mod]
            have hmod : (k + (L.length - k % L.length)) % L.length = 0 := by
              by_cases hk0 : k % L.length = 0
              · rw [hk0, Nat.sub_zero, Nat.add_mod, hk0, Nat.mod_self]; simp
              · have hlt := Nat.mod_lt k (by omega : 0 < L.length)
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : L.length - k % L.length < L.length),
                  show k % L.length + (L.length - k % L.length) = L.length by omega, Nat.mod_self]
            rw [hmod, List.rotate_zero]⟩
        rcases hrel with heq | hrev
        · left; rw [heq]; exact hrot_L
        · right
          have h1' : (apexPt n :: h1.choose).IsRotated (apexPt n :: tl).reverse := by
            rw [hrev, List.reverse_cons]
            exact ⟨1, List.rotate_append_length_eq [apexPt n] tl.reverse⟩
          exact h1'.trans hrot_L.reverse
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm

end Papers.arxiv_2303_00147
