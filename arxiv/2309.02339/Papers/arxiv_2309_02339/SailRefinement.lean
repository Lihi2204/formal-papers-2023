module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrike Bücking, Christian Haase, Karin Schaller, Jan-Hendrik de Wiljes,
"LDP Polygons and the Number 12 Revisited", arXiv:2309.02339,
https://arxiv.org/abs/2309.02339 (DOI: https://doi.org/10.37236/12783). Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Geometry.Toric.SmoothFanTwelve
public import Papers.arxiv_2309_02339.LdpPolygon

import PaperLib.Geometry.Toric.LatticeConeChain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Global Sail Refinement Fan `Σ_{Δ_sails}` and Closed Dual Edge Chain

This module constructs the smooth complete planar fan `Σ_{Δ_sails}` refining the spanning fan
`Σ_Δ` of an LDP polygon `P : LdpPoly` along the minimal Hirzebruch--Jung cone sails, and proves
Equations `eq:sumdualvol` and `eq:diff1` from Section 3 of Bücking--Haase--Schaller--de Wiljes
(`arXiv:2309.02339`):

1. **Global sail refinement fan `Σ_{Δ_sails}`**:
   - `SailFamily P`: a family of minimal cone sails `S i : ConeSail (P.verts i) (P.verts (i + 1))`
     (guaranteed to exist by `exists_sailFamily`).
   - Reversing each sail and concatenating produces `K = ∑ i, (S i).k` primitive counterclockwise
     rays `refinedRays P S : Fin K → (Fin 2 → ℤ)` satisfying
     `TauCeti.Toric.IsSmoothPlanarFanRays` (`isSmoothPlanarFanRays_refinedRays`).
2. **Closed dual edge chain telescoping (Equations `eq:sumdualvol` and `eq:diff1`)**:
   - `sum_refined_det_eq_dualNvol_sub` (Equation `eq:sumdualvol`):
     `∑ τ, det(τ^*) = v(Δ^*) - ∑ i, (S i).dualTrianglesNvol`.
   - `twelve_eq_dualNvol_add_sails_sub` (Equation `eq:diff1`):
     `12 = v(Δ^*) + K - ∑ i, (S i).dualTrianglesNvol`.

## Main declarations

- `Papers.arxiv_2309_02339.LdpPoly.SailFamily`,
  `Papers.arxiv_2309_02339.LdpPoly.exists_sailFamily`,
  `Papers.arxiv_2309_02339.LdpPoly.sailRevPt`,
  `Papers.arxiv_2309_02339.LdpPoly.refinedRayCount`,
  `Papers.arxiv_2309_02339.LdpPoly.refinedIndexEncode`,
  `Papers.arxiv_2309_02339.LdpPoly.refinedIndexDecode`,
  `Papers.arxiv_2309_02339.LdpPoly.refinedRays`,
  `Papers.arxiv_2309_02339.LdpPoly.isSmoothPlanarFanRays_refinedRays`.
- `Papers.arxiv_2309_02339.LdpPoly.sum_refined_det_eq_dualNvol_sub` (Equation `eq:sumdualvol`),
  `Papers.arxiv_2309_02339.LdpPoly.twelve_eq_dualNvol_add_sails_sub` (Equation `eq:diff1`).

## Source correspondence

- `main.tex`:
  - Section 3:
    `isSmoothPlanarFanRays_refinedRays`, `sum_refined_det_eq_dualNvol_sub`,
    `twelve_eq_dualNvol_add_sails_sub`.
-/

@[expose] public section

open Finset TauCeti.Toric PaperLib.Toric
open scoped BigOperators

namespace Papers.arxiv_2309_02339

namespace LdpPoly

/-! ### 1. Global sail family and reversed sail sectors -/

/-- A family of minimal Hirzebruch--Jung sails covering every maximal cone of `P`. -/
abbrev SailFamily (P : LdpPoly) :=
  ∀ i : Fin P.c, ConeSail (P.verts i) (P.verts (cyclicNext i))

/-- Every LDP polygon admits a global family of minimal cone sails
(by `ConeSail.exists_coneSail`). -/
theorem exists_sailFamily (P : LdpPoly) : Nonempty P.SailFamily := by
  have h : ∀ i : Fin P.c, Nonempty (ConeSail (P.verts i) (P.verts (cyclicNext i))) := by
    intro i
    have hpos := P.det_pos i
    set V : ℕ := (finTwoDet (P.verts i) (P.verts (cyclicNext i))).toNat
    have hV : finTwoDet (P.verts i) (P.verts (cyclicNext i)) = (V : ℤ) :=
      (Int.toNat_of_nonneg hpos.le).symm
    exact ConeSail.exists_coneSail V (P.prim i) (P.prim (cyclicNext i)) hV (by omega)
  exact ⟨fun i ↦ Classical.choice (h i)⟩

/-- For a `ConeSail u₁ u₂` of length `k`, its reversed points `sailRevPt S j = pts (k - j)` proceed
counterclockwise from `u₁` (`j = 0`) to `u₂` (`j = k`). -/
def sailRevPt {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂) (j : ℕ) (hj : j ≤ S.k) : Fin 2 → ℤ :=
  S.pts ⟨S.k - j, by omega⟩

theorem sailRevPt_zero {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂) :
    sailRevPt S 0 (Nat.zero_le _) = u₁ := by
  simp only [sailRevPt, Nat.sub_zero]; exact S.pts_last

theorem sailRevPt_last {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂) :
    sailRevPt S S.k le_rfl = u₂ := by
  simp only [sailRevPt, Nat.sub_self]; exact S.pts_zero

/-- Consecutive reversed sail points satisfy `det(revPts j, revPts (j + 1)) = 1`. -/
theorem det_sailRevPt_succ {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂) {j : ℕ} (hj : j < S.k) :
    finTwoDet (sailRevPt S j (by omega)) (sailRevPt S (j + 1) (by omega)) = 1 := by
  have hu := S.unimodular ⟨S.k - 1 - j, by omega⟩
  have hs : (⟨S.k - 1 - j, by omega⟩ : Fin S.k).succ = ⟨S.k - j, by omega⟩ := by
    ext; simp; omega
  have hc : (⟨S.k - 1 - j, by omega⟩ : Fin S.k).castSucc = ⟨S.k - (j + 1), by omega⟩ := by
    ext; simp; omega
  simpa only [sailRevPt, hs, hc] using hu

/-- `smoothPairDual (revPts j) (revPts (j + 1)) = S.dualVec ⟨S.k - 1 - j, _⟩`. -/
theorem smoothPairDual_sailRevPt_succ {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂) {j : ℕ}
    (hj : j < S.k) :
    smoothPairDual (sailRevPt S j (by omega)) (sailRevPt S (j + 1) (by omega)) =
      S.dualVec ⟨S.k - 1 - j, by omega⟩ := by
  rw [ConeSail.dualVec_def]
  have hs : (⟨S.k - 1 - j, by omega⟩ : Fin S.k).succ = ⟨S.k - j, by omega⟩ := by
    ext; simp; omega
  have hc : (⟨S.k - 1 - j, by omega⟩ : Fin S.k).castSucc = ⟨S.k - (j + 1), by omega⟩ := by
    ext; simp; omega
  simp only [sailRevPt, hs, hc]

/-- Every reversed sail point `sailRevPt S j` lies in the cone `planarTwoRayCone u₁ u₂`. -/
theorem sailRevPt_mem_cone {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂) {j : ℕ} (hj : j ≤ S.k) :
    intCastVec (sailRevPt S j hj) ∈ planarTwoRayCone (intCastVec u₁) (intCastVec u₂) := by
  have hdetR : 0 < finTwoDet (intCastVec u₁) (intCastVec u₂) := by
    rw [finTwoDet_intCastVec]; exact_mod_cast S.det_pos
  rw [mem_planarTwoRayCone_iff_det hdetR, finTwoDet_intCastVec, finTwoDet_intCastVec]
  constructor
  · by_cases hj0 : j = 0
    · subst hj0; rw [sailRevPt_zero, finTwoDet_self]; norm_num
    · have h1 := S.det_pts_pos (i := S.k - j) (j := S.k) (by omega) le_rfl
      rw [S.pts_last] at h1
      have hnn : (0 : ℤ) ≤ finTwoDet u₁ (sailRevPt S j hj) := by
        change 0 ≤ finTwoDet u₁ (S.pts ⟨S.k - j, by omega⟩); omega
      exact_mod_cast hnn
  · by_cases hjk : j = S.k
    · subst hjk; rw [sailRevPt_last, finTwoDet_self]; norm_num
    · have h1 := S.det_pts_pos (i := 0) (j := S.k - j) (by omega) (by omega)
      rw [S.pts_zero] at h1
      have hnn : (0 : ℤ) ≤ finTwoDet (sailRevPt S j hj) u₂ := by
        change 0 ≤ finTwoDet (S.pts ⟨S.k - j, by omega⟩) u₂; omega
      exact_mod_cast hnn

/-- Every unimodular sail sector `planarTwoRayCone (revPts j) (revPts (j + 1))` is contained in
`planarTwoRayCone u₁ u₂`. -/
theorem sailSector_le_cone {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂) {j : ℕ} (hj : j < S.k) :
    planarTwoRayCone (intCastVec (sailRevPt S j (by omega)))
      (intCastVec (sailRevPt S (j + 1) (by omega))) ≤
    planarTwoRayCone (intCastVec u₁) (intCastVec u₂) := by
  intro x hx
  rw [mem_planarTwoRayCone_iff_exists] at hx
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  exact Submodule.add_mem _
    (Submodule.smul_mem _ ⟨a, ha⟩ (sailRevPt_mem_cone S (by omega)))
    (Submodule.smul_mem _ ⟨b, hb⟩ (sailRevPt_mem_cone S (by omega)))

/-- The unimodular sail sectors cover `planarTwoRayCone u₁ u₂`. -/
theorem exists_mem_sailSector {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂) {x : Fin 2 → ℝ}
    (hx : x ∈ planarTwoRayCone (intCastVec u₁) (intCastVec u₂)) :
    ∃ j : Fin S.k, x ∈ planarTwoRayCone
      (intCastVec (sailRevPt S j.1 (by omega)))
      (intCastVec (sailRevPt S (j.1 + 1) (by omega))) := by
  have hdetR : 0 < finTwoDet (intCastVec u₁) (intCastVec u₂) := by
    rw [finTwoDet_intCastVec]; exact_mod_cast S.det_pos
  have ⟨hx1, hx2⟩ := (mem_planarTwoRayCone_iff_det hdetR).1 hx
  have h0 : 0 ≤ finTwoDet (intCastVec (sailRevPt S 0 (Nat.zero_le _))) x := by
    simpa [sailRevPt_zero] using hx1
  suffices ∀ d : ℕ, (hd : d + 1 ≤ S.k) →
      0 ≤ finTwoDet x (intCastVec (sailRevPt S (d + 1) hd)) →
      ∃ j : ℕ, ∃ hj : j < d + 1,
        0 ≤ finTwoDet (intCastVec (sailRevPt S j (by omega))) x ∧
        0 ≤ finTwoDet x (intCastVec (sailRevPt S (j + 1) (by omega))) by
    have hk : S.k - 1 + 1 = S.k := by have := S.hk; omega
    have hlast : 0 ≤ finTwoDet x (intCastVec (sailRevPt S (S.k - 1 + 1) (by omega))) := by
      have hpt : sailRevPt S (S.k - 1 + 1) (by omega) = u₂ := by
        simp only [sailRevPt, hk, Nat.sub_self]; exact S.pts_zero
      rw [hpt]; exact hx2
    obtain ⟨j, hj, h1, h2⟩ := this (S.k - 1) (by omega) hlast
    refine ⟨⟨j, by omega⟩, ?_⟩
    have hd1 : 0 < finTwoDet (intCastVec (sailRevPt S j (by omega)))
        (intCastVec (sailRevPt S (j + 1) (by omega))) := by
      rw [finTwoDet_intCastVec, det_sailRevPt_succ S (by omega)]; norm_num
    exact (mem_planarTwoRayCone_iff_det hd1).2 ⟨h1, h2⟩
  intro d
  induction d with
  | zero =>
    intro hd hle
    exact ⟨0, Nat.zero_lt_one, h0, hle⟩
  | succ d ih =>
    intro hd hle
    by_cases hmid : 0 ≤ finTwoDet (intCastVec (sailRevPt S (d + 1) (by omega))) x
    · exact ⟨d + 1, by omega, hmid, hle⟩
    · push Not at hmid
      have hmid' : 0 ≤ finTwoDet x (intCastVec (sailRevPt S (d + 1) (by omega))) := by
        rw [finTwoDet_swap]; linarith
      obtain ⟨j, hj, h1, h2⟩ := ih (by omega) hmid'
      exact ⟨j, by omega, h1, h2⟩

/-- Non-adjacent sail sectors within the same cone meet only at `⊥`. -/
theorem sailSector_inf_eq_bot {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂)
    {j₁ j₂ : ℕ} (hj₁ : j₁ + 1 < j₂) (hj₂ : j₂ < S.k) :
    planarTwoRayCone (intCastVec (sailRevPt S j₁ (by omega)))
      (intCastVec (sailRevPt S (j₁ + 1) (by omega))) ⊓
    planarTwoRayCone (intCastVec (sailRevPt S j₂ (by omega)))
      (intCastVec (sailRevPt S (j₂ + 1) (by omega))) = ⊥ := by
  have hd2 : 0 < finTwoDet (intCastVec (sailRevPt S j₂ (by omega)))
      (intCastVec (sailRevPt S (j₂ + 1) (by omega))) := by
    rw [finTwoDet_intCastVec, det_sailRevPt_succ S hj₂]; norm_num
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · rintro ⟨hx1, hx2⟩
    obtain ⟨a, b, ha, hb, hxa⟩ := mem_planarTwoRayCone_iff_exists.1 hx1
    have hge : 0 ≤ finTwoDet (intCastVec (sailRevPt S j₂ (by omega))) x :=
      ((mem_planarTwoRayCone_iff_det hd2).1 hx2).1
    have hpos_a : 0 < finTwoDet (intCastVec (sailRevPt S j₁ (by omega)))
        (intCastVec (sailRevPt S j₂ (by omega))) := by
      rw [finTwoDet_intCastVec]
      have h1 := S.det_pts_pos (i := S.k - j₂) (j := S.k - j₁) (by omega) (by omega)
      have hpos : (0 : ℤ) < finTwoDet (sailRevPt S j₁ (by omega)) (sailRevPt S j₂ (by omega)) := by
        change 0 < finTwoDet (S.pts ⟨S.k - j₁, by omega⟩) (S.pts ⟨S.k - j₂, by omega⟩); omega
      exact_mod_cast hpos
    have hpos_b : 0 < finTwoDet (intCastVec (sailRevPt S (j₁ + 1) (by omega)))
        (intCastVec (sailRevPt S j₂ (by omega))) := by
      rw [finTwoDet_intCastVec]
      have h1 := S.det_pts_pos (i := S.k - j₂) (j := S.k - (j₁ + 1)) (by omega) (by omega)
      have hpos : (0 : ℤ) < finTwoDet (sailRevPt S (j₁ + 1) (by omega))
          (sailRevPt S j₂ (by omega)) := by
        change 0 < finTwoDet (S.pts ⟨S.k - (j₁ + 1), by omega⟩) (S.pts ⟨S.k - j₂, by omega⟩); omega
      exact_mod_cast hpos
    have hdet_eq : finTwoDet x (intCastVec (sailRevPt S j₂ (by omega))) =
        a * finTwoDet (intCastVec (sailRevPt S j₁ (by omega)))
            (intCastVec (sailRevPt S j₂ (by omega))) +
        b * finTwoDet (intCastVec (sailRevPt S (j₁ + 1) (by omega)))
            (intCastVec (sailRevPt S j₂ (by omega))) := by
      rw [hxa, finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_smul_left]
    have hle : finTwoDet x (intCastVec (sailRevPt S j₂ (by omega))) ≤ 0 := by
      rw [finTwoDet_swap]; linarith
    have hab : a = 0 ∧ b = 0 := ⟨by nlinarith, by nlinarith⟩
    rw [hxa, hab.1, hab.2, zero_smul, zero_smul, add_zero]
  · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

/-- Adjacent sail sectors from adjacent cones `i` and `cyclicNext i` meet only at `⊥` unless
the first is the last sector of cone `i` and the second is the first sector of cone
`cyclicNext i`. -/
theorem sailSector_inf_adjacent_cone_eq_bot (P : LdpPoly) (S : P.SailFamily) (i : Fin P.c)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < (S i).k) (hj₂ : j₂ < (S (cyclicNext i)).k)
    (hnot : ¬(j₁ + 1 = (S i).k ∧ j₂ = 0)) :
    planarTwoRayCone (intCastVec (sailRevPt (S i) j₁ (by omega)))
      (intCastVec (sailRevPt (S i) (j₁ + 1) (by omega))) ⊓
    planarTwoRayCone (intCastVec (sailRevPt (S (cyclicNext i)) j₂ (by omega)))
      (intCastVec (sailRevPt (S (cyclicNext i)) (j₂ + 1) (by omega))) = ⊥ := by
  have hdet1 : 0 < finTwoDet (intCastVec (P.verts i)) (intCastVec (P.verts (cyclicNext i))) := by
    rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos i
  have hdet2 : 0 < finTwoDet (intCastVec (P.verts (cyclicNext i)))
      (intCastVec (P.verts (cyclicNext (cyclicNext i)))) := by
    rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos (cyclicNext i)
  have hray : planarCyclicMaxCone P.verts i ⊓ planarCyclicMaxCone P.verts (cyclicNext i) =
      PointedCone.hull ℝ {intCastVec (P.verts (cyclicNext i))} := by
    rw [planarCyclicMaxCone_def, planarCyclicMaxCone_def]
    exact planarTwoRayCone_inf_eq_ray hdet1 hdet2
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · rintro ⟨hx1, hx2⟩
    have hx_in_ray : x ∈ PointedCone.hull ℝ {intCastVec (P.verts (cyclicNext i))} := by
      rw [← hray]
      exact ⟨sailSector_le_cone (S i) hj₁ hx1, sailSector_le_cone (S (cyclicNext i)) hj₂ hx2⟩
    obtain ⟨t, ht_nn, rfl⟩ := PointedCone.mem_hull_singleton.1 hx_in_ray
    by_cases ht0 : t = 0
    · rw [ht0, zero_smul]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
      exfalso
      by_cases h1 : j₁ + 1 < (S i).k
      · have hd1 : 0 < finTwoDet (intCastVec (sailRevPt (S i) j₁ (by omega)))
            (intCastVec (sailRevPt (S i) (j₁ + 1) (by omega))) := by
          rw [finTwoDet_intCastVec, det_sailRevPt_succ (S i) hj₁]; norm_num
        have hle := ((mem_planarTwoRayCone_iff_det hd1).1 hx1).2
        rw [finTwoDet_smul_left, finTwoDet_intCastVec] at hle
        have hpos : 0 < finTwoDet (sailRevPt (S i) (j₁ + 1) (by omega))
            (P.verts (cyclicNext i)) := by
          have hp := (S i).det_pts_pos (i := 0) (j := (S i).k - (j₁ + 1)) (by omega) (by omega)
          rw [(S i).pts_zero] at hp
          change 0 < finTwoDet ((S i).pts ⟨(S i).k - (j₁ + 1), by omega⟩) (P.verts (cyclicNext i))
          omega
        have hneg : finTwoDet (P.verts (cyclicNext i))
            (sailRevPt (S i) (j₁ + 1) (by omega)) < 0 := by
          rw [finTwoDet_swap]; omega
        have hnegR : ((finTwoDet (P.verts (cyclicNext i))
            (sailRevPt (S i) (j₁ + 1) (by omega)) : ℤ) : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
        nlinarith
      · have hj₂_pos : 0 < j₂ := by omega
        have hd2 : 0 < finTwoDet (intCastVec (sailRevPt (S (cyclicNext i)) j₂ (by omega)))
            (intCastVec (sailRevPt (S (cyclicNext i)) (j₂ + 1) (by omega))) := by
          rw [finTwoDet_intCastVec, det_sailRevPt_succ (S (cyclicNext i)) hj₂]; norm_num
        have hge := ((mem_planarTwoRayCone_iff_det hd2).1 hx2).1
        rw [finTwoDet_smul_right, finTwoDet_intCastVec] at hge
        have hpos : 0 < finTwoDet (P.verts (cyclicNext i))
            (sailRevPt (S (cyclicNext i)) j₂ (by omega)) := by
          have hp := (S (cyclicNext i)).det_pts_pos
            (i := (S (cyclicNext i)).k - j₂) (j := (S (cyclicNext i)).k) (by omega) le_rfl
          rw [(S (cyclicNext i)).pts_last] at hp
          change 0 < finTwoDet (P.verts (cyclicNext i))
            ((S (cyclicNext i)).pts ⟨(S (cyclicNext i)).k - j₂, by omega⟩)
          omega
        have hneg : finTwoDet (sailRevPt (S (cyclicNext i)) j₂ (by omega))
            (P.verts (cyclicNext i)) < 0 := by
          rw [finTwoDet_swap]; omega
        have hnegR : ((finTwoDet (sailRevPt (S (cyclicNext i)) j₂ (by omega))
            (P.verts (cyclicNext i)) : ℤ) : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
        nlinarith
  · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

/-! ### 2. Flattened index encoding and smoothness of `Σ_{Δ_sails}` -/

/-- Prefix sum of sail lengths `sailOffset P S m = ∑_{i < m} (S i).k` for `m ≤ P.c`. -/
def sailOffset (P : LdpPoly) (S : P.SailFamily) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, if hi : i < P.c then (S ⟨i, hi⟩).k else 0

/-- Total number of rays `K = ∑ i : Fin P.c, (S i).k` in the refined fan `Σ_{Δ_sails}`. -/
def refinedRayCount (P : LdpPoly) (S : P.SailFamily) : ℕ :=
  ∑ i : Fin P.c, (S i).k

theorem refinedRayCount_def (P : LdpPoly) (S : P.SailFamily) :
    P.refinedRayCount S = ∑ i : Fin P.c, (S i).k := rfl

theorem three_le_refinedRayCount (P : LdpPoly) (S : P.SailFamily) :
    3 ≤ P.refinedRayCount S := by
  have h1 : P.c ≤ ∑ i : Fin P.c, (S i).k := by
    calc P.c = ∑ _i : Fin P.c, 1 := by simp
      _ ≤ ∑ i : Fin P.c, (S i).k := Finset.sum_le_sum fun i _ ↦ (S i).hk
  rw [refinedRayCount_def]; have := P.hc; omega

theorem sailOffset_zero (P : LdpPoly) (S : P.SailFamily) : sailOffset P S 0 = 0 := rfl

theorem sailOffset_succ (P : LdpPoly) (S : P.SailFamily) {m : ℕ} (hm : m < P.c) :
    sailOffset P S (m + 1) = sailOffset P S m + (S ⟨m, hm⟩).k := by
  simp only [sailOffset, Finset.sum_range_succ, hm, ↓reduceDIte]

theorem sailOffset_c (P : LdpPoly) (S : P.SailFamily) :
    sailOffset P S P.c = P.refinedRayCount S := by
  rw [sailOffset, refinedRayCount_def, ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    if hi : i < P.c then (S ⟨i, hi⟩).k else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [i.isLt]

theorem sailOffset_mono (P : LdpPoly) (S : P.SailFamily) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    sailOffset P S m₁ ≤ sailOffset P S m₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    simp only [sailOffset, Finset.sum_range_succ] at ih ⊢
    omega

theorem sailOffset_strictMono (P : LdpPoly) (S : P.SailFamily) {m₁ m₂ : ℕ}
    (h1 : m₁ < m₂) (h2 : m₂ ≤ P.c) :
    sailOffset P S m₁ < sailOffset P S m₂ := by
  have hstep : sailOffset P S m₁ < sailOffset P S (m₁ + 1) := by
    rw [sailOffset_succ P S (by omega)]; have := (S ⟨m₁, by omega⟩).hk; omega
  exact lt_of_lt_of_le hstep (sailOffset_mono P S (by omega))

/-- Bijection between refined ray indices `Fin (P.refinedRayCount S)` and pairs
`(i : Fin P.c, j : Fin (S i).k)` via `sailOffset`. -/
def refinedIndexEncode (P : LdpPoly) (S : P.SailFamily)
    (i : Fin P.c) (j : Fin (S i).k) : Fin (P.refinedRayCount S) :=
  ⟨sailOffset P S i.1 + j.1, by
    have h1 : sailOffset P S i.1 + (S i).k = sailOffset P S (i.1 + 1) :=
      (sailOffset_succ P S i.isLt).symm
    have h2 : sailOffset P S (i.1 + 1) ≤ sailOffset P S P.c :=
      sailOffset_mono P S i.isLt
    rw [sailOffset_c] at h2
    have := j.isLt; omega⟩

theorem sailOffset_succ_fin (P : LdpPoly) (S : P.SailFamily) (i : Fin P.c) :
    sailOffset P S (i.1 + 1) = sailOffset P S i.1 + (S i).k := by
  simpa only [Fin.eta] using sailOffset_succ P S i.isLt

theorem existsUnique_refinedIndex (P : LdpPoly) (S : P.SailFamily)
    (t : Fin (P.refinedRayCount S)) :
    ∃! p : (i : Fin P.c) × Fin (S i).k, P.refinedIndexEncode S p.1 p.2 = t := by
  have hlt : t.1 < sailOffset P S P.c := by rw [sailOffset_c]; exact t.isLt
  have hex : ∀ m : ℕ, m ≤ P.c → t.1 < sailOffset P S m →
      ∃ i : Fin P.c, i.1 < m ∧ sailOffset P S i.1 ≤ t.1 ∧ t.1 < sailOffset P S (i.1 + 1) := by
    intro m
    induction m with
    | zero => intro _ h0; rw [sailOffset_zero] at h0; omega
    | succ m ih =>
      intro hm ht
      by_cases hprev : t.1 < sailOffset P S m
      · obtain ⟨i, him, h1, h2⟩ := ih (by omega) hprev
        exact ⟨i, by omega, h1, h2⟩
      · exact ⟨⟨m, by omega⟩, by simp, by simp; omega, by simpa using ht⟩
  obtain ⟨i, _, h1, h2⟩ := hex P.c le_rfl hlt
  have hjlt : t.1 - sailOffset P S i.1 < (S i).k := by
    rw [sailOffset_succ_fin P S i] at h2; omega
  refine ⟨⟨i, ⟨t.1 - sailOffset P S i.1, hjlt⟩⟩, ?_, ?_⟩
  · ext; simp only [refinedIndexEncode]; omega
  · rintro ⟨i', j'⟩ heq
    have hval := congrArg Fin.val heq
    simp only [refinedIndexEncode] at hval
    have hi_eq : i' = i := by
      by_contra hne
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt' | hgt'
      · have hle : sailOffset P S (i'.1 + 1) ≤ sailOffset P S i.1 :=
          sailOffset_mono P S (by omega)
        rw [sailOffset_succ_fin P S i'] at hle
        have := j'.isLt; omega
      · have hle : sailOffset P S (i.1 + 1) ≤ sailOffset P S i'.1 :=
          sailOffset_mono P S (by omega)
        omega
    subst hi_eq
    have hj_eq : j' = ⟨t.1 - sailOffset P S i'.1, hjlt⟩ := by ext; simp; omega
    rw [hj_eq]

/-- Decoding a refined ray index `t : Fin (P.refinedRayCount S)` into its unique cone/sector pair
`(i, j)`. -/
noncomputable def refinedIndexDecode (P : LdpPoly) (S : P.SailFamily)
    (t : Fin (P.refinedRayCount S)) : (i : Fin P.c) × Fin (S i).k :=
  (P.existsUnique_refinedIndex S t).choose

theorem refinedIndexEncode_decode (P : LdpPoly) (S : P.SailFamily)
    (t : Fin (P.refinedRayCount S)) :
    P.refinedIndexEncode S (P.refinedIndexDecode S t).1 (P.refinedIndexDecode S t).2 = t :=
  (P.existsUnique_refinedIndex S t).choose_spec.1

theorem refinedIndexDecode_encode (P : LdpPoly) (S : P.SailFamily)
    (i : Fin P.c) (j : Fin (S i).k) :
    P.refinedIndexDecode S (P.refinedIndexEncode S i j) = ⟨i, j⟩ :=
  ((P.existsUnique_refinedIndex S _).choose_spec.2 ⟨i, j⟩ rfl).symm

/-- Equivalence `Fin (P.refinedRayCount S) ≃ (i : Fin P.c) × Fin (S i).k`. -/
noncomputable def refinedIndexEquiv (P : LdpPoly) (S : P.SailFamily) :
    Fin (P.refinedRayCount S) ≃ (i : Fin P.c) × Fin (S i).k where
  toFun := P.refinedIndexDecode S
  invFun := fun p ↦ P.refinedIndexEncode S p.1 p.2
  left_inv := P.refinedIndexEncode_decode S
  right_inv := fun ⟨i, j⟩ ↦ P.refinedIndexDecode_encode S i j

/-- The counterclockwise primitive rays `refinedRays P S : Fin K → (Fin 2 → ℤ)` of the smooth
refined fan `Σ_{Δ_sails}`. -/
noncomputable def refinedRays (P : LdpPoly) (S : P.SailFamily) :
    Fin (P.refinedRayCount S) → (Fin 2 → ℤ) :=
  fun t ↦
    let p := P.refinedIndexDecode S t
    sailRevPt (S p.1) p.2.1 (by omega)

theorem refinedRays_encode (P : LdpPoly) (S : P.SailFamily)
    (i : Fin P.c) (j : Fin (S i).k) :
    P.refinedRays S (P.refinedIndexEncode S i j) = sailRevPt (S i) j.1 (by omega) := by
  exact congrArg (fun p : (i : Fin P.c) × Fin (S i).k ↦ sailRevPt (S p.1) p.2.1 (by omega))
    (P.refinedIndexDecode_encode S i j)

/-- Successor formula for `refinedIndexEncode` under `cyclicNext`. -/
theorem cyclicNext_refinedIndexEncode (P : LdpPoly) (S : P.SailFamily)
    (i : Fin P.c) (j : Fin (S i).k) :
    cyclicNext (P.refinedIndexEncode S i j) =
      if hj : j.1 + 1 < (S i).k then
        P.refinedIndexEncode S i ⟨j.1 + 1, hj⟩
      else
        P.refinedIndexEncode S (cyclicNext i) ⟨0, (S (cyclicNext i)).hk⟩ := by
  ext
  rw [cyclicNext_val]
  split_ifs with hj
  · simp only [refinedIndexEncode]
    have hlt : sailOffset P S i.1 + j.1 + 1 < P.refinedRayCount S := by
      have h1 : sailOffset P S i.1 + (S i).k = sailOffset P S (i.1 + 1) :=
        (sailOffset_succ_fin P S i).symm
      have h2 : sailOffset P S (i.1 + 1) ≤ sailOffset P S P.c := sailOffset_mono P S i.isLt
      rw [sailOffset_c] at h2; omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · have hjeq : j.1 + 1 = (S i).k := by have := j.isLt; omega
    simp only [refinedIndexEncode, add_zero]
    have hsum : sailOffset P S i.1 + j.1 + 1 = sailOffset P S (i.1 + 1) := by
      rw [sailOffset_succ_fin P S i]; omega
    rw [hsum]
    by_cases hi : i.1 + 1 < P.c
    · have hci : (cyclicNext i).1 = i.1 + 1 := by rw [cyclicNext_val, Nat.mod_eq_of_lt hi]
      rw [hci]
      have hlt : sailOffset P S (i.1 + 1) < P.refinedRayCount S := by
        rw [← sailOffset_c]
        exact sailOffset_strictMono P S hi le_rfl
      rw [Nat.mod_eq_of_lt hlt]
    · have hieq : i.1 + 1 = P.c := by have := i.isLt; omega
      have hci : (cyclicNext i).1 = 0 := by rw [cyclicNext_val, hieq, Nat.mod_self]
      rw [hci, sailOffset_zero, hieq, sailOffset_c, Nat.mod_self]

/-- At the encoded index `(i, j)`, the next ray in `refinedRays P S` is
`sailRevPt (S i) (j + 1)`. -/
theorem refinedRays_cyclicNext_encode (P : LdpPoly) (S : P.SailFamily)
    (i : Fin P.c) (j : Fin (S i).k) :
    P.refinedRays S (cyclicNext (P.refinedIndexEncode S i j)) =
      sailRevPt (S i) (j.1 + 1) (by omega) := by
  rw [P.cyclicNext_refinedIndexEncode S i j]
  split_ifs with hj
  · rw [P.refinedRays_encode]
  · have hjeq : j.1 + 1 = (S i).k := by have := j.isLt; omega
    rw [P.refinedRays_encode, sailRevPt_zero]
    have hlast : sailRevPt (S i) (j.1 + 1) (by omega) = P.verts (cyclicNext i) := by
      simp only [sailRevPt, hjeq, Nat.sub_self]; exact (S i).pts_zero
    exact hlast.symm

/-- Every adjacent determinant of `refinedRays P S` equals `1`. -/
theorem det_refinedRays_eq_one (P : LdpPoly) (S : P.SailFamily)
    (t : Fin (P.refinedRayCount S)) :
    finTwoDet (P.refinedRays S t) (P.refinedRays S (cyclicNext t)) = 1 := by
  have ht : t = P.refinedIndexEncode S (P.refinedIndexDecode S t).1
      (P.refinedIndexDecode S t).2 := (P.refinedIndexEncode_decode S t).symm
  set i := (P.refinedIndexDecode S t).1
  set j := (P.refinedIndexDecode S t).2
  rw [ht, P.refinedRays_encode, P.refinedRays_cyclicNext_encode]
  exact det_sailRevPt_succ (S i) j.isLt

/-- The maximal cone of `refinedRays P S` at `(i, j)` is the unimodular sail sector `j` of
`S i`. -/
theorem planarCyclicMaxCone_refinedRays_encode (P : LdpPoly) (S : P.SailFamily)
    (i : Fin P.c) (j : Fin (S i).k) :
    planarCyclicMaxCone (P.refinedRays S) (P.refinedIndexEncode S i j) =
      planarTwoRayCone (intCastVec (sailRevPt (S i) j.1 (by omega)))
        (intCastVec (sailRevPt (S i) (j.1 + 1) (by omega))) := by
  rw [planarCyclicMaxCone_def, P.refinedRays_encode, P.refinedRays_cyclicNext_encode]

private lemma nonadjacent_refined_inf_eq_bot (P : LdpPoly) (S : P.SailFamily)
    {i₁ i₂ : Fin P.c} {j₁ : Fin (S i₁).k} {j₂ : Fin (S i₂).k}
    (hne : P.refinedIndexEncode S i₂ j₂ ≠ P.refinedIndexEncode S i₁ j₁)
    (h2n : P.refinedIndexEncode S i₂ j₂ ≠ cyclicNext (P.refinedIndexEncode S i₁ j₁))
    (h1n : P.refinedIndexEncode S i₁ j₁ ≠ cyclicNext (P.refinedIndexEncode S i₂ j₂)) :
    planarCyclicMaxCone (P.refinedRays S) (P.refinedIndexEncode S i₁ j₁) ⊓
      planarCyclicMaxCone (P.refinedRays S) (P.refinedIndexEncode S i₂ j₂) = ⊥ := by
  rw [P.planarCyclicMaxCone_refinedRays_encode, P.planarCyclicMaxCone_refinedRays_encode]
  by_cases hi : i₂ = i₁
  · subst hi
    have hjne : j₂.1 ≠ j₁.1 := fun h ↦ hne (by congr 1; exact Fin.ext h)
    have hj_not_succ : j₂.1 ≠ j₁.1 + 1 := fun h ↦ by
      apply h2n
      rw [P.cyclicNext_refinedIndexEncode]
      have hlt : j₁.1 + 1 < (S i₂).k := by have := j₂.isLt; omega
      rw [dite_eq_left hlt]
      congr 1; exact Fin.ext h
    have hj_not_pred : j₁.1 ≠ j₂.1 + 1 := fun h ↦ by
      apply h1n
      rw [P.cyclicNext_refinedIndexEncode]
      have hlt : j₂.1 + 1 < (S i₂).k := by have := j₁.isLt; omega
      rw [dite_eq_left hlt]
      congr 1; exact Fin.ext h
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · rw [inf_comm]
      exact sailSector_inf_eq_bot (S i₂) (by omega) j₁.isLt
    · exact sailSector_inf_eq_bot (S i₂) (by omega) j₂.isLt
  · by_cases hin : i₂ = cyclicNext i₁
    · subst hin
      have hnot : ¬(j₁.1 + 1 = (S i₁).k ∧ j₂.1 = 0) := by
        rintro ⟨h1, h2⟩
        apply h2n
        rw [P.cyclicNext_refinedIndexEncode, dite_eq_right (by omega)]
        congr 1; exact Fin.ext h2
      exact P.sailSector_inf_adjacent_cone_eq_bot S i₁ j₁.isLt j₂.isLt hnot
    · by_cases hjn : i₁ = cyclicNext i₂
      · subst hjn
        have hnot : ¬(j₂.1 + 1 = (S i₂).k ∧ j₁.1 = 0) := by
          rintro ⟨h1, h2⟩
          apply h1n
          rw [P.cyclicNext_refinedIndexEncode, dite_eq_right (by omega)]
          congr 1; exact Fin.ext h2
        rw [inf_comm]
        exact P.sailSector_inf_adjacent_cone_eq_bot S i₂ j₂.isLt j₁.isLt hnot
      · refine le_antisymm ?_ bot_le
        calc planarTwoRayCone (intCastVec (sailRevPt (S i₁) j₁.1 (by omega)))
              (intCastVec (sailRevPt (S i₁) (j₁.1 + 1) (by omega))) ⊓
            planarTwoRayCone (intCastVec (sailRevPt (S i₂) j₂.1 (by omega)))
              (intCastVec (sailRevPt (S i₂) (j₂.1 + 1) (by omega)))
          _ ≤ planarCyclicMaxCone P.verts i₁ ⊓ planarCyclicMaxCone P.verts i₂ :=
            inf_le_inf (sailSector_le_cone (S i₁) j₁.isLt)
              (sailSector_le_cone (S i₂) j₂.isLt)
          _ = ⊥ := P.nonadjacent_inf_eq_bot hi hin hjn

/-- **Smoothness of `Σ_{Δ_sails}`**: `P.refinedRays S` is a smooth complete planar fan ray system
(`TauCeti.Toric.IsSmoothPlanarFanRays`). -/
theorem isSmoothPlanarFanRays_refinedRays (P : LdpPoly) (S : P.SailFamily) :
    IsSmoothPlanarFanRays (P.refinedRays S) := by
  refine ⟨?_, P.det_refinedRays_eq_one S⟩
  refine isCyclicPlanarFanRays_of_nonadjacent_disjoint
    (P.three_le_refinedRayCount S)
    (fun t ↦ ?_)
    (fun t ↦ by rw [P.det_refinedRays_eq_one S t]; decide)
    (fun x ↦ ?_)
    (fun t₁ t₂ hne h2n h1n ↦ ?_)
  · have h1 := P.det_refinedRays_eq_one S t
    exact isPrimitiveLatticeVector_iff_isPrimitive.mp ⟨fun h0 ↦ by
        rw [h0, finTwoDet_zero_left] at h1; omega,
      fun d hd ↦ by
        have hd1 : (d : ℤ) ∣ finTwoDet (P.refinedRays S t) (P.refinedRays S (cyclicNext t)) := by
          rw [finTwoDet_apply]
          exact dvd_sub (dvd_mul_of_dvd_left (hd 0) _) (dvd_mul_of_dvd_left (hd 1) _)
        rw [h1] at hd1
        exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd1)⟩
  · obtain ⟨i, hxi⟩ := P.exists_mem_planarCyclicMaxCone x
    rw [planarCyclicMaxCone_def] at hxi
    obtain ⟨j, hxj⟩ := exists_mem_sailSector (S i) hxi
    exact ⟨P.refinedIndexEncode S i j, by
      rw [P.planarCyclicMaxCone_refinedRays_encode]; exact hxj⟩
  · have ht₁ := (P.refinedIndexEncode_decode S t₁).symm
    have ht₂ := (P.refinedIndexEncode_decode S t₂).symm
    rw [ht₁, ht₂] at hne h2n h1n ⊢
    exact P.nonadjacent_refined_inf_eq_bot S hne h2n h1n

/-! ### 3. Closed dual edge chain telescoping (Equations `eq:sumdualvol` and `eq:diff1`) -/

/-- Dual functional of `refinedRays P S` at `(i, j)` equals `(S i).dualVec (k_i - 1 - j)`. -/
theorem smoothConeDual_refinedRays_encode (P : LdpPoly) (S : P.SailFamily)
    (i : Fin P.c) (j : Fin (S i).k) :
    smoothConeDual (P.refinedRays S) (P.refinedIndexEncode S i j) =
      (S i).dualVec ⟨(S i).k - 1 - j.1, by omega⟩ := by
  rw [smoothConeDual_def, P.refinedRays_encode, P.refinedRays_cyclicNext_encode]
  exact smoothPairDual_sailRevPt_succ (S i) j.isLt

private def cyclicNextEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := cyclicNext
  invFun := cyclicPrev
  left_inv := cyclicPrev_cyclicNext
  right_inv := cyclicNext_cyclicPrev

/-- Exact collinearity cancellation on a shared vertex `v`: if `m₁, m₂, m₃, m₄ ∈ ℚ²` all pair to
`-1` with a nonzero lattice vector `v`, then
`det(m₁, m₂) = det(m₃, m₄) + det(m₁, m₃) + det(m₄, m₂)`. -/
private lemma finTwoDet_collinear_split {m₁ m₂ m₃ m₄ : Fin 2 → ℚ} {v : Fin 2 → ℤ}
    (hv : v ≠ 0)
    (h1 : ratDot m₁ (intToRatVec v) = -1) (h2 : ratDot m₂ (intToRatVec v) = -1)
    (h3 : ratDot m₃ (intToRatVec v) = -1) (h4 : ratDot m₄ (intToRatVec v) = -1) :
    finTwoDet m₁ m₂ = finTwoDet m₃ m₄ + finTwoDet m₁ m₃ + finTwoDet m₄ m₂ := by
  have hcol : ∀ a b c : Fin 2 → ℚ,
      ratDot a (intToRatVec v) = -1 → ratDot b (intToRatVec v) = -1 →
      ratDot c (intToRatVec v) = -1 →
      finTwoDet a b + finTwoDet b c = finTwoDet a c := by
    intro a b c ha hb hc
    rw [ratDot_apply] at ha hb hc
    simp only [intToRatVec_apply] at ha hb hc
    rw [finTwoDet_apply, finTwoDet_apply, finTwoDet_apply]
    have hv_ne : (v 0 : ℚ) ≠ 0 ∨ (v 1 : ℚ) ≠ 0 := by
      by_contra h0; push Not at h0; apply hv; ext k; fin_cases k
      · exact_mod_cast h0.1
      · exact_mod_cast h0.2
    rcases hv_ne with hv0 | hv1
    · apply mul_left_cancel₀ hv0
      linear_combination (b 1 - c 1) * ha + (c 1 - a 1) * hb + (a 1 - b 1) * hc
    · apply mul_left_cancel₀ hv1
      linear_combination -(b 0 - c 0) * ha - (c 0 - a 0) * hb - (a 0 - b 0) * hc
  have h132 := hcol m₁ m₃ m₂ h1 h3 h2
  have h342 := hcol m₃ m₄ m₂ h3 h4 h2
  linarith

/-- Inside a single cone `S : ConeSail u₁ u₂` of length `k`, the sum of reversed consecutive dual
determinants plus the boundary edge corrections equals `-S.dualTrianglesNvol`. -/
private lemma cone_dual_chain_telescoping {u₁ u₂ : Fin 2 → ℤ} (S : ConeSail u₁ u₂) :
    (∑ j ∈ Finset.range (S.k - 1),
      if hj : j + 1 < S.k then
        finTwoDet (intToRatVec (S.dualVec ⟨S.k - 1 - j, by omega⟩))
          (intToRatVec (S.dualVec ⟨S.k - 1 - (j + 1), by omega⟩))
      else 0) +
    finTwoDet (coneDual u₁ u₂) (intToRatVec (S.dualVec ⟨S.k - 1, by have := S.hk; omega⟩)) +
    finTwoDet (intToRatVec (S.dualVec ⟨0, S.hk⟩)) (coneDual u₁ u₂) =
    -S.dualTrianglesNvol := by
  rw [S.dualTrianglesNvol_eq_signed, ConeSail.signedDualTrianglesNvol_def]
  have hterm : ∀ t : ℕ, (ht : t + 1 < S.k) →
      finTwoDet (intToRatVec (S.dualVec ⟨t, by omega⟩) - coneDual u₁ u₂)
        (intToRatVec (S.dualVec ⟨t + 1, ht⟩) - coneDual u₁ u₂) =
      finTwoDet (intToRatVec (S.dualVec ⟨t, by omega⟩)) (intToRatVec (S.dualVec ⟨t + 1, ht⟩)) -
      finTwoDet (intToRatVec (S.dualVec ⟨t, by omega⟩)) (coneDual u₁ u₂) +
      finTwoDet (intToRatVec (S.dualVec ⟨t + 1, ht⟩)) (coneDual u₁ u₂) := by
    intro t ht
    rw [finTwoDet_apply, finTwoDet_apply, finTwoDet_apply, finTwoDet_apply]
    simp only [Pi.sub_apply]; ring
  have htele : ∀ n : ℕ, (hn : n ≤ S.k - 1) →
      (∑ t ∈ Finset.range n,
        if ht : t + 1 < S.k then
          finTwoDet (intToRatVec (S.dualVec ⟨t, by omega⟩) - coneDual u₁ u₂)
            (intToRatVec (S.dualVec ⟨t + 1, ht⟩) - coneDual u₁ u₂)
        else 0) =
      (∑ t ∈ Finset.range n,
        if ht : t + 1 < S.k then
          finTwoDet (intToRatVec (S.dualVec ⟨t, by omega⟩)) (intToRatVec (S.dualVec ⟨t + 1, ht⟩))
        else 0) -
      finTwoDet (intToRatVec (S.dualVec ⟨0, S.hk⟩)) (coneDual u₁ u₂) +
      finTwoDet (intToRatVec (S.dualVec ⟨n, by have := S.hk; omega⟩)) (coneDual u₁ u₂) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hprev,
        dite_eq_left (by have := S.hk; omega), dite_eq_left (by have := S.hk; omega),
        hterm n (by have := S.hk; omega)]
      ring
  have hfull := htele (S.k - 1) le_rfl
  have hrev : (∑ j ∈ Finset.range (S.k - 1),
      if hj : j + 1 < S.k then
        finTwoDet (intToRatVec (S.dualVec ⟨S.k - 1 - j, by omega⟩))
          (intToRatVec (S.dualVec ⟨S.k - 1 - (j + 1), by omega⟩))
      else 0) =
    -(∑ t ∈ Finset.range (S.k - 1),
      if ht : t + 1 < S.k then
        finTwoDet (intToRatVec (S.dualVec ⟨t, by omega⟩)) (intToRatVec (S.dualVec ⟨t + 1, ht⟩))
      else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ S.k - 2 - j)
      (fun j hj ↦ Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have h1 := Finset.mem_range.1 hj₁
        have h2 := Finset.mem_range.1 hj₂
        omega)
      (fun t ht ↦ ⟨S.k - 2 - t, Finset.mem_range.2 (by have := Finset.mem_range.1 ht; omega), by
        have := Finset.mem_range.1 ht; omega⟩)
      (fun j hj ↦ ?_)
    have hjlt := Finset.mem_range.1 hj
    rw [dite_eq_left (by omega), dite_eq_left (by omega)]
    have hi1 : (⟨S.k - 1 - j, by omega⟩ : Fin S.k) = ⟨S.k - 2 - j + 1, by omega⟩ := by
      ext; simp; omega
    have hi2 : (⟨S.k - 1 - (j + 1), by omega⟩ : Fin S.k) = ⟨S.k - 2 - j, by omega⟩ := by
      ext; simp; omega
    rw [hi1, hi2, finTwoDet_swap]
  have hswap_last : finTwoDet (coneDual u₁ u₂)
      (intToRatVec (S.dualVec ⟨S.k - 1, by have := S.hk; omega⟩)) =
      -finTwoDet (intToRatVec (S.dualVec ⟨S.k - 1, by have := S.hk; omega⟩)) (coneDual u₁ u₂) := by
    rw [finTwoDet_swap]
  rw [hfull, hrev, hswap_last]
  ring

/-- **Equation `eq:sumdualvol`**: the signed dual-chain determinant sum of the smooth refined fan
`Σ_{Δ_sails}` equals `v(Δ^*) - ∑_i (S i).dualTrianglesNvol`. -/
theorem sum_refined_det_eq_dualNvol_sub (P : LdpPoly) (S : P.SailFamily) :
    (∑ t : Fin (P.refinedRayCount S),
      ((finTwoDet (smoothConeDual (P.refinedRays S) (cyclicPrev t))
        (smoothConeDual (P.refinedRays S) t) : ℤ) : ℚ)) =
    P.dualNvol - ∑ i : Fin P.c, (S i).dualTrianglesNvol := by
  have hshift : (∑ t : Fin (P.refinedRayCount S),
      ((finTwoDet (smoothConeDual (P.refinedRays S) (cyclicPrev t))
        (smoothConeDual (P.refinedRays S) t) : ℤ) : ℚ)) =
    ∑ t : Fin (P.refinedRayCount S),
      finTwoDet (intToRatVec (smoothConeDual (P.refinedRays S) t))
        (intToRatVec (smoothConeDual (P.refinedRays S) (cyclicNext t))) := by
    refine Fintype.sum_equiv (cyclicNextEquiv (P.refinedRayCount S)).symm _ _ fun t ↦ ?_
    change ((finTwoDet (smoothConeDual (P.refinedRays S) (cyclicPrev t))
        (smoothConeDual (P.refinedRays S) t) : ℤ) : ℚ) =
      finTwoDet (intToRatVec (smoothConeDual (P.refinedRays S) (cyclicPrev t)))
        (intToRatVec (smoothConeDual (P.refinedRays S) (cyclicNext (cyclicPrev t))))
    rw [cyclicNext_cyclicPrev, finTwoDet_rat_intToRat]
  rw [hshift]
  rw [Fintype.sum_equiv (P.refinedIndexEquiv S) _
    (fun p : (i : Fin P.c) × Fin (S i).k ↦
      finTwoDet (intToRatVec (smoothConeDual (P.refinedRays S) (P.refinedIndexEncode S p.1 p.2)))
        (intToRatVec (smoothConeDual (P.refinedRays S)
          (cyclicNext (P.refinedIndexEncode S p.1 p.2)))))
    (fun t ↦ by simp only [refinedIndexEquiv, Equiv.coe_fn_mk, P.refinedIndexEncode_decode S t])]
  rw [Fintype.sum_sigma]
  have hsplit_cone : ∀ i : Fin P.c,
      (∑ j : Fin (S i).k,
        finTwoDet (intToRatVec (smoothConeDual (P.refinedRays S) (P.refinedIndexEncode S i j)))
          (intToRatVec (smoothConeDual (P.refinedRays S)
            (cyclicNext (P.refinedIndexEncode S i j))))) =
      (∑ j ∈ Finset.range ((S i).k - 1),
        if hj : j + 1 < (S i).k then
          finTwoDet (intToRatVec ((S i).dualVec ⟨(S i).k - 1 - j, by omega⟩))
            (intToRatVec ((S i).dualVec ⟨(S i).k - 1 - (j + 1), by omega⟩))
        else 0) +
      finTwoDet (intToRatVec ((S i).dualVec ⟨0, (S i).hk⟩))
        (intToRatVec ((S (cyclicNext i)).dualVec ⟨(S (cyclicNext i)).k - 1,
          by have := (S (cyclicNext i)).hk; omega⟩)) := by
    intro i
    have hsum_range : (∑ j : Fin (S i).k,
        finTwoDet (intToRatVec (smoothConeDual (P.refinedRays S) (P.refinedIndexEncode S i j)))
          (intToRatVec (smoothConeDual (P.refinedRays S)
            (cyclicNext (P.refinedIndexEncode S i j))))) =
      ∑ j ∈ Finset.range (S i).k,
        if hj : j < (S i).k then
          finTwoDet (intToRatVec (smoothConeDual (P.refinedRays S)
            (P.refinedIndexEncode S i ⟨j, hj⟩)))
            (intToRatVec (smoothConeDual (P.refinedRays S)
              (cyclicNext (P.refinedIndexEncode S i ⟨j, hj⟩))))
        else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        if hj : j < (S i).k then
          finTwoDet (intToRatVec (smoothConeDual (P.refinedRays S)
            (P.refinedIndexEncode S i ⟨j, hj⟩)))
            (intToRatVec (smoothConeDual (P.refinedRays S)
              (cyclicNext (P.refinedIndexEncode S i ⟨j, hj⟩))))
        else 0)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dite_eq_left j.isLt]
    rw [hsum_range]
    have hk_eq : (S i).k = ((S i).k - 1) + 1 := by have := (S i).hk; omega
    have hsplit_r : (∑ j ∈ Finset.range (S i).k,
        if hj : j < (S i).k then
          finTwoDet (intToRatVec (smoothConeDual (P.refinedRays S)
            (P.refinedIndexEncode S i ⟨j, hj⟩)))
            (intToRatVec (smoothConeDual (P.refinedRays S)
              (cyclicNext (P.refinedIndexEncode S i ⟨j, hj⟩))))
        else 0) =
      (∑ j ∈ Finset.range ((S i).k - 1),
        if hj : j < (S i).k then
          finTwoDet (intToRatVec (smoothConeDual (P.refinedRays S)
            (P.refinedIndexEncode S i ⟨j, hj⟩)))
            (intToRatVec (smoothConeDual (P.refinedRays S)
              (cyclicNext (P.refinedIndexEncode S i ⟨j, hj⟩))))
        else 0) +
      (if hj : (S i).k - 1 < (S i).k then
        finTwoDet (intToRatVec (smoothConeDual (P.refinedRays S)
          (P.refinedIndexEncode S i ⟨(S i).k - 1, hj⟩)))
          (intToRatVec (smoothConeDual (P.refinedRays S)
            (cyclicNext (P.refinedIndexEncode S i ⟨(S i).k - 1, hj⟩))))
      else 0) := by
      rw [← Finset.sum_range_succ, ← hk_eq]
    rw [hsplit_r, dite_eq_left (by have := (S i).hk; omega)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < (S i).k - 1 := Finset.mem_range.1 hj
      rw [dite_eq_left (by omega), dite_eq_left (by omega),
        P.cyclicNext_refinedIndexEncode S i ⟨j, by omega⟩,
        dite_eq_left (show (⟨j, by omega⟩ : Fin (S i).k).1 + 1 < (S i).k by simp; omega),
        P.smoothConeDual_refinedRays_encode, P.smoothConeDual_refinedRays_encode]
    · rw [P.cyclicNext_refinedIndexEncode S i ⟨(S i).k - 1, by have := (S i).hk; omega⟩,
        dite_eq_right (show ¬((⟨(S i).k - 1, by have := (S i).hk; omega⟩ : Fin (S i).k).1 + 1 <
          (S i).k) by simp; have := (S i).hk; omega),
        P.smoothConeDual_refinedRays_encode, P.smoothConeDual_refinedRays_encode]
      have h0 : (⟨(S i).k - 1 - ((S i).k - 1), by have := (S i).hk; omega⟩ : Fin (S i).k) =
          ⟨0, (S i).hk⟩ := by ext; simp
      have h1 : (⟨(S (cyclicNext i)).k - 1 - 0, by have := (S (cyclicNext i)).hk; omega⟩ :
          Fin (S (cyclicNext i)).k) =
          ⟨(S (cyclicNext i)).k - 1, by have := (S (cyclicNext i)).hk; omega⟩ := by
        ext; simp
      rw [h0, h1]
  simp_rw [hsplit_cone, Finset.sum_add_distrib]
  have hbdry : ∀ i : Fin P.c,
      finTwoDet (intToRatVec ((S i).dualVec ⟨0, (S i).hk⟩))
        (intToRatVec ((S (cyclicNext i)).dualVec ⟨(S (cyclicNext i)).k - 1,
          by have := (S (cyclicNext i)).hk; omega⟩)) =
      finTwoDet (P.dualVert i) (P.dualVert (cyclicNext i)) +
      finTwoDet (intToRatVec ((S i).dualVec ⟨0, (S i).hk⟩)) (P.dualVert i) +
      finTwoDet (P.dualVert (cyclicNext i))
        (intToRatVec ((S (cyclicNext i)).dualVec ⟨(S (cyclicNext i)).k - 1,
          by have := (S (cyclicNext i)).hk; omega⟩)) := by
    intro i
    refine finTwoDet_collinear_split (P.prim (cyclicNext i)).ne_zero ?_ ?_
      (P.ratDot_dualVert_right i) (P.ratDot_dualVert_left (cyclicNext i))
    · have h := (S i).ratDot_dualVec_castSucc ⟨0, (S i).hk⟩
      have hc : (⟨0, (S i).hk⟩ : Fin (S i).k).castSucc = ⟨0, by have := (S i).hk; omega⟩ := rfl
      rwa [hc, (S i).pts_zero] at h
    · have h := (S (cyclicNext i)).ratDot_dualVec_succ
        ⟨(S (cyclicNext i)).k - 1, by have := (S (cyclicNext i)).hk; omega⟩
      have hs : (⟨(S (cyclicNext i)).k - 1, by have := (S (cyclicNext i)).hk; omega⟩ :
          Fin (S (cyclicNext i)).k).succ =
          ⟨(S (cyclicNext i)).k, by omega⟩ := by ext; simp; have := (S (cyclicNext i)).hk; omega
      rw [hs, (S (cyclicNext i)).pts_last] at h
      exact h
  simp_rw [hbdry, Finset.sum_add_distrib]
  have hcyc_sum : (∑ i : Fin P.c,
      finTwoDet (P.dualVert (cyclicNext i))
        (intToRatVec ((S (cyclicNext i)).dualVec ⟨(S (cyclicNext i)).k - 1,
          by have := (S (cyclicNext i)).hk; omega⟩))) =
    ∑ i : Fin P.c,
      finTwoDet (P.dualVert i)
        (intToRatVec ((S i).dualVec ⟨(S i).k - 1, by have := (S i).hk; omega⟩)) :=
    Fintype.sum_equiv (cyclicNextEquiv P.c) _ _ fun _ ↦ rfl
  rw [hcyc_sum, ← P.dualNvol_def]
  have hcombine : (∑ i : Fin P.c,
      ∑ j ∈ Finset.range ((S i).k - 1),
        if hj : j + 1 < (S i).k then
          finTwoDet (intToRatVec ((S i).dualVec ⟨(S i).k - 1 - j, by omega⟩))
            (intToRatVec ((S i).dualVec ⟨(S i).k - 1 - (j + 1), by omega⟩))
        else 0) +
      (∑ i : Fin P.c, finTwoDet (P.dualVert i)
        (intToRatVec ((S i).dualVec ⟨(S i).k - 1, by have := (S i).hk; omega⟩))) +
      (∑ i : Fin P.c, finTwoDet (intToRatVec ((S i).dualVec ⟨0, (S i).hk⟩)) (P.dualVert i)) =
    -∑ i : Fin P.c, (S i).dualTrianglesNvol := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact cone_dual_chain_telescoping (S i)
  linarith

/-- **Equation `eq:diff1`**:
`12 = v(Δ^*) + ∑_i k_{σ_i} - ∑_i (S i).dualTrianglesNvol`. -/
theorem twelve_eq_dualNvol_add_sails_sub (P : LdpPoly) (S : P.SailFamily) :
    (12 : ℚ) = P.dualNvol + (P.refinedRayCount S : ℚ) -
      ∑ i : Fin P.c, (S i).dualTrianglesNvol := by
  have h12Z :=
    PaperLib.Toric.IsSmoothPlanarFanRays.sum_det_smoothConeDual_eq
      (P.isSmoothPlanarFanRays_refinedRays S)
  have h12Q : (∑ t : Fin (P.refinedRayCount S),
      ((finTwoDet (smoothConeDual (P.refinedRays S) (cyclicPrev t))
        (smoothConeDual (P.refinedRays S) t) : ℤ) : ℚ)) =
      12 - (P.refinedRayCount S : ℚ) := by
    have hcast : ((∑ t : Fin (P.refinedRayCount S),
        finTwoDet (smoothConeDual (P.refinedRays S) (cyclicPrev t))
          (smoothConeDual (P.refinedRays S) t) : ℤ) : ℚ) =
        ((12 - (P.refinedRayCount S : ℤ) : ℤ) : ℚ) := by exact_mod_cast h12Z
    push_cast at hcast
    exact hcast
  rw [P.sum_refined_det_eq_dualNvol_sub S] at h12Q
  linarith

end LdpPoly

end Papers.arxiv_2309_02339
