module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04350.TreePolygonShavedCore

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate Bounds and Leg Helpers for the Shaved Polygon (`arXiv:2303.04350`, Section 4)

This module establishes endpoint coordinates, perpendicular height bounds, and leg-projection
properties for the shaved offset polygon `shavedPoly CT SP`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace Real

/-! ### Endpoint Coordinates and Height Bounds for `shavedPoly` -/

section ShavedCoords

/-- Helper: at any non-leaf corner `i`, `cross2 d_in (CT.chainDir i) ≠ 0`. -/
theorem corner_cross2_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m)
    {G : TreeGeomConsts T CT} {i : Fin m} (hnl : ¬ IsLeafVertex T (CT.vert i)) :
    cross2 (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)) (CT.chainDir i) ≠ 0 := by
  have h1 := G.hsin i hnl
  have hpos : 0 < |cross2 (unitDir (T.pos (CT.vert i)) (T.pos (CT.dart i).1.1)) (CT.chainDir i)| :=
    lt_of_lt_of_le G.hs_sin h1
  exact abs_pos.mp hpos

/-- Helper: if chain `i` ends at a `B`-leaf `p.2`, then `IsShavedChainFor CT p i`. -/
theorem isShavedChainFor_of_end_legLeaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) {p : V × V} (hp : p ∈ B) {i : Fin m}
    (hve : CT.vert (finRotate m i) = p.2) :
    IsShavedChainFor CT p i := by
  have h := (leg_leaf_chains_spec CT hnc spec hp hve).2.1
  rwa [Equiv.symm_apply_apply] at h

/-- Helper: if `CT.vert i` is a leaf and `i` is not preceded by a shaved chain, then `CT.vert i` is
not a `B`-leaf (`p.2`). -/
theorem not_legLeaf_of_not_shaved_in {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) {i : Fin m}
    (hnot_in : ¬ IsShavedChain CT B ((finRotate m).symm i)) :
    ∀ p ∈ B, CT.vert i ≠ p.2 := fun p hp hvi ↦
  hnot_in ⟨p, hp, (leg_leaf_chains_spec CT hnc spec hp hvi).2.1⟩

/-- Helper: if `CT.vert i` is a non-`B` leaf, then `shavedPoly CT SP i = offsetPoly CT SP.P i`. -/
theorem shavedPoly_of_nonB_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) {hnc : T.IsNoncrossing}
    {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {i : Fin m}
    (hl : IsLeafVertex T (CT.vert i)) (hnotB : ∀ p ∈ B, CT.vert i ≠ p.2) :
    shavedPoly CT SP i = offsetPoly CT SP.P i := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  refine shavedPoly_of_unshaved CT SP hnotB
    (fun h ↦ not_isLeafVertex_of_isShavedChain CT hnc spec h hl) ?_
  rintro ⟨p, hp, hsub, _⟩
  have hv_in : T.pos (CT.vert i) ∈ segment ℝ (T.pos p.1) (T.pos p.2) := by
    have hmem : T.pos (CT.vert (finRotate m ((finRotate m).symm i))) ∈
        CT.chainSeg ((finRotate m).symm i) := right_mem_segment ℝ _ _
    rw [Equiv.apply_symm_apply] at hmem; exact hsub hmem
  obtain ⟨hp_ne, _, ⟨w₁, w₂, hw₁, hw₂, hw12⟩, hseg_sub⟩ := spec.hB_struct p hp
  have hne1 : CT.vert i ≠ p.1 := fun hEq ↦ by
    obtain ⟨w, _, huniq⟩ := (isLeafVertex_iff T _).mp hl
    rw [hEq] at huniq; exact hw12 ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
  have hne2 : CT.vert i ≠ p.2 := hnotB p hp
  have hv_open : T.pos (CT.vert i) ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) := by
    rw [openSegment_eq_segment_sdiff (fun h ↦ hp_ne (hnc_raw.2.1 h))]
    exact ⟨hv_in, fun h ↦ h.elim (fun h ↦ hne1 (hnc_raw.2.1 h)) (fun h ↦ hne2 (hnc_raw.2.1 h))⟩
  exact not_isLeafVertex_of_mem_openSegment hnc (fun h ↦ hp_ne (hnc_raw.2.1 h)) hseg_sub hv_open hl

/-- Start-endpoint coordinates `(x_0, h_0)` of `shavedPoly CT SP i` in the chain frame
`(CT.chainDir i, CT.rightNormal i)`. -/
theorem shavedPoly_start_coords {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) (i : Fin m) :
    let a := T.pos (CT.vert i)
    let u := CT.chainDir i
    let n := CT.rightNormal i
    (∀ p ∈ B, CT.vert i = p.2 →
      inner ℝ (shavedPoly CT SP i - a) u = -SP.P.δ ∧
      inner ℝ (shavedPoly CT SP i - a) n = -SP.η_leg p) ∧
    (IsLeafVertex T (CT.vert i) → (∀ p ∈ B, CT.vert i ≠ p.2) →
      shavedPoly CT SP i = offsetPoly CT SP.P i) ∧
    (¬ IsLeafVertex T (CT.vert i) →
      |inner ℝ (shavedPoly CT SP i - a) u| ≤ SP.P.δ / 4 ∧
      (IsShavedChain CT B i → inner ℝ (shavedPoly CT SP i - a) n = -SP.e₁) ∧
      (¬ IsShavedChain CT B i → inner ℝ (shavedPoly CT SP i - a) n = SP.P.ε)) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  set a := T.pos (CT.vert i)
  set u := CT.chainDir i
  set n := CT.rightNormal i
  have hu_n : ‖u‖ = 1 := CT.norm_chainDir hnc i
  have hn_n : ‖n‖ = 1 := CT.norm_rightNormal hnc i
  have hun : inner ℝ u n = 0 := by
    rw [show n = -rot90 u from rfl, inner_neg_right, inner_self_rot90, neg_zero]
  have hnu : inner ℝ n u = 0 := by rw [real_inner_comm, hun]
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_n, one_pow]
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn_n, one_pow]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hvi
    have hleaf := (leg_leaf_chains_spec CT hnc spec hp hvi).1
    have hdin_eq : unitDir a (T.pos (CT.dart i).1.1) = u := by
      have hnx := nextDart_at_leaf hnc hleaf
      change unitDir a (T.pos (CT.dart i).1.1) = unitDir a (T.pos (nextDart T (CT.dart i)).1.2)
      rw [hnx]
    have hdiff : shavedPoly CT SP i - a = SP.P.δ • (-u) + SP.η_leg p • (-n) := by
      rw [shavedPoly_of_legLeaf CT SP hp hvi]
      rw [show T.pos (CT.vert i) = a from rfl, hdin_eq,
        show rot90 u = -n from by rw [show n = -rot90 u from rfl, neg_neg]]
      abel
    rw [hdiff, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, inner_neg_left, inner_neg_left,
      inner_neg_left, inner_neg_left, huu, hnu, hun, hnn]
    exact ⟨by ring, by ring⟩
  · intro hl hnotB
    exact shavedPoly_of_nonB_leaf CT SP hl hnotB
  · intro hnl
    set d_in := unitDir a (T.pos (CT.dart i).1.1)
    have hdin_n : ‖d_in‖ = 1 := norm_unitDir (fun h ↦ (CT.dart i).2.ne' (hnc_raw.2.1 h))
    have hcr_ne : cross2 d_in u ≠ 0 := corner_cross2_ne_zero CT (G := G) hnl
    have hsin_b : G.s_sin ≤ |cross2 d_in u| := G.hsin i hnl
    have he1_le : SP.e₁ ≤ SP.P.ε := by
      have := SP.he₁_sin; nlinarith [G.hs_sin_le, SP.P.hε_pos]
    by_cases hsh_out : IsShavedChain CT B i
    · have hdiff : shavedPoly CT SP i - a = miterVec2 d_in u SP.P.ε (-SP.e₁) := by
        rw [shavedPoly_of_shaved_out CT SP hsh_out]; abel
      rw [hdiff]
      refine ⟨?_, fun _ ↦ inner_miterVec2_out hcr_ne SP.P.ε (-SP.e₁), fun h ↦ (h hsh_out).elim⟩
      calc |inner ℝ (miterVec2 d_in u SP.P.ε (-SP.e₁)) u|
          ≤ ‖miterVec2 d_in u SP.P.ε (-SP.e₁)‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ = ‖miterVec2 d_in u SP.P.ε (-SP.e₁)‖ := by rw [hu_n, mul_one]
        _ ≤ (|SP.P.ε| + |-SP.e₁|) / |cross2 d_in u| := norm_miterVec2_le hdin_n hu_n _ _
        _ ≤ (2 * SP.P.ε) / G.s_sin := by
            rw [abs_of_pos SP.P.hε_pos, abs_neg, abs_of_pos SP.he₁_pos]
            exact div_le_div₀ (by linarith [SP.P.hε_pos]) (by linarith) G.hs_sin hsin_b
        _ = (2 / G.s_sin) * SP.P.ε := by ring
        _ ≤ SP.P.δ / 4 := SP.hε_sin
    · by_cases hsh_in : IsShavedChain CT B ((finRotate m).symm i)
      · have hdiff : shavedPoly CT SP i - a = miterVec2 d_in u (-SP.e₁) SP.P.ε := by
          rw [shavedPoly_of_shaved_in CT SP hnl hsh_in]; abel
        rw [hdiff]
        refine ⟨?_, fun h ↦ (hsh_out h).elim, fun _ ↦ inner_miterVec2_out hcr_ne (-SP.e₁) SP.P.ε⟩
        calc |inner ℝ (miterVec2 d_in u (-SP.e₁) SP.P.ε) u|
            ≤ ‖miterVec2 d_in u (-SP.e₁) SP.P.ε‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ = ‖miterVec2 d_in u (-SP.e₁) SP.P.ε‖ := by rw [hu_n, mul_one]
          _ ≤ (|-SP.e₁| + |SP.P.ε|) / |cross2 d_in u| := norm_miterVec2_le hdin_n hu_n _ _
          _ ≤ (2 * SP.P.ε) / G.s_sin := by
              rw [abs_of_pos SP.P.hε_pos, abs_neg, abs_of_pos SP.he₁_pos]
              exact div_le_div₀ (by linarith [SP.P.hε_pos]) (by linarith) G.hs_sin hsin_b
          _ = (2 / G.s_sin) * SP.P.ε := by ring
          _ ≤ SP.P.δ / 4 := SP.hε_sin
      · have hnotB : ∀ p ∈ B, CT.vert i ≠ p.2 := not_legLeaf_of_not_shaved_in CT hnc spec hsh_in
        rw [shavedPoly_of_unshaved CT SP hnotB hsh_out hsh_in]
        have hc0 := (offsetPoly_chain_endpoints_coords CT hnc hmin hs SP.P i).1
        simp only [hnl, ↓reduceIte] at hc0
        exact ⟨hc0.1, fun h ↦ (hsh_out h).elim, fun _ ↦ hc0.2⟩

/-- End-endpoint coordinates `(x_1, h_1)` of `shavedPoly CT SP (finRotate m i)` in the chain frame
`(CT.chainDir i, CT.rightNormal i)`. -/
theorem shavedPoly_end_coords {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) (i : Fin m) :
    let a := T.pos (CT.vert i)
    let b := T.pos (CT.vert (finRotate m i))
    let u := CT.chainDir i
    let n := CT.rightNormal i
    let L := ‖b - a‖
    (∀ p ∈ B, CT.vert (finRotate m i) = p.2 →
      inner ℝ (shavedPoly CT SP (finRotate m i) - a) u = L + SP.P.δ ∧
      inner ℝ (shavedPoly CT SP (finRotate m i) - a) n = SP.η_leg p) ∧
    (IsLeafVertex T (CT.vert (finRotate m i)) → (∀ p ∈ B, CT.vert (finRotate m i) ≠ p.2) →
      shavedPoly CT SP (finRotate m i) = offsetPoly CT SP.P (finRotate m i)) ∧
    (¬ IsLeafVertex T (CT.vert (finRotate m i)) →
      |inner ℝ (shavedPoly CT SP (finRotate m i) - a) u - L| ≤ SP.P.δ / 4 ∧
      (IsShavedChain CT B i → inner ℝ (shavedPoly CT SP (finRotate m i) - a) n = -SP.e₁) ∧
      (¬ IsShavedChain CT B i → inner ℝ (shavedPoly CT SP (finRotate m i) - a) n = SP.P.ε)) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  set j := finRotate m i
  set a := T.pos (CT.vert i)
  set b := T.pos (CT.vert j)
  set u := CT.chainDir i
  set n := CT.rightNormal i
  set L := ‖b - a‖
  have hu_n : ‖u‖ = 1 := CT.norm_chainDir hnc i
  have hn_n : ‖n‖ = 1 := CT.norm_rightNormal hnc i
  have hun : inner ℝ u n = 0 := by
    rw [show n = -rot90 u from rfl, inner_neg_right, inner_self_rot90, neg_zero]
  have hnu : inner ℝ n u = 0 := by rw [real_inner_comm, hun]
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_n, one_pow]
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, hn_n, one_pow]
  have hba : b - a = L • u := by rw [sub_eq_norm_smul_unitDir, (CT.chain_endpoints_dir hnc i).2]
  have hsplit : shavedPoly CT SP j - a = (shavedPoly CT SP j - b) + L • u := by rw [← hba]; abel
  have hdin_j : unitDir b (T.pos (CT.dart j).1.1) = -u := by
    have h1 := CT.chainDart_unitDir i (CT.chainLen_pos i) le_rfl
    rw [CornerTour.chainDart_eq, CT.chain_end i] at h1
    dsimp only [b, u, j]; rw [← h1, unitDir_symm]; rfl
  have hrot_neg : rot90 (-u) = n := by rw [rot90_neg]; rfl
  have hprev_j : (finRotate m).symm j = i := (finRotate m).symm_apply_apply i
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hvj
    have hdiff : shavedPoly CT SP j - b = SP.P.δ • u + SP.η_leg p • n := by
      rw [shavedPoly_of_legLeaf CT SP hp hvj]
      rw [show T.pos (CT.vert j) = b from rfl, hdin_j, neg_neg, hrot_neg]; abel
    rw [hsplit, hdiff, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, huu, hnu, hun, hnn]
    exact ⟨by ring, by ring⟩
  · intro hl hnotB
    exact shavedPoly_of_nonB_leaf CT SP hl hnotB
  · intro hnl
    have hdin_n : ‖unitDir b (T.pos (CT.dart j).1.1)‖ = 1 :=
      norm_unitDir (fun h ↦ (CT.dart j).2.ne' (hnc_raw.2.1 h))
    have hcr_ne : cross2 (unitDir b (T.pos (CT.dart j).1.1)) (CT.chainDir j) ≠ 0 :=
      corner_cross2_ne_zero CT (G := G) hnl
    have hsin_b : G.s_sin ≤ |cross2 (unitDir b (T.pos (CT.dart j).1.1)) (CT.chainDir j)| :=
      G.hsin j hnl
    have he1_le : SP.e₁ ≤ SP.P.ε := by
      have := SP.he₁_sin; nlinarith [G.hs_sin_le, SP.P.hε_pos]
    have hrot_eq : n = rot90 (unitDir b (T.pos (CT.dart j).1.1)) := by rw [hdin_j, hrot_neg]
    by_cases hsh_out : IsShavedChain CT B j
    · have hnot_in : ¬ IsShavedChain CT B i := fun hi ↦
        not_both_consecutive_shaved CT spec j ⟨hprev_j.symm ▸ hi, hsh_out⟩
      have hdiff : shavedPoly CT SP j - b =
          miterVec2 (unitDir b (T.pos (CT.dart j).1.1)) (CT.chainDir j) SP.P.ε (-SP.e₁) := by
        rw [shavedPoly_of_shaved_out CT SP hsh_out]; abel
      rw [hsplit, hdiff, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        huu, hun, mul_one, mul_zero, add_zero, add_sub_cancel_right]
      refine ⟨?_, fun hi ↦ (hnot_in hi).elim, fun _ ↦ ?_⟩
      · calc |inner ℝ (miterVec2 _ (CT.chainDir j) SP.P.ε (-SP.e₁)) u|
            ≤ ‖miterVec2 _ (CT.chainDir j) SP.P.ε (-SP.e₁)‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ = ‖miterVec2 _ (CT.chainDir j) SP.P.ε (-SP.e₁)‖ := by rw [hu_n, mul_one]
          _ ≤ (|SP.P.ε| + |-SP.e₁|) / |cross2 _ (CT.chainDir j)| :=
                norm_miterVec2_le hdin_n (CT.norm_chainDir hnc j) _ _
          _ ≤ (2 * SP.P.ε) / G.s_sin := by
                rw [abs_of_pos SP.P.hε_pos, abs_neg, abs_of_pos SP.he₁_pos]
                exact div_le_div₀ (by linarith [SP.P.hε_pos]) (by linarith) G.hs_sin hsin_b
          _ = (2 / G.s_sin) * SP.P.ε := by ring
          _ ≤ SP.P.δ / 4 := SP.hε_sin
      · rw [hrot_eq]; exact inner_miterVec2_in hcr_ne SP.P.ε (-SP.e₁)
    · by_cases hsh_in : IsShavedChain CT B i
      · have hdiff : shavedPoly CT SP j - b =
            miterVec2 (unitDir b (T.pos (CT.dart j).1.1)) (CT.chainDir j) (-SP.e₁) SP.P.ε := by
          rw [shavedPoly_of_shaved_in CT SP hnl (hprev_j.symm ▸ hsh_in)]; abel
        rw [hsplit, hdiff, inner_add_left, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, huu, hun, mul_one, mul_zero, add_zero, add_sub_cancel_right]
        refine ⟨?_, fun _ ↦ ?_, fun h ↦ (h hsh_in).elim⟩
        · calc |inner ℝ (miterVec2 _ (CT.chainDir j) (-SP.e₁) SP.P.ε) u|
              ≤ ‖miterVec2 _ (CT.chainDir j) (-SP.e₁) SP.P.ε‖ * ‖u‖ := abs_real_inner_le_norm _ _
            _ = ‖miterVec2 _ (CT.chainDir j) (-SP.e₁) SP.P.ε‖ := by rw [hu_n, mul_one]
            _ ≤ (|-SP.e₁| + |SP.P.ε|) / |cross2 _ (CT.chainDir j)| :=
                  norm_miterVec2_le hdin_n (CT.norm_chainDir hnc j) _ _
            _ ≤ (2 * SP.P.ε) / G.s_sin := by
                  rw [abs_of_pos SP.P.hε_pos, abs_neg, abs_of_pos SP.he₁_pos]
                  exact div_le_div₀ (by linarith [SP.P.hε_pos]) (by linarith) G.hs_sin hsin_b
            _ = (2 / G.s_sin) * SP.P.ε := by ring
            _ ≤ SP.P.δ / 4 := SP.hε_sin
        · rw [hrot_eq]; exact inner_miterVec2_in hcr_ne (-SP.e₁) SP.P.ε
      · have hnotB : ∀ p ∈ B, CT.vert j ≠ p.2 :=
          not_legLeaf_of_not_shaved_in CT hnc spec (hprev_j.symm ▸ hsh_in)
        rw [shavedPoly_of_unshaved CT SP hnotB hsh_out (hprev_j.symm ▸ hsh_in)]
        have hc1 := (offsetPoly_chain_endpoints_coords CT hnc hmin hs SP.P i).2
        have hnl' : ¬ IsLeafVertex T (CT.vert (finRotate m i)) := hnl
        simp only [hnl', ↓reduceIte] at hc1
        exact ⟨hc1.1, fun hi ↦ (hsh_in hi).elim, fun _ ↦ hc1.2⟩

/-- Height trichotomy along every non-shaved edge `i` (`¬ IsShavedChain CT B i`) of
`shavedPoly CT SP`. -/
theorem shavedPoly_nonshaved_height_or_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {i : Fin m} (hnot_sh : ¬ IsShavedChain CT B i)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ (shavedPoly CT SP).edgeSet ℝ i) :
    let a := T.pos (CT.vert i)
    let b := T.pos (CT.vert (finRotate m i))
    let u := CT.chainDir i
    let n := CT.rightNormal i
    let L := ‖b - a‖
    0 < inner ℝ (z - a) n ∨
    (IsLeafVertex T (CT.vert i) ∧ ¬ IsLeafToLeafChain CT i ∧
      inner ℝ (z - a) u < -SP.P.δ / 2 ∧ ‖z - a‖ < 2 * SP.P.δ) ∨
    (IsLeafVertex T (CT.vert (finRotate m i)) ∧ ¬ IsLeafToLeafChain CT i ∧
      L + SP.P.δ / 2 < inner ℝ (z - a) u ∧ ‖z - b‖ < 2 * SP.P.δ) := by
  classical
  set a := T.pos (CT.vert i)
  set b := T.pos (CT.vert (finRotate m i))
  set u := CT.chainDir i
  set n := CT.rightNormal i
  set L := ‖b - a‖
  have hL_le : L ≤ G.D_max := G.hD (CT.vert (finRotate m i)) (CT.vert i)
  have hD_nn : 0 ≤ G.D_max := by linarith [G.hD_max]
  have hs_c := shavedPoly_start_coords CT hmin hs SP i
  have he_c := shavedPoly_end_coords CT hmin hs SP i
  have hnotB_end : ∀ p ∈ B, CT.vert (finRotate m i) ≠ p.2 := fun p hp hv ↦
    hnot_sh ⟨p, hp, isShavedChainFor_of_end_legLeaf CT hnc spec hp hv⟩
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hz
  rcases hz with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
  set p0 := shavedPoly CT SP i
  set p1 := shavedPoly CT SP (finRotate m i)
  have hcomb : s₀ • p0 + t₀ • p1 - a = s₀ • (p0 - a) + t₀ • (p1 - a) := by
    calc s₀ • p0 + t₀ • p1 - a
        = s₀ • p0 + t₀ • p1 - (s₀ + t₀) • a := by rw [hst₀, one_smul]
      _ = s₀ • (p0 - a) + t₀ • (p1 - a) := by module
  have hx_eq : inner ℝ (s₀ • p0 + t₀ • p1 - a) u =
      s₀ * inner ℝ (p0 - a) u + t₀ * inner ℝ (p1 - a) u := by
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hh_eq : inner ℝ (s₀ • p0 + t₀ • p1 - a) n =
      s₀ * inner ℝ (p0 - a) n + t₀ * inner ℝ (p1 - a) n := by
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  by_cases hpos : 0 < inner ℝ (s₀ • p0 + t₀ • p1 - a) n
  · exact Or.inl hpos
  · push Not at hpos; rw [hh_eq] at hpos
    have hprod_lt : ∀ (c w : ℝ), 0 ≤ w → w ≤ 2 * (G.D_max + SP.P.δ) →
        c * (SP.P.ε + SP.P.η) ≤ SP.P.η → c * w < SP.P.δ / 2 := by
      intro c w hw_nn hw_le hc_sm
      have h1 : (c * w) * (SP.P.ε + SP.P.η) ≤ w * SP.P.η := by
        have := mul_le_mul_of_nonneg_left hc_sm hw_nn; linarith only [this]
      have h2 : w * SP.P.η ≤ 2 * (G.D_max + SP.P.δ) * SP.P.η :=
        mul_le_mul_of_nonneg_right hw_le SP.P.hη_pos.le
      have h3 : 2 * (G.D_max + SP.P.δ) * SP.P.η ≤ SP.P.ε * SP.P.δ / 4 := by
        linarith only [SP.P.hη_cross]
      have h4 : SP.P.ε * SP.P.δ / 4 < (SP.P.δ / 2) * (SP.P.ε + SP.P.η) := by
        nlinarith only [SP.P.hε_pos, SP.P.hη_pos, SP.P.hδ_pos]
      exact lt_of_mul_lt_mul_right (h1.trans_lt ((h2.trans h3).trans_lt h4))
        (by linarith only [SP.P.hε_pos, SP.P.hη_pos])
    have hη_lt : SP.P.η < SP.P.δ / 2 := by
      have hM1 : 1 ≤ 2 / G.c_gap := by rw [one_le_div G.hc_gap]; exact G.hc_gap_le
      have hε_le : SP.P.ε ≤ SP.P.δ / 4 := by nlinarith [SP.P.hε_miter, SP.P.hε_pos]
      linarith only [SP.P.hη_eps, hε_le, SP.P.hδ_pos]
    by_cases hl0 : IsLeafVertex T (CT.vert i) <;>
    by_cases hl1 : IsLeafVertex T (CT.vert (finRotate m i))
    · exfalso
      have hL2L : IsLeafToLeafChain CT i := (isLeafToLeafChain_iff CT i).mpr ⟨hl0, hl1⟩
      have hnotB0 : ∀ p ∈ B, CT.vert i ≠ p.2 := fun p hp hvi ↦
        (leg_leaf_chains_spec CT hnc spec hp hvi).2.2.2.2.2.1 hL2L
      have hp0_eq : p0 = offsetPoly CT SP.P i := hs_c.2.1 hl0 hnotB0
      have hp1_eq : p1 = offsetPoly CT SP.P (finRotate m i) := he_c.2.1 hl1 hnotB_end
      have hco := offsetPoly_chain_endpoints_coords CT hnc hmin hs SP.P i
      have hc0 := hco.1; simp only [hl0, hL2L, ↓reduceIte] at hc0
      have hc1 := hco.2; simp only [hl1, hL2L, ↓reduceIte] at hc1
      rw [hp0_eq, hp1_eq, hc0.2, hc1.2, ← add_mul, hst₀, one_mul] at hpos
      linarith only [hpos, SP.P.hη_pos]
    · have hnotL2L : ¬ IsLeafToLeafChain CT i := fun h ↦ hl1 ((isLeafToLeafChain_iff CT i).mp h).2
      have hstart_x_h : inner ℝ (p0 - a) u = -SP.P.δ ∧ -SP.P.η ≤ inner ℝ (p0 - a) n := by
        by_cases hex : ∃ p ∈ B, CT.vert i = p.2
        · obtain ⟨p, hp, hvi⟩ := hex
          have h1 := hs_c.1 p hp hvi
          exact ⟨h1.1, by linarith only [h1.2, SP.hη_leg_eta p hp]⟩
        · have hnotB0 : ∀ p ∈ B, CT.vert i ≠ p.2 := fun p hp hv ↦ hex ⟨p, hp, hv⟩
          rw [show p0 = offsetPoly CT SP.P i from hs_c.2.1 hl0 hnotB0]
          have hc0 := (offsetPoly_chain_endpoints_coords CT hnc hmin hs SP.P i).1
          simp only [hl0, hnotL2L, ↓reduceIte] at hc0
          refine ⟨hc0.1, ?_⟩
          split_ifs at hc0 with h <;> linarith only [hc0.2, SP.P.hη_pos]
      have hend_c := he_c.2.2 hl1
      have hh1_eq : inner ℝ (p1 - a) n = SP.P.ε := hend_c.2.2 hnot_sh
      have hx1_le : inner ℝ (p1 - a) u ≤ L + SP.P.δ / 4 := by linarith only [(abs_le.mp hend_c.1).2]
      have ht_small : t₀ * (SP.P.ε + SP.P.η) ≤ SP.P.η := by
        have h1 : s₀ * (-SP.P.η) ≤ s₀ * inner ℝ (p0 - a) n :=
          mul_le_mul_of_nonneg_left hstart_x_h.2 hs₀
        rw [hh1_eq] at hpos
        have hs0_eq : s₀ = 1 - t₀ := by linarith only [hst₀]
        have h2 : (1 - t₀) * (-SP.P.η) + t₀ * SP.P.ε ≤ 0 := by
          rw [← hs0_eq]; linarith only [h1, hpos]
        linarith only [h2]
      have ht_x : t₀ * (L + SP.P.δ / 4 + SP.P.δ) < SP.P.δ / 2 :=
        hprod_lt t₀ (L + SP.P.δ / 4 + SP.P.δ) (by linarith only [norm_nonneg (b - a), SP.P.hδ_pos])
          (by linarith only [hL_le, hD_nn, SP.P.hδ_pos]) ht_small
      have hx_lt : inner ℝ (s₀ • p0 + t₀ • p1 - a) u < -SP.P.δ / 2 := by
        rw [hx_eq, hstart_x_h.1]
        have h1 : t₀ * inner ℝ (p1 - a) u ≤ t₀ * (L + SP.P.δ / 4) :=
          mul_le_mul_of_nonneg_left hx1_le ht₀
        have hs0_eq : s₀ = 1 - t₀ := by linarith only [hst₀]
        rw [hs0_eq]; linarith only [h1, ht_x]
      have hp0a : ‖p0 - a‖ ≤ SP.P.δ + SP.P.η := by
        by_cases hex : ∃ p ∈ B, CT.vert i = p.2
        · obtain ⟨p, hp, hvi⟩ := hex
          have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
          have hdin_n : ‖unitDir a (T.pos (CT.dart i).1.1)‖ = 1 :=
            norm_unitDir (fun h ↦ (CT.dart i).2.ne' (hnc_raw.2.1 h))
          have hsub : p0 - a = SP.P.δ • (-unitDir a (T.pos (CT.dart i).1.1)) +
              SP.η_leg p • rot90 (unitDir a (T.pos (CT.dart i).1.1)) := by
            rw [show p0 = shavedPoly CT SP i from rfl, shavedPoly_of_legLeaf CT SP hp hvi]
            abel
          rw [hsub]
          calc ‖SP.P.δ • (-unitDir a (T.pos (CT.dart i).1.1)) +
                SP.η_leg p • rot90 (unitDir a (T.pos (CT.dart i).1.1))‖
              ≤ ‖SP.P.δ • (-unitDir a (T.pos (CT.dart i).1.1))‖ +
                ‖SP.η_leg p • rot90 (unitDir a (T.pos (CT.dart i).1.1))‖ := norm_add_le _ _
            _ = SP.P.δ + SP.η_leg p := by
                rw [norm_smul, norm_smul, norm_neg, norm_rot90, hdin_n,
                  Real.norm_of_nonneg SP.P.hδ_pos.le,
                  Real.norm_of_nonneg (SP.hη_leg_pos p hp).le]; ring
            _ ≤ SP.P.δ + SP.P.η := by linarith [SP.hη_leg_eta p hp]
        · rw [show p0 = offsetPoly CT SP.P i from hs_c.2.1 hl0 (fun p hp hv ↦ hex ⟨p, hp, hv⟩)]
          exact offsetPoly_vert_dist CT hnc SP.P i
      have hnorm_p1 : ‖p1 - a‖ ≤ L + 2 * SP.P.δ := by
        have htri : ‖p1 - a‖ ≤ ‖p1 - b‖ + ‖b - a‖ := by
          have : p1 - a = (p1 - b) + (b - a) := by abel
          rw [this]; exact norm_add_le _ _
        linarith only [htri, shavedPoly_vert_dist_lt_two_delta CT SP (finRotate m i)]
      have ht_norm : t₀ * (L + 2 * SP.P.δ) < SP.P.δ / 2 :=
        hprod_lt t₀ (L + 2 * SP.P.δ) (by linarith only [norm_nonneg (b - a), SP.P.hδ_pos])
          (by linarith only [hL_le, hD_nn, SP.P.hδ_pos]) ht_small
      have hdist : ‖s₀ • p0 + t₀ • p1 - a‖ < 2 * SP.P.δ := by
        calc ‖s₀ • p0 + t₀ • p1 - a‖ = ‖s₀ • (p0 - a) + t₀ • (p1 - a)‖ := by rw [hcomb]
          _ ≤ ‖s₀ • (p0 - a)‖ + ‖t₀ • (p1 - a)‖ := norm_add_le _ _
          _ = s₀ * ‖p0 - a‖ + t₀ * ‖p1 - a‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hs₀, Real.norm_of_nonneg ht₀]
          _ ≤ 1 * (SP.P.δ + SP.P.η) + t₀ * (L + 2 * SP.P.δ) :=
              add_le_add (mul_le_mul (by linarith only [ht₀,
                hst₀]) hp0a (norm_nonneg _) zero_le_one)
                (mul_le_mul_of_nonneg_left hnorm_p1 ht₀)
          _ < 2 * SP.P.δ := by linarith only [hη_lt, ht_norm]
      exact Or.inr (Or.inl ⟨hl0, hnotL2L, hx_lt, hdist⟩)
    · have hnotL2L : ¬ IsLeafToLeafChain CT i := fun h ↦ hl0 ((isLeafToLeafChain_iff CT i).mp h).1
      have hstart_c := hs_c.2.2 hl0
      have hh0_eq : inner ℝ (p0 - a) n = SP.P.ε := hstart_c.2.2 hnot_sh
      have hx0_ge : -(SP.P.δ / 4) ≤ inner ℝ (p0 - a) u := (abs_le.mp hstart_c.1).1
      have hp1_eq : p1 = offsetPoly CT SP.P (finRotate m i) := he_c.2.1 hl1 hnotB_end
      have hc1 := (offsetPoly_chain_endpoints_coords CT hnc hmin hs SP.P i).2
      simp only [hl1, hnotL2L, ↓reduceIte] at hc1
      have hh1_ge : -SP.P.η ≤ inner ℝ (p1 - a) n := by
        rw [hp1_eq]; split_ifs at hc1 with h <;> linarith only [hc1.2, SP.P.hη_pos]
      have hs_small : s₀ * (SP.P.ε + SP.P.η) ≤ SP.P.η := by
        have h1 : t₀ * (-SP.P.η) ≤ t₀ * inner ℝ (p1 - a) n :=
          mul_le_mul_of_nonneg_left hh1_ge ht₀
        rw [hh0_eq] at hpos
        have ht0_eq : t₀ = 1 - s₀ := by linarith only [hst₀]
        have h2 : s₀ * SP.P.ε + (1 - s₀) * (-SP.P.η) ≤ 0 := by
          rw [← ht0_eq]; linarith only [h1, hpos]
        linarith only [h2]
      have hs_x : s₀ * (L + SP.P.δ + SP.P.δ / 4) < SP.P.δ / 2 :=
        hprod_lt s₀ (L + SP.P.δ + SP.P.δ / 4) (by linarith only [norm_nonneg (b - a), SP.P.hδ_pos])
          (by linarith only [hL_le, hD_nn, SP.P.hδ_pos]) hs_small
      have hx_gt : L + SP.P.δ / 2 < inner ℝ (s₀ • p0 + t₀ • p1 - a) u := by
        rw [hx_eq, hp1_eq, hc1.1]
        have h1 : s₀ * (-(SP.P.δ / 4)) ≤ s₀ * inner ℝ (p0 - a) u :=
          mul_le_mul_of_nonneg_left hx0_ge hs₀
        have ht0_eq : t₀ = 1 - s₀ := by linarith only [hst₀]
        rw [ht0_eq]; linarith only [h1, hs_x]
      have hcomb_b : s₀ • p0 + t₀ • p1 - b = s₀ • (p0 - b) + t₀ • (p1 - b) := by
        calc s₀ • p0 + t₀ • p1 - b = s₀ • p0 + t₀ • p1 - (s₀ + t₀) • b := by rw [hst₀, one_smul]
          _ = s₀ • (p0 - b) + t₀ • (p1 - b) := by module
      have hp1b : ‖p1 - b‖ ≤ SP.P.δ + SP.P.η :=
        hp1_eq ▸ offsetPoly_vert_dist CT hnc SP.P (finRotate m i)
      have hnorm_p0 : ‖p0 - b‖ ≤ L + 2 * SP.P.δ := by
        have htri : ‖p0 - b‖ ≤ ‖p0 - a‖ + ‖b - a‖ := by
          have : p0 - b = (p0 - a) - (b - a) := by abel
          rw [this]; exact norm_sub_le _ _
        linarith only [htri, shavedPoly_vert_dist_lt_two_delta CT SP i]
      have hs_norm : s₀ * (L + 2 * SP.P.δ) < SP.P.δ / 2 :=
        hprod_lt s₀ (L + 2 * SP.P.δ) (by linarith only [norm_nonneg (b - a), SP.P.hδ_pos])
          (by linarith only [hL_le, hD_nn, SP.P.hδ_pos]) hs_small
      have hdist : ‖s₀ • p0 + t₀ • p1 - b‖ < 2 * SP.P.δ := by
        calc ‖s₀ • p0 + t₀ • p1 - b‖ = ‖s₀ • (p0 - b) + t₀ • (p1 - b)‖ := by rw [hcomb_b]
          _ ≤ ‖s₀ • (p0 - b)‖ + ‖t₀ • (p1 - b)‖ := norm_add_le _ _
          _ = s₀ * ‖p0 - b‖ + t₀ * ‖p1 - b‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hs₀, Real.norm_of_nonneg ht₀]
          _ ≤ s₀ * (L + 2 * SP.P.δ) + 1 * (SP.P.δ + SP.P.η) :=
              add_le_add (mul_le_mul_of_nonneg_left hnorm_p0 hs₀)
                (mul_le_mul (by linarith only [hs₀, hst₀]) hp1b (norm_nonneg _) zero_le_one)
          _ < 2 * SP.P.δ := by linarith only [hη_lt, hs_norm]
      exact Or.inr (Or.inr ⟨hl1, hnotL2L, hx_gt, hdist⟩)
    · exfalso
      rw [(hs_c.2.2 hl0).2.2 hnot_sh, (he_c.2.2 hl1).2.2 hnot_sh, ← add_mul, hst₀, one_mul] at hpos
      linarith only [hpos, SP.P.hε_pos]

/-- Quantitative lower bound `SP.P.η ≤ inner (z - T.pos v) (CT.rightNormal i)` for any non-shaved
chain `i` and any point `z` of edge `i` within `< G.d_vert / 2` of a non-leaf vertex `v` on `i`. -/
theorem shavedPoly_nonshaved_height_ge_eta {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {i : Fin m} (hnot_sh : ¬ IsShavedChain CT B i)
    {v : V} (hv_nl : ¬ IsLeafVertex T v) (hv_on : T.pos v ∈ CT.chainSeg i)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ (shavedPoly CT SP).edgeSet ℝ i)
    (hz_close : ‖z - T.pos v‖ < G.d_vert / 2) :
    SP.P.η ≤ inner ℝ (z - T.pos v) (CT.rightNormal i) := by
  classical
  set a := T.pos (CT.vert i)
  set b := T.pos (CT.vert (finRotate m i))
  set u := CT.chainDir i
  set n := CT.rightNormal i
  set L := ‖b - a‖
  have hL_le : L ≤ G.D_max := G.hD (CT.vert (finRotate m i)) (CT.vert i)
  have hdv_le_D : G.d_vert ≤ G.D_max :=
    (G.hvert (CT.vert (finRotate m i)) (CT.vert i)
      (fun h ↦ (CT.chain_endpoints_dir hnc i).1 (congrArg T.pos h.symm))).trans hL_le
  have h16δ : 16 * SP.P.δ ≤ G.d_vert := by
    have h1 := SP.P.hδ_sin
    have h2 : G.d_vert * G.s_sin ≤ G.d_vert * 1 :=
      mul_le_mul_of_nonneg_left G.hs_sin_le G.hd_vert.le
    linarith only [h1, h2]
  have hun : inner ℝ u n = 0 := by
    rw [show n = -rot90 u from rfl, inner_neg_right, inner_self_rot90, neg_zero]
  have hvn0 : inner ℝ (T.pos v - a) n = 0 := by
    rcases hv_on with ⟨s₁, t₁, _, _, hst₁, hveq⟩
    have hba : b - a = L • u := by rw [sub_eq_norm_smul_unitDir, (CT.chain_endpoints_dir hnc i).2]
    have hdisp : T.pos v - a = (t₁ * L) • u := by
      rw [← hveq, ← smul_smul, ← hba]; dsimp only [a, b]
      rw [show s₁ = 1 - t₁ by linarith]; module
    rw [hdisp, real_inner_smul_left, hun, mul_zero]
  have hshift : inner ℝ (z - T.pos v) n = inner ℝ (z - a) n := by
    have : z - T.pos v = (z - a) - (T.pos v - a) := by abel
    rw [this, inner_sub_left, hvn0, sub_zero]
  rw [hshift]
  have hs_c := shavedPoly_start_coords CT hmin hs SP i
  have he_c := shavedPoly_end_coords CT hmin hs SP i
  have hnotB_end : ∀ p ∈ B, CT.vert (finRotate m i) ≠ p.2 := fun p hp hv ↦
    hnot_sh ⟨p, hp, isShavedChainFor_of_end_legLeaf CT hnc spec hp hv⟩
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hz
  rcases hz with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
  set p0 := shavedPoly CT SP i
  set p1 := shavedPoly CT SP (finRotate m i)
  have hz_close' : ‖s₀ • p0 + t₀ • p1 - T.pos v‖ < G.d_vert / 2 := hz_close
  have hcomb : s₀ • p0 + t₀ • p1 - a = s₀ • (p0 - a) + t₀ • (p1 - a) := by
    calc s₀ • p0 + t₀ • p1 - a = s₀ • p0 + t₀ • p1 - (s₀ + t₀) • a := by rw [hst₀, one_smul]
      _ = s₀ • (p0 - a) + t₀ • (p1 - a) := by module
  have hh_eq : inner ℝ (s₀ • p0 + t₀ • p1 - a) n =
      s₀ * inner ℝ (p0 - a) n + t₀ * inner ℝ (p1 - a) n := by
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hh_eq]
  have hp01_le : ‖p1 - p0‖ ≤ 2 * (G.D_max + SP.P.δ) := by
    have htri : ‖p1 - p0‖ ≤ ‖p1 - b‖ + ‖b - a‖ + ‖p0 - a‖ := by
      have : p1 - p0 = ((p1 - b) + (b - a)) - (p0 - a) := by abel
      rw [this]
      calc ‖((p1 - b) + (b - a)) - (p0 - a)‖
          ≤ ‖(p1 - b) + (b - a)‖ + ‖p0 - a‖ := norm_sub_le _ _
        _ ≤ ‖p1 - b‖ + ‖b - a‖ + ‖p0 - a‖ := by linarith [norm_add_le (p1 - b) (b - a)]
    have h1 := shavedPoly_vert_dist_lt_two_delta CT SP i
    have h2 := shavedPoly_vert_dist_lt_two_delta CT SP (finRotate m i)
    linarith only [htri, h1, h2, hL_le, hdv_le_D, h16δ, SP.P.hδ_pos]
  by_cases hl0 : IsLeafVertex T (CT.vert i) <;>
  by_cases hl1 : IsLeafVertex T (CT.vert (finRotate m i))
  · have hL2L : IsLeafToLeafChain CT i := (isLeafToLeafChain_iff CT i).mpr ⟨hl0, hl1⟩
    have hnotB0 : ∀ p ∈ B, CT.vert i ≠ p.2 := fun p hp hvi ↦
      (leg_leaf_chains_spec CT hnc spec hp hvi).2.2.2.2.2.1 hL2L
    rw [show p0 = offsetPoly CT SP.P i from hs_c.2.1 hl0 hnotB0,
      show p1 = offsetPoly CT SP.P (finRotate m i) from he_c.2.1 hl1 hnotB_end]
    have hco := offsetPoly_chain_endpoints_coords CT hnc hmin hs SP.P i
    have hc0 := hco.1; simp only [hl0, hL2L, ↓reduceIte] at hc0
    have hc1 := hco.2; simp only [hl1, hL2L, ↓reduceIte] at hc1
    rw [hc0.2, hc1.2, ← add_mul, hst₀, one_mul]
  · have hnotL2L : ¬ IsLeafToLeafChain CT i := fun h ↦ hl1 ((isLeafToLeafChain_iff CT i).mp h).2
    have hh0_ge : -SP.P.η ≤ inner ℝ (p0 - a) n := by
      by_cases hex : ∃ p ∈ B, CT.vert i = p.2
      · obtain ⟨p, hp, hvi⟩ := hex; linarith only [(hs_c.1 p hp hvi).2, SP.hη_leg_eta p hp]
      · rw [show p0 = offsetPoly CT SP.P i from hs_c.2.1 hl0 (fun p hp hv ↦ hex ⟨p, hp, hv⟩)]
        have hc0 := (offsetPoly_chain_endpoints_coords CT hnc hmin hs SP.P i).1
        simp only [hl0, hnotL2L, ↓reduceIte] at hc0
        split_ifs at hc0 with h <;> linarith only [hc0.2, SP.P.hη_pos]
    have hh1_eq : inner ℝ (p1 - a) n = SP.P.ε := (he_c.2.2 hl1).2.2 hnot_sh
    have hv_ne : v ≠ CT.vert i := fun h ↦ hv_nl (h ▸ hl0)
    have hdv := G.hvert v (CT.vert i) hv_ne
    have hzp0_ge : G.d_vert / 4 ≤ t₀ * ‖p1 - p0‖ := by
      have hsub : s₀ • p0 + t₀ • p1 - p0 = t₀ • (p1 - p0) := by
        rw [show s₀ = 1 - t₀ by linarith only [hst₀]]; module
      have hnorm : ‖s₀ • p0 + t₀ • p1 - p0‖ = t₀ * ‖p1 - p0‖ := by
        rw [hsub, norm_smul, Real.norm_of_nonneg ht₀]
      have htri : ‖T.pos v - a‖ ≤ ‖s₀ • p0 + t₀ • p1 - T.pos v‖ + ‖s₀ • p0 + t₀ • p1 - p0‖ +
          ‖p0 - a‖ := by
        have : T.pos v - a =
          (p0 - a) + (s₀ • p0 + t₀ • p1 - p0) - (s₀ • p0 + t₀ • p1 - T.pos v) := by
          abel
        rw [this]
        calc ‖(p0 - a) + (s₀ • p0 + t₀ • p1 - p0) - (s₀ • p0 + t₀ • p1 - T.pos v)‖
            ≤ ‖(p0 - a) + (s₀ • p0 + t₀ • p1 - p0)‖ + ‖s₀ • p0 + t₀ • p1 - T.pos v‖ :=
              norm_sub_le _ _
          _ ≤ ‖p0 - a‖ + ‖s₀ • p0 + t₀ • p1 - p0‖ + ‖s₀ • p0 + t₀ • p1 - T.pos v‖ := by
              linarith [norm_add_le (p0 - a) (s₀ • p0 + t₀ • p1 - p0)]
          _ = _ := by ring
      have hdv' : G.d_vert ≤ ‖T.pos v - a‖ := hdv
      have hp0a' : ‖p0 - a‖ < 2 * SP.P.δ := shavedPoly_vert_dist_lt_two_delta CT SP i
      linarith only [hdv', hz_close', htri, hnorm, hp0a', h16δ, SP.P.hδ_pos]
    have ht_D : 2 * SP.P.δ ≤ t₀ * (G.D_max + SP.P.δ) := by
      have h1 : t₀ * ‖p1 - p0‖ ≤ t₀ * (2 * (G.D_max + SP.P.δ)) :=
        mul_le_mul_of_nonneg_left hp01_le ht₀
      linarith only [hzp0_ge, h1, h16δ]
    have htε : 16 * SP.P.η ≤ t₀ * SP.P.ε := by
      have hDpos : 0 < G.D_max + SP.P.δ := by linarith only [G.hD_max, SP.P.hδ_pos]
      have hmul1 : 2 * SP.P.δ * SP.P.ε ≤ t₀ * SP.P.ε * (G.D_max + SP.P.δ) := by
        have := mul_le_mul_of_nonneg_right ht_D SP.P.hε_pos.le; linarith only [this]
      have hmul2 : (16 * SP.P.η) * (G.D_max + SP.P.δ) ≤ 2 * SP.P.δ * SP.P.ε := by
        linarith only [SP.P.hη_cross]
      exact le_of_mul_le_mul_right (by linarith only [hmul1, hmul2]) hDpos
    rw [hh1_eq]
    have hterm : -SP.P.η ≤ s₀ * inner ℝ (p0 - a) n := by
      have h1 : s₀ * (-SP.P.η) ≤ s₀ * inner ℝ (p0 - a) n :=
        mul_le_mul_of_nonneg_left hh0_ge hs₀
      have h2 : -SP.P.η ≤ s₀ * (-SP.P.η) := by nlinarith only [ht₀, hst₀, SP.P.hη_pos]
      linarith only [h1, h2]
    linarith only [hterm, htε, SP.P.hη_pos]
  · have hnotL2L : ¬ IsLeafToLeafChain CT i := fun h ↦ hl0 ((isLeafToLeafChain_iff CT i).mp h).1
    have hh0_eq : inner ℝ (p0 - a) n = SP.P.ε := (hs_c.2.2 hl0).2.2 hnot_sh
    have hp1_eq : p1 = offsetPoly CT SP.P (finRotate m i) := he_c.2.1 hl1 hnotB_end
    have hc1 := (offsetPoly_chain_endpoints_coords CT hnc hmin hs SP.P i).2
    simp only [hl1, hnotL2L, ↓reduceIte] at hc1
    have hh1_ge : -SP.P.η ≤ inner ℝ (p1 - a) n := by
      rw [hp1_eq]; split_ifs at hc1 with h <;> linarith only [hc1.2, SP.P.hη_pos]
    have hv_ne : v ≠ CT.vert (finRotate m i) := fun h ↦ hv_nl (h ▸ hl1)
    have hdv := G.hvert v (CT.vert (finRotate m i)) hv_ne
    have hzp1_ge : G.d_vert / 4 ≤ s₀ * ‖p1 - p0‖ := by
      have hsub : s₀ • p0 + t₀ • p1 - p1 = (-s₀) • (p1 - p0) := by
        rw [show t₀ = 1 - s₀ by linarith only [hst₀]]; module
      have hnorm : ‖s₀ • p0 + t₀ • p1 - p1‖ = s₀ * ‖p1 - p0‖ := by
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs₀]
      have htri : ‖T.pos v - b‖ ≤ ‖s₀ • p0 + t₀ • p1 - T.pos v‖ + ‖s₀ • p0 + t₀ • p1 - p1‖ +
          ‖p1 - b‖ := by
        have : T.pos v - b =
          (p1 - b) + (s₀ • p0 + t₀ • p1 - p1) - (s₀ • p0 + t₀ • p1 - T.pos v) := by
          abel
        rw [this]
        calc ‖(p1 - b) + (s₀ • p0 + t₀ • p1 - p1) - (s₀ • p0 + t₀ • p1 - T.pos v)‖
            ≤ ‖(p1 - b) + (s₀ • p0 + t₀ • p1 - p1)‖ + ‖s₀ • p0 + t₀ • p1 - T.pos v‖ :=
              norm_sub_le _ _
          _ ≤ ‖p1 - b‖ + ‖s₀ • p0 + t₀ • p1 - p1‖ + ‖s₀ • p0 + t₀ • p1 - T.pos v‖ := by
              linarith [norm_add_le (p1 - b) (s₀ • p0 + t₀ • p1 - p1)]
          _ = _ := by ring
      have hdv' : G.d_vert ≤ ‖T.pos v - b‖ := hdv
      have hp1b' : ‖p1 - b‖ < 2 * SP.P.δ := shavedPoly_vert_dist_lt_two_delta CT SP (finRotate m i)
      linarith only [hdv', hz_close', htri, hnorm, hp1b', h16δ, SP.P.hδ_pos]
    have hs_D : 2 * SP.P.δ ≤ s₀ * (G.D_max + SP.P.δ) := by
      have h1 : s₀ * ‖p1 - p0‖ ≤ s₀ * (2 * (G.D_max + SP.P.δ)) :=
        mul_le_mul_of_nonneg_left hp01_le hs₀
      linarith only [hzp1_ge, h1, h16δ]
    have hsε : 16 * SP.P.η ≤ s₀ * SP.P.ε := by
      have hDpos : 0 < G.D_max + SP.P.δ := by linarith only [G.hD_max, SP.P.hδ_pos]
      have hmul1 : 2 * SP.P.δ * SP.P.ε ≤ s₀ * SP.P.ε * (G.D_max + SP.P.δ) := by
        have := mul_le_mul_of_nonneg_right hs_D SP.P.hε_pos.le; linarith only [this]
      have hmul2 : (16 * SP.P.η) * (G.D_max + SP.P.δ) ≤ 2 * SP.P.δ * SP.P.ε := by
        linarith only [SP.P.hη_cross]
      exact le_of_mul_le_mul_right (by linarith only [hmul1, hmul2]) hDpos
    rw [hh0_eq]
    have hterm : -SP.P.η ≤ t₀ * inner ℝ (p1 - a) n := by
      have h1 : t₀ * (-SP.P.η) ≤ t₀ * inner ℝ (p1 - a) n :=
        mul_le_mul_of_nonneg_left hh1_ge ht₀
      have h2 : -SP.P.η ≤ t₀ * (-SP.P.η) := by nlinarith only [hs₀, hst₀, SP.P.hη_pos]
      linarith only [h1, h2]
    linarith only [hterm, hsε, SP.P.hη_pos]
  · rw [(hs_c.2.2 hl0).2.2 hnot_sh, (he_c.2.2 hl1).2.2 hnot_sh, ← add_mul, hst₀, one_mul]
    linarith only [SP.P.hη_eps, SP.P.hη_pos]

/-- Along any shaved chain `i` for leg `p ∈ B`, every point `z` of `(shavedPoly CT SP).edgeSet ℝ i`
satisfies `-SP.e₁ ≤ inner (z - T.pos (CT.vert i)) n_p ≤ SP.η_leg p` and
`|inner (z - T.pos (CT.vert i)) n_p| ≤ SP.e₁ + SP.η_leg p`. -/
theorem shavedPoly_shaved_edge_height_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {p : V × V} (hp : p ∈ B) {i : Fin m}
    (hsh : IsShavedChainFor CT p i) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ (shavedPoly CT SP).edgeSet ℝ i) :
    let n_p := -rot90 (unitDir (T.pos p.1) (T.pos p.2))
    (-SP.e₁ ≤ inner ℝ (z - T.pos (CT.vert i)) n_p ∧
    inner ℝ (z - T.pos (CT.vert i)) n_p ≤ SP.η_leg p ∧
    |inner ℝ (z - T.pos (CT.vert i)) n_p| ≤ SP.e₁ + SP.η_leg p) := by
  classical
  set a := T.pos (CT.vert i)
  set n_p := -rot90 (unitDir (T.pos p.1) (T.pos p.2))
  have hn_eq : CT.rightNormal i = n_p := by rw [CornerTour.rightNormal_eq, hsh.2]
  have hnl0 : ¬ IsLeafVertex T (CT.vert i) :=
    not_isLeafVertex_of_isShavedChain CT hnc spec ⟨p, hp, hsh⟩
  have hh0 : inner ℝ (shavedPoly CT SP i - a) n_p = -SP.e₁ := by
    rw [← hn_eq]; exact ((shavedPoly_start_coords CT hmin hs SP i).2.2 hnl0).2.1 ⟨p, hp, hsh⟩
  have hh1 : -SP.e₁ ≤ inner ℝ (shavedPoly CT SP (finRotate m i) - a) n_p ∧
      inner ℝ (shavedPoly CT SP (finRotate m i) - a) n_p ≤ SP.η_leg p := by
    rw [← hn_eq]
    by_cases hl1 : IsLeafVertex T (CT.vert (finRotate m i))
    · have hv_p2 : CT.vert (finRotate m i) = p.2 := by
        have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
        have hv_in : T.pos (CT.vert (finRotate m i)) ∈ segment ℝ (T.pos p.1) (T.pos p.2) :=
          hsh.1 (right_mem_segment ℝ _ _)
        obtain ⟨hp_ne, _, ⟨w₁, w₂, hw₁, hw₂, hw12⟩, hseg_sub⟩ := spec.hB_struct p hp
        by_contra hne2
        have hne1 : CT.vert (finRotate m i) ≠ p.1 := fun hEq ↦ by
          obtain ⟨w, _, huniq⟩ := (isLeafVertex_iff T _).mp hl1
          rw [hEq] at huniq; exact hw12 ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)
        have hv_open : T.pos (CT.vert (finRotate m i)) ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) := by
          rw [openSegment_eq_segment_sdiff (fun h ↦ hp_ne (hnc_raw.2.1 h))]
          exact ⟨hv_in,
            fun h ↦ h.elim (fun h ↦ hne1 (hnc_raw.2.1 h)) (fun h ↦ hne2 (hnc_raw.2.1 h))⟩
        exact not_isLeafVertex_of_mem_openSegment hnc (fun h ↦ hp_ne (hnc_raw.2.1 h))
          hseg_sub hv_open hl1
      have h1 := ((shavedPoly_end_coords CT hmin hs SP i).1 p hp hv_p2).2
      exact ⟨by linarith [SP.he₁_pos, SP.hη_leg_pos p hp], h1.le⟩
    · have h1 := ((shavedPoly_end_coords CT hmin hs SP i).2.2 hl1).2.1 ⟨p, hp, hsh⟩
      exact ⟨h1.ge, by linarith [SP.he₁_pos, SP.hη_leg_pos p hp]⟩
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hz
  rcases hz with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
  have hcomb : s₀ • shavedPoly CT SP i + t₀ • shavedPoly CT SP (finRotate m i) - a =
      s₀ • (shavedPoly CT SP i - a) + t₀ • (shavedPoly CT SP (finRotate m i) - a) := by
    calc s₀ • shavedPoly CT SP i + t₀ • shavedPoly CT SP (finRotate m i) - a
        = s₀ • shavedPoly CT SP i + t₀ • shavedPoly CT SP (finRotate m i) - (s₀ + t₀) • a := by
            rw [hst₀, one_smul]
      _ = _ := by module
  dsimp only
  rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, hh0]
  have hlo : -SP.e₁ ≤ s₀ * (-SP.e₁) + t₀ * inner ℝ (shavedPoly CT SP (finRotate m i) - a) n_p := by
    have h1 := mul_le_mul_of_nonneg_left hh1.1 ht₀
    have h2 : s₀ * (-SP.e₁) + t₀ * (-SP.e₁) = -SP.e₁ := by rw [← add_mul, hst₀, one_mul]
    linarith only [h1, h2]
  have hhi : s₀ * (-SP.e₁) + t₀ * inner ℝ (shavedPoly CT SP (finRotate m i) - a) n_p ≤
      SP.η_leg p := by
    have h1 := mul_le_mul_of_nonneg_left hh1.2 ht₀
    have h2 : s₀ * (-SP.e₁) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs₀ (by linarith only [SP.he₁_pos])
    have h3 : t₀ * SP.η_leg p ≤ 1 * SP.η_leg p :=
      mul_le_mul_of_nonneg_right (by linarith only [hs₀, hst₀]) (SP.hη_leg_pos p hp).le
    linarith only [h1, h2, h3]
  exact ⟨hlo, hhi, abs_le.mpr ⟨by linarith [SP.hη_leg_pos p hp], by linarith [SP.he₁_pos]⟩⟩

end ShavedCoords

/-! ### Local Geometry Helpers on Leg Segments -/

section LegGeometryHelpers

/-- If `segment ℝ (T.pos a) (T.pos b) ⊆ T.pointSet`, `T.pos v ∈ segment ℝ (T.pos a) (T.pos b)`,
and `v ≠ b`, then `v` has a tree neighbor `w` in direction `unitDir (T.pos a) (T.pos b)`. -/
theorem exists_leg_nbr_toward {V : Type*} [Finite V]
    {T : GeometricTree V} (hnc : T.IsNoncrossing) {a b v : V} (hab : a ≠ b)
    (hseg : segment ℝ (T.pos a) (T.pos b) ⊆ T.pointSet)
    (hv_mem : T.pos v ∈ segment ℝ (T.pos a) (T.pos b)) (hvb : v ≠ b) :
    ∃ w : V, T.graph.Adj v w ∧ unitDir (T.pos v) (T.pos w) = unitDir (T.pos a) (T.pos b) := by
  classical
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ e ∈ {e ∈ T.graph.edgeSet | v ∉ e}, T.sym2Segment e
  have hU_closed : IsClosed U := by
    refine (Set.toFinite _).isClosed_biUnion fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ x y => rw [GeometricTree.sym2Segment_mk]; exact (isCompact_segment_fin2 _ _).isClosed
  have hv_not_U : T.pos v ∉ U := by
    simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    rintro ⟨e, ⟨he, hvne⟩, hze⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : T.graph.Adj x y := (SimpleGraph.mem_edgeSet ..).mp he
      rw [GeometricTree.sym2Segment_mk] at hze
      have hv_ne_x : v ≠ x := fun h ↦ hvne (h ▸ Sym2.mem_mk_left x y)
      have hv_ne_y : v ≠ y := fun h ↦ hvne (h ▸ Sym2.mem_mk_right x y)
      have hv_op : T.pos v ∈ openSegment ℝ (T.pos x) (T.pos y) := by
        rw [openSegment_eq_segment_sdiff (fun h ↦ hxy.ne (hnc_raw.2.1 h))]
        exact ⟨hze, fun h ↦ h.elim (fun h ↦ hv_ne_x (hnc_raw.2.1 h))
          (fun h ↦ hv_ne_y (hnc_raw.2.1 h))⟩
      exact noncrossing_pos_notMem_openSegment hnc hxy hv_op
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_closed.isOpen_compl (T.pos v) hv_not_U
  have hvb_ne : T.pos v ≠ T.pos b := fun h ↦ hvb (hnc_raw.2.1 h)
  have hvb_pos : 0 < ‖T.pos b - T.pos v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvb_ne.symm)
  let δ : ℝ := min (1 / 2) (r / (2 * ‖T.pos b - T.pos v‖))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr_pos (by positivity))
  let z₀ : EuclideanSpace ℝ (Fin 2) := (1 - δ) • T.pos v + δ • T.pos b
  have hz0_seg : z₀ ∈ segment ℝ (T.pos a) (T.pos b) :=
    (convex_segment _ _).segment_subset hv_mem (right_mem_segment ℝ _ _)
      ⟨1 - δ, δ, by linarith [min_le_left (1 / 2 : ℝ) (r / (2 * ‖T.pos b - T.pos v‖))],
        hδ_pos.le, by ring, rfl⟩
  have hz0_dist : dist z₀ (T.pos v) < r := by
    rw [dist_eq_norm, show z₀ - T.pos v = δ • (T.pos b - T.pos v) by dsimp only [z₀]; module,
      norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have h1 := mul_le_mul_of_nonneg_right
      (min_le_right (1 / 2 : ℝ) (r / (2 * ‖T.pos b - T.pos v‖))) hvb_pos.le
    have h2 : r / (2 * ‖T.pos b - T.pos v‖) * ‖T.pos b - T.pos v‖ = r / 2 := by
      field_simp [hvb_pos.ne']
    linarith
  have hz0_ne : z₀ ≠ T.pos v := fun hEq ↦ by
    have h0 : δ • (T.pos b - T.pos v) = 0 := by
      have : z₀ - T.pos v = δ • (T.pos b - T.pos v) := by dsimp only [z₀]; module
      rw [← this, hEq, sub_self]
    exact hδ_pos.ne' ((smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hvb_ne.symm))
  have hz0_notU : z₀ ∉ U := hball hz0_dist
  have ⟨w, hvw, hz0_vw⟩ : ∃ w : V, T.graph.Adj v w ∧ z₀ ∈ segment ℝ (T.pos v) (T.pos w) := by
    rcases (T.mem_pointSet_iff z₀).mp (hseg hz0_seg) with ⟨u, hu⟩ | ⟨x, y, hxy, hseg_xy⟩
    · have huv : u ≠ v := fun h ↦ hz0_ne (hu.symm.trans (congrArg T.pos h))
      cases pth : (hnc_raw.1.connected u v).some with
      | nil => exact (huv rfl).elim
      | @cons _ u' _ hu1 _ =>
        by_cases hu'v : u' = v
        · exact ⟨u, hu'v ▸ hu1.symm, hu ▸ right_mem_segment ℝ _ _⟩
        · exfalso
          have hnotv : v ∉ s(u, u') := fun hv_in ↦ by
            rcases Sym2.mem_iff.mp hv_in with rfl | rfl
            · exact huv rfl
            · exact hu'v rfl
          exact hz0_notU (Set.mem_biUnion ⟨(SimpleGraph.mem_edgeSet ..).mpr hu1, hnotv⟩
            (by rw [GeometricTree.sym2Segment_mk, ← hu]; exact left_mem_segment ℝ _ _))
    · by_cases hve' : v ∈ s(x, y)
      · rcases Sym2.mem_iff.mp hve' with rfl | rfl
        · exact ⟨y, hxy, hseg_xy⟩
        · exact ⟨x, hxy.symm, segment_symm ℝ (T.pos x) (T.pos v) ▸ hseg_xy⟩
      · exact (hz0_notU (Set.mem_biUnion ⟨(SimpleGraph.mem_edgeSet ..).mpr hxy, hve'⟩
          (by rw [GeometricTree.sym2Segment_mk]; exact hseg_xy))).elim
  refine ⟨w, hvw, ?_⟩
  have hu_z0 : unitDir (T.pos v) z₀ = unitDir (T.pos v) (T.pos b) := by
    rw [unitDir_eq, unitDir_eq,
      show z₀ - T.pos v = δ • (T.pos b - T.pos v) by dsimp only [z₀]; module,
      norm_smul, Real.norm_of_nonneg hδ_pos.le, smul_smul]
    congr 1; field_simp [hδ_pos.ne', hvb_pos.ne']
  have hu_vb : unitDir (T.pos v) (T.pos b) = unitDir (T.pos a) (T.pos b) := by
    rcases hv_mem with ⟨s₁, t₁, hs₁, _, hst₁, hv_eq⟩
    have hs1_pos : 0 < s₁ := by
      rcases eq_or_lt_of_le hs₁ with rfl | hpos
      · exfalso; have : t₁ = 1 := by linarith
        subst this; simp only [zero_smul, one_smul, zero_add] at hv_eq
        exact hvb (hnc_raw.2.1 hv_eq.symm)
      · exact hpos
    rw [unitDir_eq, unitDir_eq,
      show T.pos b - T.pos v = s₁ • (T.pos b - T.pos a) by
        rw [← hv_eq, show t₁ = 1 - s₁ by linarith]; module,
      norm_smul, Real.norm_of_nonneg hs1_pos.le, smul_smul]
    congr 1
    have hLab : 0 < ‖T.pos b - T.pos a‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hab (hnc_raw.2.1 h.symm)))
    field_simp [hs1_pos.ne', hLab.ne']
  rcases hz0_vw with ⟨s₁, t₁, _, ht₁, hst₁, hEq⟩
  have ht1_pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁ with rfl | hpos
    · exfalso; have : s₁ = 1 := by linarith
      subst this; simp only [one_smul, zero_smul, add_zero] at hEq; exact hz0_ne hEq.symm
    · exact hpos
  have hu_vw : unitDir (T.pos v) z₀ = unitDir (T.pos v) (T.pos w) := by
    rw [unitDir_eq, unitDir_eq,
      show z₀ - T.pos v = t₁ • (T.pos w - T.pos v) by
        rw [← hEq, show s₁ = 1 - t₁ by linarith]; module,
      norm_smul, Real.norm_of_nonneg ht1_pos.le, smul_smul]
    congr 1
    have hdw : 0 < ‖T.pos w - T.pos v‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hvw.ne' (hnc_raw.2.1 h)))
    field_simp [ht1_pos.ne', hdw.ne']
  rw [← hu_vw, hu_z0, hu_vb]

/-- If a shaved chain `i` for leg `p ∈ B` contains `T.pos p.1`, then `CT.vert i = p.1`. -/
theorem shaved_start_eq_p1_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) {p : V × V} (hp : p ∈ B) {i : Fin m}
    (hsh : IsShavedChainFor CT p i) (hp1_mem : T.pos p.1 ∈ CT.chainSeg i) :
    CT.vert i = p.1 := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hp_ne := (spec.hB_struct p hp).1
  set u_p := unitDir (T.pos p.1) (T.pos p.2)
  have hu_n : ‖u_p‖ = 1 := norm_unitDir (fun h ↦ hp_ne (hnc_raw.2.1 h))
  by_contra hne1
  rcases hsh.1 (left_mem_segment ℝ _ _) with ⟨s₁, t₁, _, ht₁, hst₁, hEq1⟩
  have ht1_pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁ with rfl | hpos
    · exfalso; have : s₁ = 1 := by linarith
      subst this; simp only [one_smul, zero_smul, add_zero] at hEq1
      exact hne1 (hnc_raw.2.1 hEq1.symm)
    · exact hpos
  rcases hp1_mem with ⟨s₂, t₂, _, ht₂, hst₂, hEq2⟩
  have hba : T.pos (CT.vert (finRotate m i)) - T.pos (CT.vert i) =
      ‖T.pos (CT.vert (finRotate m i)) - T.pos (CT.vert i)‖ • u_p := by
    have h := sub_eq_norm_smul_unitDir (T.pos (CT.vert i)) (T.pos (CT.vert (finRotate m i)))
    rwa [(CT.chain_endpoints_dir hnc i).2, hsh.2] at h
  have hdisp : T.pos p.1 - T.pos (CT.vert i) =
      (t₂ * ‖T.pos (CT.vert (finRotate m i)) - T.pos (CT.vert i)‖) • u_p := by
    rw [← hEq2, ← smul_smul, ← hba, show s₂ = 1 - t₂ by linarith]; module
  have hproj_nn : 0 ≤ inner ℝ (T.pos p.1 - T.pos (CT.vert i)) u_p := by
    rw [hdisp, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one]
    exact mul_nonneg ht₂ (norm_nonneg _)
  have hproj_neg : inner ℝ (T.pos p.1 - T.pos (CT.vert i)) u_p < 0 := by
    have hsub : T.pos p.1 - T.pos (CT.vert i) = (-t₁) • (T.pos p.2 - T.pos p.1) := by
      rw [← hEq1, show s₁ = 1 - t₁ by linarith]; module
    rw [hsub, sub_eq_norm_smul_unitDir (T.pos p.1) (T.pos p.2), smul_smul,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hu_n, one_pow, mul_one]
    have hLp : 0 < ‖T.pos p.2 - T.pos p.1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hp_ne (hnc_raw.2.1 h.symm)))
    nlinarith
  linarith

/-- No shaved chain for `p ∈ B` can end at `p.1`. -/
theorem shaved_end_ne_p1 {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {m : ℕ} (CT : CornerTour T m) (hnc : T.IsNoncrossing)
    {B : Finset (V × V)} {K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (spec : ShavedLegSpec T B K F) {p : V × V} (hp : p ∈ B) {i : Fin m}
    (hsh : IsShavedChainFor CT p i) : CT.vert (finRotate m i) ≠ p.1 := by
  intro hEq
  have h1 := shaved_start_eq_p1_of_mem CT hnc spec hp hsh (hEq ▸ right_mem_segment ℝ _ _)
  exact (CT.chain_endpoints_dir hnc i).1 (by rw [h1, hEq])

/-- If shaved chain `i` for `p ∈ B` starts at `v` with convex corner `0 < cross2 d_in_i u_p`, then
every point `z` of `(shavedPoly CT SP).edgeSet ℝ i` satisfies `0 < inner (z - T.pos v) u_p`. -/
theorem shaved_edge_proj_pos_of_start {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {p : V × V} (hp : p ∈ B) {i : Fin m}
    (hsh : IsShavedChainFor CT p i) {v : V} (hvi : CT.vert i = v)
    (hci_pos : 0 < cross2 (unitDir (T.pos v) (T.pos (CT.dart i).1.1))
      (unitDir (T.pos p.1) (T.pos p.2)))
    {z : EuclideanSpace ℝ (Fin 2)} (hzi : z ∈ (shavedPoly CT SP).edgeSet ℝ i) :
    0 < inner ℝ (z - T.pos v) (unitDir (T.pos p.1) (T.pos p.2)) := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hp_ne := (spec.hB_struct p hp).1
  set u_p := unitDir (T.pos p.1) (T.pos p.2)
  have hu_n : ‖u_p‖ = 1 := norm_unitDir (fun h ↦ hp_ne (hnc_raw.2.1 h))
  set d_in := unitDir (T.pos v) (T.pos (CT.dart i).1.1)
  have hadj_in_i : T.graph.Adj v (CT.dart i).1.1 := hvi ▸ (CT.dart i).2.symm
  have hdin_n : ‖d_in‖ = 1 :=
    norm_unitDir (fun h ↦ hadj_in_i.ne (hnc_raw.2.1 h))
  have hx0_pos : 0 < inner ℝ (shavedPoly CT SP i - T.pos v) u_p := by
    rw [shavedPoly_of_shaved_out CT SP ⟨p, hp, hsh⟩, hvi, add_sub_cancel_left, hsh.2,
      inner_miterVec2_out_dir hu_n]
    have h1 : |inner ℝ d_in u_p| ≤ 1 := by
      calc |inner ℝ d_in u_p| ≤ ‖d_in‖ * ‖u_p‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [hdin_n, hu_n, mul_one]
    have he1_lt : SP.e₁ < SP.P.ε := by
      have := SP.he₁_sin; nlinarith [G.hs_sin_le, SP.P.hε_pos, SP.he₁_pos]
    exact div_pos (by nlinarith [(abs_le.mp h1).1, (abs_le.mp h1).2, SP.he₁_pos]) hci_pos
  have hx1_pos : 0 < inner ℝ (shavedPoly CT SP (finRotate m i) - T.pos v) u_p := by
    have hL_ge : G.d_vert ≤ ‖T.pos (CT.vert (finRotate m i)) - T.pos v‖ :=
      G.hvert (CT.vert (finRotate m i)) v (fun h ↦ (CT.chain_endpoints_dir hnc i).1 (by rw [hvi,
        ← h]))
    have h4δ : 4 * SP.P.δ < G.d_vert := by
      have : 0 ≤ Real.sqrt (2 / G.c_gap) := Real.sqrt_nonneg _
      nlinarith [SP.P.hδ_ray, SP.P.hδ_pos]
    have hec := shavedPoly_end_coords CT hmin hs SP i
    rw [hvi, hsh.2] at hec
    by_cases hl1 : IsLeafVertex T (CT.vert (finRotate m i))
    · have hv_p2 : CT.vert (finRotate m i) = p.2 := by
        have hv_in : T.pos (CT.vert (finRotate m i)) ∈ segment ℝ (T.pos p.1) (T.pos p.2) :=
          hsh.1 (right_mem_segment ℝ _ _)
        have hne1 : CT.vert (finRotate m i) ≠ p.1 := shaved_end_ne_p1 CT hnc spec hp hsh
        by_contra hne2
        have hv_op : T.pos (CT.vert (finRotate m i)) ∈ openSegment ℝ (T.pos p.1) (T.pos p.2) := by
          rw [openSegment_eq_segment_sdiff (fun h ↦ hp_ne (hnc_raw.2.1 h))]
          exact ⟨hv_in,
            fun h ↦ h.elim (fun h ↦ hne1 (hnc_raw.2.1 h)) (fun h ↦ hne2 (hnc_raw.2.1 h))⟩
        exact not_isLeafVertex_of_mem_openSegment hnc (fun h ↦ hp_ne (hnc_raw.2.1 h))
          (spec.hB_struct p hp).2.2.2 hv_op hl1
      linarith [(hec.1 p hp hv_p2).1, SP.P.hδ_pos]
    · linarith [(abs_le.mp (hec.2.2 hl1).1).1, SP.P.hδ_pos]
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hzi
  rcases hzi with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
  have hcomb : s₀ • shavedPoly CT SP i + t₀ • shavedPoly CT SP (finRotate m i) - T.pos v =
      s₀ • (shavedPoly CT SP i - T.pos v) + t₀ • (shavedPoly CT SP (finRotate m i) - T.pos v) := by
    calc _ = s₀ • shavedPoly CT SP i + t₀ • shavedPoly CT SP (finRotate m i) -
            (s₀ + t₀) • T.pos v := by rw [hst₀, one_smul]
      _ = _ := by module
  rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases eq_or_lt_of_le hs₀ with rfl | hsp
  · rw [show t₀ = 1 by linarith]; linarith
  · nlinarith

/-- If shaved chain `i` for `p ∈ B` ends at a non-leaf vertex `v`, then every point `z` of
`(shavedPoly CT SP).edgeSet ℝ i` satisfies `inner (z - T.pos v) u_p < 0`. -/
theorem shaved_edge_proj_neg_of_end {V : Type*} [Fintype V] [DecidableEq V]
    {T : GeometricTree V} {s m : ℕ} {M : Fin s → TreeSegment V}
    (CT : CornerTour T m) {hnc : T.IsNoncrossing} (hmin : IsMinimalSegmentPartition T M)
    (hs : 2 ≤ s) {G : TreeGeomConsts T CT} {B : Finset (V × V)}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} {spec : ShavedLegSpec T B K F} {R : ℝ}
    (SP : ShavedParams CT hnc G spec R) {p : V × V} (hp : p ∈ B) {i : Fin m}
    (hsh : IsShavedChainFor CT p i) {v : V} (hv_nl : ¬ IsLeafVertex T v)
    (hve : CT.vert (finRotate m i) = v)
    {z : EuclideanSpace ℝ (Fin 2)} (hzi : z ∈ (shavedPoly CT SP).edgeSet ℝ i) :
    inner ℝ (z - T.pos v) (unitDir (T.pos p.1) (T.pos p.2)) < 0 := by
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  obtain ⟨hp_ne, ⟨w_l, hpl, huniq_l⟩, _, hseg_sub⟩ := spec.hB_struct p hp
  have hv_ne2 : v ≠ p.2 :=
    fun hEq ↦ hv_nl (hEq.symm ▸ (isLeafVertex_iff T p.2).mpr ⟨w_l, hpl, huniq_l⟩)
  have hv_leg : T.pos v ∈ segment ℝ (T.pos p.1) (T.pos p.2) := hve ▸ hsh.1 (right_mem_segment ℝ _ _)
  set u_p := unitDir (T.pos p.1) (T.pos p.2)
  have hu_n : ‖u_p‖ = 1 := norm_unitDir (fun h ↦ hp_ne (hnc_raw.2.1 h))
  set i' := finRotate m i
  have hdin_i' : unitDir (T.pos v) (T.pos (CT.dart i').1.1) = -u_p := by
    have h1 := CT.chainDart_unitDir i (CT.chainLen_pos i) le_rfl
    rw [CornerTour.chainDart_eq, CT.chain_end i] at h1
    rw [← hve, show CT.vert i' = (CT.dart i').1.2 from rfl, unitDir_symm, h1, hsh.2]
  have hci'_pos : 0 < cross2 (-u_p) (CT.chainDir i') := by
    have hne0 : cross2 (-u_p) (CT.chainDir i') ≠ 0 := by
      have h := corner_cross2_ne_zero CT (G := G) (hve.symm ▸ hv_nl); rwa [hve, hdin_i'] at h
    by_contra hle; push Not at hle
    have hneg : cross2 (-u_p) (CT.chainDir i') < 0 := lt_of_le_of_ne hle hne0
    obtain ⟨w_f, hvw_f, hwf_dir⟩ := exists_leg_nbr_toward hnc hp_ne hseg_sub hv_leg hv_ne2
    have hmem_f : T.pos v + u_p ∈ OpenWedge (T.pos v) (-u_p) (CT.chainDir i') := by
      have hne_d : (-u_p) ≠ CT.chainDir i' := fun h ↦ hneg.ne (h ▸ cross2_self _)
      refine mem_openWedge_of_cross2_out (by rw [norm_neg]; exact hu_n)
        (CT.norm_chainDir hnc i') hne_d ?_ (fun h ↦ by linarith)
      rw [add_sub_cancel_left]
      have : cross2 (-u_p) (CT.chainDir i') = -cross2 u_p (CT.chainDir i') := by
        simp only [cross2_eq, PiLp.neg_apply]; ring
      linarith
    have hadj_in : T.graph.Adj v (CT.dart i').1.1 := hve ▸ (CT.dart i').2.symm
    have hve' : (CT.dart i').1.2 = v := hve
    have hccw_i' : ccwNext T v (CT.dart i').1.1 = (nextDart T (CT.dart i')).1.2 := by
      rw [nextDart_dst, hve']
    have hadj_out : T.graph.Adj v (ccwNext T v (CT.dart i').1.1) := ccwNext_adj T hadj_in
    have hda1 : Complex.arg (planeToComplex (-u_p)) =
      dirAngle (T.pos v) (T.pos (CT.dart i').1.1) := by
      rw [← hdin_i']; exact (dirAngle_eq_arg_unitDir (fun h ↦ hadj_in.ne (hnc_raw.2.1 h))).symm
    have hda2 : Complex.arg (planeToComplex (CT.chainDir i')) =
        dirAngle (T.pos v) (T.pos (ccwNext T v (CT.dart i').1.1)) := by
      rw [hccw_i', CornerTour.chainDir_eq, hve]
      exact (dirAngle_eq_arg_unitDir (fun h ↦ (hccw_i' ▸ hadj_out).ne (hnc_raw.2.1 h))).symm
    have hda_f : dirAngle (T.pos v) (T.pos v + u_p) = dirAngle (T.pos v) (T.pos w_f) := by
      have hne1 : T.pos v ≠ T.pos v + u_p := fun h ↦ by
        have h0 : u_p = 0 := by
          have : T.pos v + u_p - T.pos v = 0 := by rw [← h, sub_self]
          simpa using this
        rw [h0, norm_zero] at hu_n; norm_num at hu_n
      rw [dirAngle_eq_arg_unitDir hne1,
        dirAngle_eq_arg_unitDir (fun h ↦ hvw_f.ne (hnc_raw.2.1 h)), hwf_dir]
      congr 2; rw [unitDir_eq, add_sub_cancel_left, hu_n, inv_one, one_smul]
    rw [mem_openWedge_iff, hda1, hda2, hda_f] at hmem_f
    rcases (ccwNext_eq_iff hnc hadj_in hadj_out).mp rfl with ⟨hall, _⟩ | ⟨_, hno⟩
    · exact hv_nl ((isLeafVertex_iff T v).mpr ⟨_, hadj_in, hall⟩)
    · exact hno w_f hvw_f hmem_f.2
  have hx1_neg : inner ℝ (shavedPoly CT SP i' - T.pos v) u_p < 0 := by
    have hsh_in : IsShavedChain CT B ((finRotate m).symm i') := by
      rw [Equiv.symm_apply_apply]; exact ⟨p, hp, hsh⟩
    rw [shavedPoly_of_shaved_in CT SP (hve.symm ▸ hv_nl) hsh_in, hve, add_sub_cancel_left, hdin_i']
    have hneg_u : inner ℝ (miterVec2 (-u_p) (CT.chainDir i') (-SP.e₁) SP.P.ε) u_p =
        -inner ℝ (miterVec2 (-u_p) (CT.chainDir i') (-SP.e₁) SP.P.ε) (-u_p) := by
      rw [inner_neg_right, neg_neg]
    rw [hneg_u, inner_miterVec2_in_dir (by rw [norm_neg]; exact hu_n)]
    have h1 : |inner ℝ (-u_p) (CT.chainDir i')| ≤ 1 := by
      calc |inner ℝ (-u_p) (CT.chainDir i')|
          ≤ ‖-u_p‖ * ‖CT.chainDir i'‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [norm_neg, hu_n, CT.norm_chainDir hnc i', mul_one]
    have he1_lt : SP.e₁ < SP.P.ε := by
      have := SP.he₁_sin; nlinarith [G.hs_sin_le, SP.P.hε_pos, SP.he₁_pos]
    have hpos_div : 0 < (SP.P.ε + (-SP.e₁) * inner ℝ (-u_p) (CT.chainDir i')) /
        cross2 (-u_p) (CT.chainDir i') :=
      div_pos (by nlinarith [(abs_le.mp h1).1, (abs_le.mp h1).2, SP.he₁_pos]) hci'_pos
    linarith
  have hx0_neg : inner ℝ (shavedPoly CT SP i - T.pos v) u_p < 0 := by
    have hL_ge : G.d_vert ≤ ‖T.pos v - T.pos (CT.vert i)‖ :=
      G.hvert v (CT.vert i) (fun h ↦ (CT.chain_endpoints_dir hnc i).1 (by rw [hve, h]))
    have h4δ : 4 * SP.P.δ < G.d_vert := by
      have : 0 ≤ Real.sqrt (2 / G.c_gap) := Real.sqrt_nonneg _
      nlinarith [SP.P.hδ_ray, SP.P.hδ_pos]
    have hnl0 : ¬ IsLeafVertex T (CT.vert i) :=
      not_isLeafVertex_of_isShavedChain CT hnc spec ⟨p, hp, hsh⟩
    have hsc := (shavedPoly_start_coords CT hmin hs SP i).2.2 hnl0
    have hba : T.pos v - T.pos (CT.vert i) = ‖T.pos v - T.pos (CT.vert i)‖ • u_p := by
      have h := sub_eq_norm_smul_unitDir (T.pos (CT.vert i)) (T.pos (CT.vert i'))
      rwa [(CT.chain_endpoints_dir hnc i).2, hsh.2, hve] at h
    have hsplit : shavedPoly CT SP i - T.pos v =
        (shavedPoly CT SP i - T.pos (CT.vert i)) - (T.pos v - T.pos (CT.vert i)) := by abel
    rw [hsplit, inner_sub_left, hba, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hu_n, one_pow, mul_one]
    rw [hsh.2] at hsc; linarith [(abs_le.mp hsc.1).2, SP.P.hδ_pos]
  rw [Polygon.edgeSet, affineSegment_eq_segment] at hzi
  rcases hzi with ⟨s₀, t₀, hs₀, ht₀, hst₀, rfl⟩
  have hcomb : s₀ • shavedPoly CT SP i + t₀ • shavedPoly CT SP i' - T.pos v =
      s₀ • (shavedPoly CT SP i - T.pos v) + t₀ • (shavedPoly CT SP i' - T.pos v) := by
    calc _ = s₀ • shavedPoly CT SP i + t₀ • shavedPoly CT SP i' - (s₀ + t₀) • T.pos v := by
            rw [hst₀, one_smul]
      _ = _ := by module
  rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases eq_or_lt_of_le hs₀ with rfl | hsp
  · rw [show t₀ = 1 by linarith]; linarith
  · nlinarith

end LegGeometryHelpers

end Papers.arxiv_2303_04350
