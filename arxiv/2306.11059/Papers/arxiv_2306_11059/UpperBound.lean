module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, "Geodesic complexity of a
   tetrahedron", arXiv:2306.11059, https://arxiv.org/abs/2306.11059. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11059.UpperBoundE2

import Mathlib.Analysis.InnerProductSpace.Convex
import all Papers.arxiv_2306_11059.Orbifold
import all Papers.arxiv_2306_11059.ExpandedCutLocus
import all Papers.arxiv_2306_11059.Symmetry
import all Papers.arxiv_2306_11059.UpperBoundDefs
import all Papers.arxiv_2306_11059.UpperBoundRules
import all Papers.arxiv_2306_11059.UpperBoundE2

/-!
# Section 3 Piece $E'_3$, 5-Piece Partition, and $\mathrm{GC}(T) \le 4$ for `arXiv:2306.11059`

Completes Theorem 3.1 of `arXiv:2306.11059v1`:
1. Global right-hand continuous geodesic motion-planning rule on `E2'` (`exists_geodesicRule_E2'`),
2. Continuous geodesic motion-planning rule on `E3'` (`exists_geodesicRule_E3'`),
3. Pairwise disjointness and covering of `(E1', E2', E3', E4', E5')`,
4. `upperBoundPartition : GeodesicMotionPlanningPartition TetraOrbifold 5` and
   `geodesicComplexity_tetraOrbifold_le_four`.
-/

public section

open Filter Function Metric MulAction PaperLib Set Topology
open scoped unitInterval

namespace Papers.arxiv_2306_11059

/-! ### Geodesic Motion-Planning Rule on $E'_2$ -/

private theorem midpoint_halfTurn_mem_vertexLattice (p q : ℤ) (z : EuclideanSpace ℝ (Fin 2)) :
    midpoint ℝ z (halfTurn p q • z) ∈ vertexLattice := by
  refine (mem_vertexLattice_iff _).mpr ⟨p + 1, q, ?_⟩
  apply vec2_ext <;> simp [midpoint_eq_smul_add, halfTurn_smul] <;> ring

private theorem e2_two_lifts_acm {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hα_lo : (1 + x) / 3 ≤ α) (hα_hi : α ≤ 1 - x) (hα_lt : α < 1)
    {Q : TetraOrbifold} (hq : ((⟦pointP x α⟧ : TetraOrbifold), Q) ∈ E2') (hQ : Q ∉ Vset) :
    ∃ z₁ z₂ : EuclideanSpace ℝ (Fin 2),
      (⟦z₁⟧ : TetraOrbifold) = Q ∧ (⟦z₂⟧ : TetraOrbifold) = Q ∧
      dist (pointP x α) z₁ = dist (⟦pointP x α⟧ : TetraOrbifold) Q ∧
      dist (pointP x α) z₂ = dist (⟦pointP x α⟧ : TetraOrbifold) Q ∧
      midpoint ℝ z₁ z₂ ∈ vertexLattice ∧
      ∀ w, (⟦w⟧ : TetraOrbifold) = Q →
        dist (pointP x α) w = dist (⟦pointP x α⟧ : TetraOrbifold) Q → w = z₁ ∨ w = z₂ := by
  obtain ⟨hnotE1, hnotU3, -, hnotE5, hP_notV⟩ := (mem_E2'_iff_notMem _).mp hq
  obtain ⟨z, hz, hz_mk⟩ := exists_inClosedHexagon_mk_eq x α Q
  subst hz_mk
  have hz_notV : z ∉ vertexLattice := fun hm ↦
    hQ (by rw [mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff]; exact hm)
  have hz_x := e2_hexagon_strict_x hx0 hx1 hα_lo hα_hi hα_lt hz hnotU3
  have hdist := dist_pointP_eq_of_inClosedHexagon_acm hx0 hx1 hα_lo hα_hi hα_lt hz
  have hex_ht : ∃ h : TetraGroup,
      (h = halfTurn (-1) 1 ∨ h = halfTurn 0 1 ∨ h = halfTurn (-1) 0 ∨ h = halfTurn 0 0) ∧
      dist z (h • pointP x α) = dist z (pointP x α) := by
    by_contra hnone; push Not at hnone
    apply hnotE1; rw [mem_E1'_iff]
    refine ⟨hP_notV, hQ, lineMapPath (pointP x α) z,
      ⟨lineMap_mem_geodesicPaths_of_dist_eq hdist.symm, lineMapPath_zero _ _,
        lineMapPath_one _ _⟩, fun γ ⟨hγ, hγ0, hγ1⟩ ↦ ?_⟩
    obtain ⟨g, hgd, hgp⟩ := classify_geodesicPaths_from_nonVertex hγ hγ0 hγ1
    have hd_eq : dist z (g⁻¹ • pointP x α) = dist z (pointP x α) := by
      calc dist z (g⁻¹ • pointP x α) = dist (g • z) (g • (g⁻¹ • pointP x α)) :=
            (dist_smul g _ _).symm
        _ = dist (pointP x α) (g • z) := by rw [smul_inv_smul, dist_comm]
        _ = dist z (pointP x α) := by rw [hgd, hdist, dist_comm]
    rcases e2_voronoi_eq_cases hx0 hx1 hα_lo hα_hi hα_lt hz hz_notV hz_x hnotE5 hd_eq with
      hg1 | hg | hg | hg | hg
    · simpa [inv_eq_one.mp hg1] using hgp
    · exact (hnone _ (Or.inl hg) hd_eq).elim
    · exact (hnone _ (Or.inr (Or.inl hg)) hd_eq).elim
    · exact (hnone _ (Or.inr (Or.inr (Or.inl hg))) hd_eq).elim
    · exact (hnone _ (Or.inr (Or.inr (Or.inr hg))) hd_eq).elim
  obtain ⟨h, hh_cases, hh_dist⟩ := hex_ht
  have hh_inv : h⁻¹ = h := by rcases hh_cases with rfl | rfl | rfl | rfl <;> apply inv_halfTurn
  have hh_mid : midpoint ℝ z (h • z) ∈ vertexLattice := by
    rcases hh_cases with rfl | rfl | rfl | rfl <;> exact midpoint_halfTurn_mem_vertexLattice _ _ z
  have hh_d2 : dist (pointP x α) (h • z) = dist (⟦pointP x α⟧ : TetraOrbifold) ⟦z⟧ := by
    calc dist (pointP x α) (h • z) = dist (h⁻¹ • pointP x α) (h⁻¹ • (h • z)) :=
          (dist_smul h⁻¹ _ _).symm
      _ = dist z (h • pointP x α) := by rw [inv_smul_smul, hh_inv, dist_comm]
      _ = dist (⟦pointP x α⟧ : TetraOrbifold) ⟦z⟧ := by rw [hh_dist, hdist, dist_comm]
  refine ⟨z, h • z, rfl, MulAction.orbitRel.Quotient.quotient_smul_eq, hdist.symm, hh_d2,
    hh_mid, fun w hw_mk hw_d ↦ ?_⟩
  obtain ⟨g, rfl⟩ := Quotient.exact hw_mk
  have hd_eq : dist z (g⁻¹ • pointP x α) = dist z (pointP x α) := by
    calc dist z (g⁻¹ • pointP x α) = dist (g • z) (g • (g⁻¹ • pointP x α)) :=
          (dist_smul g _ _).symm
      _ = dist (pointP x α) (g • z) := by rw [smul_inv_smul, dist_comm]
      _ = dist z (pointP x α) := by rw [hw_d, hdist, dist_comm]
  rcases e2_voronoi_eq_cases hx0 hx1 hα_lo hα_hi hα_lt hz hz_notV hz_x hnotE5 hd_eq with
    hg1 | hg | hg | hg | hg
  · left; dsimp only; rw [inv_eq_one.mp hg1, one_smul]
  all_goals
    right
    have heq := e2_no_two_halfTurns hx0 hx1 hα_lo hα_hi hα_lt hz hz_x hnotU3
      (by first | exact Or.inl hg | exact Or.inr (Or.inl hg) |
        exact Or.inr (Or.inr (Or.inl hg)) | exact Or.inr (Or.inr (Or.inr hg)))
      hh_cases hd_eq hh_dist
    have hg_eq : g = h := by rw [← inv_inv g, heq, hh_inv]
    rw [hg_eq]

private theorem lineMap_inv_two_eq_midpoint (u v : EuclideanSpace ℝ (Fin 2)) :
    AffineMap.lineMap u v (2⁻¹ : ℝ) = midpoint ℝ u v := by
  apply vec2_ext <;> simp [AffineMap.lineMap_apply_module', midpoint_eq_smul_add] <;> ring

private theorem midpoint_applyA4Planar (a : TetraA4) (u v : EuclideanSpace ℝ (Fin 2)) :
    midpoint ℝ (applyA4Planar a u) (applyA4Planar a v) = applyA4Planar a (midpoint ℝ u v) := by
  rw [← lineMap_inv_two_eq_midpoint, ← lineMap_inv_two_eq_midpoint, applyA4Planar_lineMap]

private theorem midpoint_symReflY (u v : EuclideanSpace ℝ (Fin 2)) :
    midpoint ℝ (symReflY u) (symReflY v) = symReflY (midpoint ℝ u v) := by
  rw [← lineMap_inv_two_eq_midpoint, ← lineMap_inv_two_eq_midpoint, symReflY_lineMap]

private theorem midpoint_smul_tetraGroup (g : TetraGroup) (u v : EuclideanSpace ℝ (Fin 2)) :
    midpoint ℝ (g • u) (g • v) = g • midpoint ℝ u v := by
  rw [← lineMap_inv_two_eq_midpoint, ← lineMap_inv_two_eq_midpoint, smul_lineMap]

private theorem e2_two_lifts_of_notMem_Vset {P Q : TetraOrbifold} (hq : (P, Q) ∈ E2')
    (hQ : Q ∉ Vset) {p : EuclideanSpace ℝ (Fin 2)} (hp : (⟦p⟧ : TetraOrbifold) = P) :
    ∃ z₁ z₂ : EuclideanSpace ℝ (Fin 2),
      (⟦z₁⟧ : TetraOrbifold) = Q ∧ (⟦z₂⟧ : TetraOrbifold) = Q ∧
      dist p z₁ = dist P Q ∧ dist p z₂ = dist P Q ∧
      midpoint ℝ z₁ z₂ ∈ vertexLattice ∧
      ∀ w, (⟦w⟧ : TetraOrbifold) = Q → dist p w = dist P Q → w = z₁ ∨ w = z₂ := by
  obtain ⟨a, r, z_P, hz_acm, ha_eq⟩ := exists_a4_refl_inClosedACM P
  rw [inClosedACM_iff] at hz_acm; rcases hz_acm with ⟨hx0, hx1, hα_lo, hα_hi⟩
  let x := z_P 0; let α := z_P 1 / Real.sqrt 3
  have hzP_eq : z_P = pointP x α := by
    apply vec2_ext
    · rfl
    · simp [pointP_one, α, div_mul_cancel₀ _ sqrt3_ne_zero]
  let fPlanar : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
    if r then symReflY.trans (applyA4Planar a) else applyA4Planar a
  let fOrb : TetraOrbifold ≃ᵢ TetraOrbifold :=
    if r then orbReflY.trans (applyA4 a) else applyA4 a
  have hf_mk : ∀ u : EuclideanSpace ℝ (Fin 2), fOrb ⟦u⟧ = ⟦fPlanar u⟧ := fun u ↦ by
    cases r <;> simp [fOrb, fPlanar]
  have hfP : fOrb ⟦pointP x α⟧ = P := by
    rw [← hzP_eq]; cases r <;> simpa [fOrb] using ha_eq
  have hfV : ∀ q₀ : TetraOrbifold, fOrb q₀ ∈ Vset ↔ q₀ ∈ Vset := fun q₀ ↦ by
    cases r
    · exact applyA4_mem_Vset_iff a q₀
    · exact (applyA4_mem_Vset_iff a _).trans (orbReflY_mem_Vset_iff q₀)
  have hfPlanarV : ∀ u : EuclideanSpace ℝ (Fin 2),
      fPlanar u ∈ vertexLattice ↔ u ∈ vertexLattice := fun u ↦ by
    cases r
    · exact applyA4Planar_mem_vertexLattice_iff a u
    · exact (applyA4Planar_mem_vertexLattice_iff a _).trans (symReflY_mem_vertexLattice_iff u)
  have hfMid : ∀ u v : EuclideanSpace ℝ (Fin 2),
      fPlanar (midpoint ℝ u v) = midpoint ℝ (fPlanar u) (fPlanar v) := fun u v ↦ by
    cases r
    · exact (midpoint_applyA4Planar a u v).symm
    · simp only [fPlanar, ↓reduceIte, IsometryEquiv.trans_apply, ← midpoint_symReflY,
        ← midpoint_applyA4Planar]
  let Q' := fOrb.symm Q
  have hq' : ((⟦pointP x α⟧ : TetraOrbifold), Q') ∈ E2' := by
    have hpair : (P, Q) = (fOrb ⟦pointP x α⟧, fOrb Q') :=
      Prod.ext hfP.symm (fOrb.apply_symm_apply Q).symm
    have hmem := hq; rw [hpair] at hmem
    cases r
    · dsimp only [fOrb] at hmem
      exact (applyA4_prod_mem_E2'_iff a (⟦pointP x α⟧, Q')).mp (by
        rwa [applyA4_prod_apply])
    · dsimp only [fOrb, ↓reduceIte, IsometryEquiv.trans_apply] at hmem
      have hm1 : orbReflY_prod (⟦pointP x α⟧, Q') ∈ E2' :=
        (applyA4_prod_mem_E2'_iff a (orbReflY_prod (⟦pointP x α⟧, Q'))).mp (by
          rw [applyA4_prod_apply]; exact hmem)
      exact (orbReflY_prod_mem_E2'_iff (⟦pointP x α⟧, Q')).mp hm1
  have hQ'_notV : Q' ∉ Vset := fun hm ↦
    hQ (by rw [← fOrb.apply_symm_apply Q]; exact (hfV Q').mpr hm)
  have hα_lt : α < 1 := lt_of_le_of_ne (by linarith) fun h1 ↦ by
    have hx_z : x = 0 := le_antisymm (by linarith) hx0
    have hA : pointP x α = ptA := by
      apply vec2_ext <;> simp [pointP_zero, pointP_one, ptA_def, hx_z, h1]
    exact ((mem_E2'_iff_notMem _).mp hq').2.2.2.2
      (by rw [hA, mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff]; exact ptA_mem_vertexLattice)
  obtain ⟨w₁, w₂, hw₁_mk, hw₂_mk, hw₁_d, hw₂_d, hw_mid, hw_all⟩ :=
    e2_two_lifts_acm hx0 hx1 hα_lo hα_hi hα_lt hq' hQ'_notV
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : TetraGroup, g₀ • fPlanar (pointP x α) = p :=
    Quotient.exact (hp.trans (hfP.symm.trans (hf_mk _)))
  refine ⟨g₀ • fPlanar w₁, g₀ • fPlanar w₂, ?_, ?_, ?_, ?_, ?_, fun w hw_mk hw_d ↦ ?_⟩
  · rw [MulAction.orbitRel.Quotient.quotient_smul_eq, ← hf_mk, hw₁_mk, fOrb.apply_symm_apply]
  · rw [MulAction.orbitRel.Quotient.quotient_smul_eq, ← hf_mk, hw₂_mk, fOrb.apply_symm_apply]
  · rw [← hg₀, dist_smul, fPlanar.dist_eq, hw₁_d, ← fOrb.dist_eq, hfP, fOrb.apply_symm_apply]
  · rw [← hg₀, dist_smul, fPlanar.dist_eq, hw₂_d, ← fOrb.dist_eq, hfP, fOrb.apply_symm_apply]
  · rw [midpoint_smul_tetraGroup, smul_mem_vertexLattice_iff, ← hfMid, hfPlanarV]; exact hw_mid
  · let w₀ := fPlanar.symm (g₀⁻¹ • w)
    have hw₀_mk : (⟦w₀⟧ : TetraOrbifold) = Q' := by
      apply fOrb.injective
      rw [hf_mk, fPlanar.apply_symm_apply, MulAction.orbitRel.Quotient.quotient_smul_eq, hw_mk,
        fOrb.apply_symm_apply]
    have hw₀_d : dist (pointP x α) w₀ = dist (⟦pointP x α⟧ : TetraOrbifold) Q' := by
      calc dist (pointP x α) w₀ = dist (fPlanar (pointP x α)) (g₀⁻¹ • w) := by
            rw [← fPlanar.dist_eq, fPlanar.apply_symm_apply]
        _ = dist p w := by
            rw [← dist_smul g₀ (fPlanar (pointP x α)) (g₀⁻¹ • w), smul_inv_smul, hg₀]
        _ = dist (⟦pointP x α⟧ : TetraOrbifold) Q' := by
            rw [hw_d, ← fOrb.dist_eq ⟦pointP x α⟧ Q', hfP, fOrb.apply_symm_apply]
    have hw_recover : w = g₀ • fPlanar w₀ := by
      simp [w₀, fPlanar.apply_symm_apply, smul_inv_smul]
    rcases hw_all w₀ hw₀_mk hw₀_d with h1 | h2
    · left; rw [hw_recover, h1]
    · right; rw [hw_recover, h2]

/-! ### Determinant Sign Selection and Geodesic Rule on $E'_2$ -/

private theorem smul_det2 (g : TetraGroup) (z₁ z₂ p : EuclideanSpace ℝ (Fin 2)) :
    det2 (g • z₁ - g • p) (g • z₂ - g • p) = det2 (z₁ - p) (z₂ - p) := by
  cases h : g.rot <;>
    (simp only [det2_def, PiLp.sub_apply, smul_def, h, ↓reduceIte, Bool.false_eq_true,
      PiLp.add_apply, tetraLatticeVec_apply_zero, tetraLatticeVec_apply_one, vec2_zero, vec2_one]
     ring)

private theorem det2_ne_zero_of_midpoint_mem_vertexLattice
    {p z₁ z₂ : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ vertexLattice) (hz₁ : z₁ ∉ vertexLattice)
    (hmid : midpoint ℝ z₁ z₂ ∈ vertexLattice) (hdist : dist p z₁ = dist p z₂) :
    det2 (z₁ - p) (z₂ - p) ≠ 0 := by
  let v := midpoint ℝ z₁ z₂
  have hv_mem : v ∈ vertexLattice := hmid
  have hp_ne : p ≠ v := fun h ↦ hp (h ▸ hv_mem)
  have hz_ne : z₁ ≠ v := fun h ↦ hz₁ (h ▸ hv_mem)
  have hz₂_0 : z₂ 0 = 2 * v 0 - z₁ 0 := by
    have h : v 0 = (AffineMap.lineMap z₁ z₂ (2⁻¹ : ℝ)) 0 := by
      rw [lineMap_inv_two_eq_midpoint]
    simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] at h
    linarith
  have hz₂_1 : z₂ 1 = 2 * v 1 - z₁ 1 := by
    have h : v 1 = (AffineMap.lineMap z₁ z₂ (2⁻¹ : ℝ)) 1 := by
      rw [lineMap_inv_two_eq_midpoint]
    simp only [AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] at h
    linarith
  have hdot : (p 0 - v 0) * (z₁ 0 - v 0) + (p 1 - v 1) * (z₁ 1 - v 1) = 0 := by
    have hsq : dist p z₁ ^ 2 = dist p z₂ ^ 2 := by rw [hdist]
    rw [dist_sq_eucl, dist_sq_eucl, hz₂_0, hz₂_1] at hsq; linarith
  have hlag : det2 (z₁ - p) (z₂ - p) ^ 2 +
      4 * ((p 0 - v 0) * (z₁ 0 - v 0) + (p 1 - v 1) * (z₁ 1 - v 1)) ^ 2 =
      4 * ((p 0 - v 0) ^ 2 + (p 1 - v 1) ^ 2) * ((z₁ 0 - v 0) ^ 2 + (z₁ 1 - v 1) ^ 2) := by
    simp only [det2_def, PiLp.sub_apply, hz₂_0, hz₂_1]; ring
  have hp_pos : 0 < (p 0 - v 0) ^ 2 + (p 1 - v 1) ^ 2 := by
    by_contra hle; apply hp_ne; apply vec2_ext <;> nlinarith [sq_nonneg (p 0 - v 0),
      sq_nonneg (p 1 - v 1)]
  have hz_pos : 0 < (z₁ 0 - v 0) ^ 2 + (z₁ 1 - v 1) ^ 2 := by
    by_contra hle; apply hz_ne; apply vec2_ext <;> nlinarith [sq_nonneg (z₁ 0 - v 0),
      sq_nonneg (z₁ 1 - v 1)]
  intro h0
  rw [h0, hdot] at hlag; nlinarith

private theorem e2_exists_pos_det_pair {P Q : TetraOrbifold} (hq : (P, Q) ∈ E2') (hQ : Q ∉ Vset)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : (⟦p⟧ : TetraOrbifold) = P) :
    ∃ zp zm : EuclideanSpace ℝ (Fin 2),
      (⟦zp⟧ : TetraOrbifold) = Q ∧ (⟦zm⟧ : TetraOrbifold) = Q ∧
      dist p zp = dist P Q ∧ dist p zm = dist P Q ∧
      midpoint ℝ zp zm ∈ vertexLattice ∧
      0 < det2 (zp - p) (zm - p) ∧
      (∀ w, (⟦w⟧ : TetraOrbifold) = Q → dist p w = dist P Q → w = zp ∨ w = zm) := by
  obtain ⟨z₁, z₂, hm₁, hm₂, hd₁, hd₂, hmid, hall⟩ := e2_two_lifts_of_notMem_Vset hq hQ hp
  have hp_notV : p ∉ vertexLattice := fun hm ↦
    ((mem_E2'_iff_notMem _).mp hq).2.2.2.2
      (by rw [← hp, mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff]; exact hm)
  have hz₁_notV : z₁ ∉ vertexLattice := fun hm ↦
    hQ (by rw [← hm₁, mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff]; exact hm)
  have hne := det2_ne_zero_of_midpoint_mem_vertexLattice hp_notV hz₁_notV hmid (hd₁.trans hd₂.symm)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨z₂, z₁, hm₂, hm₁, hd₂, hd₁, by rwa [midpoint_comm], ?_, fun w hw hdw ↦
        (hall w hw hdw).symm⟩
    have hswap : det2 (z₂ - p) (z₁ - p) = -det2 (z₁ - p) (z₂ - p) := by simp [det2_def]; ring
    linarith
  · exact ⟨z₁, z₂, hm₁, hm₂, hd₁, hd₂, hmid, hpos, hall⟩

private theorem e2_unique_geodesic_of_mem_Vset {P Q : TetraOrbifold} (hq : (P, Q) ∈ E2')
    (hQ : Q ∈ Vset) :
    ∃! γ ∈ TauCeti.geodesicPaths TetraOrbifold, γ 0 = P ∧ γ 1 = Q := by
  obtain ⟨v, rfl⟩ := (mem_Vset_iff_exists_applyV4 Q).mp hQ
  have hP_not : P ∉ oppYTree v := fun hP ↦
    ((mem_E2'_iff_notMem _).mp hq).2.1 (oppYTree_vertex_subset_U3 v ⟨hP, rfl⟩)
  obtain ⟨γ₀, ⟨hγ₀_geo, hγ₀_0, hγ₀_1⟩, hγ₀_uniq⟩ := unique_geodesic_of_notMem_oppYTree v hP_not
  let rev : C(I, TetraOrbifold) → C(I, TetraOrbifold) := fun η ↦
    ⟨fun t ↦ η (unitInterval.symm t),
      η.continuous.comp ((continuous_const.sub continuous_subtype_val).subtype_mk _)⟩
  have hrev_inv : ∀ η : C(I, TetraOrbifold), rev (rev η) = η := fun η ↦ by
    ext t; exact congrArg η (unitInterval.symm_symm t)
  have hrev_geo : ∀ η : C(I, TetraOrbifold), η ∈ TauCeti.geodesicPaths TetraOrbifold →
      rev η ∈ TauCeti.geodesicPaths TetraOrbifold := fun η hη ↦ by
    rw [TauCeti.mem_geodesicPaths_iff] at hη ⊢
    intro s t
    have h := hη (unitInterval.symm s) (unitInterval.symm t)
    change dist (η (unitInterval.symm s)) (η (unitInterval.symm t)) =
      |(s : ℝ) - t| * dist (η (unitInterval.symm 0)) (η (unitInterval.symm 1))
    rw [unitInterval.symm_zero, unitInterval.symm_one, h, dist_comm (η 0) (η 1)]; congr 1
    simp only [unitInterval.coe_symm_eq]
    rw [show (1 - (s : ℝ)) - (1 - (t : ℝ)) = -((s : ℝ) - t) by ring, abs_neg]
  refine ⟨rev γ₀, ⟨hrev_geo γ₀ hγ₀_geo,
      by change γ₀ (unitInterval.symm 0) = P; rw [unitInterval.symm_zero, hγ₀_1],
      by change γ₀ (unitInterval.symm 1) = applyV4 v ⟦ptA⟧; rw [unitInterval.symm_one, hγ₀_0]⟩,
    fun γ ⟨hγ, hγ0, hγ1⟩ ↦ ?_⟩
  have h_eq : rev γ = γ₀ := hγ₀_uniq (rev γ) ⟨hrev_geo γ hγ,
    by change γ (unitInterval.symm 0) = applyV4 v ⟦ptA⟧; rw [unitInterval.symm_zero, hγ1],
    by change γ (unitInterval.symm 1) = P; rw [unitInterval.symm_one, hγ0]⟩
  rw [← hrev_inv γ, h_eq]

private theorem continuous_lineMapPath_of_continuous {α : Type*} [TopologicalSpace α]
    {f g : α → EuclideanSpace ℝ (Fin 2)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ lineMapPath (f a) (g a)) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous
    (fun p : α × I ↦ (⟦AffineMap.lineMap (f p.1) (g p.1) (p.2 : ℝ)⟧ : TetraOrbifold))
  refine continuous_quotient_mk'.comp ?_
  simp only [AffineMap.lineMap_apply_module']
  exact (((continuous_subtype_val.comp continuous_snd).smul
    ((hg.comp continuous_fst).sub (hf.comp continuous_fst))).add (hf.comp continuous_fst))

private theorem dist_lineMapPath_le (p₁ z₁ p₂ z₂ : EuclideanSpace ℝ (Fin 2)) :
    dist (lineMapPath p₁ z₁) (lineMapPath p₂ z₂) ≤ dist p₁ p₂ + dist z₁ z₂ := by
  refine (ContinuousMap.dist_le (add_nonneg dist_nonneg dist_nonneg)).mpr fun t ↦ ?_
  rw [lineMapPath_apply, lineMapPath_apply, tetraOrbifold_dist_eq_orbitDist]
  refine (MulAction.orbitDist_mk_le_dist _ _).trans ?_
  rw [dist_eq_norm, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
    show (t : ℝ) • (z₁ - p₁) + p₁ - ((t : ℝ) • (z₂ - p₂) + p₂) =
      (1 - (t : ℝ)) • (p₁ - p₂) + (t : ℝ) • (z₁ - z₂) by module]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  calc ‖(1 - (t : ℝ)) • (p₁ - p₂) + (t : ℝ) • (z₁ - z₂)‖
      ≤ ‖(1 - (t : ℝ)) • (p₁ - p₂)‖ + ‖(t : ℝ) • (z₁ - z₂)‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * dist p₁ p₂ + (t : ℝ) * dist z₁ z₂ := by
        rw [norm_smul_of_nonneg ht1, norm_smul_of_nonneg ht0, dist_eq_norm, dist_eq_norm]
    _ ≤ 1 * dist p₁ p₂ + 1 * dist z₁ z₂ := add_le_add
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
        (mul_le_mul_of_nonneg_right t.2.2 dist_nonneg)
    _ = dist p₁ p₂ + dist z₁ z₂ := by ring

/-- `E2'` admits a continuous geodesic motion-planning rule (the global right-hand rule on pairs
of minimal geodesics, extending continuously across vertex endpoints by geodesic uniqueness). -/
theorem exists_geodesicRule_E2' : Topology.HasGeodesicMotionPlanningRule E2' := by
  classical
  have hex_all : ∀ q : E2', ∃ γ ∈ TauCeti.geodesicPaths TetraOrbifold,
      γ 0 = q.1.1 ∧ γ 1 = q.1.2 := fun q ↦ TauCeti.IsGeodesicSpace.exists_mem_geodesicPaths _ _
  let pOut : E2' → EuclideanSpace ℝ (Fin 2) := fun q ↦ Quotient.out q.1.1
  have hpOut : ∀ q : E2', (⟦pOut q⟧ : TetraOrbifold) = q.1.1 := fun q ↦ Quotient.out_eq q.1.1
  let φ : E2' → C(I, TetraOrbifold) := fun q ↦
    if hQ : q.1.2 ∈ Vset then Classical.choose (hex_all q)
    else lineMapPath (pOut q) (Classical.choose (e2_exists_pos_det_pair q.2 hQ (hpOut q)))
  have hφ_end : ∀ q : E2', φ q 0 = q.1.1 ∧ φ q 1 = q.1.2 := fun q ↦ by
    dsimp only [φ]; split_ifs with hQ
    · exact (Classical.choose_spec (hex_all q)).2
    · obtain ⟨_, hm₁, _, _, _, _, _, _⟩ :=
        Classical.choose_spec (e2_exists_pos_det_pair q.2 hQ (hpOut q))
      rw [lineMapPath_zero, lineMapPath_one, hpOut q, hm₁]; exact ⟨rfl, rfl⟩
  have hφ_geo : ∀ q : E2', φ q ∈ TauCeti.geodesicPaths TetraOrbifold := fun q ↦ by
    dsimp only [φ]; split_ifs with hQ
    · exact (Classical.choose_spec (hex_all q)).1
    · obtain ⟨_, hm₁, _, hd₁, _, _, _, _⟩ :=
        Classical.choose_spec (e2_exists_pos_det_pair q.2 hQ (hpOut q))
      exact lineMap_mem_geodesicPaths_of_dist_eq (by rw [hpOut q, hm₁]; exact hd₁)
  have hφ_eq_of_pos_det : ∀ (q : E2') (hqV : q.1.2 ∉ Vset) (p zp zm : EuclideanSpace ℝ (Fin 2)),
      (⟦p⟧ : TetraOrbifold) = q.1.1 → (⟦zp⟧ : TetraOrbifold) = q.1.2 →
      (⟦zm⟧ : TetraOrbifold) = q.1.2 → dist p zp = dist q.1.1 q.1.2 →
      dist p zm = dist q.1.1 q.1.2 → 0 < det2 (zp - p) (zm - p) →
      φ q = lineMapPath p zp := by
    intro q hqV p zp zm hp hzp hzm hdp hdm hdet
    have hφ_d : φ q =
        lineMapPath (pOut q) (Classical.choose (e2_exists_pos_det_pair q.2 hqV (hpOut q))) := by
      dsimp only [φ]; split_ifs; rfl
    rw [hφ_d]
    let cp := Classical.choose (e2_exists_pos_det_pair q.2 hqV (hpOut q))
    obtain ⟨cm, hc₁, hc₂, hcd₁, hcd₂, _, hcdet, hcall⟩ :=
      Classical.choose_spec (e2_exists_pos_det_pair q.2 hqV (hpOut q))
    obtain ⟨g, hg⟩ : ∃ g : TetraGroup, g • p = pOut q := Quotient.exact ((hpOut q).trans hp.symm)
    have hgp_p : dist (pOut q) (g • zp) = dist q.1.1 q.1.2 := by
      rw [← hg, dist_smul, hdp]
    have hgp_m : dist (pOut q) (g • zm) = dist q.1.1 q.1.2 := by
      rw [← hg, dist_smul, hdm]
    have hmk_p : (⟦g • zp⟧ : TetraOrbifold) = q.1.2 :=
      MulAction.orbitRel.Quotient.quotient_smul_eq.trans hzp
    have hmk_m : (⟦g • zm⟧ : TetraOrbifold) = q.1.2 :=
      MulAction.orbitRel.Quotient.quotient_smul_eq.trans hzm
    have hne_pm : g • zp ≠ g • zm := fun heq ↦ by
      have : zp = zm := smul_left_cancel g heq
      rw [this] at hdet
      have h0 : det2 (zm - p) (zm - p) = 0 := by simp only [det2_def]; ring
      linarith
    have hdet_g : 0 < det2 (g • zp - pOut q) (g • zm - pOut q) := by
      rw [← hg, smul_det2]; exact hdet
    have hc_eq : g • zp = cp := by
      rcases hcall (g • zp) hmk_p hgp_p with h1 | h1
      · exact h1
      · rcases hcall (g • zm) hmk_m hgp_m with h2 | h2
        · exfalso; rw [h1, h2] at hdet_g
          have hsw : det2 (cm - pOut q) (cp - pOut q) = -det2 (cp - pOut q) (cm - pOut q) := by
            simp [det2_def]; ring
          linarith
        · exact (hne_pm (h1.trans h2.symm)).elim
    change lineMapPath (pOut q) cp = lineMapPath p zp
    rw [← hc_eq, ← hg]; ext t; simp only [lineMapPath_apply, ← smul_lineMap]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun q₀ ↦ by
    by_cases hQ₀ : q₀.1.2 ∈ Vset
    · exact Topology.continuousAt_of_unique_geodesic hφ_end hφ_geo
        (e2_unique_geodesic_of_mem_Vset q₀.2 hQ₀)
    · rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
      intro u hu; by_contra hnot
      rw [Filter.not_tendsto_iff_exists_frequently_notMem] at hnot
      obtain ⟨V, hV_nhds, hV_freq⟩ := hnot
      obtain ⟨ψ, hψ_mono, hψ_not⟩ := extraction_of_frequently_atTop hV_freq
      have huψ : Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 q₀) := hu.comp hψ_mono.tendsto_atTop
      have hP_lim : Tendsto (fun k ↦ (u (ψ k)).1.1) atTop (𝓝 q₀.1.1) :=
        (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp huψ
      have hQ_lim : Tendsto (fun k ↦ (u (ψ k)).1.2) atTop (𝓝 q₀.1.2) :=
        (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp huψ
      have hQ_notV : ∀ᶠ k in atTop, (u (ψ k)).1.2 ∉ Vset :=
        hQ_lim.eventually (isClosed_Vset.isOpen_compl.mem_nhds hQ₀)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hQ_notV
      let p₀ := pOut q₀
      obtain ⟨z₀p, z₀m, hz₀p_mk, hz₀m_mk, hz₀p_d, hz₀m_d, _, hz₀_det, hz₀_all⟩ :=
        e2_exists_pos_det_pair q₀.2 hQ₀ (hpOut q₀)
      have hp_lift : ∀ k : ℕ, ∃ p : EuclideanSpace ℝ (Fin 2),
          (⟦p⟧ : TetraOrbifold) = (u (ψ (N + k))).1.1 ∧
          dist p p₀ = dist (u (ψ (N + k))).1.1 q₀.1.1 := fun k ↦ by
        obtain ⟨x, hx⟩ := Quotient.exists_rep (u (ψ (N + k))).1.1
        obtain ⟨g, hg⟩ := exists_smul_dist_eq_orbitDist x p₀
        exact ⟨g • x, MulAction.orbitRel.Quotient.quotient_smul_eq.trans hx, by
          rw [hg, ← tetraOrbifold_dist_eq_orbitDist, hx, hpOut q₀]⟩
      choose pk hpk_mk hpk_dist using hp_lift
      have hAddN : Tendsto (fun k ↦ N + k) atTop atTop := by
        simpa only [add_comm N] using tendsto_add_atTop_nat N
      have hpk_lim : Tendsto pk atTop (𝓝 p₀) := by
        rw [tendsto_iff_dist_tendsto_zero]
        simpa [hpk_dist] using tendsto_iff_dist_tendsto_zero.mp (hP_lim.comp hAddN)
      have hzk_ex : ∀ k : ℕ, ∃ zp zm : EuclideanSpace ℝ (Fin 2),
          (⟦zp⟧ : TetraOrbifold) = (u (ψ (N + k))).1.2 ∧
          (⟦zm⟧ : TetraOrbifold) = (u (ψ (N + k))).1.2 ∧
          dist (pk k) zp = dist (u (ψ (N + k))).1.1 (u (ψ (N + k))).1.2 ∧
          dist (pk k) zm = dist (u (ψ (N + k))).1.1 (u (ψ (N + k))).1.2 ∧
          midpoint ℝ zp zm ∈ vertexLattice ∧
          0 < det2 (zp - pk k) (zm - pk k) := fun k ↦ by
        obtain ⟨zp, zm, h1, h2, h3, h4, h5, h6, -⟩ :=
          e2_exists_pos_det_pair (u (ψ (N + k))).2 (hN (N + k) (by omega)) (hpk_mk k)
        exact ⟨zp, zm, h1, h2, h3, h4, h5, h6⟩
      choose zkp zkm hzk_spec using hzk_ex
      obtain ⟨D, hD⟩ := isBounded_iff.mp (isCompact_univ (X := TetraOrbifold)).isBounded
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (tendsto_iff_dist_tendsto_zero.mp hpk_lim (Iio_mem_nhds zero_lt_one))
      let R : ℝ := max 1 (Finset.sup' (Finset.range (M + 1))
        ⟨0, Finset.mem_range.mpr (by omega)⟩ fun j ↦ dist (pk j) p₀)
      have hR : ∀ k, dist (pk k) p₀ ≤ R := fun k ↦ by
        by_cases hk : k ≤ M
        · exact (Finset.le_sup' (fun j ↦ dist (pk j) p₀)
            (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
        · exact (hM k (by omega)).le.trans (le_max_left _ _)
      have hcomp : IsCompact (Metric.closedBall p₀ (R + max D 0) ×ˢ
          Metric.closedBall p₀ (R + max D 0)) :=
        (isCompact_closedBall p₀ _).prod (isCompact_closedBall p₀ _)
      have hmem : ∀ k : ℕ, (zkp k, zkm k) ∈ Metric.closedBall p₀ (R + max D 0) ×ˢ
          Metric.closedBall p₀ (R + max D 0) := fun k ↦ by
        have hd : dist (u (ψ (N + k))).1.1 (u (ψ (N + k))).1.2 ≤ max D 0 :=
          (hD (mem_univ _) (mem_univ _)).trans (le_max_left _ _)
        exact ⟨Metric.mem_closedBall.mpr (by
            calc dist (zkp k) p₀ ≤ dist (pk k) (zkp k) + dist (pk k) p₀ := by
                  rw [dist_comm (pk k)]; exact dist_triangle _ _ _
              _ ≤ max D 0 + R := add_le_add ((hzk_spec k).2.2.1 ▸ hd) (hR k)
              _ = R + max D 0 := add_comm _ _),
          Metric.mem_closedBall.mpr (by
            calc dist (zkm k) p₀ ≤ dist (pk k) (zkm k) + dist (pk k) p₀ := by
                  rw [dist_comm (pk k)]; exact dist_triangle _ _ _
              _ ≤ max D 0 + R := add_le_add ((hzk_spec k).2.2.2.1 ▸ hd) (hR k)
              _ = R + max D 0 := add_comm _ _)⟩
      obtain ⟨⟨wp, wm⟩, -, θ, hθ_mono, hθ_lim⟩ := hcomp.isSeqCompact hmem
      have hwp_lim : Tendsto (fun j ↦ zkp (θ j)) atTop (𝓝 wp) :=
        continuous_fst.continuousAt.tendsto.comp hθ_lim
      have hwm_lim : Tendsto (fun j ↦ zkm (θ j)) atTop (𝓝 wm) :=
        continuous_snd.continuousAt.tendsto.comp hθ_lim
      have hpθ : Tendsto (fun j ↦ pk (θ j)) atTop (𝓝 p₀) := hpk_lim.comp hθ_mono.tendsto_atTop
      have hPθ : Tendsto (fun j ↦ (u (ψ (N + θ j))).1.1) atTop (𝓝 q₀.1.1) :=
        (hP_lim.comp hAddN).comp hθ_mono.tendsto_atTop
      have hQθ : Tendsto (fun j ↦ (u (ψ (N + θ j))).1.2) atTop (𝓝 q₀.1.2) :=
        (hQ_lim.comp hAddN).comp hθ_mono.tendsto_atTop
      have hwp_mk : (⟦wp⟧ : TetraOrbifold) = q₀.1.2 := tendsto_nhds_unique
        (continuous_quotient_mk'.continuousAt.tendsto.comp hwp_lim)
        (hQθ.congr fun j ↦ ((hzk_spec (θ j)).1).symm)
      have hwm_mk : (⟦wm⟧ : TetraOrbifold) = q₀.1.2 := tendsto_nhds_unique
        (continuous_quotient_mk'.continuousAt.tendsto.comp hwm_lim)
        (hQθ.congr fun j ↦ ((hzk_spec (θ j)).2.1).symm)
      have hwp_d : dist p₀ wp = dist q₀.1.1 q₀.1.2 := tendsto_nhds_unique
        ((hpθ.dist hwp_lim).congr fun j ↦ (hzk_spec (θ j)).2.2.1) (hPθ.dist hQθ)
      have hwm_d : dist p₀ wm = dist q₀.1.1 q₀.1.2 := tendsto_nhds_unique
        ((hpθ.dist hwm_lim).congr fun j ↦ (hzk_spec (θ j)).2.2.2.1) (hPθ.dist hQθ)
      have hw_mid : midpoint ℝ wp wm ∈ vertexLattice := by
        have hmid_lim : Tendsto (fun j ↦ midpoint ℝ (zkp (θ j)) (zkm (θ j)))
            atTop (𝓝 (midpoint ℝ wp wm)) := by
          simp only [← lineMap_inv_two_eq_midpoint, AffineMap.lineMap_apply_module']
          exact ((hwm_lim.sub hwp_lim).const_smul (2⁻¹ : ℝ)).add hwp_lim
        exact isClosed_vertexLattice.mem_of_tendsto hmid_lim
          (Eventually.of_forall fun j ↦ (hzk_spec (θ j)).2.2.2.2.1)
      have hw_ne : wp ≠ wm := fun heq ↦ by
        rw [heq, midpoint_self] at hw_mid
        exact hQ₀ (by rw [← hwm_mk, mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff]; exact hw_mid)
      have hw_det : 0 ≤ det2 (wp - p₀) (wm - p₀) := by
        have c0 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
          (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
        have c1 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
          (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
        have hdet_lim : Tendsto (fun j ↦ det2 (zkp (θ j) - pk (θ j)) (zkm (θ j) - pk (θ j)))
            atTop (𝓝 (det2 (wp - p₀) (wm - p₀))) := by
          simp only [det2_def, PiLp.sub_apply]
          exact (((c0.continuousAt.tendsto.comp hwp_lim).sub
              (c0.continuousAt.tendsto.comp hpθ)).mul
            ((c1.continuousAt.tendsto.comp hwm_lim).sub
              (c1.continuousAt.tendsto.comp hpθ))).sub
            (((c1.continuousAt.tendsto.comp hwp_lim).sub
              (c1.continuousAt.tendsto.comp hpθ)).mul
            ((c0.continuousAt.tendsto.comp hwm_lim).sub
              (c0.continuousAt.tendsto.comp hpθ)))
        exact isClosed_Ici.mem_of_tendsto hdet_lim
          (Eventually.of_forall fun j ↦ (hzk_spec (θ j)).2.2.2.2.2.le)
      have hwp_eq : wp = z₀p := by
        rcases hz₀_all wp hwp_mk hwp_d with h1 | h1
        · exact h1
        · rcases hz₀_all wm hwm_mk hwm_d with h2 | h2
          · exfalso; rw [h1, h2] at hw_det
            have hsw : det2 (z₀m - p₀) (z₀p - p₀) = -det2 (z₀p - p₀) (z₀m - p₀) := by
              simp [det2_def]; ring
            linarith
          · exact (hw_ne (h1.trans h2.symm)).elim
      have hlim_path : Tendsto (fun j ↦ φ (u (ψ (N + θ j)))) atTop (𝓝 (φ q₀)) := by
        have hφ0 : φ q₀ = lineMapPath p₀ z₀p :=
          hφ_eq_of_pos_det q₀ hQ₀ p₀ z₀p z₀m (hpOut q₀) hz₀p_mk hz₀m_mk hz₀p_d hz₀m_d hz₀_det
        have hφj : ∀ j, φ (u (ψ (N + θ j))) = lineMapPath (pk (θ j)) (zkp (θ j)) := fun j ↦
          hφ_eq_of_pos_det _ (hN (N + θ j) (by omega)) _ _ _ (hpk_mk (θ j))
            (hzk_spec (θ j)).1 (hzk_spec (θ j)).2.1 (hzk_spec (θ j)).2.2.1
            (hzk_spec (θ j)).2.2.2.1 (hzk_spec (θ j)).2.2.2.2.2
        rw [hφ0, show (fun j ↦ φ (u (ψ (N + θ j)))) =
            fun j ↦ lineMapPath (pk (θ j)) (zkp (θ j)) from funext hφj]
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ ↦ dist_nonneg)
          (fun j ↦ dist_lineMapPath_le (pk (θ j)) (zkp (θ j)) p₀ z₀p) ?_
        simpa only [add_zero] using (tendsto_iff_dist_tendsto_zero.mp hpθ).add
          (tendsto_iff_dist_tendsto_zero.mp (hwp_eq ▸ hwp_lim))
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim_path.eventually hV_nhds)
      exact hψ_not (N + θ K) (hK K le_rfl)
  exact ⟨⟨φ, hφ_cont⟩, hφ_end, hφ_geo⟩


/-! ### Geodesic Motion-Planning Rule on $E'_3$ -/

private theorem ulEval_dist_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ ClosedULParam) :
    dist (⟦pointP p.1 p.2.1⟧ : TetraOrbifold) ⟦vec2 (2 + p.1) (p.2.2 * Real.sqrt 3)⟧ =
      dist (pointP p.1 p.2.1) (vec2 (2 + p.1) (p.2.2 * Real.sqrt 3)) := by
  rcases p with ⟨x, α, y⟩
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq]; exact sq_sqrt3
  obtain ⟨hx_bd, hα_bd, hy_bd⟩ := closedULParam_bounds hp
  rw [ClosedULParam_def, Set.mem_ofPred] at hp
  rcases hp with ⟨hx_abs, hα_lo, hα_hi, h1, h2, hy1⟩
  rw [Set.mem_Icc] at hx_bd hα_bd hy_bd
  dsimp only at *
  have pos_dist : ∀ {x' α' y' : ℝ}, 0 ≤ x' → x' ≤ 1 / 2 → (1 + x') / 3 ≤ α' → α' ≤ 1 - x' →
      α' < 1 → 1 - x' ^ 2 ≤ 3 * α' * y' → x' * (2 - x') ≤ 3 * (1 - α') * (1 - y') → y' ≤ 1 →
      dist (⟦pointP x' α'⟧ : TetraOrbifold) ⟦vec2 (2 + x') (y' * Real.sqrt 3)⟧ =
        dist (pointP x' α') (vec2 (2 + x') (y' * Real.sqrt 3)) := by
    intro x' α' y' hx0 hx1 ha_lo ha_hi ha_lt h1' h2' hy1'
    refine dist_pointP_eq_of_inClosedHexagon_acm hx0 hx1 ha_lo ha_hi ha_lt ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [vec2_zero, vec2_one]
    · linarith
    · linarith
    all_goals
      rw [show y' * Real.sqrt 3 * Real.sqrt 3 = y' * (Real.sqrt 3 * Real.sqrt 3) by ring, hsq]
    · have : 0 ≤ 1 - α' := by linarith
      have : 0 ≤ 3 - 3 * y' := by linarith
      nlinarith
    · linarith
    · have : 0 ≤ y' := by nlinarith
      nlinarith
    · linarith
  have hd_eq : dist (⟦pointP x α⟧ : TetraOrbifold) ⟦vec2 (2 + x) (y * Real.sqrt 3)⟧ =
      dist (pointP x α) (vec2 (2 + x) (y * Real.sqrt 3)) := by
    by_cases hα1 : α = 1
    · subst hα1; have hx0 : x = 0 := abs_nonpos_iff.mp (by linarith)
      subst hx0
      have hP : pointP 0 1 = ptA := by apply vec2_ext <;> simp [pointP_zero, pointP_one, ptA_def]
      rw [hP, dist_comm, ← dist_ptA_eq_of_voronoiA (by simp) (by
        simp only [vec2_zero, vec2_one]
        rw [show y * Real.sqrt 3 * Real.sqrt 3 = y * (Real.sqrt 3 * Real.sqrt 3) by ring, hsq]
        have hy_lo : 1 ≤ 3 * y := by linarith
        rw [abs_of_nonneg (by norm_num), abs_of_nonpos (by linarith)]; linarith), dist_comm]
    · have ha_lt : α < 1 := lt_of_le_of_ne hα_bd.2 hα1
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx_abs hα_lo hα_hi h2
        exact pos_dist hx0 hx_abs hα_lo hα_hi ha_lt h1 h2 hy1
      · rw [abs_of_neg hx0] at hx_abs hα_lo hα_hi h2
        have hdist_r := pos_dist (x' := -x) (by linarith) hx_abs hα_lo hα_hi ha_lt
          (by linarith) (by linarith) hy1
        have hp_refl : orbReflY ⟦pointP x α⟧ = ⟦pointP (-x) α⟧ := by
          rw [orbReflY_apply]; refine congrArg Quotient.mk'' ?_
          apply vec2_ext <;> simp [symReflY_apply, pointP_zero, pointP_one]
        have hq_refl : orbReflY ⟦vec2 (2 + x) (y * Real.sqrt 3)⟧ =
            ⟦vec2 (2 - x) (y * Real.sqrt 3)⟧ := by
          rw [orbReflY_apply]; exact Quotient.sound ⟨trans (-1) 0, by
            (apply vec2_ext <;> simp [trans_smul]); ring⟩
        have hde : dist (pointP x α) (vec2 (2 + x) (y * Real.sqrt 3)) =
            dist (pointP (-x) α) (vec2 (2 - x) (y * Real.sqrt 3)) := by
          have hsq' : dist (pointP x α) (vec2 (2 + x) (y * Real.sqrt 3)) ^ 2 =
              dist (pointP (-x) α) (vec2 (2 - x) (y * Real.sqrt 3)) ^ 2 := by
            rw [dist_sq_eucl, dist_sq_eucl]; simp [pointP_zero, pointP_one]; ring
          nlinarith [dist_nonneg (x := pointP x α) (y := vec2 (2 + x) (y * Real.sqrt 3)),
            dist_nonneg (x := pointP (-x) α) (y := vec2 (2 - x) (y * Real.sqrt 3))]
        rw [← orbReflY.dist_eq, hp_refl, hq_refl, hde]; simpa [sub_eq_add_neg] using hdist_r
  exact hd_eq

private theorem ulPath_mem_geodesicPaths {p : ℝ × ℝ × ℝ} (hp : p ∈ ClosedULParam) :
    ulPath p ∈ TauCeti.geodesicPaths TetraOrbifold := by
  rw [ulPath_def]; exact lineMap_mem_geodesicPaths_of_dist_eq (ulEval_dist_eq hp).symm

private theorem ulEval_Q_dist_gt_of_lattice {x y : ℝ}
    (hx_lo : -(1 / 2) ≤ x) (hx_hi : x ≤ 1 / 2) (hy_lo : 1 / 4 ≤ y) (hy_hi : y ≤ 1)
    (hy_gt : 1 + |x| < 3 * y) (m n : ℤ) (hne : ¬ (m = 1 ∧ n = 1)) :
    x ^ 2 + 3 * (1 - y) ^ 2 < (2 + x - (2 * (m : ℝ) + n - 1)) ^ 2 + 3 * (y - n) ^ 2 := by
  have hx_le := le_abs_self x
  have hx_neg := neg_abs_le x
  have hub : x ^ 2 + 3 * (1 - y) ^ 2 < 2 := by
    have : x ^ 2 ≤ 1 / 4 := by nlinarith
    have : (1 - y) ^ 2 ≤ 9 / 16 := by nlinarith
    linarith
  rcases show n ≤ -1 ∨ n = 0 ∨ n = 1 ∨ 2 ≤ n by omega with hn | rfl | rfl | hn
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast hn
    nlinarith [sq_nonneg (2 + x - (2 * (m : ℝ) + n - 1))]
  · push_cast
    rcases show m ≤ 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m by omega with hm | rfl | rfl | hm
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      nlinarith
    · push_cast; nlinarith [show 0 < 3 * y + x - 1 by linarith]
    · push_cast; nlinarith [show 0 < 3 * y - x - 1 by linarith]
    · have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  · have hm_ne : m ≠ 1 := fun hm1 ↦ hne ⟨hm1, rfl⟩
    push_cast
    rcases show m ≤ 0 ∨ 2 ≤ m by omega with hm | hm
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      nlinarith
    · have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg (2 + x - (2 * (m : ℝ) + n - 1))]

private theorem ulEval_vertex_dists {x α y : ℝ} (hp : (x, α, y) ∈ ClosedULParam) :
    (dist (⟦pointP x α⟧ : TetraOrbifold) (applyV4 0 ⟦ptA⟧) ^ 2 = x ^ 2 + 3 * (1 - α) ^ 2) ∧
    (dist (⟦pointP x α⟧ : TetraOrbifold) (applyV4 2 ⟦ptA⟧) ^ 2 = (1 - x) ^ 2 + 3 * α ^ 2) ∧
    (dist (⟦pointP x α⟧ : TetraOrbifold) (applyV4 3 ⟦ptA⟧) ^ 2 = (1 + x) ^ 2 + 3 * α ^ 2) ∧
    (dist (⟦pointP x α⟧ : TetraOrbifold) (applyV4 1 ⟦ptA⟧) ^ 2 =
      (2 - |x|) ^ 2 + 3 * (1 - α) ^ 2) ∧
    (dist (⟦vec2 (2 + x) (y * Real.sqrt 3)⟧ : TetraOrbifold) (applyV4 1 ⟦ptA⟧) ^ 2 =
      x ^ 2 + 3 * (1 - y) ^ 2) ∧
    (dist (⟦vec2 (2 + x) (y * Real.sqrt 3)⟧ : TetraOrbifold) (applyV4 0 ⟦ptA⟧) ^ 2 =
      (2 - |x|) ^ 2 + 3 * (1 - y) ^ 2) ∧
    (1 + |x| < 3 * y →
      dist (⟦vec2 (2 + x) (y * Real.sqrt 3)⟧ : TetraOrbifold) (applyV4 1 ⟦ptA⟧) ^ 2 <
        dist (⟦vec2 (2 + x) (y * Real.sqrt 3)⟧ : TetraOrbifold) (applyV4 2 ⟦ptA⟧) ^ 2 ∧
      dist (⟦vec2 (2 + x) (y * Real.sqrt 3)⟧ : TetraOrbifold) (applyV4 1 ⟦ptA⟧) ^ 2 <
        dist (⟦vec2 (2 + x) (y * Real.sqrt 3)⟧ : TetraOrbifold) (applyV4 3 ⟦ptA⟧) ^ 2) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  have hmul3 : ∀ a : ℝ, a * Real.sqrt 3 * Real.sqrt 3 = 3 * a := fun a ↦ by
    have : Real.sqrt 3 * Real.sqrt 3 = 3 := by rw [← sq]; exact hsq
    calc a * Real.sqrt 3 * Real.sqrt 3 = a * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 3 * a := by rw [this]; ring
  obtain ⟨hx_bd, hα_bd, hy_bd⟩ := closedULParam_bounds hp
  rw [ClosedULParam_def, Set.mem_ofPred] at hp
  rcases hp with ⟨hx_abs, hα_lo, hα_hi, h1, _, hy1⟩
  rw [Set.mem_Icc] at hx_bd hα_bd hy_bd
  dsimp only at hx_bd hα_bd hy_bd hx_abs hα_lo hα_hi h1 hy1
  have h_abs : ∀ a b : ℝ, a + b ≤ 4 → -a + b ≤ 4 → a - b ≤ 4 → -a - b ≤ 4 → |a| + |b| ≤ 4 :=
    fun a b h1 h2 h3 h4 ↦ by
      rcases abs_cases a with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases b with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have eval_v : ∀ (z : EuclideanSpace ℝ (Fin 2)) (v : Fin 4) (g : TetraGroup) (x₀ y₀ : ℝ),
      g • applyV4Planar v z = vec2 x₀ (y₀ * Real.sqrt 3) → |x₀| ≤ 2 → |x₀| + |3 * y₀ - 3| ≤ 4 →
      dist (⟦z⟧ : TetraOrbifold) (applyV4 v ⟦ptA⟧) ^ 2 = x₀ ^ 2 + 3 * (y₀ - 1) ^ 2 := by
    intro z v g x₀ y₀ hvec hx hy
    rw [dist_sq_applyV4_ptA_eq hvec (by simpa using hx)
      (by simpa [vec2_zero, vec2_one, hmul3] using hy)]
    simp only [vec2_zero, vec2_one]; ring_nf; rw [hsq]; ring
  have hx_l := abs_le.mp hx_abs
  have hP0 : dist (⟦pointP x α⟧ : TetraOrbifold) (applyV4 0 ⟦ptA⟧) ^ 2 =
      x ^ 2 + 3 * (1 - α) ^ 2 := by
    have hα3 : |x| + |3 * α - 3| ≤ 4 := by
      rw [abs_of_nonpos (a := 3 * α - 3) (by linarith [hα_bd.2])]; linarith
    rw [eval_v _ 0 1 x α (by rw [one_smul, applyV4Planar_zero]; rfl)
      (hx_abs.trans (by norm_num)) hα3]; ring
  have hP2 : dist (⟦pointP x α⟧ : TetraOrbifold) (applyV4 2 ⟦ptA⟧) ^ 2 =
      (1 - x) ^ 2 + 3 * α ^ 2 := by
    have hbd1 : |1 - x| ≤ 2 := abs_le.mpr ⟨by linarith [hx_l.2], by linarith [hx_l.1]⟩
    have hbd2 : |1 - x| + |3 * (1 - α) - 3| ≤ 4 := by
      rw [abs_of_nonneg (by linarith [hx_l.2]), abs_of_nonpos (by linarith [hα_bd.1])]
      linarith [neg_le_abs x]
    rw [eval_v _ 2 1 (1 - x) (1 - α) (by
      rw [one_smul, applyV4Planar_two]
      (apply vec2_ext <;> simp [symRot180M_apply, pointP_zero, pointP_one]); ring) hbd1 hbd2]
    ring
  have hP3 : dist (⟦pointP x α⟧ : TetraOrbifold) (applyV4 3 ⟦ptA⟧) ^ 2 =
      (1 + x) ^ 2 + 3 * α ^ 2 := by
    have hbd1 : |-1 - x| ≤ 2 := abs_le.mpr ⟨by linarith [hx_l.2], by linarith [hx_l.1]⟩
    have hbd2 : |-1 - x| + |3 * (1 - α) - 3| ≤ 4 := by
      rw [abs_of_nonpos (by linarith [hx_l.1]), abs_of_nonpos (by linarith [hα_bd.1])]
      linarith [le_abs_self x]
    rw [eval_v _ 3 1 (-1 - x) (1 - α) (by
      rw [one_smul, applyV4Planar_three]
      (apply vec2_ext <;> simp [symRot180AB_apply, pointP_zero, pointP_one]); ring) hbd1 hbd2]
    ring
  have hP1 : dist (⟦pointP x α⟧ : TetraOrbifold) (applyV4 1 ⟦ptA⟧) ^ 2 =
      (2 - |x|) ^ 2 + 3 * (1 - α) ^ 2 := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hα_lo ⊢
      rw [eval_v _ 1 (trans 0 1) (2 - x) (2 - α) (by rw [applyV4Planar_one]; apply vec2_ext <;>
        simp [trans_smul, symRot180BC_apply, pointP_zero, pointP_one] <;> ring)
        (abs_le.mpr ⟨by linarith, by linarith⟩)
        (h_abs _ _ (by linarith) (by linarith) (by linarith) (by linarith))]; ring
    · rw [abs_of_neg hx0] at hα_lo ⊢
      rw [eval_v _ 1 (trans (-1) 1) (-2 - x) (2 - α) (by rw [applyV4Planar_one]; apply vec2_ext <;>
        simp [trans_smul, symRot180BC_apply, pointP_zero, pointP_one] <;> ring)
        (abs_le.mpr ⟨by linarith, by linarith⟩)
        (h_abs _ _ (by linarith) (by linarith) (by linarith) (by linarith))]; ring
  have hQ1 : dist (⟦vec2 (2 + x) (y * Real.sqrt 3)⟧ : TetraOrbifold) (applyV4 1 ⟦ptA⟧) ^ 2 =
      x ^ 2 + 3 * (1 - y) ^ 2 := by
    rw [eval_v _ 1 (trans 0 1) (-x) (2 - y) (by
        rw [applyV4Planar_one]; (apply vec2_ext <;> simp [trans_smul, symRot180BC_apply]); ring)
      (abs_le.mpr ⟨by linarith [hx_l.2], by linarith [hx_l.1]⟩)
      (h_abs _ _ (by linarith [hx_l.1, hy_bd.1, hy_bd.2]) (by linarith [hx_l.2, hy_bd.1, hy_bd.2])
        (by linarith [hx_l.1, hy_bd.1, hy_bd.2]) (by linarith [hx_l.2, hy_bd.1, hy_bd.2]))]; ring
  have hQ0 : dist (⟦vec2 (2 + x) (y * Real.sqrt 3)⟧ : TetraOrbifold) (applyV4 0 ⟦ptA⟧) ^ 2 =
      (2 - |x|) ^ 2 + 3 * (1 - y) ^ 2 := by
    have hxy : 1 + |x| ≤ 3 * y := by
      have hmul : (1 - |x|) * (1 + |x|) ≤ (1 - |x|) * (3 * y) := calc
        (1 - |x|) * (1 + |x|) = 1 - x ^ 2 := by rw [← sq_abs x]; ring
        _ ≤ 3 * α * y := h1
        _ ≤ 3 * (1 - |x|) * y := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hα_hi (by norm_num)) (by linarith [hy_bd.1])
        _ = (1 - |x|) * (3 * y) := by ring
      exact le_of_mul_le_mul_left hmul (by linarith [hx_abs])
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hxy ⊢
      rw [eval_v _ 0 (halfTurn 0 1) (2 - x) (2 - y) (by
          rw [applyV4Planar_zero, iso_refl_apply]
          (apply vec2_ext <;> simp [halfTurn_smul]); ring)
        (abs_le.mpr ⟨by linarith [hx_l.2], by linarith⟩)
        (h_abs _ _ (by linarith [hx_l.2, hy_bd.2]) (by linarith [hx_l.2, hy_bd.2])
          (by linarith [hx_l.2, hy_bd.2]) (by linarith [hx_l.2, hy_bd.2]))]; ring
    · rw [abs_of_neg hx0] at hxy ⊢
      rw [eval_v _ 0 1 (2 + x) y (by rw [one_smul, applyV4Planar_zero]; rfl)
        (abs_le.mpr ⟨by linarith [hx_l.1], by linarith⟩)
        (h_abs _ _ (by linarith [hx_l.1, hy_bd.2]) (by linarith [hx_l.1, hy_bd.2])
          (by linarith [hx_l.1, hy_bd.2]) (by linarith [hx_l.1, hy_bd.2]))]; ring
  refine ⟨hP0, hP2, hP3, hP1, hQ1, hQ0, fun hy_gt ↦ ?_⟩
  have hQ23 : ∀ v : Fin 4, v = 2 ∨ v = 3 → x ^ 2 + 3 * (1 - y) ^ 2 <
      dist (⟦vec2 (2 + x) (y * Real.sqrt 3)⟧ : TetraOrbifold) (applyV4 v ⟦ptA⟧) ^ 2 := by
    intro v hv; let Q := vec2 (2 + x) (y * Real.sqrt 3)
    obtain ⟨w, hw_lat, hw_mk⟩ : ∃ w ∈ vertexLattice, (⟦w⟧ : TetraOrbifold) = applyV4 v ⟦ptA⟧ :=
      ⟨applyV4Planar v ptA, (applyV4Planar_mem_vertexLattice_iff v ptA).mpr ptA_mem_vertexLattice,
        (applyV4_apply v ptA).symm⟩
    obtain ⟨g, hg⟩ := exists_smul_dist_eq_orbitDist w Q
    have hdist_Q : dist (⟦Q⟧ : TetraOrbifold) (applyV4 v ⟦ptA⟧) = dist Q (g • w) := by
      rw [← hw_mk, tetraOrbifold_dist_eq_orbitDist, MulAction.orbitDist_comm, ← hg, dist_comm]
    have hgw_lat : g • w ∈ vertexLattice := by
      have : (⟦g • w⟧ : TetraOrbifold) ∈ Vset := by
        rw [MulAction.orbitRel.Quotient.quotient_smul_eq, hw_mk]
        exact (applyV4_mem_Vset_iff v _).mpr
          (by rw [mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff]; exact ptA_mem_vertexLattice)
      rwa [mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff] at this
    have hne_D : g • w ≠ ptDPlus := fun h_eq ↦ by
      have hmk : applyV4 v ⟦ptA⟧ = applyV4 1 ⟦ptA⟧ := by
        rw [← hw_mk, ← MulAction.orbitRel.Quotient.quotient_smul_eq (g := g), h_eq,
          applyV4_apply, applyV4Planar_one, symRot180BC_ptA,
          ← show trans 0 1 • ptD = ptDPlus from by
            apply vec2_ext <;> simp [trans_smul, ptD_def, ptDPlus_def]; ring]
        exact MulAction.orbitRel.Quotient.quotient_smul_eq
      rcases hv with rfl | rfl <;> exact absurd (applyV4_ptA_injective hmk) (by decide)
    rcases (mem_vertexLattice_iff _).mp hgw_lat with ⟨m, n, hmn⟩
    rw [hdist_Q, hmn, dist_sq_eucl]; simp only [Q, vec2_zero, vec2_one]
    have hsq_diff : (2 + x - (2 * (m : ℝ) + n - 1)) ^ 2 + (y * Real.sqrt 3 - n * Real.sqrt 3) ^ 2 =
        (2 + x - (2 * (m : ℝ) + n - 1)) ^ 2 + 3 * (y - n) ^ 2 := by
      have : (y * Real.sqrt 3 - n * Real.sqrt 3) ^ 2 = (y - n) ^ 2 * Real.sqrt 3 ^ 2 := by ring
      rw [this, hsq]; ring
    rw [hsq_diff]
    refine ulEval_Q_dist_gt_of_lattice hx_l.1 hx_l.2 hy_bd.1 hy_bd.2 hy_gt m n ?_
    rintro ⟨rfl, rfl⟩
    exact hne_D (by rw [hmn]; apply vec2_ext <;> simp [ptDPlus_def])
  exact ⟨hQ23 2 (Or.inl rfl) |>.trans_eq' hQ1.symm, hQ23 3 (Or.inr rfl) |>.trans_eq' hQ1.symm⟩

private theorem ulEval_injOn_ClosedULParam : Set.InjOn ulEval ClosedULParam := by
  rintro ⟨x₁, α₁, y₁⟩ hp₁ ⟨x₂, α₂, y₂⟩ hp₂ heq
  have hdP := fun v ↦ congrArg (fun q : TetraOrbifold × TetraOrbifold ↦
    dist q.1 (applyV4 v ⟦ptA⟧) ^ 2) heq
  have hdQ := fun v ↦ congrArg (fun q : TetraOrbifold × TetraOrbifold ↦
    dist q.2 (applyV4 v ⟦ptA⟧) ^ 2) heq
  have dv1 := ulEval_vertex_dists hp₁; have dv2 := ulEval_vertex_dists hp₂
  simp only [ulEval_def] at hdP hdQ
  have h2 := hdP 2; have h3 := hdP 3; rw [dv1.2.1, dv2.2.1] at h2; rw [dv1.2.2.1, dv2.2.2.1] at h3
  have hx : x₁ = x₂ := by linarith
  subst hx
  have h0 := hdP 0; rw [dv1.1, dv2.1] at h0
  have hb1 := closedULParam_bounds hp₁; have hb2 := closedULParam_bounds hp₂
  have hα : α₁ = α₂ := by nlinarith [hb1.2.1.2, hb2.2.1.2]
  subst hα
  have hq1 := hdQ 1; rw [dv1.2.2.2.2.1, dv2.2.2.2.2.1] at hq1
  have hy : y₁ = y₂ := by nlinarith [hb1.2.2.2, hb2.2.2.2]
  subst hy; rfl

private theorem ulEval_mem_E4'_or_ClosedE5Star {p : ℝ × ℝ × ℝ} (hp : p ∈ ClosedULParam)
    (hne : ulEval p ∉ E4' ∪ ClosedE5Star) :
    |p.1| < 1 / 2 ∧ 1 + |p.1| < 3 * p.2.1 ∧ 1 + |p.1| < 3 * p.2.2 := by
  rcases p with ⟨x, α, y⟩; have hsq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  obtain ⟨hx_bd, hα_bd, hy_bd⟩ := closedULParam_bounds hp
  rw [ClosedULParam_def, Set.mem_ofPred] at hp
  rcases hp with ⟨hx_abs, hα_lo, hα_hi, h1, h2, hy1⟩
  rw [Set.mem_Icc] at hx_bd hα_bd hy_bd
  dsimp only at *
  have hmem0 : ∀ (t : I) (b₁ b₂ : Bool),
      (⟦pointP x α⟧ : TetraOrbifold) = ⟦e5P b₁ b₂ t⟧ →
      (⟦vec2 (2 + x) (y * Real.sqrt 3)⟧ : TetraOrbifold) = ⟦e5Q b₁ b₂ t⟧ → False :=
    fun t b₁ b₂ hP hQ ↦ hne (Or.inr (by
      rw [ClosedE5Star_def, mem_iUnion]
      refine ⟨0, e5Eval (t, b₁, b₂), ⟨(t, b₁, b₂), rfl⟩, ?_⟩
      rw [applyA4_prod_apply, show edgeCoset 0 = ⟨0, 0⟩ from rfl, applyA4_zero, applyA4_zero,
        e5Eval_def, ulEval_def, hP, hQ]))
  have hmem2 : ∀ (t : I) (b₁ b₂ : Bool),
      (⟦pointP x α⟧ : TetraOrbifold) = ⟦applyA4Planar ⟨1, 0⟩ (e5P b₁ b₂ t)⟧ →
      (⟦vec2 (2 + x) (y * Real.sqrt 3)⟧ : TetraOrbifold) =
        ⟦applyA4Planar ⟨1, 0⟩ (e5Q b₁ b₂ t)⟧ → False :=
    fun t b₁ b₂ hP hQ ↦ hne (Or.inr (by
      rw [ClosedE5Star_def, mem_iUnion]
      refine ⟨2, e5Eval (t, b₁, b₂), ⟨(t, b₁, b₂), rfl⟩, ?_⟩
      rw [applyA4_prod_apply, show edgeCoset 2 = ⟨1, 0⟩ from rfl, e5Eval_def, ulEval_def,
        applyA4_apply, applyA4_apply, hP, hQ]))
  have h_abs_lt : |x| < 1 / 2 := by
    refine lt_of_le_of_ne hx_abs fun h_eq ↦ ?_
    have hα_eq : α = 1 / 2 := by linarith
    have hy_eq : y = 1 / 2 := by
      have hx_sq : x ^ 2 = 1 / 4 := by rw [← sq_abs, h_eq]; norm_num
      rw [hx_sq, hα_eq] at h1; rw [h_eq, hα_eq] at h2; linarith
    have hc0 : ((0 : I) : ℝ) = 0 := rfl
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp h_eq with rfl | rfl
    · exact hmem0 0 false false
        (congrArg _ (by
          apply vec2_ext <;> simp [e5P_def, e5P0_def, pointP_zero, pointP_one, hα_eq]))
        (Quotient.sound ⟨halfTurn 0 0, by
          apply vec2_ext <;> simp [e5Q_def, e5Q0_def, halfTurn_smul, hy_eq] <;> ring⟩)
    · exact hmem2 0 false false
        (congrArg Quotient.mk'' (by
          apply vec2_ext <;> simp only [applyA4Planar_def, IsometryEquiv.trans_apply,
            applyC3Planar_one, applyV4Planar_zero, iso_refl_apply, symRot120C_apply, e5P_def,
            e5P0_def, ↓reduceIte, Bool.false_eq_true, pointP_zero, pointP_one, vec2_zero, vec2_one,
            hc0, hα_eq] <;> (rw [← sub_eq_zero]; ring_nf); rw [sqrt3_sq]; ring))
        (congrArg Quotient.mk'' (by
          apply vec2_ext <;> simp only [applyA4Planar_def, IsometryEquiv.trans_apply,
            applyC3Planar_one, applyV4Planar_zero, iso_refl_apply, symRot120C_apply, e5Q_def,
            e5Q0_def, ↓reduceIte, Bool.false_eq_true, vec2_zero, vec2_one, hc0,
            hy_eq] <;> (rw [← sub_eq_zero]; ring_nf); rw [sqrt3_sq]; ring))
  have hα_gt : 1 + |x| < 3 * α := by
    refine lt_of_le_of_ne (by linarith) fun h_eq ↦ ?_
    have hα_eq : α = (1 + |x|) / 3 := by linarith
    have hy_eq : y = 1 - |x| := by
      have : 1 - |x| ≤ y := by by_contra hlt; nlinarith [sq_abs x, abs_nonneg x]
      have : y ≤ 1 - |x| := by by_contra hgt; nlinarith [abs_nonneg x]
      linarith
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [abs_of_neg hx] at hα_eq hy_eq
      exact hmem2 ⟨1 + 2 * x, by linarith [hx_bd.1], by linarith⟩ false true
        (congrArg Quotient.mk'' (by
          apply vec2_ext <;> simp only [applyA4Planar_def, IsometryEquiv.trans_apply,
            applyC3Planar_one, applyV4Planar_zero, iso_refl_apply, symRot120C_apply, e5P_def,
            e5P0_def, ↓reduceIte, Bool.false_eq_true, pointP_zero, pointP_one, vec2_zero, vec2_one,
            hα_eq] <;> (rw [← sub_eq_zero]; ring_nf); rw [sqrt3_sq]; ring))
        (congrArg Quotient.mk'' (by
          apply vec2_ext <;> simp only [applyA4Planar_def, IsometryEquiv.trans_apply,
            applyC3Planar_one, applyV4Planar_zero, iso_refl_apply, symRot120C_apply, e5Q_def,
            e5Q0_def, ↓reduceIte, Bool.false_eq_true, vec2_zero, vec2_one,
            hy_eq] <;> (rw [← sub_eq_zero]; ring_nf); rw [sqrt3_sq]; ring))
    · simp only [abs_zero, add_zero, sub_zero] at hα_eq hy_eq
      exact hne (Or.inl (by
        rw [E4'_def]; right; refine ⟨1, Set.mem_univ _, ?_⟩
        dsimp only
        rw [ulEval_def, applyV4_apply, applyV4_apply, applyV4Planar_one, symRot180BC_ptA]
        refine Prod.ext (congrArg Quotient.mk'' (by
            (apply vec2_ext <;> simp [symRot180BC_apply, ptCentroidBCD_def, pointP_zero,
              pointP_one, hα_eq]); ring))
          (Quotient.sound ⟨trans 0 (-1), by
            (apply vec2_ext <;> simp [trans_smul, ptD_def, hy_eq]); ring⟩)))
    · rw [abs_of_nonneg hx.le] at hα_eq hy_eq
      exact hmem0 ⟨1 - 2 * x, by linarith [hx_bd.2], by linarith⟩ false true
        (congrArg _ (by
          (apply vec2_ext <;> simp [e5P_def, e5P0_def, pointP_zero, pointP_one, hα_eq]); ring))
        (Quotient.sound ⟨halfTurn 0 0, by apply vec2_ext <;>
          simp [e5Q_def, e5Q0_def, halfTurn_smul, hy_eq] <;> ring⟩)
  have hy_gt : 1 + |x| < 3 * y := by
    have hxy : 1 + |x| ≤ 3 * y := by
      have hmul : (1 - |x|) * (1 + |x|) ≤ (1 - |x|) * (3 * y) := calc
        (1 - |x|) * (1 + |x|) = 1 - x ^ 2 := by rw [← sq_abs x]; ring
        _ ≤ 3 * α * y := h1
        _ ≤ 3 * (1 - |x|) * y := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hα_hi (by norm_num)) (by linarith [hy_bd.1])
        _ = (1 - |x|) * (3 * y) := by ring
      exact le_of_mul_le_mul_left hmul (by linarith [hx_abs])
    refine lt_of_le_of_ne hxy fun h_eq ↦ ?_
    have hy_eq : y = (1 + |x|) / 3 := by linarith
    have hα_eq : α = 1 - |x| := by
      have : 1 - |x| ≤ α := by by_contra hlt; nlinarith [sq_abs x, abs_nonneg x]
      linarith
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [abs_of_neg hx] at hα_eq hy_eq
      exact hmem2 ⟨1 + 2 * x, by linarith [hx_bd.1], by linarith⟩ true false
        (congrArg Quotient.mk'' (by
          apply vec2_ext <;> simp only [applyA4Planar_def, IsometryEquiv.trans_apply,
            applyC3Planar_one, applyV4Planar_zero, iso_refl_apply, symRot120C_apply,
            symRot180M_apply, e5P_def, e5P0_def, ↓reduceIte, Bool.false_eq_true, pointP_zero,
            pointP_one, vec2_zero, vec2_one, hα_eq] <;>
            (rw [← sub_eq_zero]; ring_nf); rw [sqrt3_sq]; ring))
        (congrArg Quotient.mk'' (by
          apply vec2_ext <;> simp only [applyA4Planar_def, IsometryEquiv.trans_apply,
            applyC3Planar_one, applyV4Planar_zero, iso_refl_apply, symRot120C_apply,
            symRot180M_apply, trans_smul, PiLp.add_apply, tetraLatticeVec_apply_zero,
            tetraLatticeVec_apply_one, e5Q_def, e5Q0_def, ↓reduceIte, Bool.false_eq_true,
            vec2_zero, vec2_one, hy_eq] <;>
            (rw [← sub_eq_zero]; ring_nf); rw [sqrt3_sq]; ring))
    · simp only [abs_zero, add_zero, sub_zero] at hα_eq hy_eq
      exact hne (Or.inl (by
        rw [E4'_def]; left; refine ⟨0, Set.mem_univ _, ?_⟩
        dsimp only; rw [ulEval_def, applyV4_zero, applyV4_zero]
        refine Prod.ext (congrArg Quotient.mk'' (by apply vec2_ext <;>
          simp [ptA_def, pointP_zero, pointP_one, hα_eq]))
          (Quotient.sound ⟨halfTurn 0 0, by
            (apply vec2_ext <;> simp [halfTurn_smul, ptCentroidBCD_def, hy_eq]); ring⟩)))
    · rw [abs_of_nonneg hx.le] at hα_eq hy_eq
      exact hmem0 ⟨1 - 2 * x, by linarith [hx_bd.2], by linarith⟩ false false
        (congrArg _ (by
          (apply vec2_ext <;> simp [e5P_def, e5P0_def, pointP_zero, pointP_one, hα_eq]); ring))
        (Quotient.sound ⟨halfTurn 0 0, by apply vec2_ext <;>
          simp [e5Q_def, e5Q0_def, halfTurn_smul, hy_eq] <;> ring⟩)
  exact ⟨h_abs_lt, hα_gt, hy_gt⟩

private theorem exists_geodesicRule_ClosedPiece0_sdiff :
    Topology.HasGeodesicMotionPlanningRule (ClosedPiece0 \ (E4' ∪ ClosedE5Star)) := by
  let S₀ := ClosedPiece0 \ (E4' ∪ ClosedE5Star)
  have hex : ∀ q : S₀, ∃ p ∈ ClosedULParam, ulEval p = q.1 := by
    rintro ⟨q, hqC, _⟩; rwa [ClosedPiece0_def, Set.mem_image] at hqC
  choose lift hl_mem hl_eq using hex
  let φ : S₀ → C(I, TetraOrbifold) := fun q ↦ ulPath (lift q)
  have hv2 : ∀ x y : ℝ, vec2 x y = x • vec2 1 0 + y • vec2 0 1 := fun x y ↦ by
    apply vec2_ext <;> simp
  have hp : Continuous (fun p : ℝ × ℝ × ℝ ↦ pointP p.1 p.2.1) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ pointP p.1 p.2.1) =
        fun p ↦ p.1 • vec2 1 0 + (p.2.1 * Real.sqrt 3) • vec2 0 1 :=
      funext fun p ↦ hv2 p.1 (p.2.1 * Real.sqrt 3)
    rw [heq]; fun_prop
  have hq : Continuous (fun p : ℝ × ℝ × ℝ ↦ vec2 (2 + p.1) (p.2.2 * Real.sqrt 3)) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ vec2 (2 + p.1) (p.2.2 * Real.sqrt 3)) =
        fun p ↦ (2 + p.1) • vec2 1 0 + (p.2.2 * Real.sqrt 3) • vec2 0 1 :=
      funext fun p ↦ hv2 (2 + p.1) (p.2.2 * Real.sqrt 3)
    rw [heq]; fun_prop
  have hcont_ulPath : Continuous ulPath := by
    rw [show ulPath = fun p : ℝ × ℝ × ℝ ↦
        lineMapPath (pointP p.1 p.2.1) (vec2 (2 + p.1) (p.2.2 * Real.sqrt 3)) from
      funext ulPath_def]
    exact continuous_lineMapPath_of_continuous hp hq
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_seqContinuous]; intro u q₀ hu
    by_contra hnot; rw [Filter.not_tendsto_iff_exists_frequently_notMem] at hnot
    obtain ⟨V, hV_nhds, hV_freq⟩ := hnot
    obtain ⟨ψ, hψ_mono, hψ_not⟩ := extraction_of_frequently_atTop hV_freq
    obtain ⟨p, hp_mem, θ, hθ_mono, hθ_lim⟩ :=
      isCompact_ClosedULParam.isSeqCompact (fun k ↦ hl_mem (u (ψ k)))
    have hp_eval : ulEval p = q₀.1 := tendsto_nhds_unique
      (continuous_ulEval.continuousAt.tendsto.comp hθ_lim)
      (((continuous_subtype_val.continuousAt.tendsto.comp hu).comp
        (hψ_mono.tendsto_atTop.comp hθ_mono.tendsto_atTop)).congr
        (fun k ↦ (hl_eq (u (ψ (θ k)))).symm))
    have hp_eq : p = lift q₀ :=
      ulEval_injOn_ClosedULParam hp_mem (hl_mem q₀) (hp_eval.trans (hl_eq q₀).symm)
    have hlim : Tendsto (fun k ↦ φ (u (ψ (θ k)))) atTop (𝓝 (φ q₀)) := by
      dsimp only [φ]; rw [← hp_eq]; exact hcont_ulPath.continuousAt.tendsto.comp hθ_lim
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually hV_nhds)
    exact hψ_not (θ N) (hN N le_rfl)
  refine ⟨⟨φ, hφ_cont⟩, fun q ↦ ?_, fun q ↦ ulPath_mem_geodesicPaths (hl_mem q)⟩
  change (ulPath (lift q) 0, ulPath (lift q) 1).1 = q.1.1 ∧
    (ulPath (lift q) 0, ulPath (lift q) 1).2 = q.1.2
  rw [← hl_eq q, ulPath_def, ulEval_def, lineMapPath_zero, lineMapPath_one]; exact ⟨rfl, rfl⟩

theorem exists_geodesicRule_E3' : Topology.HasGeodesicMotionPlanningRule E3' := by
  have : Finite TetraA4 := Finite.of_equiv (Fin 3 × Fin 4)
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun a ↦ (a.c3, a.v4), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let C : TetraA4 → Set (TetraOrbifold × TetraOrbifold) :=
    fun a ↦ (applyA4_prod a '' ClosedPiece0) \ (E4' ∪ ClosedE5Star)
  have hC_cov : ⋃ a : TetraA4, C a = E3' := by rw [E3'_def]; ext q; simp [C]
  have hC_disj : Pairwise (Disjoint on C) := by
    intro a₁ a₂ hne; refine Set.disjoint_left.mpr fun q h1 h2 ↦ hne ?_
    have extract : ∀ a : TetraA4, q ∈ C a →
        (∀ v : Fin 4, v ≠ 0 → dist q.1 (applyA4 a ⟦ptA⟧) < dist q.1 (applyA4 a (applyV4 v ⟦ptA⟧))) ∧
        (∀ v : Fin 4, v ≠ 1 → dist q.2 (applyA4 a ⟦ptD⟧) <
          dist q.2 (applyA4 a (applyV4 v ⟦ptA⟧))) := by
      rintro a ⟨⟨q₀, hq₀C, rfl⟩, hq_not⟩
      rw [ClosedPiece0_def, Set.mem_image] at hq₀C; obtain ⟨⟨x, α, y⟩, hp, rfl⟩ := hq₀C
      have hq₀_not : ulEval (x, α, y) ∉ E4' ∪ ClosedE5Star := fun h ↦ hq_not (by
        rcases h with h4 | h5
        · exact Or.inl ((applyA4_prod_mem_E4'_iff a _).mpr h4)
        · exact Or.inr ((applyA4_prod_mem_ClosedE5Star_iff a _).mpr h5))
      obtain ⟨hx_lt, hα_gt, hy_gt⟩ := ulEval_mem_E4'_or_ClosedE5Star hp hq₀_not
      dsimp only at hx_lt hα_gt hy_gt
      have dv := ulEval_vertex_dists hp
      have hP0_lt : ∀ v : Fin 4, v ≠ 0 →
          dist (ulEval (x, α, y)).1 (applyV4 0 ⟦ptA⟧) ^ 2 <
            dist (ulEval (x, α, y)).1 (applyV4 v ⟦ptA⟧) ^ 2 := by
        refine forall4 (fun h ↦ absurd rfl h) (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
          rw [ulEval_def]
        · rw [dv.1, dv.2.2.2.1]; nlinarith [hx_lt, sq_abs x]
        · rw [dv.1, dv.2.1]; have := abs_le.mp hx_lt.le; linarith [le_abs_self x]
        · rw [dv.1, dv.2.2.1]; have := abs_le.mp hx_lt.le; linarith [neg_abs_le x]
      have hQ1_lt : ∀ v : Fin 4, v ≠ 1 →
          dist (ulEval (x, α, y)).2 (applyV4 1 ⟦ptA⟧) ^ 2 <
            dist (ulEval (x, α, y)).2 (applyV4 v ⟦ptA⟧) ^ 2 := by
        refine forall4 (fun _ ↦ ?_) (fun h ↦ absurd rfl h) (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
          rw [ulEval_def]
        · rw [dv.2.2.2.2.1, dv.2.2.2.2.2.1]; nlinarith [hx_lt, sq_abs x]
        · exact (dv.2.2.2.2.2.2 hy_gt).1
        · exact (dv.2.2.2.2.2.2 hy_gt).2
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · simp only [applyA4_prod_apply, (applyA4 a).dist_eq]
        nth_rw 1 [← applyV4_zero ⟦ptA⟧]
        exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (hP0_lt v hv)
      · simp only [applyA4_prod_apply, (applyA4 a).dist_eq]
        rw [show (⟦ptD⟧ : TetraOrbifold) = applyV4 1 ⟦ptA⟧ from by
          rw [applyV4_apply, applyV4Planar_one, symRot180BC_ptA]]
        exact (sq_lt_sq₀ dist_nonneg dist_nonneg).mp (hQ1_lt v hv)
    obtain ⟨hP1, hQ1⟩ := extract a₁ h1; obtain ⟨hP2, hQ2⟩ := extract a₂ h2
    have hVof : ∀ (a b : TetraA4) {w : EuclideanSpace ℝ (Fin 2)}, w ∈ vertexLattice →
        ∃ v : Fin 4, applyA4 a ⟦w⟧ = applyA4 b (applyV4 v ⟦ptA⟧) := fun a b w hw ↦ by
      have hmem : (applyA4 b).symm (applyA4 a ⟦w⟧) ∈ Vset := by
        rw [applyA4_symm, applyA4_mem_Vset_iff, applyA4_mem_Vset_iff, mem_Vset_iff,
          mk_mem_tetraOrbifoldVertices_iff]; exact hw
      obtain ⟨v, hv⟩ := (mem_Vset_iff_exists_applyV4 _).mp hmem
      exact ⟨v, by rw [← hv, (applyA4 b).apply_symm_apply]⟩
    have hA : applyA4 a₁ ⟦ptA⟧ = applyA4 a₂ ⟦ptA⟧ := by
      by_contra hneA
      obtain ⟨v₁, hv₁⟩ := hVof a₁ a₂ ptA_mem_vertexLattice
      obtain ⟨v₂, hv₂⟩ := hVof a₂ a₁ ptA_mem_vertexLattice
      have h1 := hP1 v₂ (fun h0 ↦ hneA (by rw [hv₂, h0, applyV4_zero]))
      have h2 := hP2 v₁ (fun h0 ↦ hneA (by rw [hv₁, h0, applyV4_zero]))
      rw [← hv₂] at h1; rw [← hv₁] at h2; linarith
    have hD : applyA4 a₁ ⟦ptD⟧ = applyA4 a₂ ⟦ptD⟧ := by
      by_contra hneD
      have hDv : ∀ a : TetraA4, applyA4 a ⟦ptD⟧ = applyA4 a (applyV4 1 ⟦ptA⟧) := fun a ↦ by
        rw [applyV4_apply, applyV4Planar_one, symRot180BC_ptA]
      obtain ⟨v₁, hv₁⟩ := hVof a₁ a₂ ptD_mem_vertexLattice
      obtain ⟨v₂, hv₂⟩ := hVof a₂ a₁ ptD_mem_vertexLattice
      have h1 := hQ1 v₂ (fun h1' ↦ hneD (by rw [hv₂, h1', ← hDv]))
      have h2 := hQ2 v₁ (fun h1' ↦ hneD (by rw [hv₁, h1', ← hDv]))
      rw [← hv₂] at h1; rw [← hv₁] at h2; linarith
    exact applyA4_ptA_ptD_injective hA hD
  have hC_closed : ∀ a, IsClosed ((Subtype.val : E3' → TetraOrbifold × TetraOrbifold) ⁻¹' C a) := by
    intro a; have hcl : IsClosed (applyA4_prod a '' ClosedPiece0) :=
      (applyA4_prod a).isClosed_image.mpr isClosed_ClosedPiece0
    have heq : (Subtype.val : E3' → TetraOrbifold × TetraOrbifold) ⁻¹' C a =
        (Subtype.val : E3' → TetraOrbifold × TetraOrbifold) ⁻¹'
          (applyA4_prod a '' ClosedPiece0) := by
      ext ⟨q, hq⟩; rw [E3'_def] at hq; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hq.2⟩⟩
    rw [heq]; exact hcl.preimage continuous_subtype_val
  have hC_rule : ∀ a, Topology.HasGeodesicMotionPlanningRule (C a) := fun a ↦ by
    have himg : C a = applyA4_prod a '' (ClosedPiece0 \ (E4' ∪ ClosedE5Star)) := by
      ext q; simp only [C, Set.mem_sdiff, mem_image, mem_union]
      exact ⟨fun ⟨⟨x, hx, hxq⟩, hqnot⟩ ↦ ⟨x, ⟨hx, fun h ↦ hqnot (by
        rw [← hxq]; rcases h with h4 | h5
        · exact Or.inl ((applyA4_prod_mem_E4'_iff a x).mpr h4)
        · exact Or.inr ((applyA4_prod_mem_ClosedE5Star_iff a x).mpr h5))⟩, hxq⟩,
        fun ⟨x, ⟨hx, hxnot⟩, hxq⟩ ↦ ⟨⟨x, hx, hxq⟩, fun h ↦ hxnot (by
          rw [← hxq] at h; rcases h with h4 | h5
          · exact Or.inl ((applyA4_prod_mem_E4'_iff a x).mp h4)
          · exact Or.inr ((applyA4_prod_mem_ClosedE5Star_iff a x).mp h5))⟩⟩
    rw [himg]; exact hasGeodesicRule_mapA4 a exists_geodesicRule_ClosedPiece0_sdiff
  exact exists_geodesicRule_of_finite_closed_cover C hC_cov hC_disj hC_closed hC_rule



/-! ### Pairwise Disjointness and the 5-Piece Partition `upperBoundPartition` -/

private theorem disjoint_E1'_E4' : Disjoint E1' E4' := by
  refine Set.disjoint_left.mpr fun q hq1 hq4 ↦ ?_
  rcases hq4 with ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩
  · exact hq1.1 ((mem_Vset_iff_exists_applyV4 _).mpr ⟨v, rfl⟩)
  · exact hq1.2.1 ((mem_Vset_iff_exists_applyV4 _).mpr ⟨v, rfl⟩)

private theorem disjoint_E1'_E3' : Disjoint E1' E3' := by
  refine Set.disjoint_left.mpr fun q hq1 hq3 ↦ ?_
  rw [E3'_def] at hq3; rcases hq3 with ⟨hqU, _⟩
  rw [mem_iUnion] at hqU; obtain ⟨a, q₀, hq₀, rfl⟩ := hqU
  have hq₀1 : q₀ ∈ E1' := (applyA4_prod_mem_E1'_iff a q₀).mp hq1
  rw [ClosedPiece0_def, mem_image] at hq₀; obtain ⟨⟨x, α, y⟩, hp, rfl⟩ := hq₀
  obtain ⟨_, hα_bd, _⟩ := closedULParam_bounds hp
  by_cases hα1 : α = 1
  · subst hα1; rw [ClosedULParam_def, Set.mem_ofPred] at hp; dsimp only at hp
    have hx0 : x = 0 := abs_nonpos_iff.mp (by linarith [hp.2.2.1])
    subst hx0; apply hq₀1.1
    rw [ulEval_def]; dsimp only
    rw [show pointP 0 1 = ptA from by
      apply vec2_ext <;> simp [pointP_zero, pointP_one, ptA_def],
      mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff]
    exact ptA_mem_vertexLattice
  · have hα_lt : α < 1 := lt_of_le_of_ne hα_bd.2 hα1
    have hP_notV : pointP x α ∉ vertexLattice := fun hm ↦ by
      rcases (mem_vertexLattice_iff _).mp hm with ⟨m, k, hmk⟩
      have hk : α = (k : ℝ) := mul_right_cancel₀ sqrt3_ne_zero
        (by simpa [pointP_one] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hmk)
      have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith [hα_bd.1] : (0 : ℝ) < k)
      have hk1 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
      omega
    let z₁ := vec2 (2 + x) (y * Real.sqrt 3)
    let z₂ := trans (-1) 0 • z₁
    have hd1 : dist (⟦pointP x α⟧ : TetraOrbifold) ⟦z₁⟧ = dist (pointP x α) z₁ := by
      simpa only [z₁] using ulEval_dist_eq hp
    have hd_sq : dist (pointP x α) z₂ ^ 2 = dist (pointP x α) z₁ ^ 2 := by
      rw [dist_sq_eucl, dist_sq_eucl]
      simp [z₁, z₂, trans_smul, pointP_zero, pointP_one]; ring
    have hd2 : dist (pointP x α) z₂ = dist (⟦pointP x α⟧ : TetraOrbifold) ⟦z₂⟧ := by
      rw [MulAction.orbitRel.Quotient.quotient_smul_eq, hd1]
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hd_sq
    have hpos : 0 < dist (⟦pointP x α⟧ : TetraOrbifold) ⟦z₁⟧ := by
      rw [hd1]; refine dist_pos.mpr fun h_eq ↦ ?_
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h_eq
      simp [pointP_zero, z₁] at h0
    obtain ⟨γ₀, -, huniq⟩ := hq₀1.2.2
    have heq_path := (huniq (lineMapPath (pointP x α) z₁)
      ⟨lineMap_mem_geodesicPaths_of_dist_eq hd1.symm,
        lineMapPath_zero _ _, lineMapPath_one _ _⟩).trans
      (huniq (lineMapPath (pointP x α) z₂)
        ⟨lineMap_mem_geodesicPaths_of_dist_eq hd2, lineMapPath_zero _ _,
          by rw [lineMapPath_one, MulAction.orbitRel.Quotient.quotient_smul_eq]; rfl⟩).symm
    have hpt_eq := eq_of_geodesicPath_eq_of_notMem_vertexLattice hP_notV hpos
      (fun t ↦ by simpa only [lineMapPath_apply] using DFunLike.congr_fun heq_path t)
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hpt_eq
    simp [z₁, z₂, trans_smul] at h0

private theorem disjoint_E1'_E5' : Disjoint E1' E5' := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := sq_sqrt3
  have hm_eq : applyA4 ⟨0, 2⟩ = orbRot180M := by
    ext x; induction x using Quotient.inductionOn with
    | h z => rw [applyA4_apply, applyA4Planar_def, IsometryEquiv.trans_apply, applyC3Planar_zero,
        iso_refl_apply, applyV4Planar_two, orbRot180M_apply]
  refine Set.disjoint_left.mpr fun q hq1 hq5 ↦ ?_
  rw [E5'_def, E5Star_def] at hq5
  rcases hq5 with ⟨hqS, hqn4⟩ | hqF
  · rw [ClosedE5Star_def, mem_iUnion] at hqS; obtain ⟨i, q₀, hq₀, rfl⟩ := hqS
    have hq₀1 : q₀ ∈ E1' := (applyA4_prod_mem_E1'_iff (edgeCoset i) q₀).mp hq1
    have hq₀_n4 : q₀ ∉ E4' := fun h4 ↦ hqn4 ((applyA4_prod_mem_E4'_iff (edgeCoset i) q₀).mpr h4)
    rw [ClosedE5Star0_def, Set.mem_range] at hq₀; obtain ⟨⟨t, b₁, b₂⟩, rfl⟩ := hq₀
    have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h1 ↦
      hq₀_n4 ((e5Eval_mem_E4'_iff _).mpr h1)
    have hbase : e5Eval (t, false, b₂) ∈ E1' := by
      cases b₁
      · exact hq₀1
      · have hrel : e5Eval (t, true, b₂) = applyA4_prod ⟨0, 2⟩ (e5Eval (t, false, b₂)) := by
          rw [applyA4_prod_apply, hm_eq, e5Eval_def, e5Eval_def]; dsimp only
          rw [orbRot180M_apply, orbRot180M_apply, Prod.mk.injEq]
          refine ⟨by simp [e5P_def], Quotient.sound ⟨trans 0 (-1), ?_⟩⟩
          apply vec2_ext <;> simp [e5Q_def, symRot180M_apply, trans_smul]
        exact (applyA4_prod_mem_E1'_iff ⟨0, 2⟩ _).mp (hrel ▸ hq₀1)
    let p := e5P0 b₂ t; let z₁ := e5Q0 b₂ t; let z₂ := halfTurn 0 0 • z₁
    have hp_notV : p ∉ vertexLattice := by
      simpa [p, e5P_def] using (e5P_notMem_vertexLattice (b₁ := false) (b₂ := b₂) t.2.1 ht_lt).1
    have hacm := e5P0_inClosedACM (b₂ := b₂) t.2.1 t.2.2
    have hP_eq : p = pointP ((1 - (t : ℝ)) / 2)
        (if b₂ then (3 - (t : ℝ)) / 6 else (1 + (t : ℝ)) / 2) := by
      cases b₂ <;> apply vec2_ext <;> simp [p, e5P0_def, pointP_zero, pointP_one]
    have hd1 : dist (⟦p⟧ : TetraOrbifold) ⟦z₁⟧ = dist p z₁ := by
      rw [hP_eq]
      exact dist_pointP_eq_of_inClosedHexagon_acm hacm.1 hacm.2.1 hacm.2.2.1 hacm.2.2.2
        (by cases b₂ <;> simp <;> linarith) (e5Q0_inClosedHexagon t.2.1 t.2.2)
    have hd_sq : dist p z₂ ^ 2 = dist p z₁ ^ 2 := by
      cases b₂ <;> (rw [dist_sq_eucl, dist_sq_eucl]; simp only [p, z₁, z₂, e5P0_def, e5Q0_def,
        halfTurn_smul, PiLp.sub_apply, PiLp.add_apply, tetraLatticeVec_apply_zero,
        tetraLatticeVec_apply_one, vec2_zero, vec2_one, Bool.false_eq_true, ↓reduceIte,
        Int.cast_zero]; ring_nf; rw [hsq]; ring)
    have hd2 : dist p z₂ = dist (⟦p⟧ : TetraOrbifold) ⟦z₂⟧ := by
      rw [MulAction.orbitRel.Quotient.quotient_smul_eq, hd1]
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hd_sq
    have hpos : 0 < dist (⟦p⟧ : TetraOrbifold) ⟦z₁⟧ := by
      rw [hd1]; refine dist_pos.mpr fun h_eq ↦ ?_
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h_eq
      cases b₂ <;> (simp [p, z₁, e5P0_def, e5Q0_def] at h0; linarith)
    obtain ⟨γ₀, -, huniq⟩ := hbase.2.2
    have heq_path := (huniq (lineMapPath p z₁)
      ⟨lineMap_mem_geodesicPaths_of_dist_eq hd1.symm,
        by rw [lineMapPath_zero, e5Eval_def]; dsimp only; simp [p, e5P_def],
        by rw [lineMapPath_one, e5Eval_def]; dsimp only; simp [z₁, e5Q_def]⟩).trans
      (huniq (lineMapPath p z₂)
        ⟨lineMap_mem_geodesicPaths_of_dist_eq hd2,
          by rw [lineMapPath_zero, e5Eval_def]; dsimp only; simp [p, e5P_def],
          by rw [lineMapPath_one, e5Eval_def]; dsimp only [z₂]
             rw [MulAction.orbitRel.Quotient.quotient_smul_eq]
             simp [z₁, e5Q_def]⟩).symm
    have hpt_eq := eq_of_geodesicPath_eq_of_notMem_vertexLattice hp_notV hpos
      (fun s ↦ by simpa only [lineMapPath_apply] using DFunLike.congr_fun heq_path s)
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hpt_eq
    cases b₂ <;> (simp [z₁, z₂, e5Q0_def, halfTurn_smul] at h0; linarith)
  · rw [mem_iUnion] at hqF; obtain ⟨v, hv1, -⟩ := hqF
    exact hq1.1 ((mem_Vset_iff_exists_applyV4 _).mpr ⟨v, Set.mem_singleton_iff.mp hv1⟩)

private theorem disjoint_E3'_E5' : Disjoint E3' E5' := by
  refine Set.disjoint_left.mpr fun q hq3 hq5 ↦ ?_
  rw [E3'_def] at hq3; rcases hq3 with ⟨hqU, hqnot⟩
  rw [E5'_def, E5Star_def] at hq5
  rcases hq5 with ⟨hqS, -⟩ | hqF
  · exact hqnot (Or.inr hqS)
  · rw [mem_iUnion] at hqF; obtain ⟨v, hv1, -, hv_notT⟩ := hqF
    rw [Set.mem_singleton_iff] at hv1
    rw [mem_iUnion] at hqU; obtain ⟨a, q₀, hq₀, rfl⟩ := hqU
    rw [ClosedPiece0_def, mem_image] at hq₀; obtain ⟨⟨x, α, y⟩, hp, rfl⟩ := hq₀
    have hq₀_not : ulEval (x, α, y) ∉ E4' ∪ ClosedE5Star := fun h ↦ hqnot (by
      rcases h with h4 | h5
      · exact Or.inl ((applyA4_prod_mem_E4'_iff a _).mpr h4)
      · exact Or.inr ((applyA4_prod_mem_ClosedE5Star_iff a _).mpr h5))
    obtain ⟨_, hα_gt, hy_gt⟩ := ulEval_mem_E4'_or_ClosedE5Star hp hq₀_not
    dsimp only at hα_gt hy_gt
    obtain ⟨_, hα_bd, hy_bd⟩ := closedULParam_bounds hp
    have hPV : (⟦pointP x α⟧ : TetraOrbifold) ∈ Vset := by
      rw [← applyA4_mem_Vset_iff a]
      change (applyA4_prod a (ulEval (x, α, y))).1 ∈ Vset
      rw [hv1]; exact (mem_Vset_iff_exists_applyV4 _).mpr ⟨v, rfl⟩
    rw [mem_Vset_iff, mk_mem_tetraOrbifoldVertices_iff] at hPV
    rcases (mem_vertexLattice_iff _).mp hPV with ⟨m, k, hmk⟩
    have hk : α = (k : ℝ) := mul_right_cancel₀ sqrt3_ne_zero
      (by simpa [pointP_one] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hmk)
    have hk1 : k = 1 := by
      have hgt : (0 : ℤ) < k := by exact_mod_cast (by linarith [abs_nonneg x] : (0 : ℝ) < k)
      have hle : k ≤ (1 : ℤ) := by exact_mod_cast (by linarith [hα_bd.2] : (k : ℝ) ≤ 1)
      omega
    have hα1 : α = 1 := by rw [hk, hk1]; norm_num
    subst hα1; rw [ClosedULParam_def, Set.mem_ofPred] at hp; dsimp only at hp
    have hx0 : x = 0 := abs_nonpos_iff.mp (by linarith [hp.2.2.1])
    subst hx0
    have hP0 : pointP 0 1 = ptA := by apply vec2_ext <;> simp [pointP_zero, pointP_one, ptA_def]
    let b := a4Mul ⟨0, v⟩ a
    have hv_eq : ∀ u : TetraOrbifold, applyV4 v u = applyA4 ⟨0, v⟩ u := fun u ↦ by
      rw [applyA4_def, IsometryEquiv.trans_apply, applyC3_zero]
    have hv_self : ∀ u : TetraOrbifold, applyV4 v (applyV4 v u) = u := fun u ↦ by
      nth_rw 2 [← applyV4_symm v]; exact (applyV4 v).apply_symm_apply u
    have hbA : applyA4 b ⟦ptA⟧ = ⟦ptA⟧ := by
      rw [← applyA4_applyA4, ← hv_eq, ← hP0]
      change applyV4 v (applyA4_prod a (ulEval (0, 1, y))).1 = ⟦pointP 0 1⟧
      rw [hv1, hv_self, hP0]
    have hb_cases : b = ⟨0, 0⟩ ∨ b = ⟨1, 3⟩ ∨ b = ⟨2, 2⟩ := by
      have h0 : applyV4 (v4Mul b.v4 (c3V4Vert b.c3 0)) ⟦ptA⟧ = applyV4 0 ⟦ptA⟧ := by
        rw [← applyA4_applyV4_ptA, applyV4_zero]; exact hbA
      have hinj := applyV4_ptA_injective h0
      have hdec : ∀ (c : Fin 3) (w : Fin 4), v4Mul w (c3V4Vert c 0) = 0 →
          (⟨c, w⟩ : TetraA4) = ⟨0, 0⟩ ∨ (⟨c, w⟩ : TetraA4) = ⟨1, 3⟩ ∨
            (⟨c, w⟩ : TetraA4) = ⟨2, 2⟩ := by decide
      exact hdec b.c3 b.v4 hinj
    have hmemA := a4_fix_ptA_mem_oppYTreeA b hb_cases (by linarith [hp.2.2.2.1]) hy_bd.2
    apply hv_notT
    rw [oppYTree_def]
    refine ⟨applyA4 b ⟦vec2 2 (y * Real.sqrt 3)⟧, hmemA, ?_⟩
    rw [← applyA4_applyA4, ← hv_eq, hv_self]
    simp [applyA4_prod_apply, ulEval_def]

private theorem disjoint_E4'_E5' : Disjoint E4' E5' := by
  refine Set.disjoint_left.mpr fun q hq4 hq5 ↦ ?_
  rw [E5'_def, E5Star_def] at hq5
  rcases hq5 with ⟨-, hqn4⟩ | hqF
  · exact hqn4 hq4
  · rw [mem_iUnion] at hqF; obtain ⟨v, hv⟩ := hqF
    exact Set.disjoint_left.mp (vertex_fiber_disjoint_E4' v) hv hq4

/-- The 5 locally compact subsets `(E1', E2', E3', E4', E5')` partitioning
`TetraOrbifold × TetraOrbifold`. -/
noncomputable def upperBoundSets : Fin 5 → Set (TetraOrbifold × TetraOrbifold) :=
  ![E1', E2', E3', E4', E5']

private theorem forall5 {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) : ∀ i, P i := by
  rintro ⟨_ | _ | _ | _ | _ | k, hk⟩; exacts [h0, h1, h2, h3, h4, by omega]

theorem pairwiseDisjoint_upperBoundSets : Pairwise (Disjoint on upperBoundSets) := by
  have hd12 : Disjoint E1' E2' := Set.disjoint_left.mpr fun q h1 h2 ↦
    h2 (Or.inl (Or.inl (Or.inl h1)))
  have hd32 : Disjoint E3' E2' := Set.disjoint_left.mpr fun q h3 h2 ↦
    h2 (Or.inl (Or.inl (Or.inr h3)))
  have hd42 : Disjoint E4' E2' := Set.disjoint_left.mpr fun q h4 h2 ↦
    h2 (Or.inl (Or.inr h4))
  have hd52 : Disjoint E5' E2' := Set.disjoint_left.mpr fun q h5 h2 ↦
    h2 (Or.inr h5)
  have hd34 : Disjoint E3' E4' := Set.disjoint_left.mpr fun q h3 h4 ↦ h3.2 (Or.inl h4)
  intro i j; revert i j
  refine forall5
    (forall5 (fun h ↦ (h rfl).elim) (fun _ ↦ hd12) (fun _ ↦ disjoint_E1'_E3')
      (fun _ ↦ disjoint_E1'_E4') (fun _ ↦ disjoint_E1'_E5'))
    (forall5 (fun _ ↦ hd12.symm) (fun h ↦ (h rfl).elim) (fun _ ↦ hd32.symm)
      (fun _ ↦ hd42.symm) (fun _ ↦ hd52.symm))
    (forall5 (fun _ ↦ disjoint_E1'_E3'.symm) (fun _ ↦ hd32) (fun h ↦ (h rfl).elim)
      (fun _ ↦ hd34) (fun _ ↦ disjoint_E3'_E5'))
    (forall5 (fun _ ↦ disjoint_E1'_E4'.symm) (fun _ ↦ hd42) (fun _ ↦ hd34.symm)
      (fun h ↦ (h rfl).elim) (fun _ ↦ disjoint_E4'_E5'))
    (forall5 (fun _ ↦ disjoint_E1'_E5'.symm) (fun _ ↦ hd52) (fun _ ↦ disjoint_E3'_E5'.symm)
      (fun _ ↦ disjoint_E4'_E5'.symm) (fun h ↦ (h rfl).elim))

theorem iUnion_upperBoundSets : ⋃ i, upperBoundSets i = Set.univ := by
  refine eq_univ_of_forall fun q ↦ ?_
  by_cases h : q ∈ E1' ∪ E3' ∪ E4' ∪ E5'
  · rcases h with ((h1 | h3) | h4) | h5
    · exact mem_iUnion.mpr ⟨0, by simpa [upperBoundSets] using h1⟩
    · exact mem_iUnion.mpr ⟨2, by simpa [upperBoundSets] using h3⟩
    · exact mem_iUnion.mpr ⟨3, by simpa [upperBoundSets] using h4⟩
    · exact mem_iUnion.mpr ⟨4, by simpa [upperBoundSets] using h5⟩
  · exact mem_iUnion.mpr ⟨1, by dsimp [upperBoundSets]; rwa [E2'_def, Set.mem_compl_iff]⟩

private theorem locallyCompact_upperBoundSets :
    ∀ i, LocallyCompactSpace (upperBoundSets i) :=
  forall5 locallyCompactSpace_E1' locallyCompactSpace_E2' locallyCompactSpace_E3'
    locallyCompactSpace_E4' locallyCompactSpace_E5'

private theorem hasGeodesicRule_upperBoundSets :
    ∀ i, Topology.HasGeodesicMotionPlanningRule (upperBoundSets i) :=
  forall5 exists_geodesicRule_E1' exists_geodesicRule_E2' exists_geodesicRule_E3'
    exists_geodesicRule_E4' exists_geodesicRule_E5'

/-- Explicit 5-piece locally compact geodesic motion-planning partition of `TetraOrbifold`
(Theorem 3.1). -/
noncomputable def upperBoundPartition :
    Topology.GeodesicMotionPlanningPartition TetraOrbifold 5 where
  sets := upperBoundSets
  pairwiseDisjoint := pairwiseDisjoint_upperBoundSets
  iUnion_eq := iUnion_upperBoundSets
  locallyCompact := locallyCompact_upperBoundSets
  rules i := Classical.choose (hasGeodesicRule_upperBoundSets i)
  isGeodesicRule i := Classical.choose_spec (hasGeodesicRule_upperBoundSets i)

/-- `TetraOrbifold` admits a geodesic motion-planning partition into `5` pieces (Theorem 3.1). -/
theorem nonempty_geodesicMotionPlanningPartition_five :
    Nonempty (Topology.GeodesicMotionPlanningPartition TetraOrbifold 5) :=
  ⟨upperBoundPartition⟩

/-- Normalized geodesic complexity upper bound $\mathrm{GC}(T) \le 4$ on `TetraOrbifold`. -/
theorem geodesicComplexity_tetraOrbifold_le_four :
    Topology.geodesicComplexity TetraOrbifold ≤ 4 := by
  have : Nonempty TetraOrbifold := ⟨⟦0⟧⟩
  exact (Topology.geodesicComplexity_le_natCast_iff (n := 4)).mpr
    nonempty_geodesicMotionPlanningPartition_five

end Papers.arxiv_2306_11059
