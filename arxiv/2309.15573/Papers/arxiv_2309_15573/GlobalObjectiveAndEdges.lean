module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Potapov, Jason Ralph, Theofilos
   Triommatis, "The Maximum Cover with Rotating Field of View", arXiv:2309.15573 (v1),
   https://arxiv.org/abs/2309.15573. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_15573/README.md.
-/

public import Papers.arxiv_2309_15573.LMRDisproofs
public import Papers.arxiv_2309_15573.DerivativeAndApproximation

/-!
# Global Objective Function, `Alg:Upper_Lower` Disproof, and Edge Geometry (`arXiv:2309.15573v1`)

Formalization of Section 3.3 (`eq:Func_whole`, `archive.tex:953-1141`), the disproof of literal
`Alg:Upper_Lower` in Section 5 (`archive.tex:1514-1534`), and the edge-angle / signed-normal-
distance primitives for *The Maximum Cover with Rotating Field of View* (`arXiv:2309.15573v1`),
proved under standard Lean axioms:

* **Global domain and piecewise objective (`eq:Func_whole`)**: `lmrDomain`,
  `lmrDomain_eq_Icc_min_max`, `exists_zsmul_two_pi_mem_lmrDomain_of_nonempty`, and
  `eq_Func_whole_piecewise` on each open breakpoint cell of `sortedLMRBreakpoints`.
* **Disproof of literal `Alg:Upper_Lower`**: `paperAlgUpperLower` and concrete counterexamples on
  `unitSquarePolygon` (`paperAlgUpperLower_unitSquare_spurious_upper`,
  `paperAlgUpperLower_unitSquare_collinear`) and `pentagon`
  (`paperAlgUpperLower_pentagon_spurious_upper`).
* **Edge direction and normal-distance primitives**: `edgeAngle`, `edgeNormalDist`,
  `norm_smul_unitDir_arctan2`, `mem_closedEdgeHalfPlane_iff_unitDir`,
  `mem_openEdgeHalfPlane_iff_unitDir`, and `areaForm_edgeAngle_ray`.

## Main declarations

* `lmrDomain`, `lmrDomain_def`, `lmrDomain_eq_Icc_endpoints`, `lmrDomain_eq_Icc_min_max`,
  `isCompact_lmrDomain`, `nonempty_lmrDomain`, `lmrDomain_subset_Ioo_pi`,
  `exists_zsmul_two_pi_mem_lmrDomain_of_nonempty`, `eq_Func_whole_piecewise`.
* `paperAlgUpperLower`, `paperAlgUpperLower_def`,
  `paperAlgUpperLower_unitSquare_spurious_upper`, `paperAlgUpperLower_unitSquare_collinear`,
  `paperAlgUpperLower_pentagon_spurious_upper`.
* `edgeAngle`, `edgeAngle_def`, `edgeNormalDist`, `edgeNormalDist_def`,
  `norm_euclideanSpace_fin_two`, `norm_smul_unitDir_arctan2`, `edgeVec_eq_norm_smul_unitDir`,
  `mem_closedEdgeHalfPlane_iff_unitDir`, `mem_openEdgeHalfPlane_iff_unitDir`,
  `areaForm_edgeAngle_ray`.

## Source correspondence

* `archive.tex` (`arXiv:2309.15573v1`):
  - Section 3.3 (`sec:Equiv_Classes`, `eq:Func_whole`, L953-1141): `lmrDomain`,
    `exists_zsmul_two_pi_mem_lmrDomain_of_nonempty`, `eq_Func_whole_piecewise`.
  - Section 5 (`Alg:Upper_Lower`, L1514-1534): `paperAlgUpperLower`,
    `paperAlgUpperLower_unitSquare_spurious_upper`, `paperAlgUpperLower_unitSquare_collinear`,
    `paperAlgUpperLower_pentagon_spurious_upper`.

## Formalization Notes

* `Alg:Upper_Lower` (`archive.tex:1514-1534`) returns two flat vertex lists rather than a
  per-section `(lowerEdge, upperEdge)` assignment, omits duplicate-ray handling when vertices are
  collinear with `C`, and runs its update step at `j = n` beyond the final vertex `P_{k_n}`,
  appending the opposite-chain vertex `P_0` to `upper_Edges` on `unitSquarePolygon` (`C = (-2, -1)`)
  and `pentagon` (`C = (0, 0)`).
-/

public section

namespace Papers.arxiv_2309_15573

open EuclideanGeometry MeasureTheory Polygon Set Filter
open scoped Real EuclideanGeometry Topology

/-! ### Section 1: Breakpoint Domain `𝒟_G` and Piecewise Objective (`eq:Func_whole`) -/

section GlobalObjective

private lemma list_getLastD_eq_getElem (l : List ℝ) (hl : 0 < l.length) :
    l.getLastD 0 = l[l.length - 1]'(Nat.sub_lt hl Nat.zero_lt_one) := by
  induction l with
  | nil => simp at hl
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys => simpa using ih (by simp)

private lemma unitDir_add_zsmul_two_pi (θ : ℝ) (k : ℤ) :
    unitDir (θ + (k : ℝ) * (2 * π)) = unitDir θ := by
  ext i
  fin_cases i <;> simp [unitDir_apply_zero, unitDir_apply_one,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Global rotation domain `𝒟_G = [θ₁, θ_Q]` (`archive.tex:1122-1123`) spanned by
`sortedLMRBreakpoints poly C hconv hC φ`. -/
noncomputable def lmrDomain {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (φ : ℝ) : Set ℝ :=
  let b := sortedLMRBreakpoints poly C hconv hC φ
  Icc (b.headD 0) (b.getLastD 0)

/-- Definitional unfolding of `lmrDomain`. -/
theorem lmrDomain_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (φ : ℝ) :
    lmrDomain poly C hconv hC φ =
      Icc ((sortedLMRBreakpoints poly C hconv hC φ).headD 0)
        ((sortedLMRBreakpoints poly C hconv hC φ).getLastD 0) := by rfl

/-- Endpoint characterization of `lmrDomain` when `0 < φ`. -/
theorem lmrDomain_eq_Icc_endpoints {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {φ : ℝ} (hφ0 : 0 < φ) :
    have h2 : 2 ≤ (sortedLMRBreakpoints poly C hconv hC φ).length :=
      two_le_sortedLMRBreakpoints_length poly C hconv hC hφ0
    lmrDomain poly C hconv hC φ =
      Icc ((sortedLMRBreakpoints poly C hconv hC φ)[0]'(by omega))
        ((sortedLMRBreakpoints poly C hconv hC φ)[
          (sortedLMRBreakpoints poly C hconv hC φ).length - 1]'(by omega)) := by
  let b := sortedLMRBreakpoints poly C hconv hC φ
  have h2 : 2 ≤ b.length := two_le_sortedLMRBreakpoints_length poly C hconv hC hφ0
  have hb_ne : b ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hhd : b.headD 0 = b[0]'(by omega) := by
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hb_ne
    simp [hx]
  have hgl : b.getLastD 0 = b[b.length - 1]'(by omega) :=
    list_getLastD_eq_getElem b (by omega)
  dsimp only
  rw [lmrDomain_def]
  change Icc (b.headD 0) (b.getLastD 0) = Icc (b[0]'(by omega)) (b[b.length - 1]'(by omega))
  rw [hhd, hgl]

/-- Explicit closed-interval formula `𝒟_G = [θ₀ + ψ_min - φ, θ₀ + ψ_max]` when `0 < φ`. -/
theorem lmrDomain_eq_Icc_min_max {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {φ : ℝ} (hφ0 : 0 < φ) :
    have h2 : 2 ≤ (sortedVertexAngles poly C hconv hC).length :=
      two_le_sortedVertexAngles_length poly C hconv hC
    lmrDomain poly C hconv hC φ =
      Icc (exteriorRefAngle poly C hconv hC +
          (sortedVertexAngles poly C hconv hC)[0]'(by omega) - φ)
        (exteriorRefAngle poly C hconv hC +
          (sortedVertexAngles poly C hconv hC)[
            (sortedVertexAngles poly C hconv hC).length - 1]'(by omega)) := by
  let θ₀ := exteriorRefAngle poly C hconv hC
  let ang := sortedVertexAngles poly C hconv hC
  let b := sortedLMRBreakpoints poly C hconv hC φ
  have h2a : 2 ≤ ang.length := two_le_sortedVertexAngles_length poly C hconv hC
  have h2b : 2 ≤ b.length := two_le_sortedLMRBreakpoints_length poly C hconv hC hφ0
  have hslt_a := sortedLT_sortedVertexAngles poly C hconv hC
  have hslt_b := sortedLT_sortedLMRBreakpoints poly C hconv hC φ
  obtain ⟨kmin, hkmin⟩ := mem_sortedVertexAngles_iff.mp (List.getElem_mem (l := ang) (n := 0)
    (by omega))
  obtain ⟨kmax, hkmax⟩ := mem_sortedVertexAngles_iff.mp
    (List.getElem_mem (l := ang) (n := ang.length - 1) (by omega))
  have hlo_mem : θ₀ + ang[0]'(by omega) - φ ∈ b :=
    mem_sortedLMRBreakpoints_iff.mpr ⟨kmin, Or.inr (by dsimp [θ₀]; rw [hkmin])⟩
  have hhi_mem : θ₀ + ang[ang.length - 1]'(by omega) ∈ b :=
    mem_sortedLMRBreakpoints_iff.mpr ⟨kmax, Or.inl (by dsimp [θ₀]; rw [hkmax])⟩
  have h_le : ∀ x ∈ b, θ₀ + ang[0]'(by omega) - φ ≤ x ∧
      x ≤ θ₀ + ang[ang.length - 1]'(by omega) := by
    intro x hx
    obtain ⟨k, rfl | rfl⟩ := mem_sortedLMRBreakpoints_iff.mp hx <;>
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp
        (mem_sortedVertexAngles_iff.mpr ⟨k, rfl⟩) <;>
      have hge := (hslt_a.getElem_le_getElem_iff (hi := by omega) (hj := hj)).mpr
        (Nat.zero_le j) <;>
      have hle := (hslt_a.getElem_le_getElem_iff (hi := hj) (hj := by omega)).mpr
        (Nat.le_sub_one_of_lt hj) <;>
      change ang[j]'hj = _ at hj_eq
    · exact ⟨by linarith [hj_eq], by linarith [hj_eq]⟩
    · exact ⟨by linarith [hj_eq], by linarith [hj_eq]⟩
  have hb0_pos : 0 < (sortedLMRBreakpoints poly C hconv hC φ).length := by
    change 0 < b.length; omega
  have hbl_pos : (sortedLMRBreakpoints poly C hconv hC φ).length - 1 <
      (sortedLMRBreakpoints poly C hconv hC φ).length := by
    change b.length - 1 < b.length; omega
  have hb0_eq : b[0]'(by omega) = θ₀ + ang[0]'(by omega) - φ := by
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hlo_mem
    have hj' : j < (sortedLMRBreakpoints poly C hconv hC φ).length := hj
    have h0j := (hslt_b.getElem_le_getElem_iff (hi := hb0_pos) (hj := hj')).mpr (Nat.zero_le j)
    change b[j]'hj = _ at hj_eq
    rw [hj_eq] at h0j
    exact le_antisymm h0j (h_le _ (List.getElem_mem (by omega))).1
  have hbl_eq : b[b.length - 1]'(by omega) = θ₀ + ang[ang.length - 1]'(by omega) := by
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hhi_mem
    have hj' : j < (sortedLMRBreakpoints poly C hconv hC φ).length := hj
    have hjl := (hslt_b.getElem_le_getElem_iff (hi := hj') (hj := hbl_pos)).mpr
      (Nat.le_sub_one_of_lt hj)
    change b[j]'hj = _ at hj_eq
    rw [hj_eq] at hjl
    exact le_antisymm (h_le _ (List.getElem_mem (by omega))).2 hjl
  dsimp only
  rw [lmrDomain_eq_Icc_endpoints poly C hconv hC hφ0]
  exact congrArg₂ Icc hb0_eq hbl_eq

/-- `lmrDomain poly C hconv hC φ` is compact. -/
theorem isCompact_lmrDomain {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) (φ : ℝ) : IsCompact (lmrDomain poly C hconv hC φ) := isCompact_Icc

/-- `lmrDomain poly C hconv hC φ` is nonempty when `0 < φ`. -/
theorem nonempty_lmrDomain {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {φ : ℝ} (hφ0 : 0 < φ) : (lmrDomain poly C hconv hC φ).Nonempty := by
  have h2 := two_le_sortedVertexAngles_length poly C hconv hC
  have hslt := sortedLT_sortedVertexAngles poly C hconv hC
  have hlt := (hslt.getElem_lt_getElem_iff (hi := by omega) (hj := by omega)).mpr
    (show 0 < (sortedVertexAngles poly C hconv hC).length - 1 by omega)
  rw [lmrDomain_eq_Icc_min_max poly C hconv hC hφ0]
  exact ⟨_, left_mem_Icc.mpr (by linarith)⟩

/-- `lmrDomain` is contained in `(θ₀ - π, θ₀ + π)` when `0 < φ < π`. -/
theorem lmrDomain_subset_Ioo_pi {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) :
    lmrDomain poly C hconv hC φ ⊆
      Ioo (exteriorRefAngle poly C hconv hC - π) (exteriorRefAngle poly C hconv hC + π) := by
  have h2 := two_le_sortedVertexAngles_length poly C hconv hC
  have hm0 := sortedVertexAngles_mem_Ioo poly C hconv hC
    (List.getElem_mem (l := sortedVertexAngles poly C hconv hC) (n := 0) (by omega))
  have hml := sortedVertexAngles_mem_Ioo poly C hconv hC
    (List.getElem_mem (l := sortedVertexAngles poly C hconv hC)
      (n := (sortedVertexAngles poly C hconv hC).length - 1) (by omega))
  rw [lmrDomain_eq_Icc_min_max poly C hconv hC hφ0]
  exact fun _ ⟨h1, h2'⟩ ↦ ⟨by linarith [hm0.1, hφπ], by linarith [hml.2]⟩

private lemma sin_pos_mem_Ioo_zero_pi_of_Ico {δ : ℝ} (h0 : 0 ≤ δ) (h2π : δ < 2 * π)
    (hs : 0 < Real.sin δ) : δ ∈ Ioo 0 π := by
  refine ⟨lt_of_le_of_ne h0 fun h ↦ by simp [← h] at hs, by_contra fun hle ↦ ?_⟩
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (not_lt.mp hle)) (by linarith)
  rw [Real.sin_sub_pi] at hsin; linarith

/-- Every direction `θ` whose open sector meets `poly.hull ℝ` has a `2 * π`-translate in the
interior of `lmrDomain poly C hconv hC φ`. -/
theorem exists_zsmul_two_pi_mem_lmrDomain_of_nonempty {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    {θ φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π)
    (hne : (poly.hull ℝ ∩ openSector C θ φ).Nonempty) :
    ∃ k : ℤ, θ + (k : ℝ) * (2 * π) ∈ interior (lmrDomain poly C hconv hC φ) ∧
      θ + (k : ℝ) * (2 * π) ∈ lmrDomain poly C hconv hC φ := by
  obtain ⟨x, hxH, hxO⟩ := hne
  have h2 := two_le_sortedVertexAngles_length poly C hconv hC
  let θ₀ := exteriorRefAngle poly C hconv hC
  let γ := θ₀ + ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C))
  let k : ℤ := Int.floor ((γ - θ) / (2 * π))
  let θ' : ℝ := θ + (k : ℝ) * (2 * π)
  let δ : ℝ := γ - θ'
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hδ0 : 0 ≤ δ := by
    have hfl := mul_le_mul_of_nonneg_right (Int.floor_le ((γ - θ) / (2 * π))) h2pi.le
    rw [div_mul_cancel₀ _ h2pi.ne'] at hfl
    dsimp [δ, θ']; linarith
  have hδ2pi : δ < 2 * π := by
    have hfl := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((γ - θ) / (2 * π))) h2pi
    rw [div_mul_cancel₀ _ h2pi.ne', add_mul, one_mul] at hfl
    dsimp [δ, θ']; linarith
  have hxO' : x ∈ openSector C θ' φ := by
    rwa [show openSector C θ' φ = openSector C θ φ by
      ext y; simp [θ', mem_openSector_iff, unitDir_add_zsmul_two_pi,
        show θ + (k : ℝ) * (2 * π) + φ = θ + φ + (k : ℝ) * (2 * π) by ring]]
  rw [mem_openSector_iff_areaForm hφ0 hφπ] at hxO'
  have hnorm : 0 < ‖x - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_hull hC hxH))
  have hvec : x - C = ‖x - C‖ • unitDir γ := sub_eq_norm_smul_unitDir C x θ₀
  have hs1 : 0 < Real.sin δ := by
    have h1 := hxO'.1
    rw [hvec, map_smul, areaForm_unitDir_unitDir, smul_eq_mul] at h1
    exact (mul_pos_iff_of_pos_left hnorm).mp h1
  have hδI : δ ∈ Ioo 0 π := sin_pos_mem_Ioo_zero_pi_of_Ico hδ0 hδ2pi hs1
  have hs2 : 0 < Real.sin (φ - δ) := by
    have h2' := hxO'.2
    rw [hvec, map_smul, LinearMap.smul_apply, areaForm_unitDir_unitDir, smul_eq_mul,
      show θ' + φ - γ = φ - δ by dsimp [δ]; ring] at h2'
    exact (mul_pos_iff_of_pos_left hnorm).mp h2'
  have hφδ : 0 < φ - δ :=
    (sin_pos_iff_pos_of_mem_Ioo_neg_pi_pi ⟨by linarith [hφ0, hδI.2], by linarith [hφπ, hδI.1]⟩).mp
      hs2
  have hccw := ccwAngle_hull_mem_Icc_first_last poly C hconv hC hxH
  have hmem : θ' ∈ Ioo (exteriorRefAngle poly C hconv hC +
      (sortedVertexAngles poly C hconv hC)[0]'(by omega) - φ)
      (exteriorRefAngle poly C hconv hC +
      (sortedVertexAngles poly C hconv hC)[
        (sortedVertexAngles poly C hconv hC).length - 1]'(by omega)) := by
    dsimp [δ, γ, θ₀] at hφδ hδI
    dsimp only at hccw
    exact ⟨by linarith [hccw.1, hφδ], by linarith [hccw.2, hδI.1]⟩
  rw [lmrDomain_eq_Icc_min_max poly C hconv hC hφ0, interior_Icc]
  exact ⟨k, hmem, Ioo_subset_Icc_self hmem⟩

/-- **Global objective piecewise form (`eq:Func_whole`, `archive.tex:1115-1140`)**: on every open
cell `Ioo b[a] b[a + 1]` of `sortedLMRBreakpoints poly C hconv hC φ`, either `hitIndices` is empty
and `interArea (poly.hull ℝ) C θ φ = 0`, or there exist cell-constant endpoints `j ≤ i` and a
cell-constant middle area `M_val` with `interArea (poly.hull ℝ) C θ φ = interArea (S i) C θ φ +
(if j < i then interArea (S j) C θ φ else 0) + M_val`. -/
theorem eq_Func_whole_piecewise {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) {a : ℕ}
    (ha : a + 1 < (sortedLMRBreakpoints poly C hconv hC φ).length) :
    let S := closedVertexSection poly C hconv hC
    let b := sortedLMRBreakpoints poly C hconv hC φ
    let cell := Ioo (b[a]'(Nat.lt_of_succ_lt ha)) (b[a + 1]'ha)
    (∀ θ ∈ cell, hitIndices S (poly.hull ℝ ∩ openSector C θ φ) = ∅ ∧
        interArea (poly.hull ℝ) C θ φ = 0) ∨
      ∃ j i : Fin ((sortedVertexAngles poly C hconv hC).length - 1), j ≤ i ∧
        ∀ θ ∈ cell, ∃ h : (hitIndices S (poly.hull ℝ ∩ openSector C θ φ)).Nonempty,
          (hitIndices S (poly.hull ℝ ∩ openSector C θ φ)).min' h = j ∧
          (hitIndices S (poly.hull ℝ ∩ openSector C θ φ)).max' h = i ∧
          volume.real (lmrMiddle S (poly.hull ℝ ∩ openSector C θ φ)) =
            (if j < i then ∑ k ∈ Finset.Ioo j i, volume.real (S k) else 0) ∧
          interArea (poly.hull ℝ) C θ φ =
            interArea (S i) C θ φ + (if j < i then interArea (S j) C θ φ else 0) +
              (if j < i then ∑ k ∈ Finset.Ioo j i, volume.real (S k) else 0) := by
  intro S b cell
  have ha' : a < b.length := Nat.lt_of_succ_lt ha
  have hlt_b : b[a]'ha' < b[a + 1]'ha :=
    ((sortedLT_sortedLMRBreakpoints poly C hconv hC φ).getElem_lt_getElem_iff
      (hi := ha') (hj := ha)).mpr (Nat.lt_succ_self a)
  let θ_m : ℝ := (b[a]'ha' + b[a + 1]'ha) / 2
  have hθm : θ_m ∈ cell := by dsimp [cell, θ_m]; constructor <;> linarith [hlt_b]
  by_cases hHm : (hitIndices S (poly.hull ℝ ∩ openSector C θ_m φ)).Nonempty
  · right
    let j := (hitIndices S (poly.hull ℝ ∩ openSector C θ_m φ)).min' hHm
    let i := (hitIndices S (poly.hull ℝ ∩ openSector C θ_m φ)).max' hHm
    refine ⟨j, i, Finset.min'_le _ _ (Finset.max'_mem _ _), fun θ hθ ↦ ?_⟩
    have hHeq := hitIndices_const_on_open_cell poly C hconv hC hφ0 hφπ ha hθ hθm
    have hH : (hitIndices S (poly.hull ℝ ∩ openSector C θ φ)).Nonempty := hHeq ▸ hHm
    have hmin : (hitIndices S (poly.hull ℝ ∩ openSector C θ φ)).min' hH = j := by congr 1
    have hmax : (hitIndices S (poly.hull ℝ ∩ openSector C θ φ)).max' hH = i := by congr 1
    have hvolL : volume.real (lmrLeft S (poly.hull ℝ ∩ openSector C θ φ)) =
        interArea (S i) C θ φ := by
      rw [lmrLeft_def, dite_eq_left hH, hmax, interArea_def]
      congr 1; ext x
      exact ⟨fun hx ↦ ⟨hx.2, hx.1.2⟩, fun hx ↦ ⟨⟨(mem_closedVertexSection_iff.mp hx.1).2, hx.2⟩,
        hx.1⟩⟩
    have hM_eq : volume.real (lmrMiddle S (poly.hull ℝ ∩ openSector C θ φ)) =
        if j < i then ∑ k ∈ Finset.Ioo j i, volume.real (S k) else 0 := by
      split_ifs with hji
      · have hlt' : (hitIndices S (poly.hull ℝ ∩ openSector C θ φ)).min' hH <
            (hitIndices S (poly.hull ℝ ∩ openSector C θ φ)).max' hH := by rwa [hmin, hmax]
        rw [(remark_M_equal_on_open_cell poly C hconv hC hH hlt').2, hmin, hmax]
      · have he : (hitIndices S (poly.hull ℝ ∩ openSector C θ φ)).min' hH =
            (hitIndices S (poly.hull ℝ ∩ openSector C θ φ)).max' hH :=
          le_antisymm (Finset.min'_le _ _ (Finset.max'_mem _ _))
            (by rw [hmin, hmax]; exact not_lt.mp hji)
        have hm0 : lmrMiddle S (poly.hull ℝ ∩ openSector C θ φ) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
            obtain ⟨_, hxK, hmx, _⟩ := mem_lmrMiddle_iff.mp hx
            obtain ⟨r, hr⟩ :=
              mem_iUnion.mp ((iUnion_closedVertexSection_eq poly C hconv hC).symm ▸ hxK.1)
            have hrH : r ∈ hitIndices S (poly.hull ℝ ∩ openSector C θ φ) :=
              mem_hitIndices_iff.mpr ⟨x, hr, hxK⟩
            exact hmx ((le_antisymm ((hitIndices S _).le_max' r hrH)
              (he ▸ (hitIndices S _).min'_le r hrH)) ▸ hr)
        rw [hm0, measureReal_empty]
    have hvolR : volume.real (lmrRight S (poly.hull ℝ ∩ openSector C θ φ)) =
        if j < i then interArea (S j) C θ φ else 0 := by
      rw [lmrRight_def, dite_eq_left hH]
      split_ifs with he hji hji
      · exact absurd (by rw [← hmin, ← hmax, he]) hji.ne
      · simp
      · rw [hmin, interArea_def]
        congr 1; ext x
        exact ⟨fun hx ↦ ⟨hx.2, hx.1.2⟩, fun hx ↦ ⟨⟨(mem_closedVertexSection_iff.mp hx.1).2, hx.2⟩,
          hx.1⟩⟩
      · have hji_lt : j < i := lt_of_le_of_ne
          (by rw [← hmin, ← hmax]; exact Finset.min'_le _ _ (Finset.max'_mem _ _))
          (by rwa [← hmin, ← hmax])
        exact absurd hji_lt hji
    refine ⟨hH, hmin, hmax, hM_eq, ?_⟩
    rw [interArea_eq_lmr_sum poly C hconv hC hφ0 hφπ, hvolL, hM_eq, hvolR]; ring
  · left; intro θ hθ
    have hHempty : hitIndices S (poly.hull ℝ ∩ openSector C θ φ) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp ((hitIndices_const_on_open_cell poly C hconv hC hφ0 hφπ ha
        hθ hθm) ▸ hHm)
    have hKempty : poly.hull ℝ ∩ openSector C θ φ = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨q, hq⟩ := mem_iUnion.mp ((iUnion_closedVertexSection_eq poly C hconv hC).symm ▸ hx.1)
      have hmem : q ∈ hitIndices S (poly.hull ℝ ∩ openSector C θ φ) :=
        mem_hitIndices_iff.mpr ⟨x, hq, hx⟩
      rw [hHempty] at hmem; simp at hmem
    exact ⟨hHempty, by rw [interArea_def, hKempty, measureReal_empty]⟩

end GlobalObjective

/-! ### Section 2: `Alg:Upper_Lower` Disproof and Edge Geometry Primitives -/

section SectionEdges

/-- Literal iterative routine `Alg:Upper_Lower` (`archive.tex:1518-1532`) taking a vertex list
`k : List (Fin n)` and returning `(upper_Edges, lower_Edges)` as lists of vertices. -/
noncomputable def paperAlgUpperLower {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : List (Fin n)) :
    List (EuclideanSpace ℝ (Fin 2)) × List (EuclideanSpace ℝ (Fin 2)) :=
  match k with
  | [] => ([], [])
  | k₁ :: rest =>
    let initU := [poly k₁, poly (finRotate n k₁)]
    let initL := [poly k₁, poly ((finRotate n).symm k₁)]
    let res := rest.foldl (fun (st : List (EuclideanSpace ℝ (Fin 2)) ×
        List (EuclideanSpace ℝ (Fin 2)) × Fin n) kj ↦
      if poly kj = poly st.2.2 then
        (st.1 ++ [poly (finRotate n kj)], st.2.1, finRotate n kj)
      else
        (st.1, st.2.1 ++ [poly ((finRotate n).symm kj)], st.2.2)) (initU, initL, finRotate n k₁)
    (res.1, res.2.1)

/-- Definitional unfolding of `paperAlgUpperLower`. -/
theorem paperAlgUpperLower_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : List (Fin n)) :
    paperAlgUpperLower poly k =
      match k with
      | [] => ([], [])
      | k₁ :: rest =>
        let initU := [poly k₁, poly (finRotate n k₁)]
        let initL := [poly k₁, poly ((finRotate n).symm k₁)]
        let res := rest.foldl (fun (st : List (EuclideanSpace ℝ (Fin 2)) ×
            List (EuclideanSpace ℝ (Fin 2)) × Fin n) kj ↦
          if poly kj = poly st.2.2 then
            (st.1 ++ [poly (finRotate n kj)], st.2.1, finRotate n kj)
          else
            (st.1, st.2.1 ++ [poly ((finRotate n).symm kj)], st.2.2))
          (initU, initL, finRotate n k₁)
        (res.1, res.2.1) := by rfl

private lemma unitSquarePolygon_hull_bounds {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquarePolygon.hull ℝ) : 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  have hmem := mem_iInter.mp (hull_subset_iInter_closedEdgeHalfPlane
    isStrictlyPosConvex_unitSquarePolygon.isWeaklyPosConvex hx)
  have h0 := mem_closedEdgeHalfPlane_iff.mp (hmem 0)
  have h1 := mem_closedEdgeHalfPlane_iff.mp (hmem 1)
  have h2 := mem_closedEdgeHalfPlane_iff.mp (hmem 2)
  have h3 := mem_closedEdgeHalfPlane_iff.mp (hmem 3)
  simp only [edgeVec_def, vsub_eq_sub, show finRotate 4 0 = 1 by decide,
    show finRotate 4 1 = 2 by decide, show finRotate 4 2 = 3 by decide,
    show finRotate 4 3 = 0 by decide, stdPlaneOrientation_areaForm_apply,
    unitSquarePolygon_zero, unitSquarePolygon_one, unitSquarePolygon_two,
    unitSquarePolygon_three] at h0 h1 h2 h3
  simp at h0 h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma unitSquarePolygon_ne_0_2 : unitSquarePolygon 0 ≠ unitSquarePolygon 2 := by
  intro h; have h0 := congrArg (· 0) h
  rw [unitSquarePolygon_zero, unitSquarePolygon_two] at h0; simp at h0

private lemma unitSquarePolygon_ne_0_3 : unitSquarePolygon 0 ≠ unitSquarePolygon 3 := by
  intro h; have h1 := congrArg (· 1) h
  rw [unitSquarePolygon_zero, unitSquarePolygon_three] at h1; simp at h1

private lemma algStep_pos {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (u l : List (EuclideanSpace ℝ (Fin 2))) (cur kj : Fin n) (h : poly kj = poly cur) :
    (if poly kj = poly cur then (u ++ [poly (finRotate n kj)], l, finRotate n kj)
      else (u, l ++ [poly ((finRotate n).symm kj)], cur)) =
      (u ++ [poly (finRotate n kj)], l, finRotate n kj) := by
  simp [h]

private lemma algStep_neg {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (u l : List (EuclideanSpace ℝ (Fin 2))) (cur kj : Fin n) (h : poly kj ≠ poly cur) :
    (if poly kj = poly cur then (u ++ [poly (finRotate n kj)], l, finRotate n kj)
      else (u, l ++ [poly ((finRotate n).symm kj)], cur)) =
      (u, l ++ [poly ((finRotate n).symm kj)], cur) := by
  simp [h]

private lemma unitSquarePolygon_1023 :
    paperAlgUpperLower unitSquarePolygon [1, 0, 2, 3] =
      ([!₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[0, 0]], [!₂[1, 0], !₂[0, 0], !₂[0, 1]]) := by
  rw [paperAlgUpperLower_def]; dsimp only
  rw [show finRotate 4 1 = 2 by decide, show (finRotate 4).symm 1 = 0 by decide, List.foldl_cons]
  dsimp only
  rw [algStep_neg unitSquarePolygon _ _ 2 0 unitSquarePolygon_ne_0_2,
    show (finRotate 4).symm 0 = 3 by decide, List.foldl_cons]
  dsimp only
  rw [algStep_pos unitSquarePolygon _ _ 2 2 rfl, show finRotate 4 2 = 3 by decide, List.foldl_cons]
  dsimp only
  rw [algStep_pos unitSquarePolygon _ _ 3 3 rfl, show finRotate 4 3 = 0 by decide, List.foldl_nil]
  simp only [unitSquarePolygon_zero, unitSquarePolygon_one, unitSquarePolygon_two,
    unitSquarePolygon_three, List.cons_append, List.nil_append]

private lemma unitSquarePolygon_1203 :
    paperAlgUpperLower unitSquarePolygon [1, 2, 0, 3] =
      ([!₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[0, 0]], [!₂[1, 0], !₂[0, 0], !₂[0, 1]]) := by
  rw [paperAlgUpperLower_def]; dsimp only
  rw [show finRotate 4 1 = 2 by decide, show (finRotate 4).symm 1 = 0 by decide, List.foldl_cons]
  dsimp only
  rw [algStep_pos unitSquarePolygon _ _ 2 2 rfl, show finRotate 4 2 = 3 by decide, List.foldl_cons]
  dsimp only
  rw [algStep_neg unitSquarePolygon _ _ 3 0 unitSquarePolygon_ne_0_3,
    show (finRotate 4).symm 0 = 3 by decide, List.foldl_cons]
  dsimp only
  rw [algStep_pos unitSquarePolygon _ _ 3 3 rfl, show finRotate 4 3 = 0 by decide, List.foldl_nil]
  simp only [unitSquarePolygon_zero, unitSquarePolygon_one, unitSquarePolygon_two,
    unitSquarePolygon_three, List.cons_append, List.nil_append]

/-- **Disproof of `Alg:Upper_Lower` (`archive.tex:1514-1534`) on `unitSquarePolygon`**: for
`C = !₂[-2, -1]` (slopes `1/3 < 1/2 < 2/3 < 1`, ray order `[1, 0, 2, 3]`), the final step `j = n`
advances past `P₃` and appends `P₀ = (0, 0)` to `upper_Edges`, even though edge `3` (`P₃ → P₀`)
lies on the lower/near boundary (`areaForm (edgeVec 3) (C - P₃) < 0`) and `upper_Edges` already
contains all `4` vertices while there are only `3` sections. -/
theorem paperAlgUpperLower_unitSquare_spurious_upper :
    let C : EuclideanSpace ℝ (Fin 2) := !₂[-2, -1]
    let k : List (Fin 4) := [1, 0, 2, 3]
    C ∉ unitSquarePolygon.hull ℝ ∧
      (paperAlgUpperLower unitSquarePolygon k).1 =
        [!₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[0, 0]] ∧
      (paperAlgUpperLower unitSquarePolygon k).2 = [!₂[1, 0], !₂[0, 0], !₂[0, 1]] ∧
      stdPlaneOrientation.areaForm (unitSquarePolygon.edgeVec 3) (C - unitSquarePolygon 3) < 0 := by
  refine ⟨fun h ↦ by have := (unitSquarePolygon_hull_bounds h).1; simp at this; linarith,
    congrArg Prod.fst unitSquarePolygon_1023, congrArg Prod.snd unitSquarePolygon_1023, ?_⟩
  rw [edgeVec_def, vsub_eq_sub, show finRotate 4 3 = 0 by decide,
    stdPlaneOrientation_areaForm_apply, unitSquarePolygon_zero, unitSquarePolygon_three]
  simp

/-- **Disproof of `Alg:Upper_Lower` (`archive.tex:1514-1534`) for collinear vertices**: on
`unitSquarePolygon` with `C = !₂[-1, -1]`, vertices `P₀ = (0, 0)` and `P₂ = (1, 1)` are collinear
with `C` (producing `3` distinct vertex rays / `2` sections rather than `n = 4` distinct rays), and
both `[1, 0, 2, 3]` and `[1, 2, 0, 3]` give spurious edge chains. -/
theorem paperAlgUpperLower_unitSquare_collinear :
    let C : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
    C ∉ unitSquarePolygon.hull ℝ ∧
      stdPlaneOrientation.areaForm (unitSquarePolygon 0 - C) (unitSquarePolygon 2 - C) = 0 ∧
      (paperAlgUpperLower unitSquarePolygon [1, 2, 0, 3]).1 =
        [!₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[0, 0]] ∧
      (paperAlgUpperLower unitSquarePolygon [1, 2, 0, 3]).2 = [!₂[1, 0], !₂[0, 0], !₂[0, 1]] ∧
      (paperAlgUpperLower unitSquarePolygon [1, 0, 2, 3]).1 =
        [!₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[0, 0]] := by
  refine ⟨fun h ↦ by have := (unitSquarePolygon_hull_bounds h).1; simp at this; linarith, ?_,
    congrArg Prod.fst unitSquarePolygon_1203, congrArg Prod.snd unitSquarePolygon_1203,
    congrArg Prod.fst unitSquarePolygon_1023⟩
  rw [stdPlaneOrientation_areaForm_apply, unitSquarePolygon_zero, unitSquarePolygon_two]
  simp

/-- **Disproof of `Alg:Upper_Lower` (`archive.tex:1514-1534`) on `pentagon`**: with `C = 0` and
`k = [0, 1, 2, 3, 4]`, `upper_Edges` wraps around at `j = 5` to duplicate vertex `(10, 0)` (length
`6` for `4` sections), while `lower_Edges` has only `2` vertices `[(10, 0), (1, 5)]`. -/
theorem paperAlgUpperLower_pentagon_spurious_upper :
    let k : List (Fin 5) := [0, 1, 2, 3, 4]
    (paperAlgUpperLower pentagon k).1.length = 6 ∧
      (paperAlgUpperLower pentagon k).2.length = 2 ∧
      (paperAlgUpperLower pentagon k).1 =
        [!₂[10, 0], !₂[10, 5], !₂[8, 8], !₂[2, 8], !₂[1, 5], !₂[10, 0]] ∧
      (paperAlgUpperLower pentagon k).2 = [!₂[10, 0], !₂[1, 5]] := by
  have heq : paperAlgUpperLower pentagon [0, 1, 2, 3, 4] =
      ([!₂[10, 0], !₂[10, 5], !₂[8, 8], !₂[2, 8], !₂[1, 5], !₂[10, 0]],
        [!₂[10, 0], !₂[1, 5]]) := by
    rw [paperAlgUpperLower_def]; dsimp only
    rw [show finRotate 5 0 = 1 by decide, show (finRotate 5).symm 0 = 4 by decide, List.foldl_cons]
    dsimp only
    rw [algStep_pos pentagon _ _ 1 1 rfl, show finRotate 5 1 = 2 by decide, List.foldl_cons]
    dsimp only
    rw [algStep_pos pentagon _ _ 2 2 rfl, show finRotate 5 2 = 3 by decide, List.foldl_cons]
    dsimp only
    rw [algStep_pos pentagon _ _ 3 3 rfl, show finRotate 5 3 = 4 by decide, List.foldl_cons]
    dsimp only
    rw [algStep_pos pentagon _ _ 4 4 rfl, show finRotate 5 4 = 0 by decide, List.foldl_nil]
    simp only [pentagon_zero, pentagon_one, pentagon_two, pentagon_three, pentagon_four,
      List.cons_append, List.nil_append]
  refine ⟨?_, ?_, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · rw [congrArg Prod.fst heq]; rfl
  · rw [congrArg Prod.snd heq]; rfl

/-- Four-quadrant direction angle of edge `e` (`poly.edgeVec e`). -/
noncomputable def edgeAngle {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (e : Fin n) : ℝ :=
  Real.arctan2 (poly.edgeVec e 1) (poly.edgeVec e 0)

/-- Definitional unfolding of `edgeAngle`. -/
theorem edgeAngle_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (e : Fin n) :
    edgeAngle poly e = Real.arctan2 (poly.edgeVec e 1) (poly.edgeVec e 0) := by rfl

/-- Signed perpendicular distance `areaForm (unitDir (edgeAngle poly e)) (poly e - C)` from
center `C` to edge `e`. Positive when `C` lies outside edge `e` (lower/near edge) and negative when
`C` lies on the interior side of edge `e` (upper/far edge). -/
noncomputable def edgeNormalDist {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (e : Fin n) : ℝ :=
  stdPlaneOrientation.areaForm (unitDir (edgeAngle poly e)) (poly e - C)

/-- Definitional unfolding of `edgeNormalDist`. -/
theorem edgeNormalDist_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (e : Fin n) :
    edgeNormalDist poly C e =
      stdPlaneOrientation.areaForm (unitDir (edgeAngle poly e)) (poly e - C) := by rfl

/-- Exact norm formula for `v : EuclideanSpace ℝ (Fin 2)`: `‖v‖ = √(v 0 ^ 2 + v 1 ^ 2)`. -/
theorem norm_euclideanSpace_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]; simp; ring
  have hr : 0 ≤ Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := Real.sqrt_nonneg _
  have hr2 : Real.sqrt (v 0 ^ 2 + v 1 ^ 2) ^ 2 = ‖v‖ ^ 2 := by
    rw [Real.sq_sqrt (by positivity), hsq]
  nlinarith [norm_nonneg v]

/-- Polar decomposition `‖v‖ • unitDir (Real.arctan2 (v 1) (v 0)) = v`. -/
theorem norm_smul_unitDir_arctan2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ • unitDir (Real.arctan2 (v 1) (v 0)) = v := by
  rw [norm_euclideanSpace_fin_two]; ext i; fin_cases i
  · simp [Real.norm_mul_cos_arctan2]
  · simp [Real.norm_mul_sin_arctan2]

/-- Edge vector factorization `poly.edgeVec e = ‖poly.edgeVec e‖ • unitDir (edgeAngle poly e)`. -/
theorem edgeVec_eq_norm_smul_unitDir {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (e : Fin n) :
    poly.edgeVec e = ‖poly.edgeVec e‖ • unitDir (edgeAngle poly e) :=
  (norm_smul_unitDir_arctan2 (poly.edgeVec e)).symm

/-- Half-plane characterization in terms of `edgeAngle` when `poly.IsStrictlyPosConvex`. -/
theorem mem_closedEdgeHalfPlane_iff_unitDir {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (e : Fin n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ poly.closedEdgeHalfPlane stdPlaneOrientation e ↔
      0 ≤ stdPlaneOrientation.areaForm (unitDir (edgeAngle poly e)) (x - poly e) := by
  rw [mem_closedEdgeHalfPlane_iff, vsub_eq_sub]
  conv_lhs => rw [edgeVec_eq_norm_smul_unitDir poly e, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg_iff_of_pos_left
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges e).symm))

/-- Open half-plane characterization in terms of `edgeAngle` when `poly.IsStrictlyPosConvex`. -/
theorem mem_openEdgeHalfPlane_iff_unitDir {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (e : Fin n)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ poly.openEdgeHalfPlane stdPlaneOrientation e ↔
      0 < stdPlaneOrientation.areaForm (unitDir (edgeAngle poly e)) (x - poly e) := by
  rw [mem_openEdgeHalfPlane_iff, vsub_eq_sub]
  conv_lhs => rw [edgeVec_eq_norm_smul_unitDir poly e, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_pos_iff_of_pos_left
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges e).symm))

/-- Ray evaluation of `areaForm (unitDir (edgeAngle poly e))`: equals `t * sin (γ - α_e) - d_e`. -/
theorem areaForm_edgeAngle_ray {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (e : Fin n) (γ t : ℝ) :
    stdPlaneOrientation.areaForm (unitDir (edgeAngle poly e)) ((C + t • unitDir γ) - poly e) =
      t * Real.sin (γ - edgeAngle poly e) - edgeNormalDist poly C e := by
  rw [show (C + t • unitDir γ) - poly e = t • unitDir γ - (poly e - C) by module,
    map_sub, map_smul, areaForm_unitDir_unitDir, smul_eq_mul, edgeNormalDist_def]

end SectionEdges

end Papers.arxiv_2309_15573
