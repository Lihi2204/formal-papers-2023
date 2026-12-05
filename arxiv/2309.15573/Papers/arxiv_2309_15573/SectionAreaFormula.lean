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

public import Papers.arxiv_2309_15573.SectionEdges

import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Analytical Area Formula for Vertex Sections and Global LMR Branches (`arXiv:2309.15573v1`)

Exact two-sector analytical formula `twoSectorAreaFormula` for the intersection of any vertex
section `closedVertexSection poly C hconv hC i` with a rotating sector `openSector C θ φ`, and
the complete analytical form of `eq:Func_whole` (`archive.tex:1115-1140`) on every open breakpoint
cell of `sortedLMRBreakpoints`, proved under standard Lean axioms:

* **Closed subsector area (`interArea_closedVertexSection_subsector`)**: for every nonempty
  subsector `[θ₀ + γ₁, θ₀ + γ₂] ⊆ [θ₀ + a_i, θ₀ + b_i]`,
  `interArea (S i) C (θ₀ + γ₁) (γ₂ - γ₁) = twoSectorAreaFormula (d_u ^ 2) (d_l ^ 2) α_u α_l ...`.
* **General overlap (`interArea_closedVertexSection_eq_twoSectorAreaFormula`)**: for any `θ` in
  `(θ₀ - π, θ₀ + π)`, `0 < φ < π`, and hit section `r ∈ hitIndices`, clamping
  `l_r = max a_r (θ - θ₀)` and `u_r = min b_r (θ - θ₀ + φ)` equates `interArea (S r) C θ φ` to
  `twoSectorAreaFormula`.
* **Analytical `eq:Func_whole` (`eq_Func_whole_analytical`)**: plugs `twoSectorAreaFormula`
  explicitly into the left and right terms of `eq_Func_whole_piecewise` on each open cell, with
  all denominator sines strictly nonzero throughout the cell.

## Main declarations

* `interArea_closedVertexSection_subsector`,
  `interArea_closedVertexSection_eq_twoSectorAreaFormula`,
  `eq_Func_whole_analytical`.

## Source correspondence

* `archive.tex` (`arXiv:2309.15573v1`):
  - Section 3.3 (`eq:Func_whole`, L1115-1140) and Section 5 (L1598-1609):
    `interArea_closedVertexSection_subsector`,
    `interArea_closedVertexSection_eq_twoSectorAreaFormula`, `eq_Func_whole_analytical`.

## Formalization Notes

* Uses canonical normal distances `edgeNormalDist poly C e` and direction angles `edgeAngle poly e`
  from `sectionLowerEdge` and `sectionUpperEdge` directly via `sin (θ - α)`, avoiding the
  coordinate singularity `cos α = 0` on vertical edges and the `d₁, d₂` sign/swap bugs noted in
  `TwoSectorArea.lean`.
-/

public section

namespace Papers.arxiv_2309_15573

open EuclideanGeometry MeasureTheory Polygon Set Filter
open scoped Real EuclideanGeometry Topology

/-! ### Section 1: Quadrilateral Construction for Interior Subsectors -/

section SectionAreaFormula

private noncomputable def secQuad (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![C + a₀ • unitDir θ, C + b₀ • unitDir θ,
    C + b₁ • unitDir (θ + φ), C + a₁ • unitDir (θ + φ)]⟩

private lemma secQuad_zero (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    secQuad C θ φ a₀ b₀ a₁ b₁ 0 = C + a₀ • unitDir θ := rfl
private lemma secQuad_one (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    secQuad C θ φ a₀ b₀ a₁ b₁ 1 = C + b₀ • unitDir θ := rfl
private lemma secQuad_two (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    secQuad C θ φ a₀ b₀ a₁ b₁ 2 = C + b₁ • unitDir (θ + φ) := rfl
private lemma secQuad_three (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    secQuad C θ φ a₀ b₀ a₁ b₁ 3 = C + a₁ • unitDir (θ + φ) := rfl
private lemma secQuad_v0 (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    (secQuad C θ φ a₀ b₀ a₁ b₁).vertices 0 = C + a₀ • unitDir θ := rfl
private lemma secQuad_v1 (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    (secQuad C θ φ a₀ b₀ a₁ b₁).vertices 1 = C + b₀ • unitDir θ := rfl
private lemma secQuad_v2 (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    (secQuad C θ φ a₀ b₀ a₁ b₁).vertices 2 = C + b₁ • unitDir (θ + φ) := rfl
private lemma secQuad_v3 (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    (secQuad C θ φ a₀ b₀ a₁ b₁).vertices 3 = C + a₁ • unitDir (θ + φ) := rfl

private lemma areaForm_sec_diff (u v : EuclideanSpace ℝ (Fin 2)) (p q r s : ℝ) :
    stdPlaneOrientation.areaForm (p • u - q • v) (r • u - s • v) =
      (q * r - p * s) * stdPlaneOrientation.areaForm u v := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    stdPlaneOrientation.areaForm_apply_self, stdPlaneOrientation.areaForm_swap v u]
  ring

private lemma areaForm_sec_eval (u v : EuclideanSpace ℝ (Fin 2)) (p₁ q₁ p₂ q₂ : ℝ) :
    stdPlaneOrientation.areaForm (p₁ • u + q₁ • v) (p₂ • u + q₂ • v) =
      (p₁ * q₂ - q₁ * p₂) * stdPlaneOrientation.areaForm u v := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    stdPlaneOrientation.areaForm_apply_self, stdPlaneOrientation.areaForm_swap v u]
  ring

private lemma isStrictlyPosConvex_four_sec {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h02 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 2 - poly 0))
    (h03 : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 3 - poly 0))
    (h10 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 0 - poly 1))
    (h13 : 0 < stdPlaneOrientation.areaForm (poly 2 - poly 1) (poly 3 - poly 1))
    (h20 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 0 - poly 2))
    (h21 : 0 < stdPlaneOrientation.areaForm (poly 3 - poly 2) (poly 1 - poly 2))
    (h31 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 1 - poly 3))
    (h32 : 0 < stdPlaneOrientation.areaForm (poly 0 - poly 3) (poly 2 - poly 3)) :
    poly.IsStrictlyPosConvex stdPlaneOrientation := by
  refine ⟨by decide, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, finRotate_apply,
      Fin.reduceAdd] at hki hkr ⊢
  all_goals first | exact (hki rfl).elim | exact (hkr rfl).elim | assumption

private lemma secQuad_isStrictlyPosConvex {C : EuclideanSpace ℝ (Fin 2)} {θ φ a₀ b₀ a₁ b₁ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) (ha₀ : 0 < a₀) (hab₀ : a₀ < b₀)
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) :
    (secQuad C θ φ a₀ b₀ a₁ b₁).IsStrictlyPosConvex stdPlaneOrientation := by
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hdir : stdPlaneOrientation.areaForm (unitDir θ) (unitDir (θ + φ)) = Real.sin φ := by
    rw [areaForm_unitDir_unitDir, add_sub_cancel_left]
  have h1 : 0 < b₀ - a₀ := sub_pos.mpr hab₀; have h2 : 0 < b₁ - a₁ := sub_pos.mpr hab₁
  have hb₀ : 0 < b₀ := ha₀.trans hab₀; have hb₁ : 0 < b₁ := ha₁.trans hab₁
  have step : ∀ (p₁ q₁ p₂ q₂ : ℝ) {x y : EuclideanSpace ℝ (Fin 2)},
      x = p₁ • unitDir θ + q₁ • unitDir (θ + φ) →
      y = p₂ • unitDir θ + q₂ • unitDir (θ + φ) → 0 < p₁ * q₂ - q₁ * p₂ →
      0 < stdPlaneOrientation.areaForm x y := fun p₁ q₁ p₂ q₂ x y hx hy hp ↦ by
    rw [hx, hy, areaForm_sec_eval, hdir]; exact mul_pos hp hsin
  refine isStrictlyPosConvex_four_sec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [secQuad_zero, secQuad_one, secQuad_two, secQuad_three]
  · exact step (b₀ - a₀) 0 (-a₀) b₁ (by module) (by module) (by nlinarith)
  · exact step (b₀ - a₀) 0 (-a₀) a₁ (by module) (by module) (by nlinarith)
  · exact step (-b₀) b₁ (-(b₀ - a₀)) 0 (by module) (by module) (by nlinarith)
  · exact step (-b₀) b₁ (-b₀) a₁ (by module) (by module) (by nlinarith)
  · exact step 0 (-(b₁ - a₁)) a₀ (-b₁) (by module) (by module) (by nlinarith)
  · exact step 0 (-(b₁ - a₁)) b₀ (-b₁) (by module) (by module) (by nlinarith)
  · exact step a₀ (-a₁) b₀ (-a₁) (by module) (by module) (by nlinarith)
  · exact step a₀ (-a₁) 0 (b₁ - a₁) (by module) (by module) (by nlinarith)

private lemma secQuad_signedArea (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ) :
    (secQuad C θ φ a₀ b₀ a₁ b₁).signedArea stdPlaneOrientation =
      2⁻¹ * (b₀ * b₁ - a₀ * a₁) * Real.sin φ := by
  rw [Polygon.signedArea_four_eq_diag, vsub_eq_sub, vsub_eq_sub,
    secQuad_zero, secQuad_one, secQuad_two, secQuad_three,
    show (C + b₁ • unitDir (θ + φ)) - (C + a₀ • unitDir θ) =
      b₁ • unitDir (θ + φ) - a₀ • unitDir θ by module,
    show (C + a₁ • unitDir (θ + φ)) - (C + b₀ • unitDir θ) =
      a₁ • unitDir (θ + φ) - b₀ • unitDir θ by module,
    areaForm_sec_diff, stdPlaneOrientation.areaForm_swap (unitDir (θ + φ)),
    areaForm_unitDir_unitDir, add_sub_cancel_left]
  ring

private lemma secQuad_edge0_iff (C x : EuclideanSpace ℝ (Fin 2)) {θ φ a₀ b₀ a₁ b₁ : ℝ}
    (hab₀ : a₀ < b₀) :
    0 ≤ stdPlaneOrientation.areaForm
        (secQuad C θ φ a₀ b₀ a₁ b₁ 1 - secQuad C θ φ a₀ b₀ a₁ b₁ 0)
        (x - secQuad C θ φ a₀ b₀ a₁ b₁ 0) ↔
      0 ≤ stdPlaneOrientation.areaForm (unitDir θ) (x - C) := by
  rw [secQuad_zero, secQuad_one,
    show (C + b₀ • unitDir θ) - (C + a₀ • unitDir θ) = (b₀ - a₀) • unitDir θ by module,
    show x - (C + a₀ • unitDir θ) = (x - C) - a₀ • unitDir θ by module,
    map_smul, LinearMap.smul_apply, map_sub, map_smul, stdPlaneOrientation.areaForm_apply_self,
    smul_zero, sub_zero, smul_eq_mul, mul_nonneg_iff_of_pos_left (sub_pos.mpr hab₀)]

private lemma secQuad_edge2_iff (C x : EuclideanSpace ℝ (Fin 2)) {θ φ a₀ b₀ a₁ b₁ : ℝ}
    (hab₁ : a₁ < b₁) :
    0 ≤ stdPlaneOrientation.areaForm
        (secQuad C θ φ a₀ b₀ a₁ b₁ 3 - secQuad C θ φ a₀ b₀ a₁ b₁ 2)
        (x - secQuad C θ φ a₀ b₀ a₁ b₁ 2) ↔
      0 ≤ stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ)) := by
  rw [secQuad_two, secQuad_three,
    show (C + a₁ • unitDir (θ + φ)) - (C + b₁ • unitDir (θ + φ)) =
      -(b₁ - a₁) • unitDir (θ + φ) by module,
    show x - (C + b₁ • unitDir (θ + φ)) = (x - C) - b₁ • unitDir (θ + φ) by module,
    map_smul, LinearMap.smul_apply, map_sub, map_smul, stdPlaneOrientation.areaForm_apply_self,
    smul_zero, sub_zero, smul_eq_mul, stdPlaneOrientation.areaForm_swap (unitDir (θ + φ)) (x - C),
    show -(b₁ - a₁) * -stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ)) =
      (b₁ - a₁) * stdPlaneOrientation.areaForm (x - C) (unitDir (θ + φ)) by ring,
    mul_nonneg_iff_of_pos_left (sub_pos.mpr hab₁)]

private lemma secQuad_edge1_C_pos (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ)
    (hφ0 : 0 < φ) (hφπ : φ < π) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) :
    0 < stdPlaneOrientation.areaForm
        (secQuad C θ φ a₀ b₀ a₁ b₁ 2 - secQuad C θ φ a₀ b₀ a₁ b₁ 1)
        (C - secQuad C θ φ a₀ b₀ a₁ b₁ 1) := by
  have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  rw [secQuad_one, secQuad_two,
    show (C + b₁ • unitDir (θ + φ)) - (C + b₀ • unitDir θ) =
      b₁ • unitDir (θ + φ) - b₀ • unitDir θ by module,
    show C - (C + b₀ • unitDir θ) = (0 : ℝ) • unitDir (θ + φ) - b₀ • unitDir θ by module,
    areaForm_sec_diff, stdPlaneOrientation.areaForm_swap (unitDir (θ + φ)),
    areaForm_unitDir_unitDir, add_sub_cancel_left]
  linarith [show 0 < b₁ * b₀ * Real.sin φ by positivity]

private lemma secQuad_edge3_C_neg (C : EuclideanSpace ℝ (Fin 2)) (θ φ a₀ b₀ a₁ b₁ : ℝ)
    (hφ0 : 0 < φ) (hφπ : φ < π) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    stdPlaneOrientation.areaForm
        (secQuad C θ φ a₀ b₀ a₁ b₁ 0 - secQuad C θ φ a₀ b₀ a₁ b₁ 3)
        (C - secQuad C θ φ a₀ b₀ a₁ b₁ 3) < 0 := by
  have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  rw [secQuad_zero, secQuad_three,
    show (C + a₀ • unitDir θ) - (C + a₁ • unitDir (θ + φ)) =
      a₀ • unitDir θ - a₁ • unitDir (θ + φ) by module,
    show C - (C + a₁ • unitDir (θ + φ)) = (0 : ℝ) • unitDir θ - a₁ • unitDir (θ + φ) by module,
    areaForm_sec_diff, areaForm_unitDir_unitDir, add_sub_cancel_left]
  linarith [show 0 < a₀ * a₁ * Real.sin φ by positivity]

private lemma forall_fin_four_sec {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma eq_proj_smul_unitDir_of_areaForm_eq_zero {α : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (h : stdPlaneOrientation.areaForm (unitDir α) w = 0) :
    w = (Real.cos α * w 0 + Real.sin α * w 1) • unitDir α := by
  rw [stdPlaneOrientation_areaForm_apply, unitDir_apply_zero, unitDir_apply_one] at h
  ext i; fin_cases i
  · simp [unitDir_apply_zero]
    linear_combination -Real.sin α * h - w 0 * Real.sin_sq_add_cos_sq α
  · simp [unitDir_apply_one]
    linear_combination Real.cos α * h - w 1 * Real.sin_sq_add_cos_sq α

private lemma areaForm_unitDir_edgeAngle_eq_zero_of_mem_edgeSet {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) {e : Fin n}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ poly.edgeSet ℝ e) :
    stdPlaneOrientation.areaForm (unitDir (edgeAngle poly e)) (x - poly e) = 0 := by
  have hx_seg : x ∈ segment ℝ (poly e) (poly (finRotate n e)) :=
    (show poly.edgeSet ℝ e = segment ℝ (poly e) (poly (finRotate n e)) by
      rw [Polygon.edgeSet_eq_image_edgePath, segment_eq_image_lineMap]; rfl) ▸ hx
  obtain ⟨u, v, _, _, huv, hu_eq⟩ := hx_seg
  have haf : stdPlaneOrientation.areaForm (poly.edgeVec e) (x - poly e) = 0 := by
    rw [← hu_eq, show u • poly e + v • poly (finRotate n e) - poly e =
        v • poly.edgeVec e + (u + v - 1) • poly e by
      rw [edgeVec_def, vsub_eq_sub]; module, huv, sub_self, zero_smul, add_zero, map_smul,
      stdPlaneOrientation.areaForm_apply_self, smul_zero]
  rw [edgeVec_eq_norm_smul_unitDir poly e, map_smul, LinearMap.smul_apply, smul_eq_mul,
    mul_eq_zero] at haf
  exact haf.resolve_left
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hconv.isWeaklyPosConvex.hasNondegenerateEdges e).symm))

private lemma closedSector_sub_of_sub_Ioo {C : EuclideanSpace ℝ (Fin 2)} {θ₀ a b γ₁ γ₂ : ℝ}
    (ha0 : 0 < a) (hbπ : b < π) (h1 : a ≤ γ₁) (h12 : γ₁ < γ₂) (h2 : γ₂ ≤ b) :
    closedSector C (θ₀ + γ₁) (γ₂ - γ₁) ⊆ closedSector C (θ₀ + a) (b - a) := by
  intro x hx
  obtain ⟨p, q, hp0, hq0, hx_eq⟩ := mem_closedSector_iff.mp hx
  rw [add_assoc, add_sub_cancel] at hx_eq
  have hba0 : 0 < b - a := by linarith
  have hbaπ : b - a < π := by linarith
  rw [mem_closedSector_iff_areaForm hba0 hbaπ, add_assoc, add_sub_cancel, hx_eq]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    areaForm_unitDir_unitDir]
  have hs1 : 0 ≤ Real.sin ((θ₀ + γ₁) - (θ₀ + a)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs2 : 0 ≤ Real.sin ((θ₀ + γ₂) - (θ₀ + a)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs3 : 0 ≤ Real.sin ((θ₀ + b) - (θ₀ + γ₁)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs4 : 0 ≤ Real.sin ((θ₀ + b) - (θ₀ + γ₂)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma interArea_closedVertexSection_strict {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) {γ₁ γ₂ : ℝ}
    (hγ₁ : (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) < γ₁)
    (hγ₁₂ : γ₁ < γ₂)
    (hγ₂ : γ₂ < (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)) :
    let θ₀ := exteriorRefAngle poly C hconv hC
    let e_l := sectionLowerEdge poly C hconv hC i
    let e_u := sectionUpperEdge poly C hconv hC i
    interArea (closedVertexSection poly C hconv hC i) C (θ₀ + γ₁) (γ₂ - γ₁) =
      twoSectorAreaFormula (edgeNormalDist poly C e_u ^ 2) (edgeNormalDist poly C e_l ^ 2)
        (edgeAngle poly e_u) (edgeAngle poly e_l) (θ₀ + γ₁) (γ₂ - γ₁) := by
  intro θ₀ e_l e_u
  let d_l := edgeNormalDist poly C e_l
  let h_u := -edgeNormalDist poly C e_u
  let α_l := edgeAngle poly e_l
  let α_u := edgeAngle poly e_u
  let θ' := θ₀ + γ₁
  let φ' := γ₂ - γ₁
  have hb := sortedVertexAngles_section_bounds poly C hconv hC i
  have hsum : θ' + φ' = θ₀ + γ₂ := by dsimp [θ', φ']; ring
  have hφ0 : 0 < φ' := sub_pos.mpr hγ₁₂
  have hφπ : φ' < π := by dsimp [φ']; linarith [hb.1.1, hb.2.1.2]
  obtain ⟨hd_l, hh_u, hsin_l0, hsin_u0, hv0_edge, hv1_edge, _, hlt0⟩ :=
    section_ray_params poly C hconv hC i hγ₁.le (hγ₁₂.trans hγ₂).le
  obtain ⟨_, _, hsin_l1, hsin_u1, hv3_edge, hv2_edge, _, hlt1⟩ :=
    section_ray_params poly C hconv hC i (hγ₁.trans hγ₁₂).le hγ₂.le
  let a₀ := d_l / Real.sin (θ' - α_l)
  let b₀ := h_u / Real.sin (α_u - θ')
  let a₁ := d_l / Real.sin (θ' + φ' - α_l)
  let b₁ := h_u / Real.sin (α_u - (θ' + φ'))
  have ha₀ : 0 < a₀ := div_pos hd_l hsin_l0
  have ha₁ : 0 < a₁ := div_pos hd_l (by rw [hsum]; exact hsin_l1)
  have hab₀ : a₀ < b₀ := hlt0 ⟨hγ₁, hγ₁₂.trans hγ₂⟩
  have hab₁ : a₁ < b₁ := by dsimp [a₁, b₁]; rw [hsum]; exact hlt1 ⟨hγ₁.trans hγ₁₂, hγ₂⟩
  have hquad := secQuad_isStrictlyPosConvex (C := C) (θ := θ') hφ0 hφπ ha₀ hab₀ ha₁ hab₁
  have hC1 := secQuad_edge1_C_pos C θ' φ' a₀ b₀ a₁ b₁ hφ0 hφπ (ha₀.trans hab₀) (ha₁.trans hab₁)
  have hC3 := secQuad_edge3_C_neg C θ' φ' a₀ b₀ a₁ b₁ hφ0 hφπ ha₀ ha₁
  simp only [secQuad_v0, secQuad_v1, secQuad_v2, secQuad_v3] at hC1 hC3
  have hv1_0 : stdPlaneOrientation.areaForm (unitDir α_u) ((C + b₀ • unitDir θ') - poly e_u) = 0 :=
    areaForm_unitDir_edgeAngle_eq_zero_of_mem_edgeSet hconv hv1_edge
  have hv2_0 : stdPlaneOrientation.areaForm (unitDir α_u)
      ((C + b₁ • unitDir (θ' + φ')) - poly e_u) = 0 :=
    areaForm_unitDir_edgeAngle_eq_zero_of_mem_edgeSet hconv (by
      dsimp only [b₁, h_u, α_u, e_u, θ₀]; rw [hsum]; exact hv2_edge)
  have hv0_0 : stdPlaneOrientation.areaForm (unitDir α_l) ((C + a₀ • unitDir θ') - poly e_l) = 0 :=
    areaForm_unitDir_edgeAngle_eq_zero_of_mem_edgeSet hconv hv0_edge
  have hv3_0 : stdPlaneOrientation.areaForm (unitDir α_l)
      ((C + a₁ • unitDir (θ' + φ')) - poly e_l) = 0 :=
    areaForm_unitDir_edgeAngle_eq_zero_of_mem_edgeSet hconv (by
      dsimp only [a₁, d_l, α_l, e_l, θ₀]; rw [hsum]; exact hv3_edge)
  have hwu0 : stdPlaneOrientation.areaForm (unitDir α_u)
      ((C + b₁ • unitDir (θ' + φ')) - (C + b₀ • unitDir θ')) = 0 := by
    rw [show (C + b₁ • unitDir (θ' + φ')) - (C + b₀ • unitDir θ') =
        ((C + b₁ • unitDir (θ' + φ')) - poly e_u) - ((C + b₀ • unitDir θ') - poly e_u) by
      module, map_sub, hv2_0, hv1_0, sub_zero]
  have hwl0 : stdPlaneOrientation.areaForm (unitDir α_l)
      ((C + a₀ • unitDir θ') - (C + a₁ • unitDir (θ' + φ'))) = 0 := by
    rw [show (C + a₀ • unitDir θ') - (C + a₁ • unitDir (θ' + φ')) =
        ((C + a₀ • unitDir θ') - poly e_l) - ((C + a₁ • unitDir (θ' + φ')) - poly e_l) by
      module, map_sub, hv0_0, hv3_0, sub_zero]
  set c_u := Real.cos α_u * ((C + b₁ • unitDir (θ' + φ')) - (C + b₀ • unitDir θ')) 0 +
    Real.sin α_u * ((C + b₁ • unitDir (θ' + φ')) - (C + b₀ • unitDir θ')) 1
  have hcu_eq : (C + b₁ • unitDir (θ' + φ')) - (C + b₀ • unitDir θ') = c_u • unitDir α_u :=
    eq_proj_smul_unitDir_of_areaForm_eq_zero hwu0
  have hCu_id : stdPlaneOrientation.areaForm (unitDir α_u) (C - (C + b₀ • unitDir θ')) = h_u := by
    rw [show C - (C + b₀ • unitDir θ') =
        -((poly e_u - C) + ((C + b₀ • unitDir θ') - poly e_u)) by module,
      map_neg, map_add, hv1_0, add_zero, ← edgeNormalDist_def]
  have hcu_pos : 0 < c_u := by
    have hmul : 0 < c_u * h_u := by
      rw [← hCu_id, ← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, ← hcu_eq]
      exact hC1
    exact (mul_pos_iff_of_pos_right hh_u).mp hmul
  set c_l := Real.cos α_l * ((C + a₀ • unitDir θ') - (C + a₁ • unitDir (θ' + φ'))) 0 +
    Real.sin α_l * ((C + a₀ • unitDir θ') - (C + a₁ • unitDir (θ' + φ'))) 1
  have hcl_eq : (C + a₀ • unitDir θ') - (C + a₁ • unitDir (θ' + φ')) = c_l • unitDir α_l :=
    eq_proj_smul_unitDir_of_areaForm_eq_zero hwl0
  have hCl_id : stdPlaneOrientation.areaForm (unitDir α_l)
      (C - (C + a₁ • unitDir (θ' + φ'))) = -d_l := by
    rw [show C - (C + a₁ • unitDir (θ' + φ')) =
        -((poly e_l - C) + ((C + a₁ • unitDir (θ' + φ')) - poly e_l)) by module,
      map_neg, map_add, hv3_0, add_zero, ← edgeNormalDist_def]
  have hcl_pos : 0 < c_l := by
    have hmul : c_l * (-d_l) < 0 := by
      rw [← hCl_id, ← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, ← hcl_eq]
      exact hC3
    nlinarith
  have hu_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      0 ≤ stdPlaneOrientation.areaForm
        ((C + b₁ • unitDir (θ' + φ')) - (C + b₀ • unitDir θ')) (x - (C + b₀ • unitDir θ')) ↔
      x ∈ poly.closedEdgeHalfPlane stdPlaneOrientation e_u := fun x ↦ by
    rw [hcu_eq, map_smul, LinearMap.smul_apply, smul_eq_mul,
      show x - (C + b₀ • unitDir θ') = (x - poly e_u) - ((C + b₀ • unitDir θ') - poly e_u) by
        module,
      map_sub, hv1_0, sub_zero, mul_nonneg_iff_of_pos_left hcu_pos,
      ← mem_closedEdgeHalfPlane_iff_unitDir hconv e_u x]
  have hl_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      0 ≤ stdPlaneOrientation.areaForm
        ((C + a₀ • unitDir θ') - (C + a₁ • unitDir (θ' + φ')))
        (x - (C + a₁ • unitDir (θ' + φ'))) ↔
      x ∈ poly.closedEdgeHalfPlane stdPlaneOrientation e_l := fun x ↦ by
    rw [hcl_eq, map_smul, LinearMap.smul_apply, smul_eq_mul,
      show x - (C + a₁ • unitDir (θ' + φ')) =
        (x - poly e_l) - ((C + a₁ • unitDir (θ' + φ')) - poly e_l) by module,
      map_sub, hv3_0, sub_zero, mul_nonneg_iff_of_pos_left hcl_pos,
      ← mem_closedEdgeHalfPlane_iff_unitDir hconv e_l x]
  have hhull : (secQuad C θ' φ' a₀ b₀ a₁ b₁).hull ℝ =
      closedVertexSection poly C hconv hC i ∩ closedSector C θ' φ' := by
    rw [hquad.hull_eq_iInter_closedEdgeHalfPlane,
      closedVertexSection_eq_inter_closedEdgeHalfPlanes]
    ext x
    rw [mem_iInter, forall_fin_four_sec]
    simp only [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub,
      finRotate_apply, Fin.reduceAdd]
    rw [secQuad_edge0_iff C x hab₀, secQuad_edge2_iff C x hab₁]
    simp only [secQuad_v0, secQuad_v1, secQuad_v2, secQuad_v3]
    rw [hu_iff x, hl_iff x, mem_inter_iff, mem_inter_iff, mem_inter_iff]
    constructor
    · rintro ⟨h0, hxu, h2, hxl⟩
      have hx_sec : x ∈ closedSector C θ' φ' :=
        (mem_closedSector_iff_areaForm hφ0 hφπ).mpr ⟨h0, h2⟩
      exact ⟨⟨⟨closedSector_sub_of_sub_Ioo hb.1.1 hb.2.1.2 hγ₁.le hγ₁₂ hγ₂.le hx_sec, hxl⟩, hxu⟩,
        hx_sec⟩
    · rintro ⟨⟨⟨_, hxl⟩, hxu⟩, hx_sec⟩
      have hsec := (mem_closedSector_iff_areaForm hφ0 hφπ).mp hx_sec
      exact ⟨hsec.1, hxu, hsec.2, hxl⟩
  rw [interArea_eq_measureReal_closedSector _ C hφ0 hφπ, ← hhull,
    hquad.measureReal_hull_eq_signedArea, secQuad_signedArea, twoSectorAreaFormula_def]
  have hsu0' : Real.sin (θ' - α_u) = -Real.sin (α_u - θ') := by
    rw [← Real.sin_neg]; congr 1; ring
  have hsu1' : Real.sin (θ' + φ' - α_u) = -Real.sin (α_u - (θ' + φ')) := by
    rw [← Real.sin_neg]; congr 1; ring
  have hsu1_pos : 0 < Real.sin (α_u - (θ' + φ')) := by
    dsimp only [α_u]; rw [hsum]; exact hsin_u1
  have hsl1_pos : 0 < Real.sin (θ' + φ' - α_l) := by
    dsimp only [α_l]; rw [hsum]; exact hsin_l1
  dsimp only [a₀, b₀, a₁, b₁, h_u, d_l]
  rw [hsu0', hsu1']
  dsimp only [θ', φ', α_u, α_l]
  rw [show θ₀ + γ₁ + (γ₂ - γ₁) = θ₀ + γ₂ by ring]
  have hsu0_pos' : 0 < Real.sin (edgeAngle poly e_u - (θ₀ + γ₁)) := hsin_u0
  have hsu1_pos' : 0 < Real.sin (edgeAngle poly e_u - (θ₀ + γ₂)) := hsin_u1
  have hsl0_pos' : 0 < Real.sin (θ₀ + γ₁ - edgeAngle poly e_l) := hsin_l0
  have hsl1_pos' : 0 < Real.sin (θ₀ + γ₂ - edgeAngle poly e_l) := hsin_l1
  field_simp [hsl0_pos'.ne', hsl1_pos'.ne', hsu0_pos'.ne', hsu1_pos'.ne']

end SectionAreaFormula

/-! ### Section 2: General Subsectors and Analytical `eq:Func_whole` -/

section SubsectorAndGlobalFormula

/-- Exact two-sector formula for `interArea (closedVertexSection poly C hconv hC i)` over any
nonempty closed subsector `[θ₀ + γ₁, θ₀ + γ₂] ⊆ [θ₀ + a_i, θ₀ + b_i]`. -/
theorem interArea_closedVertexSection_subsector {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    (i : Fin ((sortedVertexAngles poly C hconv hC).length - 1)) {γ₁ γ₂ : ℝ}
    (hγ₁ : (sortedVertexAngles poly C hconv hC)[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) ≤ γ₁)
    (hγ₁₂ : γ₁ < γ₂)
    (hγ₂ : γ₂ ≤ (sortedVertexAngles poly C hconv hC)[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)) :
    let θ₀ := exteriorRefAngle poly C hconv hC
    let e_l := sectionLowerEdge poly C hconv hC i
    let e_u := sectionUpperEdge poly C hconv hC i
    interArea (closedVertexSection poly C hconv hC i) C (θ₀ + γ₁) (γ₂ - γ₁) =
      twoSectorAreaFormula (edgeNormalDist poly C e_u ^ 2) (edgeNormalDist poly C e_l ^ 2)
        (edgeAngle poly e_u) (edgeAngle poly e_l) (θ₀ + γ₁) (γ₂ - γ₁) := by
  intro θ₀ e_l e_u
  have hb := sortedVertexAngles_section_bounds poly C hconv hC i
  let φ' := γ₂ - γ₁
  have hφ0 : 0 < φ' := sub_pos.mpr hγ₁₂
  let δ : ℕ → ℝ := fun k ↦ φ' / (2 * ((k : ℝ) + 2))
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ div_pos hφ0 (by positivity)
  have hδ_half : ∀ k : ℕ, 2 * δ k < φ' := fun k ↦ by
    dsimp [δ]
    rw [show 2 * (φ' / (2 * ((k : ℝ) + 2))) = φ' / ((k : ℝ) + 2) by
      have hk : (k : ℝ) + 2 ≠ 0 := by positivity
      field_simp]
    exact div_lt_self hφ0 (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
  have hδ_anti : ∀ ⦃m n : ℕ⦄, m ≤ n → δ n ≤ δ m := fun m n hmn ↦ by
    dsimp [δ]
    exact div_le_div_of_nonneg_left hφ0.le (by positivity)
      (by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn])
  let T : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    closedVertexSection poly C hconv hC i ∩
      closedSector C (θ₀ + (γ₁ + δ k)) ((γ₂ - δ k) - (γ₁ + δ k))
  have hT_mono : Monotone T := fun m n hmn x ⟨hxS, hxC⟩ ↦ by
    have hxH := (mem_closedVertexSection_iff.mp hxS).2
    have hx_ne := ne_of_mem_hull hC hxH
    have hx_ψ := ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hxH
    have hm1 : γ₁ + δ m ∈ Ioo 0 π := ⟨by linarith [hb.1.1, hδ_pos m],
      by linarith [hδ_half m, hb.2.1.2]⟩
    have hm2 : γ₂ - δ m ∈ Ioo 0 π := ⟨by linarith [hb.1.1, hδ_half m],
      by linarith [hδ_pos m, hb.2.1.2]⟩
    have hn1 : γ₁ + δ n ∈ Ioo 0 π := ⟨by linarith [hb.1.1, hδ_pos n],
      by linarith [hδ_half n, hb.2.1.2]⟩
    have hn2 : γ₂ - δ n ∈ Ioo 0 π := ⟨by linarith [hb.1.1, hδ_half n],
      by linarith [hδ_pos n, hb.2.1.2]⟩
    have hψm := (mem_sector_rel_iff_ccwAngle hx_ne hm1 hm2
      (by dsimp [φ'] at hδ_half; linarith [hδ_half m]) hx_ψ).1.mp hxC
    refine ⟨hxS, (mem_sector_rel_iff_ccwAngle hx_ne hn1 hn2
      (by dsimp [φ'] at hδ_half; linarith [hδ_half n]) hx_ψ).1.mpr
      ⟨by linarith [hδ_anti hmn, hψm.1], by linarith [hδ_anti hmn, hψm.2]⟩⟩
  have hT_union : (⋃ k : ℕ, T k) =
      closedVertexSection poly C hconv hC i ∩ openSector C (θ₀ + γ₁) (γ₂ - γ₁) := by
    ext x
    rw [mem_iUnion]
    by_cases hxS : x ∈ closedVertexSection poly C hconv hC i
    · have hxH := (mem_closedVertexSection_iff.mp hxS).2
      have hx_ne := ne_of_mem_hull hC hxH
      have hx_ψ := ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hxH
      let ψ := ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (x - C))
      have hγ₁I : γ₁ ∈ Ioo 0 π := ⟨lt_of_lt_of_le hb.1.1 hγ₁, by linarith [hb.2.1.2]⟩
      have hγ₂I : γ₂ ∈ Ioo 0 π := ⟨by linarith [hb.1.1], lt_of_le_of_lt hγ₂ hb.2.1.2⟩
      rw [mem_inter_iff, (mem_sector_rel_iff_ccwAngle hx_ne hγ₁I hγ₂I hγ₁₂ hx_ψ).2]
      constructor
      · rintro ⟨k, _, hxk⟩
        have hk1 : γ₁ + δ k ∈ Ioo 0 π := ⟨by linarith [hb.1.1, hδ_pos k],
          by linarith [hδ_half k, hb.2.1.2]⟩
        have hk2 : γ₂ - δ k ∈ Ioo 0 π := ⟨by linarith [hb.1.1, hδ_half k],
          by linarith [hδ_pos k, hb.2.1.2]⟩
        have hψk := (mem_sector_rel_iff_ccwAngle hx_ne hk1 hk2
          (by dsimp [φ'] at hδ_half; linarith [hδ_half k]) hx_ψ).1.mp hxk
        exact ⟨hxS, ⟨by linarith [hδ_pos k, hψk.1], by linarith [hδ_pos k, hψk.2]⟩⟩
      · rintro ⟨_, hψ1, hψ2⟩
        let m : ℝ := min (ψ - γ₁) (γ₂ - ψ)
        have hm_pos : 0 < m := lt_min (sub_pos.mpr hψ1) (sub_pos.mpr hψ2)
        obtain ⟨N, hN⟩ := exists_nat_gt (φ' / (2 * m))
        have hδN : δ N < m := by
          dsimp [δ]
          rw [div_lt_iff₀ (by positivity)]
          have h1 : φ' < (N : ℝ) * (2 * m) :=
            (div_lt_iff₀ (show 0 < 2 * m by positivity)).mp hN
          linarith
        have hN1 : γ₁ + δ N ∈ Ioo 0 π := ⟨by linarith [hb.1.1, hδ_pos N],
          by linarith [hδ_half N, hb.2.1.2]⟩
        have hN2 : γ₂ - δ N ∈ Ioo 0 π := ⟨by linarith [hb.1.1, hδ_half N],
          by linarith [hδ_pos N, hb.2.1.2]⟩
        exact ⟨N, hxS, (mem_sector_rel_iff_ccwAngle hx_ne hN1 hN2
          (by dsimp [φ'] at hδ_half; linarith [hδ_half N]) hx_ψ).1.mpr
          ⟨by linarith [hδN, min_le_left (ψ - γ₁) (γ₂ - ψ)],
            by linarith [hδN, min_le_right (ψ - γ₁) (γ₂ - ψ)]⟩⟩
    · simp [T, hxS]
  have hT_tend : Tendsto (fun k ↦ volume.real (T k)) atTop
      (𝓝 (interArea (closedVertexSection poly C hconv hC i) C (θ₀ + γ₁) (γ₂ - γ₁))) := by
    have h_meas := MeasureTheory.tendsto_measure_iUnion_atTop
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) hT_mono
    rw [hT_union] at h_meas
    have hfin : volume (closedVertexSection poly C hconv hC i ∩ openSector C (θ₀ + γ₁) (γ₂ - γ₁)) ≠
        ⊤ :=
      ((measure_mono (inter_subset_left.trans fun _ h ↦
        (mem_closedVertexSection_iff.mp h).2)).trans_lt
        poly.isCompact_hull.measure_lt_top).ne
    have hreal := (ENNReal.tendsto_toReal hfin).comp h_meas
    simpa only [Function.comp_def, measureReal_def, interArea_def] using hreal
  have hT_eq : ∀ k : ℕ, volume.real (T k) = twoSectorAreaFormula (edgeNormalDist poly C e_u ^ 2)
      (edgeNormalDist poly C e_l ^ 2) (edgeAngle poly e_u) (edgeAngle poly e_l)
      (θ₀ + (γ₁ + δ k)) ((γ₂ - δ k) - (γ₁ + δ k)) := fun k ↦ by
    have h0 : 0 < (γ₂ - δ k) - (γ₁ + δ k) := by dsimp [φ'] at hδ_half; linarith [hδ_half k]
    have hπ : (γ₂ - δ k) - (γ₁ + δ k) < π := by linarith [hb.1.1, hb.2.1.2, hδ_pos k]
    rw [show volume.real (T k) =
        interArea (closedVertexSection poly C hconv hC i) C (θ₀ + (γ₁ + δ k))
          ((γ₂ - δ k) - (γ₁ + δ k)) from
        (interArea_eq_measureReal_closedSector _ C h0 hπ).symm]
    exact interArea_closedVertexSection_strict poly C hconv hC i (by linarith [hδ_pos k])
      (sub_pos.mp h0) (by linarith [hδ_pos k])
  have hδ_tend : Tendsto δ atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (φ' / (2 * ε))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos k)]
    dsimp [δ]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : φ' < (N : ℝ) * (2 * ε) := (div_lt_iff₀ (show 0 < 2 * ε by positivity)).mp hN
    have h2 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    nlinarith
  obtain ⟨_, _, hsl1, hsu1, _, _, _, _⟩ :=
    section_ray_params poly C hconv hC i hγ₁ (hγ₁₂.le.trans hγ₂)
  obtain ⟨_, _, hsl2, hsu2, _, _, _, _⟩ :=
    section_ray_params poly C hconv hC i (hγ₁.trans hγ₁₂.le) hγ₂
  have hsu1_ne : Real.sin (θ₀ + γ₁ - edgeAngle poly e_u) ≠ 0 := by
    rw [show θ₀ + γ₁ - edgeAngle poly e_u = -(edgeAngle poly e_u - (θ₀ + γ₁)) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr hsu1.ne'
  have hsu2_ne : Real.sin (θ₀ + γ₂ - edgeAngle poly e_u) ≠ 0 := by
    rw [show θ₀ + γ₂ - edgeAngle poly e_u = -(edgeAngle poly e_u - (θ₀ + γ₂)) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr hsu2.ne'
  have ht_left : Tendsto (fun k ↦ θ₀ + (γ₁ + δ k)) atTop (𝓝 (θ₀ + γ₁)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.add hδ_tend)
  have ht_phi : Tendsto (fun k ↦ (γ₂ - δ k) - (γ₁ + δ k)) atTop (𝓝 (γ₂ - γ₁)) := by
    simpa using (tendsto_const_nhds.sub hδ_tend).sub (tendsto_const_nhds.add hδ_tend)
  have ht_sum : Tendsto (fun k ↦ (θ₀ + (γ₁ + δ k)) + ((γ₂ - δ k) - (γ₁ + δ k))) atTop
      (𝓝 (θ₀ + γ₂)) := by
    simpa [show θ₀ + γ₁ + (γ₂ - γ₁) = θ₀ + γ₂ by ring] using ht_left.add ht_phi
  have hF_tend : Tendsto (fun k ↦ twoSectorAreaFormula (edgeNormalDist poly C e_u ^ 2)
      (edgeNormalDist poly C e_l ^ 2) (edgeAngle poly e_u) (edgeAngle poly e_l)
      (θ₀ + (γ₁ + δ k)) ((γ₂ - δ k) - (γ₁ + δ k))) atTop
      (𝓝 (twoSectorAreaFormula (edgeNormalDist poly C e_u ^ 2) (edgeNormalDist poly C e_l ^ 2)
        (edgeAngle poly e_u) (edgeAngle poly e_l) (θ₀ + γ₁) (γ₂ - γ₁))) := by
    simp only [twoSectorAreaFormula_def]
    have hnum_u := (tendsto_const_nhds (x := edgeNormalDist poly C e_u ^ 2)).mul
      (Real.continuous_sin.tendsto _ |>.comp ht_phi)
    have hden_u := ((tendsto_const_nhds (x := (2 : ℝ))).mul
      (Real.continuous_sin.tendsto _ |>.comp
        (ht_sum.sub (tendsto_const_nhds (x := edgeAngle poly e_u))))).mul
      (Real.continuous_sin.tendsto _ |>.comp
        (ht_left.sub (tendsto_const_nhds (x := edgeAngle poly e_u))))
    have hnum_l := (tendsto_const_nhds (x := edgeNormalDist poly C e_l ^ 2)).mul
      (Real.continuous_sin.tendsto _ |>.comp ht_phi)
    have hden_l := ((tendsto_const_nhds (x := (2 : ℝ))).mul
      (Real.continuous_sin.tendsto _ |>.comp
        (ht_sum.sub (tendsto_const_nhds (x := edgeAngle poly e_l))))).mul
      (Real.continuous_sin.tendsto _ |>.comp
        (ht_left.sub (tendsto_const_nhds (x := edgeAngle poly e_l))))
    refine (hnum_u.div (by simpa [show θ₀ + γ₁ + (γ₂ - γ₁) = θ₀ + γ₂ by ring] using hden_u)
        (by simpa [show θ₀ + γ₁ + (γ₂ - γ₁) = θ₀ + γ₂ by ring] using
          mul_ne_zero (mul_ne_zero two_ne_zero hsu2_ne) hsu1_ne)).sub
      (hnum_l.div (by simpa [show θ₀ + γ₁ + (γ₂ - γ₁) = θ₀ + γ₂ by ring] using hden_l)
        (by simpa [show θ₀ + γ₁ + (γ₂ - γ₁) = θ₀ + γ₂ by ring] using
          mul_ne_zero (mul_ne_zero two_ne_zero hsl2.ne') hsl1.ne'))
  exact tendsto_nhds_unique (hT_tend.congr hT_eq) hF_tend

/-- General analytical formula for `interArea (closedVertexSection poly C hconv hC r) C θ φ` when
`θ ∈ (θ₀ - π, θ₀ + π)`, `0 < φ < π`, and `r ∈ hitIndices`. -/
theorem interArea_closedVertexSection_eq_twoSectorAreaFormula {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (C : EuclideanSpace ℝ (Fin 2))
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (hC : C ∉ poly.hull ℝ)
    {θ φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π)
    (hθ : θ ∈ Ioo (exteriorRefAngle poly C hconv hC - π) (exteriorRefAngle poly C hconv hC + π))
    {r : Fin ((sortedVertexAngles poly C hconv hC).length - 1)}
    (hr : r ∈ hitIndices (closedVertexSection poly C hconv hC) (poly.hull ℝ ∩ openSector C θ φ)) :
    let θ₀ := exteriorRefAngle poly C hconv hC
    let ang := sortedVertexAngles poly C hconv hC
    let a_r := ang[r.1]'(lt_of_lt_of_le r.isLt (Nat.sub_le _ 1))
    let b_r := ang[r.1 + 1]'(Nat.add_lt_of_lt_sub r.isLt)
    let l_r := max a_r (θ - θ₀)
    let u_r := min b_r (θ - θ₀ + φ)
    let e_l := sectionLowerEdge poly C hconv hC r
    let e_u := sectionUpperEdge poly C hconv hC r
    a_r ≤ l_r ∧ l_r < u_r ∧ u_r ≤ b_r ∧
      interArea (closedVertexSection poly C hconv hC r) C θ φ =
        twoSectorAreaFormula (edgeNormalDist poly C e_u ^ 2) (edgeNormalDist poly C e_l ^ 2)
          (edgeAngle poly e_u) (edgeAngle poly e_l) (θ₀ + l_r) (u_r - l_r) := by
  intro θ₀ ang a_r b_r l_r u_r e_l e_u
  obtain ⟨x, hxS, hxH, hxO⟩ := mem_hitIndices_iff.mp hr
  have hψx := mem_closedVertexSection_ccw hxS
  have ho := (mem_openSector_iff_mem_Ioo_exteriorRefAngle poly C hconv hC hφ0 hφπ hθ hxH).mp hxO
  have hb := sortedVertexAngles_section_bounds poly C hconv hC r
  have hlu : l_r < u_r := by
    dsimp only [l_r, u_r, a_r, b_r, ang, θ₀]
    exact lt_min
      (max_lt hb.2.2.1 (by linarith [ho.1, hψx.2]))
      (max_lt (by linarith [hψx.1, ho.2]) (by linarith [hφ0]))
  have hal : a_r ≤ l_r := le_max_left _ _
  have hub : u_r ≤ b_r := min_le_left _ _
  have hvol_eq : volume (closedVertexSection poly C hconv hC r ∩ openSector C θ φ) =
      volume (closedVertexSection poly C hconv hC r ∩ openSector C (θ₀ + l_r) (u_r - l_r)) := by
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_right _ fun y hy ↦ ?_))
    · have hsub : closedVertexSection poly C hconv hC r ∩ openSector C θ φ ⊆
          (closedVertexSection poly C hconv hC r ∩ openSector C (θ₀ + l_r) (u_r - l_r)) ∪
            (closedRay C (θ₀ + l_r) ∪ closedRay C (θ₀ + u_r)) := by
        intro y ⟨hyS, hyO⟩
        have hyH := (mem_closedVertexSection_iff.mp hyS).2
        have hy_ne := ne_of_mem_hull hC hyH
        have hy_ψ := mem_closedVertexSection_ccw hyS
        have hy_o := (mem_openSector_iff_mem_Ioo_exteriorRefAngle poly C hconv hC hφ0 hφπ hθ
          hyH).mp hyO
        let ψ := ccwAngle (planeToComplexL2 (unitDir θ₀)) (planeToComplexL2 (y - C))
        have hy_l : l_r ≤ ψ := max_le hy_ψ.1 (by linarith [hy_o.1])
        have hy_u : ψ ≤ u_r := le_min hy_ψ.2 (by linarith [hy_o.2])
        rcases eq_or_lt_of_le hy_l with hl | hl
        · exact Or.inr (Or.inl (mem_closedRay_iff.mpr ⟨‖y - C‖, norm_nonneg _, by
            have := sub_eq_norm_smul_unitDir C y θ₀
            change y - C = ‖y - C‖ • unitDir (θ₀ + ψ) at this
            rw [← hl] at this
            exact eq_add_of_sub_eq' this⟩))
        · rcases eq_or_lt_of_le hy_u with hu | hu
          · exact Or.inr (Or.inr (mem_closedRay_iff.mpr ⟨‖y - C‖, norm_nonneg _, by
              have := sub_eq_norm_smul_unitDir C y θ₀
              change y - C = ‖y - C‖ • unitDir (θ₀ + ψ) at this
              rw [hu] at this
              exact eq_add_of_sub_eq' this⟩))
          · have hlI : l_r ∈ Ioo 0 π := ⟨lt_of_lt_of_le hb.1.1 hal,
              by linarith [hlu, hub, hb.2.1.2]⟩
            have huI : u_r ∈ Ioo 0 π := ⟨by linarith [hb.1.1, hal, hlu],
              lt_of_le_of_lt hub hb.2.1.2⟩
            exact Or.inl ⟨hyS, (mem_sector_rel_iff_ccwAngle hy_ne hlI huI hlu
              (ccwAngle_exteriorRefAngle_mem_Ioo poly C hconv hC hyH)).2.mpr ⟨hl, hu⟩⟩
      calc volume (closedVertexSection poly C hconv hC r ∩ openSector C θ φ)
          ≤ volume ((closedVertexSection poly C hconv hC r ∩ openSector C (θ₀ + l_r) (u_r - l_r)) ∪
              (closedRay C (θ₀ + l_r) ∪ closedRay C (θ₀ + u_r))) := measure_mono hsub
        _ ≤ volume (closedVertexSection poly C hconv hC r ∩ openSector C (θ₀ + l_r) (u_r - l_r)) +
              (volume (closedRay C (θ₀ + l_r)) + volume (closedRay C (θ₀ + u_r))) :=
            (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
        _ = volume (closedVertexSection poly C hconv hC r ∩
              openSector C (θ₀ + l_r) (u_r - l_r)) := by
            rw [volume_closedRay_eq_zero, volume_closedRay_eq_zero, add_zero, add_zero]
    · obtain ⟨p, q, hp0, hq0, hy_eq⟩ := mem_openSector_iff.mp hy
      rw [add_assoc, add_sub_cancel] at hy_eq
      have hluπ : u_r - l_r < π := by linarith [hb.1.1, hal, hub, hb.2.1.2]
      have hlθ : θ - θ₀ ≤ l_r := le_max_right _ _
      have huθ : u_r ≤ θ - θ₀ + φ := min_le_right _ _
      rw [mem_openSector_iff_areaForm hφ0 hφπ, hy_eq]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        areaForm_unitDir_unitDir]
      have hs1 : 0 ≤ Real.sin ((θ₀ + l_r) - θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hs2 : 0 < Real.sin ((θ₀ + u_r) - θ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hs3 : 0 < Real.sin (θ + φ - (θ₀ + l_r)) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hs4 : 0 ≤ Real.sin (θ + φ - (θ₀ + u_r)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨hal, hlu, hub, ?_⟩
  rw [interArea_def, measureReal_def, hvol_eq, ← measureReal_def, ← interArea_def]
  exact interArea_closedVertexSection_subsector poly C hconv hC r hal hlu hub

/-- **Complete analytical form of `eq:Func_whole` (`archive.tex:1115-1140`)**: on every open cell
`Ioo b[a] b[a + 1]` of `sortedLMRBreakpoints poly C hconv hC φ`, either `interArea = 0` or there
exist cell-constant endpoints `j ≤ i` such that `interArea (poly.hull ℝ) C θ φ` equals the explicit
sum of `twoSectorAreaFormula` terms (for `i` and, when `j < i`, for `j`) plus the cell-constant
middle area `∑ k ∈ Finset.Ioo j i, volume.real (S k)`. Moreover, when `j < i`, the left endpoint
`θ₀ + l_i = θ₀ + a_i` and right endpoint `θ₀ + u_j = θ₀ + b_j` stay constant on the entire cell. -/
theorem eq_Func_whole_analytical {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (C : EuclideanSpace ℝ (Fin 2)) (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hC : C ∉ poly.hull ℝ) {φ : ℝ} (hφ0 : 0 < φ) (hφπ : φ < π) {a : ℕ}
    (ha : a + 1 < (sortedLMRBreakpoints poly C hconv hC φ).length) :
    let θ₀ := exteriorRefAngle poly C hconv hC
    let ang := sortedVertexAngles poly C hconv hC
    let S := closedVertexSection poly C hconv hC
    let b := sortedLMRBreakpoints poly C hconv hC φ
    let cell := Ioo (b[a]'(Nat.lt_of_succ_lt ha)) (b[a + 1]'ha)
    (∀ θ ∈ cell, hitIndices S (poly.hull ℝ ∩ openSector C θ φ) = ∅ ∧
        interArea (poly.hull ℝ) C θ φ = 0) ∨
      ∃ j i : Fin (ang.length - 1), j ≤ i ∧
        ∀ θ ∈ cell,
          let a_i := ang[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))
          let b_i := ang[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt)
          let l_i := max a_i (θ - θ₀)
          let u_i := min b_i (θ - θ₀ + φ)
          let a_j := ang[j.1]'(lt_of_lt_of_le j.isLt (Nat.sub_le _ 1))
          let b_j := ang[j.1 + 1]'(Nat.add_lt_of_lt_sub j.isLt)
          let l_j := max a_j (θ - θ₀)
          let u_j := min b_j (θ - θ₀ + φ)
          let e_li := sectionLowerEdge poly C hconv hC i
          let e_ui := sectionUpperEdge poly C hconv hC i
          let e_lj := sectionLowerEdge poly C hconv hC j
          let e_uj := sectionUpperEdge poly C hconv hC j
          (j < i → l_i = a_i ∧ u_j = b_j) ∧
          interArea (poly.hull ℝ) C θ φ =
            twoSectorAreaFormula (edgeNormalDist poly C e_ui ^ 2)
                (edgeNormalDist poly C e_li ^ 2) (edgeAngle poly e_ui) (edgeAngle poly e_li)
                (θ₀ + l_i) (u_i - l_i) +
              (if j < i then
                twoSectorAreaFormula (edgeNormalDist poly C e_uj ^ 2)
                  (edgeNormalDist poly C e_lj ^ 2) (edgeAngle poly e_uj) (edgeAngle poly e_lj)
                  (θ₀ + l_j) (u_j - l_j)
              else 0) +
              (if j < i then ∑ k ∈ Finset.Ioo j i, volume.real (S k) else 0) := by
  intro θ₀ ang S b cell
  rcases eq_Func_whole_piecewise poly C hconv hC hφ0 hφπ ha with h0 | ⟨j, i, hji, hpos⟩
  · exact Or.inl h0
  · refine Or.inr ⟨j, i, hji, fun θ hθ ↦ ?_⟩
    obtain ⟨hH, hmin, hmax, _, heq⟩ := hpos θ hθ
    have hθI := (open_cell_breakpoint_split poly C hconv hC hφ0 hφπ ha hθ).1
    have hiH : i ∈ hitIndices S (poly.hull ℝ ∩ openSector C θ φ) :=
      hmax ▸ Finset.max'_mem _ hH
    have hjH : j ∈ hitIndices S (poly.hull ℝ ∩ openSector C θ φ) :=
      hmin ▸ Finset.min'_mem _ hH
    have hAi := (interArea_closedVertexSection_eq_twoSectorAreaFormula poly C hconv hC hφ0 hφπ
      hθI hiH).2.2.2
    have hAj := (interArea_closedVertexSection_eq_twoSectorAreaFormula poly C hconv hC hφ0 hφπ
      hθI hjH).2.2.2
    refine ⟨fun hji_lt ↦ ?_, ?_⟩
    · obtain ⟨x_j, hx_jS, hx_jH, hx_jO⟩ := mem_hitIndices_iff.mp hjH
      obtain ⟨x_i, hx_iS, hx_iH, hx_iO⟩ := mem_hitIndices_iff.mp hiH
      have ho_j := (mem_openSector_iff_mem_Ioo_exteriorRefAngle poly C hconv hC hφ0 hφπ hθI
        hx_jH).mp hx_jO
      have ho_i := (mem_openSector_iff_mem_Ioo_exteriorRefAngle poly C hconv hC hφ0 hφπ hθI
        hx_iH).mp hx_iO
      have hccw_j := mem_closedVertexSection_ccw hx_jS
      have hccw_i := mem_closedVertexSection_ccw hx_iS
      have hbj_ai : ang[j.1 + 1]'(Nat.add_lt_of_lt_sub j.isLt) ≤
          ang[i.1]'(lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)) :=
        ((sortedLT_sortedVertexAngles poly C hconv hC).getElem_le_getElem_iff
          (hi := Nat.add_lt_of_lt_sub j.isLt)
          (hj := lt_of_lt_of_le i.isLt (Nat.sub_le _ 1))).mpr hji_lt
      exact ⟨max_eq_left (by linarith [ho_j.1, hccw_j.2, hbj_ai]),
        min_eq_left (by linarith [hbj_ai, hccw_i.1, ho_i.2])⟩
    · rw [heq, hAi]
      split_ifs with hji_lt
      · rw [hAj]
      · rfl

end SubsectorAndGlobalFormula

end Papers.arxiv_2309_15573
