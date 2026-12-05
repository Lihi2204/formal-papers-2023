/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19569.PolytopeTriangulation

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Conic Hulls, Minkowski Polytope Gauges, Facet Functionals, and Simplex Coordinates

Develops conic hulls (`coneOver`), Minkowski polytope gauges and distances (`polytopeGauge`,
`polytopeDist`), facet cone coverings (`exists_isFacet_mem_coneOver`,
`eq_biUnion_coneOver_facets`), canonical facet functionals (`facetFunctional`), face-cone
intersection laws (`coneOver_inter_coneOver_of_isFace_ne`,
`coneOver_inter_coneOver_of_subset_isFacet`), and facet-simplex coordinate bases (`simplexBasis`,
`simplexCoord`, `polytopeDist_eq_sum_simplexCoord`).

## Main declarations

- `coneOver`, `polytopeGauge`, `polytopeDist`, `polytopeDist_le_iff`, `polytopeDist_add_le`
- `finite_facets_of_isModuleTopology`, `exists_isFacet_mem_coneOver`,
  `eq_biUnion_coneOver_facets`, `facetFunctional`, `exists_isFacet_superset_of_isModuleTopology`,
  `coneOver_inter_coneOver_of_isFace_ne`, `coneOver_inter_coneOver_of_subset_isFacet`
- `simplexBasis`, `simplexCoord`, `mem_coneOver_simplex_iff`, `mem_coneOver_isFace_iff`,
  `polytopeDist_eq_sum_simplexCoord`

## Source correspondence

- `bound_v12.tex` Section 3.4 Definition 3.10(2) (lines 637–643), Section 4.3 Definition 4.12
  (lines 1584–1588), and Definition 4.17 (`\label{defi:M}`, lines 1893–1935):
  `polytopeGauge`, `polytopeDist`, `coneOver`, `facetFunctional`, `simplexBasis`, `simplexCoord`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19569

open Set Finset Filter Topology Convex
open scoped BigOperators Pointwise NNReal ENNReal Polynomial RealInnerProductSpace

/-! ### 3. Conic Hull `coneOver`, Polytope Gauge, Facet Functionals, and Simplex Coordinates -/

section ConeAndGaugeModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **conic hull** $\mathbb{R}_{\ge 0} S$ of a subset $S \subseteq E$, defined as the
$\mathbb{R}_{\ge 0}$-submodule spanned by $S$. -/
def coneOver (S : Set E) : Set E := (Submodule.span ℝ≥0 S : Set E)

theorem coneOver_def (S : Set E) : coneOver S = (Submodule.span ℝ≥0 S : Set E) := rfl

@[simp, grind =]
theorem coneOver_empty : coneOver (∅ : Set E) = {0} := by
  rw [coneOver_def, Submodule.span_empty, Submodule.bot_coe]

/-- Zero always belongs to `coneOver S`. -/
@[simp]
theorem zero_mem_coneOver (S : Set E) : (0 : E) ∈ coneOver S :=
  (Submodule.span ℝ≥0 S).zero_mem

/-- Every element of $S$ belongs to `coneOver S`. -/
theorem subset_coneOver (S : Set E) : S ⊆ coneOver S :=
  Submodule.subset_span

/-- `coneOver` is monotone under set inclusion. -/
theorem coneOver_mono {S T : Set E} (h : S ⊆ T) : coneOver S ⊆ coneOver T :=
  Submodule.span_mono h

/-- `coneOver S` is closed under addition. -/
theorem add_mem_coneOver {S : Set E} {x y : E} (hx : x ∈ coneOver S) (hy : y ∈ coneOver S) :
    x + y ∈ coneOver S :=
  (Submodule.span ℝ≥0 S).add_mem hx hy

/-- `coneOver S` is closed under multiplication by nonnegative real scalars. -/
theorem smul_mem_coneOver {S : Set E} {t : ℝ} (ht : 0 ≤ t) {x : E} (hx : x ∈ coneOver S) :
    t • x ∈ coneOver S :=
  (Submodule.span ℝ≥0 S).smul_mem ⟨t, ht⟩ hx

/-- For a nonempty convex set $S$, `z ∈ coneOver S` iff `z = t • x` for some `t ≥ 0` and `x ∈ S`. -/
theorem mem_coneOver_iff {S : Set E} (hSne : S.Nonempty) (hSconv : Convex ℝ S) {z : E} :
    z ∈ coneOver S ↔ ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ S, z = t • x := by
  refine ⟨fun hz ↦ ?_, fun ⟨t, ht, x, hx, hzx⟩ ↦ hzx ▸ smul_mem_coneOver ht (subset_coneOver S hx)⟩
  rw [coneOver_def] at hz
  refine Submodule.span_induction
    (p := fun w _ ↦ ∃ t : ℝ, 0 ≤ t ∧ ∃ x ∈ S, w = t • x)
    (fun x hx ↦ ⟨1, zero_le_one, x, hx, (one_smul ℝ x).symm⟩)
    (let ⟨x₀, hx₀⟩ := hSne; ⟨0, le_rfl, x₀, hx₀, (zero_smul ℝ x₀).symm⟩)
    (fun w₁ w₂ _ _ ⟨t₁, ht₁, x₁, hx₁, hw₁⟩ ⟨t₂, ht₂, x₂, hx₂, hw₂⟩ ↦ ?_)
    (fun (c : ℝ≥0) w _ ⟨t, ht, x, hx, hw⟩ ↦
      ⟨(c : ℝ) * t, mul_nonneg c.2 ht, x, hx, by rw [hw, NNReal.smul_def, smul_smul]⟩) hz
  subst hw₁ hw₂
  by_cases hsum : t₁ + t₂ = 0
  · have ht₁0 : t₁ = 0 := by linarith
    have ht₂0 : t₂ = 0 := by linarith
    exact ⟨0, le_rfl, x₁, hx₁, by simp [ht₁0, ht₂0]⟩
  · have hpos : 0 < t₁ + t₂ := lt_of_le_of_ne (add_nonneg ht₁ ht₂) (Ne.symm hsum)
    refine ⟨t₁ + t₂, hpos.le, (t₁ / (t₁ + t₂)) • x₁ + (t₂ / (t₁ + t₂)) • x₂,
      hSconv hx₁ hx₂ (div_nonneg ht₁ hpos.le) (div_nonneg ht₂ hpos.le)
        (by rw [← add_div, div_self hpos.ne']), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']

/-- The **Minkowski polytope gauge** $d_Q(y) := \inf\{t \in \mathbb{R}_{\ge 0} \mid y \in t Q\}
\in \mathbb{R}_{\ge 0} \cup \{\infty\}$. -/
noncomputable def polytopeGauge (Q : Set E) (y : E) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : y ∈ (t : ℝ) • Q), (t : ℝ≥0∞)

theorem polytopeGauge_def (Q : Set E) (y : E) :
    polytopeGauge Q y = ⨅ (t : ℝ≥0) (_ : y ∈ (t : ℝ) • Q), (t : ℝ≥0∞) := rfl

/-- Real-valued **polytope distance** `polytopeDist Q y = (polytopeGauge Q y).toReal`. -/
noncomputable def polytopeDist (Q : Set E) (y : E) : ℝ :=
  (polytopeGauge Q y).toReal

theorem polytopeDist_def (Q : Set E) (y : E) :
    polytopeDist Q y = (polytopeGauge Q y).toReal := rfl

/-- Whenever `polytopeGauge Q y < ⊤`, `ENNReal.ofReal (polytopeDist Q y)` recovers
`polytopeGauge Q y`. -/
theorem ofReal_polytopeDist {Q : Set E} {y : E} (h : polytopeGauge Q y < ⊤) :
    ENNReal.ofReal (polytopeDist Q y) = polytopeGauge Q y :=
  ENNReal.ofReal_toReal h.ne

/-- `polytopeDist Q y` is always nonnegative. -/
theorem polytopeDist_nonneg (Q : Set E) (y : E) : 0 ≤ polytopeDist Q y :=
  ENNReal.toReal_nonneg

end ConeAndGaugeModule

section OriginInteriorPolytope

private lemma coneOver_image_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (S : Set E) :
    e '' coneOver S = coneOver (e '' S) := by
  have h := Submodule.map_span (e.toLinearMap.restrictScalars ℝ≥0) S
  ext y
  have hmem := SetLike.ext_iff.mp h y
  simpa [coneOver_def] using hmem

private lemma polytopeGauge_image_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (Q : Set E) (y : E) :
    polytopeGauge (e '' Q) (e y) = polytopeGauge Q y := by
  rw [polytopeGauge_def, polytopeGauge_def]
  refine iInf_congr fun t ↦ ?_
  have hiff : (e y ∈ (t : ℝ) • ((e : E → F) '' Q)) ↔ (y ∈ (t : ℝ) • Q) := by
    simp only [Set.mem_smul_set, Set.mem_image]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, htx⟩ ↦ ⟨x, hx, e.injective (by simpa [map_smul] using htx)⟩,
      fun ⟨x, hx, htx⟩ ↦ ⟨e x, ⟨x, hx, rfl⟩, by simpa [map_smul] using congrArg e htx⟩⟩
  by_cases hy : y ∈ (t : ℝ) • Q
  · simp [hiff.mpr hy, hy]
  · simp [mt hiff.mp hy, hy]

private lemma polytopeDist_image_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (Q : Set E) (y : E) :
    polytopeDist (e '' Q) (e y) = polytopeDist Q y := by
  rw [polytopeDist_def, polytopeDist_def, polytopeGauge_image_linearEquiv]

private lemma vectorSpan_eq_top_of_zero_mem_interior_euclidean {n : ℕ}
    {P' : Set (EuclideanSpace ℝ (Fin n))} (h0' : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior P') :
    vectorSpan ℝ P' = ⊤ := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0'
  rw [eq_top_iff]; intro v _
  let t : ℝ := r / (2 * (‖v‖ + 1))
  have ht : 0 < t := div_pos hr_pos (by positivity)
  have hm : t • v ∈ P' := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hsub : t • v ∈ vectorSpan ℝ P' := by
    simpa using vsub_mem_vectorSpan ℝ hm (interior_subset h0')
  have hsmul := (vectorSpan ℝ P').smul_mem t⁻¹ hsub
  rwa [inv_smul_smul₀ ht.ne'] at hsmul

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsModuleTopology ℝ E] [FiniteDimensional ℝ E]

/-- If `0 ∈ interior P` in a finite-dimensional real module-topology space `E`, then
`affineDim P = Module.finrank ℝ E`. -/
theorem affineDim_eq_finrank_of_zero_mem_interior {P : Set E}
    (h0 : (0 : E) ∈ interior P) : affineDim P = Module.finrank ℝ E := by
  let e := moduleTopologyEquivEuclidean E
  have h0' := continuousLinearEquiv_zero_mem_interior e h0
  have htop := vectorSpan_eq_top_of_zero_mem_interior_euclidean h0'
  have h1 := affineDim_image_affineEquiv e.toLinearEquiv.toAffineEquiv P
  have himg : ((e.toLinearEquiv.toAffineEquiv : E → _) '' P) = (e : E → _) '' P := rfl
  rw [himg, affineDim_def, htop, finrank_top, finrank_euclideanSpace_fin] at h1
  exact h1.symm

/-- If $0 \in \mathrm{int}(P)$, then `polytopeGauge P y < ⊤` for every $y \in E$. -/
theorem polytopeGauge_lt_top {P : Set E} (h0 : (0 : E) ∈ interior P)
    (y : E) : polytopeGauge P y < ⊤ := by
  let e := moduleTopologyEquivEuclidean E
  rw [← polytopeGauge_image_linearEquiv e.toLinearEquiv]
  have h0' := continuousLinearEquiv_zero_mem_interior e h0
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0'
  let t : ℝ≥0 := ⟨2 * (‖e y‖ + 1) / r, div_nonneg (by positivity) hr_pos.le⟩
  have ht_pos : 0 < (t : ℝ) := div_pos (by positivity) hr_pos
  have hmem : (t : ℝ)⁻¹ • e y ∈ (e : E → _) '' P := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    change (2 * (‖e y‖ + 1) / r)⁻¹ * ‖e y‖ < r
    rw [inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖e y‖ + 1))]
    nlinarith [norm_nonneg (e y)]
  have hy_mem : e y ∈ (t : ℝ) • ((e : E → _) '' P) :=
    (Set.mem_smul_set_iff_inv_smul_mem₀ ht_pos.ne' _ (e y)).mpr hmem
  exact lt_of_le_of_lt (iInf₂_le t hy_mem) ENNReal.coe_lt_top

/-- For a polytope $P$ with $0 \in \mathrm{int}(P)$, the infimum in `polytopeDist P y` is attained:
`y ∈ polytopeDist P y • P`. -/
theorem mem_smul_of_polytopeDist {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (y : E) : y ∈ polytopeDist P y • P := by
  let e := moduleTopologyEquivEuclidean E
  let P' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := (e : E → _) '' P
  have hP' : IsPolytope P' := hP.image_linearMap e.toLinearMap
  have h0P : (0 : E) ∈ P := interior_subset h0
  have h0P' : (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∈ P' := ⟨0, h0P, map_zero e⟩
  suffices hmem' : e y ∈ polytopeDist P' (e y) • P' by
    have heq_dist : polytopeDist P' (e y) = polytopeDist P y :=
      polytopeDist_image_linearEquiv e.toLinearEquiv P y
    rw [heq_dist, Set.mem_smul_set] at hmem'
    obtain ⟨_, ⟨x, hxP, rfl⟩, hzx⟩ := hmem'
    exact Set.mem_smul_set.mpr ⟨x, hxP, e.injective (by simpa [map_smul] using hzx)⟩
  set d := polytopeDist P' (e y)
  have hd_nn : 0 ≤ d := polytopeDist_nonneg P' (e y)
  have hlt_top : polytopeGauge P' (e y) < ⊤ := by
    have heq_g : polytopeGauge P' (e y) = polytopeGauge P y :=
      polytopeGauge_image_linearEquiv e.toLinearEquiv P y
    rw [heq_g]; exact polytopeGauge_lt_top h0 y
  have hofReal : ENNReal.ofReal d = polytopeGauge P' (e y) := ofReal_polytopeDist hlt_top
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := 0).mp hP'.isCompact.isBounded
  have hex_lt (n : ℕ) : ∃ t : ℝ≥0, e y ∈ (t : ℝ) • P' ∧ (t : ℝ) < d + ((n : ℝ) + 1)⁻¹ := by
    have hpos_rhs : 0 ≤ d + ((n : ℝ) + 1)⁻¹ := add_nonneg hd_nn (by positivity)
    have hlt : polytopeGauge P' (e y) < ENNReal.ofReal (d + ((n : ℝ) + 1)⁻¹) := by
      rw [← hofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_add_of_le_of_pos hd_nn (by positivity))).mpr
        (lt_add_of_pos_right d (by positivity))
    rw [polytopeGauge_def, iInf_lt_iff] at hlt
    obtain ⟨t, hy_t, ht_lt⟩ := by simpa only [iInf_lt_iff] using hlt
    have ht_lt' : ENNReal.ofReal (t : ℝ) < ENNReal.ofReal (d + ((n : ℝ) + 1)⁻¹) := by
      rwa [ENNReal.ofReal_coe_nnreal]
    exact ⟨t, hy_t, (ENNReal.ofReal_lt_ofReal_iff (lt_add_of_le_of_pos hd_nn (by positivity))).mp
      ht_lt'⟩
  rcases hd_nn.eq_or_lt with hd0 | hd_pos
  · rw [← hd0]
    have hy0 : e y = 0 := by
      by_contra hne0
      have hnorm : 0 < ‖e y‖ := norm_pos_iff.mpr hne0
      let R' : ℝ := max R 1
      have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      obtain ⟨N, hN⟩ := exists_nat_gt (R' / ‖e y‖)
      obtain ⟨t, hmem_t, ht_lt⟩ := hex_lt N
      obtain ⟨p, hpP', htp⟩ := Set.mem_smul_set.mp hmem_t
      rw [← hd0, zero_add] at ht_lt
      have hp_norm : ‖p‖ ≤ R' :=
        (by simpa [dist_zero_right] using hR hpP' : ‖p‖ ≤ R).trans (le_max_left R 1)
      have hy_le : ‖e y‖ ≤ (t : ℝ) * R' := by
        have hns : ‖(t : ℝ) • p‖ = (t : ℝ) * ‖p‖ := by
          rw [norm_smul]; exact congrArg (· * ‖p‖) (Real.norm_of_nonneg t.2)
        rw [← htp, hns]
        exact mul_le_mul_of_nonneg_left hp_norm t.2
      have ht_inv : (t : ℝ) * R' < ((N : ℝ) + 1)⁻¹ * R' :=
        mul_lt_mul_of_pos_right ht_lt hR'_pos
      have hN' : ((N : ℝ) + 1)⁻¹ * R' < ‖e y‖ := by
        rw [inv_mul_lt_iff₀ (by positivity)]
        have hN_mul : R' < (N : ℝ) * ‖e y‖ := (div_lt_iff₀ hnorm).mp hN
        nlinarith
      linarith
    exact Set.mem_smul_set.mpr ⟨0, h0P', by rw [zero_smul, hy0]⟩
  · choose tn hyn htn_lt using hex_lt
    have htn_ge (n : ℕ) : d ≤ (tn n : ℝ) := by
      have hle : ENNReal.ofReal d ≤ (tn n : ℝ≥0∞) := hofReal ▸ iInf₂_le (tn n) (hyn n)
      exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hle
    have htn_pos (n : ℕ) : 0 < (tn n : ℝ) := lt_of_lt_of_le hd_pos (htn_ge n)
    have h_upper_tend : Tendsto (fun n : ℕ ↦ d + ((n : ℝ) + 1)⁻¹) atTop (𝓝 d) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1' : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div] using h1
      simpa only [add_zero] using tendsto_const_nhds.add h1'
    have htn_tend : Tendsto (fun n : ℕ ↦ (tn n : ℝ)) atTop (𝓝 d) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper_tend
        htn_ge fun n ↦ (htn_lt n).le
    have hseq_mem (n : ℕ) : (tn n : ℝ)⁻¹ • e y ∈ P' :=
      (Set.mem_smul_set_iff_inv_smul_mem₀ (htn_pos n).ne' P' (e y)).mp (hyn n)
    have hseq_tend : Tendsto (fun n : ℕ ↦ (tn n : ℝ)⁻¹ • e y) atTop (𝓝 (d⁻¹ • e y)) :=
      (htn_tend.inv₀ hd_pos.ne').smul tendsto_const_nhds
    have hd_mem : d⁻¹ • e y ∈ P' := hP'.isCompact.isClosed.mem_of_tendsto hseq_tend
      (Eventually.of_forall hseq_mem)
    exact (Set.mem_smul_set_iff_inv_smul_mem₀ hd_pos.ne' P' (e y)).mpr hd_mem

/-- For $0 \le t$ and a polytope $P$ with $0 \in \mathrm{int}(P)$,
`polytopeDist P y ≤ t ↔ y ∈ t • P`. -/
theorem polytopeDist_le_iff {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    {y : E} {t : ℝ} (ht : 0 ≤ t) : polytopeDist P y ≤ t ↔ y ∈ t • P := by
  constructor
  · intro hle
    obtain ⟨p, hpP, hyp⟩ := Set.mem_smul_set.mp (mem_smul_of_polytopeDist hP h0 y)
    have hd_nn : 0 ≤ polytopeDist P y := polytopeDist_nonneg P y
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hd0 : polytopeDist P y = 0 := le_antisymm hle hd_nn
      exact Set.mem_smul_set.mpr ⟨0, interior_subset h0, by rw [zero_smul, ← hyp, hd0, zero_smul]⟩
    · refine Set.mem_smul_set.mpr ⟨(polytopeDist P y / t) • p +
          (1 - polytopeDist P y / t) • (0 : E),
        hP.convex hpP (interior_subset h0) (div_nonneg hd_nn ht_pos.le)
          (sub_nonneg.mpr ((div_le_one ht_pos).mpr hle)) (by ring), ?_⟩
      rw [smul_zero, add_zero, smul_smul, mul_div_cancel₀ _ ht_pos.ne', hyp]
  · intro hy
    let t_nn : ℝ≥0 := ⟨t, ht⟩
    have hle : polytopeGauge P y ≤ (t_nn : ℝ≥0∞) := iInf₂_le t_nn hy
    exact (ENNReal.toReal_le_toReal (polytopeGauge_lt_top h0 y).ne ENNReal.coe_ne_top).mpr hle

/-- At the origin, `polytopeDist P 0 = 0` when $0 \in \mathrm{int}(P)$. -/
theorem polytopeDist_zero {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    polytopeDist P 0 = 0 :=
  le_antisymm ((polytopeDist_le_iff hP h0 le_rfl).mpr ⟨0, interior_subset h0, zero_smul ℝ _⟩)
    (polytopeDist_nonneg P 0)

/-- Nonnegative homogeneity of `polytopeDist P`. -/
theorem polytopeDist_smul_of_nonneg {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    {c : ℝ} (hc : 0 ≤ c) (y : E) : polytopeDist P (c • y) = c * polytopeDist P y := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [polytopeDist_zero hP h0]
  · refine le_antisymm ?_ ?_
    · rw [polytopeDist_le_iff hP h0 (mul_nonneg hc_pos.le (polytopeDist_nonneg P y))]
      obtain ⟨p, hpP, hyp⟩ := Set.mem_smul_set.mp (mem_smul_of_polytopeDist hP h0 y)
      exact Set.mem_smul_set.mpr ⟨p, hpP, by rw [mul_smul, hyp]⟩
    · rw [← le_div_iff₀' hc_pos,
        polytopeDist_le_iff hP h0 (div_nonneg (polytopeDist_nonneg P (c • y)) hc_pos.le)]
      obtain ⟨p, hpP, hcp⟩ := Set.mem_smul_set.mp (mem_smul_of_polytopeDist hP h0 (c • y))
      refine Set.mem_smul_set.mpr ⟨p, hpP, ?_⟩
      have h1 := congrArg (c⁻¹ • ·) hcp
      simpa [smul_smul, inv_mul_cancel₀ hc_pos.ne', div_eq_inv_mul] using h1

/-- Subadditivity (triangle inequality) of `polytopeDist P`. -/
theorem polytopeDist_add_le {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (x y : E) : polytopeDist P (x + y) ≤ polytopeDist P x + polytopeDist P y := by
  set a := polytopeDist P x
  set b := polytopeDist P y
  have ha : 0 ≤ a := polytopeDist_nonneg P x
  have hb : 0 ≤ b := polytopeDist_nonneg P y
  rw [polytopeDist_le_iff hP h0 (add_nonneg ha hb)]
  obtain ⟨p, hpP, hxp⟩ := Set.mem_smul_set.mp (mem_smul_of_polytopeDist hP h0 x)
  obtain ⟨q, hqP, hyq⟩ := Set.mem_smul_set.mp (mem_smul_of_polytopeDist hP h0 y)
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    exact Set.mem_smul_set.mpr ⟨p, hpP, by
      change (a + b) • p = x + y
      rw [hab, zero_smul, ← hxp, ← hyq]
      rw [show polytopeDist P x = 0 from ha0, show polytopeDist P y = 0 from hb0]
      simp only [zero_smul, add_zero]⟩
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    refine Set.mem_smul_set.mpr ⟨(a / (a + b)) • p + (b / (a + b)) • q,
      hP.convex hpP hqP (div_nonneg ha hpos.le) (div_nonneg hb hpos.le)
        (by rw [← add_div, div_self hpos.ne']), ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne',
      hxp, hyq]

/-- Every convex polytope in a finite-dimensional real module-topology space has finitely many
facets. -/
theorem finite_facets_of_isModuleTopology {P : Set E} (hP : IsPolytope P) :
    {σ : Set E | IsFacet P σ}.Finite :=
  (finite_faces_of_isModuleTopology hP).subset fun _ h ↦ h.isFace

/-- If $0 \in \mathrm{int}(P)$ for a polytope $P$ and `1 ≤ Module.finrank ℝ E`, every vector
$y \in E$ lies in `coneOver σ` for some facet $\sigma$ of $P$. -/
theorem exists_isFacet_mem_coneOver {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hdim : 1 ≤ Module.finrank ℝ E) (y : E) : ∃ σ, IsFacet P σ ∧ y ∈ coneOver σ := by
  have : IsTopologicalAddGroup E := IsModuleTopology.isTopologicalAddGroup ℝ E
  let e := moduleTopologyEquivEuclidean E
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have : IsModuleTopology ℝ F := isModuleTopologyOfFiniteDimensional
  let P' : Set F := (e : E → F) '' P
  have hP' : IsPolytope P' := hP.image_linearMap e.toLinearMap
  have h0' : (0 : F) ∈ interior P' := continuousLinearEquiv_zero_mem_interior e h0
  obtain ⟨u, c, huc, hP'_eq⟩ := hP'.eq_iInter_facet_halfspace ⟨0, h0'⟩
  have hne_facets' : Nonempty {G : Set F // IsFacet P' G} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hP'_univ : P' = Set.univ := by rw [hP'_eq]; simp
    have hfin_pos : 0 < Module.finrank ℝ F := by rw [finrank_euclideanSpace_fin]; omega
    have : Nontrivial F := Module.nontrivial_of_finrank_pos hfin_pos
    exact not_isPolytope_univ (hP'_univ ▸ hP')
  by_cases hy0 : y = 0
  · obtain ⟨⟨G, hG⟩⟩ := hne_facets'
    have hσ : IsFacet P (e.symm '' G) := by
      have h := (isFacet_image_continuousAffineEquiv e.symm.toContinuousAffineEquiv P' G).mpr hG
      rwa [show (e.symm.toContinuousAffineEquiv : F → E) '' P' = P by ext; simp [P']] at h
    exact ⟨e.symm '' G, hσ, hy0 ▸ zero_mem_coneOver _⟩
  · have hey_ne : e y ≠ 0 := fun h ↦ hy0 (e.injective (h.trans (map_zero e).symm))
    set d := polytopeDist P' (e y)
    have hd_pos : 0 < d := by
      refine lt_of_le_of_ne (polytopeDist_nonneg P' (e y)) fun hd0 ↦ hey_ne ?_
      have hmem0 : e y ∈ (0 : ℝ) • P' := by
        have h1 := mem_smul_of_polytopeDist hP' h0' (e y)
        change e y ∈ d • P' at h1
        rwa [← hd0] at h1
      obtain ⟨p, _, hp0⟩ := Set.mem_smul_set.mp hmem0
      simpa using hp0.symm
    let z : F := d⁻¹ • e y
    have hzP' : z ∈ P' := (Set.mem_smul_set_iff_inv_smul_mem₀ hd_pos.ne' P' (e y)).mp
      (mem_smul_of_polytopeDist hP' h0' (e y))
    have hz_not_int : z ∉ interior P' := fun hz_int ↦ by
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
      have hz_ne : z ≠ 0 := smul_ne_zero (inv_ne_zero hd_pos.ne') hey_ne
      have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      let ε : ℝ := r / (2 * ‖z‖)
      have hε_pos : 0 < ε := div_pos hr_pos (by positivity)
      have h1ε_mem : (1 + ε) • z ∈ P' := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, show (1 + ε) • z - z = ε • z by module, norm_smul,
          Real.norm_of_nonneg hε_pos.le]
        dsimp [ε]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * ‖z‖)]
        have hr_le : r * ‖z‖ < r * (2 * ‖z‖) := by nlinarith
        exact hr_le
      have hey_mem : e y ∈ (d / (1 + ε)) • P' := Set.mem_smul_set.mpr ⟨(1 + ε) • z, h1ε_mem, by
        dsimp [z]
        rw [smul_smul, smul_smul, mul_assoc]
        have hmul : (d / (1 + ε)) * ((1 + ε) * d⁻¹) = 1 := by field_simp
        rw [hmul, one_smul]⟩
      have hd_le : d ≤ d / (1 + ε) :=
        (polytopeDist_le_iff hP' h0' (div_nonneg hd_pos.le (by positivity))).mpr hey_mem
      have : d * (1 + ε) ≤ d := (le_div_iff₀ (by positivity)).mp hd_le
      linarith [mul_pos hd_pos hε_pos]
    have hex_active : ∃ G : {G : Set F // IsFacet P' G}, ⟪z, u G⟫ = c G := by
      by_contra hnone; push Not at hnone
      have _ : Finite {G : Set F // IsFacet P' G} := hP'.finite_facets
      let U_open : Set F := ⋂ G : {G : Set F // IsFacet P' G}, {x : F | ⟪x, u G⟫ < c G}
      have hU_isOpen : IsOpen U_open := isOpen_iInter_of_finite fun G ↦
        isOpen_lt (continuous_id.inner continuous_const) continuous_const
      have hzU : z ∈ U_open := Set.mem_iInter.mpr fun G ↦ lt_of_le_of_ne
        (by rw [hP'_eq] at hzP'; exact Set.mem_iInter.mp hzP' G) (hnone G)
      have hU_sub : U_open ⊆ P' := fun x hx ↦ by
        rw [hP'_eq]
        refine Set.mem_iInter.mpr fun G ↦ ?_
        have hlt : ⟪x, u G⟫ < c G := Set.mem_iInter.mp hx G
        exact hlt.le
      exact hz_not_int (interior_maximal hU_sub hU_isOpen hzU)
    obtain ⟨G, hGz⟩ := hex_active
    have hzG : z ∈ G.1 := by
      rw [(huc G).2.2.1, mem_supportFaceSet_iff]
      refine ⟨hzP', fun w hwP' ↦ ?_⟩
      rw [hGz]; rw [hP'_eq] at hwP'; exact Set.mem_iInter.mp hwP' G
    have hey_cone : e y ∈ coneOver G.1 := by
      have : e y = d • z := by simp [z, smul_smul, mul_inv_cancel₀ hd_pos.ne']
      rw [this]
      exact smul_mem_coneOver hd_pos.le (subset_coneOver _ hzG)
    refine ⟨e.symm '' G.1, ?_, ?_⟩
    · have h := (isFacet_image_continuousAffineEquiv e.symm.toContinuousAffineEquiv P' G.1).mpr G.2
      rwa [show (e.symm.toContinuousAffineEquiv : F → E) '' P' = P by ext; simp [P']] at h
    · have hcone_eq := coneOver_image_linearEquiv e.symm.toLinearEquiv G.1
      change (e.symm : F → E) '' coneOver G.1 = coneOver (e.symm '' G.1) at hcone_eq
      rw [← hcone_eq]
      exact ⟨e y, hey_cone, e.symm_apply_apply y⟩

/-- When $0 \in \mathrm{int}(P)$ and `1 ≤ Module.finrank ℝ E`, the set of facets of $P$ is
nonempty. -/
theorem nonempty_facets_of_zero_mem_interior {P : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hdim : 1 ≤ Module.finrank ℝ E) :
    {σ : Set E | IsFacet P σ}.Nonempty := by
  obtain ⟨σ, hσ, -⟩ := exists_isFacet_mem_coneOver hP h0 hdim 0
  exact ⟨σ, hσ⟩

/-- When $0 \in \mathrm{int}(P)$ and `1 ≤ Module.finrank ℝ E`, the cones over the facets of $P$
cover the whole space $E$. -/
theorem eq_biUnion_coneOver_facets {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hdim : 1 ≤ Module.finrank ℝ E) :
    (Set.univ : Set E) = ⋃ σ ∈ {σ : Set E | IsFacet P σ}, coneOver σ :=
  Set.Subset.antisymm (fun y _ ↦ by
    obtain ⟨σ, hσ, hy⟩ := exists_isFacet_mem_coneOver hP h0 hdim y
    exact Set.mem_iUnion₂.mpr ⟨σ, hσ, hy⟩) (Set.subset_univ _)

/-- For a polytope $P$ with $0 \in \mathrm{int}(P)$ and any facet $\sigma$ of $P$, there exists a
unique linear functional $\varphi \colon E \to_{\mathbb{R}} \mathbb{R}$ such that
`affineSpan ℝ σ = {x | φ x = 1}`, `P ⊆ {x | φ x ≤ 1}`, and `σ = {x ∈ P | φ x = 1}`. -/
theorem existsUnique_facetFunctional {P σ : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (hσ : IsFacet P σ) :
    ∃! φ : E →ₗ[ℝ] ℝ, (affineSpan ℝ σ : Set E) = {x : E | φ x = 1} ∧
      P ⊆ {x : E | φ x ≤ 1} ∧ σ = {x ∈ P | φ x = 1} := by
  have : IsTopologicalAddGroup E := IsModuleTopology.isTopologicalAddGroup ℝ E
  let e := moduleTopologyEquivEuclidean E
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let P' : Set F := (e : E → F) '' P
  let σ' : Set F := (e : E → F) '' σ
  have hP' : IsPolytope P' := hP.image_linearMap e.toLinearMap
  have h0' : (0 : F) ∈ interior P' := continuousLinearEquiv_zero_mem_interior e h0
  have hσ' : IsFacet P' σ' :=
    (isFacet_image_continuousAffineEquiv e.toContinuousAffineEquiv P σ).mpr hσ
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hP'.existsUnique_unit_normal_of_isFacet ⟨0, h0'⟩ hσ'
  have hsupp := (hP'.normalCone_eq_ray_and_supportFaceSet_of_isFacet ⟨0, h0'⟩ hσ' hu_norm hu_mem).1
  obtain ⟨x₀, hx₀σ⟩ := hσ.nonempty
  have hx₀σ' : e x₀ ∈ σ' := ⟨x₀, hx₀σ, rfl⟩
  let c : ℝ := ⟪e x₀, u⟫
  have hc_const (y : F) (hy : y ∈ σ') : ⟪y, u⟫ = c :=
    le_antisymm ((hu_mem hx₀σ').2 y (hσ'.isFace.subset hy))
      ((hu_mem hy).2 (e x₀) (hσ'.isFace.subset hx₀σ'))
  have hc_pos : 0 < c := by
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0'
    have hmem : (r / 2) • u ∈ P' := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        hu_norm, mul_one]
      exact half_lt_self hr_pos
    have hle : ⟪(r / 2) • u, u⟫ ≤ c := (hu_mem hx₀σ').2 _ hmem
    rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, hu_norm, mul_one, mul_one] at hle
    linarith
  let φ' : F →ₗ[ℝ] ℝ := c⁻¹ • (innerSL ℝ u).toLinearMap
  let φ : E →ₗ[ℝ] ℝ := φ'.comp e.toLinearMap
  have hφ_apply (x : E) : φ x = c⁻¹ * ⟪e x, u⟫ := by
    simp [φ, φ', real_inner_comm u]
  have hφ_P : P ⊆ {x : E | φ x ≤ 1} := fun x hxP ↦ by
    rw [Set.mem_ofPred_eq, hφ_apply, inv_mul_le_iff₀ hc_pos, mul_one]
    exact (hu_mem hx₀σ').2 (e x) ⟨x, hxP, rfl⟩
  have hφ_σ : σ = {x ∈ P | φ x = 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, hφ_apply]
    constructor
    · intro hxσ
      exact ⟨hσ.isFace.subset hxσ, by rw [hc_const (e x) ⟨x, hxσ, rfl⟩, inv_mul_cancel₀ hc_pos.ne']⟩
    · rintro ⟨hxP, hφx⟩
      have hinner : ⟪e x, u⟫ = c := by
        have := congrArg (c * ·) hφx
        rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, mul_one] at this
      have hex_σ' : e x ∈ σ' := by
        rw [hsupp, mem_supportFaceSet_iff]
        exact ⟨⟨x, hxP, rfl⟩, fun w hw ↦ hinner ▸ (hu_mem hx₀σ').2 w hw⟩
      obtain ⟨z, hzσ, hzx⟩ := hex_σ'
      exact e.injective hzx ▸ hzσ
  have hφ_ne : φ ≠ 0 := fun h0_map ↦ by
    have : φ x₀ = 1 := ((Set.ext_iff.mp hφ_σ x₀).mp hx₀σ).2
    simp [h0_map] at this
  have hdim_P : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
    rw [← affineDim_def, affineDim_eq_finrank_of_zero_mem_interior h0]
  have hspan_dir : (affineSpan ℝ σ).direction = LinearMap.ker φ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      change φ (a - b) = 0
      rw [map_sub, ((Set.ext_iff.mp hφ_σ a).mp ha).2, ((Set.ext_iff.mp hφ_σ b).mp hb).2, sub_self]
    · rw [direction_affineSpan]
      have h1 := hσ.finrank_vectorSpan
      have h2 := Module.Dual.finrank_ker_add_one_of_ne_zero hφ_ne
      omega
  have hφ_aff : (affineSpan ℝ σ : Set E) = {x : E | φ x = 1} := by
    have hx₀_1 : φ x₀ = 1 := ((Set.ext_iff.mp hφ_σ x₀).mp hx₀σ).2
    ext x
    constructor
    · intro hx
      have hsub : x - x₀ ∈ LinearMap.ker φ :=
        hspan_dir ▸ AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ σ hx₀σ)
      rw [LinearMap.mem_ker, map_sub] at hsub
      change φ x = 1; linarith
    · intro hx
      change φ x = 1 at hx
      have hsub : x -ᵥ x₀ ∈ (affineSpan ℝ σ).direction := by
        rw [hspan_dir, LinearMap.mem_ker, vsub_eq_sub, map_sub, hx, hx₀_1, sub_self]
      simpa [vsub_vadd] using
        AffineSubspace.vadd_mem_of_mem_direction hsub (subset_affineSpan ℝ σ hx₀σ)
  refine ⟨φ, ⟨hφ_aff, hφ_P, hφ_σ⟩, fun ψ ⟨hψ_aff, _, _⟩ ↦ ?_⟩
  have hset_eq : {x : E | ψ x = 1} = {x : E | φ x = 1} := hψ_aff.symm.trans hφ_aff
  have hx₀_ψ : ψ x₀ = 1 := by
    have : x₀ ∈ {x : E | ψ x = 1} := hψ_aff ▸ subset_affineSpan ℝ σ hx₀σ
    exact this
  have hx₀_φ : φ x₀ = 1 := ((Set.ext_iff.mp hφ_σ x₀).mp hx₀σ).2
  ext x
  have hker_mem : x - φ x • x₀ + x₀ ∈ {z : E | φ z = 1} := by
    simp [map_add, map_sub, map_smul, hx₀_φ]
  rw [← hset_eq] at hker_mem
  change ψ (x - φ x • x₀ + x₀) = 1 at hker_mem
  simp only [map_add, map_sub, map_smul, hx₀_ψ, smul_eq_mul, mul_one] at hker_mem
  linarith

/-- Canonical linear functional $\varphi_\sigma \colon E \to_{\mathbb{R}} \mathbb{R}$ cutting out a
facet $\sigma$ of an origin-interior polytope $P$ as `{x ∈ P | φ x = 1}`. -/
noncomputable def facetFunctional (P : Set E) (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (σ : Set E) (hσ : IsFacet P σ) : E →ₗ[ℝ] ℝ :=
  (existsUnique_facetFunctional hP h0 hσ).choose

/-- `affineSpan ℝ σ` is the affine hyperplane `{x | facetFunctional ... x = 1}`. -/
theorem affineSpan_eq_of_facetFunctional {P : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) {σ : Set E} (hσ : IsFacet P σ) :
    (affineSpan ℝ σ : Set E) = {x : E | facetFunctional P hP h0 σ hσ x = 1} :=
  (existsUnique_facetFunctional hP h0 hσ).choose_spec.1.1

/-- `P` is contained in `{x | facetFunctional ... x ≤ 1}`. -/
theorem subset_le_one_of_facetFunctional {P : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) {σ : Set E} (hσ : IsFacet P σ) :
    P ⊆ {x : E | facetFunctional P hP h0 σ hσ x ≤ 1} :=
  (existsUnique_facetFunctional hP h0 hσ).choose_spec.1.2.1

/-- `σ` equals `{x ∈ P | facetFunctional ... x = 1}`. -/
theorem eq_inter_eq_one_of_facetFunctional {P : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) {σ : Set E} (hσ : IsFacet P σ) :
    σ = {x ∈ P | facetFunctional P hP h0 σ hσ x = 1} :=
  (existsUnique_facetFunctional hP h0 hσ).choose_spec.1.2.2

/-- `facetFunctional` evaluates to `1` at every point of $\sigma$. -/
theorem facetFunctional_apply_of_mem {P : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) {σ : Set E} (hσ : IsFacet P σ) {x : E} (hx : x ∈ σ) :
    facetFunctional P hP h0 σ hσ x = 1 :=
  ((Set.ext_iff.mp (eq_inter_eq_one_of_facetFunctional hP h0 hσ) x).mp hx).2

/-- Uniqueness of `facetFunctional` from its hyperplane equation `affineSpan ℝ σ = {x | ψ x = 1}`
(or full specification). -/
theorem facetFunctional_unique {P : Set E} (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    {σ : Set E} (hσ : IsFacet P σ) {ψ : E →ₗ[ℝ] ℝ}
    (hψ : (affineSpan ℝ σ : Set E) = {x : E | ψ x = 1} ∧
      P ⊆ {x : E | ψ x ≤ 1} ∧ σ = {x ∈ P | ψ x = 1}) :
    ψ = facetFunctional P hP h0 σ hσ :=
  (existsUnique_facetFunctional hP h0 hσ).choose_spec.2 ψ hψ

/-- The origin never lies in the affine span of a facet $\sigma$ when $0 \in \mathrm{int}(P)$. -/
theorem zero_notMem_affineSpan_of_isFacet {P σ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) : (0 : E) ∉ affineSpan ℝ σ := by
  intro hmem
  have hmem' : (0 : E) ∈ (affineSpan ℝ σ : Set E) := hmem
  rw [affineSpan_eq_of_facetFunctional hP h0 hσ, Set.mem_ofPred_eq, map_zero] at hmem'
  exact zero_ne_one hmem'

/-- Every point on a facet $\sigma$ of $P$ ($0 \in \mathrm{int}(P)$) has `polytopeDist P x = 1`. -/
theorem polytopeDist_eq_one_of_mem_isFacet {P σ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) {x : E} (hx : x ∈ σ) :
    polytopeDist P x = 1 := by
  refine le_antisymm ((polytopeDist_le_iff hP h0 zero_le_one).mpr
    ⟨x, hσ.isFace.subset hx, one_smul ℝ x⟩) ?_
  obtain ⟨p, hpP, hxp⟩ := Set.mem_smul_set.mp (mem_smul_of_polytopeDist hP h0 x)
  set d := polytopeDist P x
  have hd_nn : 0 ≤ d := polytopeDist_nonneg P x
  let φ := facetFunctional P hP h0 σ hσ
  have h1 : φ x = 1 := facetFunctional_apply_of_mem hP h0 hσ hx
  have hp_le : φ p ≤ 1 := subset_le_one_of_facetFunctional hP h0 hσ hpP
  rw [← hxp, map_smul, smul_eq_mul] at h1
  by_cases hp0 : φ p ≤ 0
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hd_nn hp0]
  · push Not at hp0; nlinarith

/-- Every nonempty proper face `F` of a polytope `P` in a finite-dimensional real
module-topology space is contained in some facet `σ` of `P`. -/
theorem exists_isFacet_superset_of_isModuleTopology {P F : Set E} (hP : IsPolytope P)
    (hF : IsFace P F) (hFne : F.Nonempty) (hFP : F ≠ P) :
    ∃ σ : Set E, IsFacet P σ ∧ F ⊆ σ := by
  have : IsTopologicalAddGroup E := IsModuleTopology.isTopologicalAddGroup ℝ E
  let e := moduleTopologyEquivEuclidean E
  have hPe : IsPolytope (e '' P) := hP.image_linearMap e.toLinearMap
  have hFe : IsFace (e '' P) (e '' F) := (isFace_image_continuousLinearEquiv e P F).mpr hF
  have hFPe : e '' F ≠ e '' P := fun hEq ↦ hFP (Set.image_injective.mpr e.injective hEq)
  obtain ⟨H, hH, hFH⟩ := exists_isFacet_superset hPe hFe (hFne.image e) hFPe
  refine ⟨e.symm '' H, ?_, fun x hx ↦ ⟨e x, hFH ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  have h := (isFacet_image_continuousAffineEquiv e.symm.toContinuousAffineEquiv (e '' P) H).mpr hH
  rwa [show (e.symm.toContinuousAffineEquiv : _ → E) '' (e '' P) = P by ext; simp] at h

/-- For any two proper faces $\tau_1, \tau_2$ of an origin-interior polytope $P$, the intersection
of their conic hulls equals the conic hull of their intersection:
`coneOver τ₁ ∩ coneOver τ₂ = coneOver (τ₁ ∩ τ₂)`. -/
theorem coneOver_inter_coneOver_of_isFace_ne {P τ₁ τ₂ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hτ₁ : IsFace P τ₁) (hne₁ : τ₁ ≠ P) (hτ₂ : IsFace P τ₂)
    (hne₂ : τ₂ ≠ P) : coneOver τ₁ ∩ coneOver τ₂ = coneOver (τ₁ ∩ τ₂) := by
  refine Set.Subset.antisymm ?_
    (Set.subset_inter (coneOver_mono Set.inter_subset_left) (coneOver_mono Set.inter_subset_right))
  rcases τ₁.eq_empty_or_nonempty with rfl | h1ne
  · simp
  rcases τ₂.eq_empty_or_nonempty with rfl | h2ne
  · simp
  obtain ⟨σ₁, hσ₁, hsub₁⟩ := exists_isFacet_superset_of_isModuleTopology hP hτ₁ h1ne hne₁
  obtain ⟨σ₂, hσ₂, hsub₂⟩ := exists_isFacet_superset_of_isModuleTopology hP hτ₂ h2ne hne₂
  rintro z ⟨hz₁, hz₂⟩
  by_cases hz0 : z = 0
  · exact hz0 ▸ zero_mem_coneOver _
  obtain ⟨t₁, ht₁, x₁, hx₁, hzx₁⟩ := (mem_coneOver_iff h1ne (hτ₁.convex hP.convex)).mp hz₁
  obtain ⟨t₂, ht₂, x₂, hx₂, hzx₂⟩ := (mem_coneOver_iff h2ne (hτ₂.convex hP.convex)).mp hz₂
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ fun h ↦ hz0 (by simp [hzx₁, ← h])
  have hd₁ : polytopeDist P z = t₁ := by
    rw [hzx₁, polytopeDist_smul_of_nonneg hP h0 ht₁,
      polytopeDist_eq_one_of_mem_isFacet hP h0 hσ₁ (hsub₁ hx₁), mul_one]
  have hd₂ : polytopeDist P z = t₂ := by
    rw [hzx₂, polytopeDist_smul_of_nonneg hP h0 ht₂,
      polytopeDist_eq_one_of_mem_isFacet hP h0 hσ₂ (hsub₂ hx₂), mul_one]
  have ht_eq : t₁ = t₂ := hd₁.symm.trans hd₂
  have hx_eq : x₁ = x₂ := by
    have h := hzx₁.symm.trans (ht_eq ▸ hzx₂)
    simpa [inv_smul_smul₀ ht₁_pos.ne'] using congrArg (t₁⁻¹ • ·) h
  rw [hzx₁]
  exact smul_mem_coneOver ht₁ (subset_coneOver _ ⟨hx₁, hx_eq ▸ hx₂⟩)

/-- For any convex subsets $S_1, S_2 \subseteq \sigma$ of a facet $\sigma$ of $P$
($0 \in \mathrm{int}(P)$), `coneOver S₁ ∩ coneOver S₂ = coneOver (S₁ ∩ S₂)`. -/
theorem coneOver_inter_coneOver_of_subset_isFacet {P σ S₁ S₂ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hS₁ : S₁ ⊆ σ) (hS₂ : S₂ ⊆ σ)
    (hc₁ : Convex ℝ S₁) (hc₂ : Convex ℝ S₂) :
    coneOver S₁ ∩ coneOver S₂ = coneOver (S₁ ∩ S₂) := by
  refine Set.Subset.antisymm ?_
    (Set.subset_inter (coneOver_mono Set.inter_subset_left) (coneOver_mono Set.inter_subset_right))
  rcases S₁.eq_empty_or_nonempty with rfl | h1ne
  · simp
  rcases S₂.eq_empty_or_nonempty with rfl | h2ne
  · simp
  rintro z ⟨hz₁, hz₂⟩
  by_cases hz0 : z = 0
  · exact hz0 ▸ zero_mem_coneOver _
  obtain ⟨t₁, ht₁, x₁, hx₁, hzx₁⟩ := (mem_coneOver_iff h1ne hc₁).mp hz₁
  obtain ⟨t₂, ht₂, x₂, hx₂, hzx₂⟩ := (mem_coneOver_iff h2ne hc₂).mp hz₂
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁ fun h ↦ hz0 (by simp [hzx₁, ← h])
  let φ := facetFunctional P hP h0 σ hσ
  have ht_eq : t₁ = t₂ := by
    have h1 := congrArg φ hzx₁
    have h2 := congrArg φ hzx₂
    rw [map_smul, smul_eq_mul, facetFunctional_apply_of_mem hP h0 hσ (hS₁ hx₁), mul_one] at h1
    rw [map_smul, smul_eq_mul, facetFunctional_apply_of_mem hP h0 hσ (hS₂ hx₂), mul_one] at h2
    exact h1.symm.trans h2
  have hx_eq : x₁ = x₂ := by
    have h := hzx₁.symm.trans (ht_eq ▸ hzx₂)
    simpa [inv_smul_smul₀ ht₁_pos.ne'] using congrArg (t₁⁻¹ • ·) h
  rw [hzx₁]
  exact smul_mem_coneOver ht₁ (subset_coneOver _ ⟨hx₁, hx_eq ▸ hx₂⟩)

/-! #### Facet-simplex $\mathbb{R}$-basis and coordinate projections -/

/-- Every affine $(\mathrm{dim}\,\sigma)$-simplex $\Delta$ for a facet $\sigma$ of an
origin-interior set $P$ has exactly `Module.finrank ℝ E` extreme points. -/
theorem ncard_extremePoints_of_facet_simplex {P σ Δ : Set E}
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) :
    (Δ.extremePoints ℝ).ncard = Module.finrank ℝ E := by
  have h1 := hΔ.ncard_extremePoints
  have h2 := hσ.2.2.2
  rw [affineDim_eq_finrank_of_zero_mem_interior h0] at h2
  omega

/-- The extreme points of an affine $(\mathrm{dim}\,\sigma)$-simplex $\Delta \subseteq \sigma$ in a
facet $\sigma$ of an origin-interior polytope $P$ are $\mathbb{R}$-linearly independent. -/
theorem linearIndependent_extremePoints_of_facet_simplex {P σ Δ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) :
    LinearIndependent ℝ ((↑) : Δ.extremePoints ℝ → E) := by
  let φ := facetFunctional P hP h0 σ hσ
  have hφ_one (v : Δ.extremePoints ℝ) : φ v.1 = 1 :=
    facetFunctional_apply_of_mem hP h0 hσ (hΔsub (extremePoints_subset v.2))
  rw [linearIndependent_iff']
  intro s w hsum i hi
  have hφ_sum : ∑ v ∈ s, w v = 0 := by
    have h0_apply := congrArg φ hsum
    simpa [map_sum, map_smul, hφ_one] using h0_apply
  exact hΔ.affineIndependent_extremePoints s w hφ_sum
    (by rwa [s.weightedVSub_eq_linear_combination hφ_sum]) i hi

/-- Canonical $\mathbb{R}$-basis of $E$ indexed by the extreme points of an affine
$(\mathrm{dim}\,\sigma)$-simplex $\Delta \subseteq \sigma$ in a facet $\sigma$ of $P$. -/
noncomputable def simplexBasis (P : Set E) {σ Δ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) :
    Module.Basis (Δ.extremePoints ℝ) ℝ E :=
  Module.Basis.mk (linearIndependent_extremePoints_of_facet_simplex hP h0 hσ hΔsub hΔ) <| by
    classical
    let _ : Fintype (Δ.extremePoints ℝ) := hΔ.extremePoints_finite.fintype
    have hcard : Fintype.card (Δ.extremePoints ℝ) = Module.finrank ℝ E := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact ncard_extremePoints_of_facet_simplex h0 hσ hΔ
    have hspan : Submodule.span ℝ (Set.range ((↑) : Δ.extremePoints ℝ → E)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq <| by
        rw [finrank_span_eq_card
          (linearIndependent_extremePoints_of_facet_simplex hP h0 hσ hΔsub hΔ), hcard]
    exact hspan.ge

@[simp, grind =]
theorem simplexBasis_apply (P : Set E) {σ Δ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (v : Δ.extremePoints ℝ) :
    simplexBasis P hP h0 hσ hΔsub hΔ v = v.1 :=
  Module.Basis.mk_apply _ _ v

/-- Coordinate functional $\mathrm{proj}_{\Delta, v} \colon E \to_{\mathbb{R}} \mathbb{R}$ dual to
vertex $v \in V(\Delta)$ in `simplexBasis`. -/
noncomputable def simplexCoord (P : Set E) {σ Δ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (v : Δ.extremePoints ℝ) : E →ₗ[ℝ] ℝ :=
  (simplexBasis P hP h0 hσ hΔsub hΔ).coord v

theorem simplexCoord_def (P : Set E) {σ Δ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (v : Δ.extremePoints ℝ) :
    simplexCoord P hP h0 hσ hΔsub hΔ v = (simplexBasis P hP h0 hσ hΔsub hΔ).coord v := rfl

/-- Evaluating `simplexCoord` at a simplex vertex `u` agrees with `(simplexBasis ...).repr`. -/
@[grind =]
theorem simplexCoord_apply_coe (P : Set E) {σ Δ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (v u : Δ.extremePoints ℝ) :
    simplexCoord P hP h0 hσ hΔsub hΔ v u.1 = (simplexBasis P hP h0 hσ hΔsub hΔ).repr u.1 v := rfl

@[simp]
theorem simplexCoord_self (P : Set E) {σ Δ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (v : Δ.extremePoints ℝ) :
    simplexCoord P hP h0 hσ hΔsub hΔ v v.1 = 1 := by
  rw [simplexCoord_def, Module.Basis.coord_apply, ← simplexBasis_apply P hP h0 hσ hΔsub hΔ v,
    Module.Basis.repr_self, Finsupp.single_eq_same]

theorem simplexCoord_eq_zero_of_ne (P : Set E) {σ Δ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) {v u : Δ.extremePoints ℝ} (hvu : v ≠ u) :
    simplexCoord P hP h0 hσ hΔsub hΔ v u.1 = 0 := by
  rw [simplexCoord_def, Module.Basis.coord_apply, ← simplexBasis_apply P hP h0 hσ hΔsub hΔ u,
    Module.Basis.repr_self, Finsupp.single_eq_of_ne hvu]

/-- Basis expansion `∑ v : Δ.extremePoints ℝ, simplexCoord ... v x • v.1 = x`. -/
theorem sum_simplexCoord_smul (P : Set E) {σ Δ : Set E} [Fintype (Δ.extremePoints ℝ)]
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (x : E) :
    ∑ v : Δ.extremePoints ℝ, simplexCoord P hP h0 hσ hΔsub hΔ v x • v.1 = x := by
  simpa [simplexCoord_def] using (simplexBasis P hP h0 hσ hΔsub hΔ).sum_repr x

/-- Uniqueness of coordinates in `simplexBasis`: if `∑ v, c v • v.1 = x`, then
`c v = simplexCoord ... v x`. -/
theorem eq_simplexCoord_of_sum_smul_eq (P : Set E) {σ Δ : Set E} [Fintype (Δ.extremePoints ℝ)]
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) {c : Δ.extremePoints ℝ → ℝ} {x : E}
    (hsum : ∑ v : Δ.extremePoints ℝ, c v • v.1 = x) (v : Δ.extremePoints ℝ) :
    c v = simplexCoord P hP h0 hσ hΔsub hΔ v x := by
  classical
  rw [← hsum, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · rw [simplexCoord_self, mul_one]
  · intro u _ huv
    rw [simplexCoord_eq_zero_of_ne P hP h0 hσ hΔsub hΔ huv.symm, mul_zero]
  · intro hv; exact False.elim (hv (Finset.mem_univ v))

/-- Coordinate characterization of `coneOver Δ`: `x ∈ coneOver Δ` iff every `simplexCoord ... v x`
is nonnegative. -/
theorem mem_coneOver_simplex_iff (P : Set E) {σ Δ : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) {x : E} :
    x ∈ coneOver Δ ↔ ∀ v : Δ.extremePoints ℝ, 0 ≤ simplexCoord P hP h0 hσ hΔsub hΔ v x := by
  classical
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ.extremePoints_finite.fintype
  constructor
  · intro hx
    obtain ⟨t, ht, y, hyΔ, rfl⟩ := (mem_coneOver_iff hΔ.nonempty hΔ.convex).mp hx
    let S_fin : Finset E := (Finset.univ : Finset (Δ.extremePoints ℝ)).image Subtype.val
    have hset : Δ.extremePoints ℝ = (S_fin : Set E) := by ext z; simp [S_fin]
    rw [hΔ.eq_convexHull_extremePoints, hset] at hyΔ
    obtain ⟨w, hw_nn, _, hwy⟩ := Finset.mem_convexHull'.mp hyΔ
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)] at hwy
    have hsum : ∑ u : Δ.extremePoints ℝ, (t * w u.1) • u.1 = t • y := by
      rw [← hwy, Finset.smul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ mul_smul t (w u.1) u.1
    intro v
    rw [← eq_simplexCoord_of_sum_smul_eq P hP h0 hσ hΔsub hΔ hsum v]
    exact mul_nonneg ht (hw_nn v.1 (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
  · intro hnn
    rw [← sum_simplexCoord_smul P hP h0 hσ hΔsub hΔ x]
    have hmem : ∀ v ∈ (Finset.univ : Finset (Δ.extremePoints ℝ)),
        simplexCoord P hP h0 hσ hΔsub hΔ v x • v.1 ∈ coneOver Δ := fun v _ ↦
      smul_mem_coneOver (hnn v) (subset_coneOver Δ (extremePoints_subset v.2))
    exact (Submodule.span ℝ≥0 Δ).sum_mem hmem

/-- Coordinate characterization of `coneOver Δ'` for any face `IsFace Δ Δ'`: coordinates on
`Δ'.extremePoints ℝ` are nonnegative and coordinates outside `Δ'.extremePoints ℝ` vanish. -/
theorem mem_coneOver_isFace_iff (P : Set E) {σ Δ Δ' : Set E} (hP : IsPolytope P)
    (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (hΔ' : IsFace Δ Δ') {x : E} :
    x ∈ coneOver Δ' ↔
      (∀ v : Δ.extremePoints ℝ, v.1 ∈ Δ'.extremePoints ℝ →
        0 ≤ simplexCoord P hP h0 hσ hΔsub hΔ v x) ∧
      (∀ v : Δ.extremePoints ℝ, v.1 ∉ Δ'.extremePoints ℝ →
        simplexCoord P hP h0 hσ hΔsub hΔ v x = 0) := by
  classical
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ.extremePoints_finite.fintype
  rcases Δ'.eq_empty_or_nonempty with rfl | hΔ'ne
  · simp only [coneOver_empty, Set.mem_singleton_iff, extremePoints_empty, Set.mem_empty_iff_false,
      IsEmpty.forall_iff, implies_true, not_false_eq_true, forall_const, true_and]
    exact ⟨fun hx v ↦ by simp [hx], fun h0c ↦ by
      rw [← sum_simplexCoord_smul P hP h0 hσ hΔsub hΔ x]; simp [h0c]⟩
  · constructor
    · intro hx
      obtain ⟨t, ht, y, hyΔ', rfl⟩ :=
        (mem_coneOver_iff hΔ'ne (hΔ'.convex hΔ.convex)).mp hx
      let V' : Finset (Δ.extremePoints ℝ) :=
        Finset.univ.filter fun v ↦ v.1 ∈ Δ'.extremePoints ℝ
      have hV' : ((V'.image Subtype.val : Finset E) : Set E) = Δ'.extremePoints ℝ := by
        ext z
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Subtype.exists, V',
          Finset.mem_filter, Finset.mem_univ, true_and, hΔ'.extremePoints_eq, Set.mem_inter_iff]
        exact ⟨fun ⟨a, ha, ⟨_, ha'⟩, haz⟩ ↦ haz ▸ ⟨ha, ha'⟩,
          fun ⟨hz₁, hz₂⟩ ↦ ⟨z, hz₁, ⟨hz₁, hz₂⟩, rfl⟩⟩
      rw [hΔ.eq_convexHull_extremePoints_of_isFace hΔ', ← hV'] at hyΔ'
      obtain ⟨w, hw_nn, _, hwy⟩ := Finset.mem_convexHull'.mp hyΔ'
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)] at hwy
      let c : Δ.extremePoints ℝ → ℝ := fun v ↦ if v ∈ V' then t * w v.1 else 0
      have hsum : ∑ v : Δ.extremePoints ℝ, c v • v.1 = t • y := by
        rw [← hwy, Finset.smul_sum]
        symm
        calc
          ∑ v ∈ V', t • (w v.1 • v.1)
              = ∑ v ∈ V', c v • v.1 := Finset.sum_congr rfl fun v hv ↦ by
                change t • (w v.1 • v.1) = (if v ∈ V' then t * w v.1 else 0) • v.1
                split_ifs
                exact smul_smul t (w v.1) v.1
          _ = ∑ v : Δ.extremePoints ℝ, c v • v.1 :=
            Finset.sum_subset (Finset.subset_univ V') fun v _ hv ↦ by
              change (if v ∈ V' then t * w v.1 else 0) • v.1 = 0
              split_ifs
              exact zero_smul ℝ _
      have hc_eq (v : Δ.extremePoints ℝ) :
          simplexCoord P hP h0 hσ hΔsub hΔ v (t • y) = c v :=
        (eq_simplexCoord_of_sum_smul_eq P hP h0 hσ hΔsub hΔ hsum v).symm
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · have hvV' : v ∈ V' := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        rw [hc_eq v]; simp only [c, hvV', ↓reduceIte]
        exact mul_nonneg ht (hw_nn v.1 (Finset.mem_image_of_mem _ hvV'))
      · have hvV' : v ∉ V' := fun h ↦ hv (Finset.mem_filter.mp h).2
        rw [hc_eq v]; simp [c, hvV']
    · rintro ⟨hnn, hzero⟩
      rw [← sum_simplexCoord_smul P hP h0 hσ hΔsub hΔ x]
      refine (Submodule.span ℝ≥0 Δ').sum_mem fun v _ ↦ ?_
      by_cases hv : v.1 ∈ Δ'.extremePoints ℝ
      · exact smul_mem_coneOver (hnn v hv) (subset_coneOver Δ' (extremePoints_subset hv))
      · rw [hzero v hv, zero_smul]; exact zero_mem_coneOver Δ'

/-- For any two faces $\Delta'_1, \Delta'_2$ of $\Delta$,
`coneOver Δ'₁ ∩ coneOver Δ'₂ = coneOver (Δ'₁ ∩ Δ'₂)`. -/
theorem coneOver_inter_coneOver_of_isFace_simplex (P : Set E) {σ Δ Δ'₁ Δ'₂ : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) (h₁ : IsFace Δ Δ'₁) (h₂ : IsFace Δ Δ'₂) :
    coneOver Δ'₁ ∩ coneOver Δ'₂ = coneOver (Δ'₁ ∩ Δ'₂) :=
  coneOver_inter_coneOver_of_subset_isFacet hP h0 hσ (h₁.subset.trans hΔsub)
    (h₂.subset.trans hΔsub) (h₁.convex hΔ.convex) (h₂.convex hΔ.convex)

/-- On `coneOver Δ`, the Minkowski gauge `polytopeDist P x` equals the sum of the simplex
coordinates `∑ v : Δ.extremePoints ℝ, simplexCoord ... v x`. -/
theorem polytopeDist_eq_sum_simplexCoord (P : Set E) {σ Δ : Set E} [Fintype (Δ.extremePoints ℝ)]
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) (hσ : IsFacet P σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ) {x : E} (hx : x ∈ coneOver Δ) :
    polytopeDist P x = ∑ v : Δ.extremePoints ℝ, simplexCoord P hP h0 hσ hΔsub hΔ v x := by
  let φ := facetFunctional P hP h0 σ hσ
  have hφ_sum : φ x = ∑ v : Δ.extremePoints ℝ, simplexCoord P hP h0 hσ hΔsub hΔ v x := by
    conv_lhs => rw [← sum_simplexCoord_smul P hP h0 hσ hΔsub hΔ x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_smul, smul_eq_mul,
      facetFunctional_apply_of_mem hP h0 hσ (hΔsub (extremePoints_subset v.2)), mul_one]
  obtain ⟨t, ht, y, hyΔ, rfl⟩ := (mem_coneOver_iff hΔ.nonempty hΔ.convex).mp hx
  rw [← hφ_sum, map_smul, smul_eq_mul, facetFunctional_apply_of_mem hP h0 hσ (hΔsub hyΔ), mul_one,
    polytopeDist_smul_of_nonneg hP h0 ht, polytopeDist_eq_one_of_mem_isFacet hP h0 hσ (hΔsub hyΔ),
    mul_one]

end OriginInteriorPolytope


end Papers.arxiv_2310_19569
