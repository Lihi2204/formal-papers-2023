module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Charitos, Ioannis
   Papadoperakis, Georgios Tsapogas, "Geometries on Polygons in the unit disc",
   arXiv:2311.05968, https://arxiv.org/abs/2311.05968. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_05968/README.md.
-/

public import PaperLib.Geometry.Horofunction.Visual
public import PaperLib.Geometry.Metric.CatZeroIsometry
public import PaperLib.Topology.Path.Variation
public import Papers.arxiv_2311_05968.EuclideanStripMetric

import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Polygon.Basic

/-!
# Geodesics and Completeness of the Parallel-Strip Metric on Convex Polygons

Formalizes the geodesic structure and completeness results of Section 4.2 of
Charalampos Charitos, Ioannis Papadoperakis, and Georgios Tsapogas,
*Geometries on Polygons in the unit disc* (`arXiv:2311.05968`), under standard Lean axioms.

Building on `Papers.arxiv_2311_05968.EuclideanStripMetric`, we show that for every strictly
positively convex planar polygon $P = \mathrm{int}(\mathrm{conv}(V))$ with parallel-strip metric
`StripPolyPoint poly hpoly W`:
- `stripDist` is additive along closed Euclidean segments and strictly subadditive on
  non-collinear triples, characterizing metric betweenness by Euclidean segment membership.
- Constant-speed reparametrizations of Euclidean segments (`euclideanSegmentStrip`) are the unique
  geodesic segments, establishing `Metric.IsUniquelyGeodesicSpace`.
- Sequences approaching $\partial P$ diverge to $+\infty$ in `stripDist`, every open Euclidean
  chord is an isometric line, and `StripPolyPoint` is both straight (`Metric.IsStraightSpace`)
  and geodesically complete (`TauCeti.IsGeodesicallyComplete`), with isometric lines precisely the
  open Euclidean chords in $P$.
-/

public section

open Filter Set Topology
open scoped unitInterval

namespace Papers.arxiv_2311_05968

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### Segment Additivity, Strict Triangle Inequality, and Geodesics -/

section Geodesics

variable {n : ℕ}

/-- Additivity of `stripDist` along Euclidean line segments in `interior (poly.hull ℝ)`. -/
theorem stripDist_add_of_mem_segment {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    {x y z : StripPolyPoint poly hpoly W} (hz : z.val ∈ segment ℝ x.val y.val) :
    dist x z + dist z y = dist x y := by
  obtain ⟨a, b, ha, hb, hab, hz_eq⟩ := hz
  have hterm : ∀ k : ℕ,
      W.weight k * stripPseudoDist poly hpoly (W.dir k) x.toInterior z.toInterior +
        W.weight k * stripPseudoDist poly hpoly (W.dir k) z.toInterior y.toInterior =
      W.weight k * stripPseudoDist poly hpoly (W.dir k) x.toInterior y.toInterior := by
    intro k
    rw [← mul_add]
    congr 1
    set θ := W.dir k
    have hc : stripCoord θ z.val = a * stripCoord θ x.val + b * stripCoord θ y.val := by
      rw [← hz_eq, stripCoord_add, stripCoord_smul, stripCoord_smul]
    rcases le_total (stripCoord θ x.val) (stripCoord θ y.val) with hxy | hyx
    · exact stripPseudoDist_add_of_between hpoly θ
        (by
          rw [StripPolyPoint.toInterior_val, StripPolyPoint.toInterior_val, hc]
          have h1 : (a + b) * stripCoord θ x.val = stripCoord θ x.val := by rw [hab, one_mul]
          nlinarith [mul_le_mul_of_nonneg_left hxy hb])
        (by
          rw [StripPolyPoint.toInterior_val, StripPolyPoint.toInterior_val, hc]
          have h1 : (a + b) * stripCoord θ y.val = stripCoord θ y.val := by rw [hab, one_mul]
          nlinarith [mul_le_mul_of_nonneg_left hxy ha])
    · rw [stripPseudoDist_symm poly hpoly θ x.toInterior z.toInterior,
        stripPseudoDist_symm poly hpoly θ z.toInterior y.toInterior,
        stripPseudoDist_symm poly hpoly θ x.toInterior y.toInterior, add_comm]
      exact stripPseudoDist_add_of_between hpoly θ
        (by
          rw [StripPolyPoint.toInterior_val, StripPolyPoint.toInterior_val, hc]
          have h1 : (a + b) * stripCoord θ y.val = stripCoord θ y.val := by rw [hab, one_mul]
          nlinarith [mul_le_mul_of_nonneg_left hyx ha])
        (by
          rw [StripPolyPoint.toInterior_val, StripPolyPoint.toInterior_val, hc]
          have h1 : (a + b) * stripCoord θ x.val = stripCoord θ x.val := by rw [hab, one_mul]
          nlinarith [mul_le_mul_of_nonneg_left hyx hb])
  rw [dist_stripPolyPoint_eq, dist_stripPolyPoint_eq, dist_stripPolyPoint_eq,
    stripDist_def, stripDist_def, stripDist_def,
    ← (summable_stripTerm x z).tsum_add (summable_stripTerm z y)]
  exact tsum_congr hterm

/-- Strict triangle inequality for non-collinear triples in `StripPolyPoint`. -/
theorem stripDist_lt_add_of_not_collinear {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    {x y z : StripPolyPoint poly hpoly W}
    (hnc : z.val ∉ affineSpan ℝ ({x.val, y.val} : Set ℂ)) :
    dist x y < dist x z + dist z y := by
  by_cases hxy : x = y
  · subst hxy
    have hzx : z ≠ x := by
      intro h; subst h
      exact hnc (subset_affineSpan ℝ _ (by simp))
    rw [dist_self]
    exact add_pos (dist_pos.mpr hzx.symm) (dist_pos.mpr hzx)
  · have hv_ne : y.val - x.val ≠ 0 := sub_ne_zero.mpr (fun h ↦ hxy (StripPolyPoint.ext h.symm))
    have hv_pos : 0 < ‖y.val - x.val‖ := norm_pos_iff.mpr hv_ne
    let θ₀ : CirclePt := ⟨‖y.val - x.val‖⁻¹ • (y.val - x.val), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne'])⟩
    have hxy0 : stripPseudoDist poly hpoly θ₀ x.toInterior y.toInterior = 0 := by
      rw [stripPseudoDist_eq_zero_iff, ← stripCoord_def, StripPolyPoint.toInterior_val,
        StripPolyPoint.toInterior_val]
      have hsc : y.val - x.val = ‖y.val - x.val‖ • θ₀.1 := by
        change y.val - x.val = ‖y.val - x.val‖ • (‖y.val - x.val‖⁻¹ • (y.val - x.val))
        rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      rw [hsc, stripCoord_smul, stripCoord_self, mul_zero]
    have hxz_ne : stripCoord θ₀ (z.val - x.val) ≠ 0 := by
      intro h0
      rw [stripCoord_eq_re_im] at h0
      have hnorm : θ₀.1.re ^ 2 + θ₀.1.im ^ 2 = 1 := by
        have h := congr_arg (· ^ 2) (circlePt_norm θ₀)
        rw [Complex.sq_norm, Complex.normSq_apply] at h; linarith
      set c := θ₀.1.re * (z.val - x.val).re + θ₀.1.im * (z.val - x.val).im
      have hvec : z.val - x.val = c • θ₀.1 := by
        apply Complex.ext
        · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, c]
          linear_combination -(z.val - x.val).re * hnorm - θ₀.1.im * h0
        · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, c]
          linear_combination -(z.val - x.val).im * hnorm + θ₀.1.re * h0
      have hmem : z.val ∈ affineSpan ℝ ({x.val, y.val} : Set ℂ) := by
        set t := c / ‖y.val - x.val‖
        have hz_eq : z.val = AffineMap.lineMap x.val y.val t := by
          rw [AffineMap.lineMap_apply_module']
          have : t • (y.val - x.val) = c • θ₀.1 := by
            change (c / ‖y.val - x.val‖) • (y.val - x.val) =
              c • (‖y.val - x.val‖⁻¹ • (y.val - x.val))
            rw [smul_smul, div_eq_mul_inv]
          rw [this, ← hvec]; abel
        rw [hz_eq]
        exact AffineMap.lineMap_mem t (subset_affineSpan ℝ _ (by simp))
          (subset_affineSpan ℝ _ (by simp))
      exact hnc hmem
    have hxz_ne' : inner ℝ (Complex.I * θ₀.1) (z.toInterior.1 - x.toInterior.1) ≠ 0 := by
      rw [StripPolyPoint.toInterior_val, StripPolyPoint.toInterior_val, ← stripCoord_def]
      exact hxz_ne
    have hxz_pos : 0 < stripPseudoDist poly hpoly θ₀ x.toInterior z.toInterior :=
      lt_of_le_of_ne (stripPseudoDist_nonneg poly hpoly _ _ _)
        (Ne.symm ((stripPseudoDist_eq_zero_iff poly hpoly _ _ _).not.mpr hxz_ne'))
    let g : CirclePt → ℝ := fun θ ↦
      stripPseudoDist poly hpoly θ x.toInterior z.toInterior +
        stripPseudoDist poly hpoly θ z.toInterior y.toInterior -
        stripPseudoDist poly hpoly θ x.toInterior y.toInterior
    have hg_cont : Continuous g :=
      (((continuous_stripPseudoDist poly hpoly).comp
          (continuous_id.prodMk (continuous_const.prodMk continuous_const))).add
        ((continuous_stripPseudoDist poly hpoly).comp
          (continuous_id.prodMk (continuous_const.prodMk continuous_const)))).sub
        ((continuous_stripPseudoDist poly hpoly).comp
          (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
    have hg0 : 0 < g θ₀ := by
      dsimp only [g]
      linarith [stripPseudoDist_nonneg poly hpoly θ₀ z.toInterior y.toInterior]
    obtain ⟨k, hk⟩ := W.dense_range.exists_mem_open (isOpen_lt continuous_const hg_cont) ⟨θ₀, hg0⟩
    have hlt_k : W.weight k * stripPseudoDist poly hpoly (W.dir k) x.toInterior y.toInterior <
        W.weight k * stripPseudoDist poly hpoly (W.dir k) x.toInterior z.toInterior +
          W.weight k * stripPseudoDist poly hpoly (W.dir k) z.toInterior y.toInterior := by
      have hk' : 0 < g (W.dir k) := hk
      dsimp only [g] at hk'
      rw [← mul_add]
      exact mul_lt_mul_of_pos_left (by linarith) (W.weight_pos k)
    rw [dist_stripPolyPoint_eq, dist_stripPolyPoint_eq, dist_stripPolyPoint_eq,
      stripDist_def, stripDist_def, stripDist_def,
      ← (summable_stripTerm x z).tsum_add (summable_stripTerm z y)]
    refine (summable_stripTerm x y).tsum_lt_tsum (fun j ↦ ?_) hlt_k
      ((summable_stripTerm x z).add (summable_stripTerm z y))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (stripPseudoDist_triangle poly hpoly (W.dir j) x.toInterior y.toInterior z.toInterior)
      (W.weight_pos j).le

/-- Metric betweenness in `StripPolyPoint` holds if and only if `z.val ∈ segment ℝ x.val y.val`. -/
theorem stripDist_add_eq_iff_mem_segment {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    {x y z : StripPolyPoint poly hpoly W} :
    dist x z + dist z y = dist x y ↔ z.val ∈ segment ℝ x.val y.val := by
  refine ⟨fun h ↦ ?_, stripDist_add_of_mem_segment⟩
  by_contra hnot
  by_cases haff : z.val ∈ affineSpan ℝ ({x.val, y.val} : Set ℂ)
  · by_cases hxy : x = y
    · subst hxy
      rw [dist_self] at h
      have hxz : dist x z = 0 := by
        linarith [dist_nonneg (x := x) (y := z), dist_nonneg (x := z) (y := x)]
      have heq : x = z := dist_eq_zero.mp hxz
      exact hnot (by rw [← heq]; exact left_mem_segment ℝ x.val x.val)
    · rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at haff
      obtain ⟨t, ht⟩ := haff
      have ht_not : t ∉ Icc (0 : ℝ) 1 := by
        intro hIcc
        exact hnot ⟨1 - t, t, sub_nonneg.mpr hIcc.2, hIcc.1, sub_add_cancel 1 t, by
          rw [← ht, AffineMap.lineMap_apply_module']; module⟩
      rw [mem_Icc, not_and_or, not_le, not_le] at ht_not
      rcases ht_not with ht0 | ht1
      · have hx_seg : x.val ∈ segment ℝ z.val y.val := by
          refine ⟨1 / (1 - t), -t / (1 - t), div_nonneg zero_le_one (by linarith),
            div_nonneg (by linarith) (by linarith), ?_, ?_⟩
          · field_simp [show 1 - t ≠ 0 by linarith]; ring
          · rw [← ht, AffineMap.lineMap_apply_module']
            have h1t : (1 - t) ≠ 0 := by linarith
            calc (1 / (1 - t)) • (t • (y.val - x.val) + x.val) + (-t / (1 - t)) • y.val
                = ((1 - t) / (1 - t)) • x.val + ((t - t) / (1 - t)) • y.val := by module
              _ = x.val := by
                  rw [div_self h1t, sub_self, zero_div, one_smul, zero_smul, add_zero]
        have hadd := stripDist_add_of_mem_segment (x := z) (y := y) (z := x) hx_seg
        have hzx_pos : 0 < dist z x := dist_pos.mpr (fun heq ↦ by
          have h0 : t • (y.val - x.val) = 0 := by
            have := congr_arg StripPolyPoint.val heq
            rw [← ht, AffineMap.lineMap_apply_module'] at this
            simpa using sub_eq_zero.mpr this
          rcases smul_eq_zero.mp h0 with h' | h'
          · linarith
          · exact hxy (StripPolyPoint.ext (sub_eq_zero.mp h').symm))
        rw [dist_comm z x] at hadd hzx_pos
        linarith
      · have hy_seg : y.val ∈ segment ℝ x.val z.val := by
          refine ⟨(t - 1) / t, 1 / t, div_nonneg (by linarith) (by linarith),
            div_nonneg zero_le_one (by linarith), ?_, ?_⟩
          · field_simp [show t ≠ 0 by linarith]; ring
          · rw [← ht, AffineMap.lineMap_apply_module']
            have ht0' : t ≠ 0 := by linarith
            calc ((t - 1) / t) • x.val + (1 / t) • (t • (y.val - x.val) + x.val)
                = ((t - 1 + 1 - t) / t) • x.val + (t / t) • y.val := by module
              _ = y.val := by rw [show t - 1 + 1 - t = 0 by ring, zero_div, zero_smul,
                  div_self ht0', one_smul, zero_add]
        have hadd := stripDist_add_of_mem_segment (x := x) (y := z) (z := y) hy_seg
        have hzy_pos : 0 < dist y z := dist_pos.mpr (fun heq ↦ by
          have h0 : (t - 1) • (y.val - x.val) = 0 := by
            have := congr_arg StripPolyPoint.val heq
            rw [← ht, AffineMap.lineMap_apply_module'] at this
            have h1 : (t • (y.val - x.val) + x.val) - y.val = (t - 1) • (y.val - x.val) := by
              module
            rw [← h1, ← this, sub_self]
          rcases smul_eq_zero.mp h0 with h' | h'
          · linarith
          · exact hxy (StripPolyPoint.ext (sub_eq_zero.mp h').symm))
        rw [dist_comm y z] at hadd hzy_pos
        linarith
  · linarith [stripDist_lt_add_of_not_collinear haff]

/-- The linear Euclidean segment path between two points in `StripPolyPoint`. -/
noncomputable def stripEuclidPath {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    (x y : StripPolyPoint poly hpoly W) : Path x y where
  toFun t := ⟨(1 - (t : ℝ)) • x.val + (t : ℝ) • y.val,
    (poly.convex_hull (R := ℝ)).interior x.mem y.mem (sub_nonneg.mpr t.2.2) t.2.1
      (sub_add_cancel 1 _)⟩
  continuous_toFun := by
    have hcont : Continuous (fun t : I ↦
        (⟨(1 - (t : ℝ)) • x.val + (t : ℝ) • y.val,
          (poly.convex_hull (R := ℝ)).interior x.mem y.mem (sub_nonneg.mpr t.2.2) t.2.1
            (sub_add_cancel 1 _)⟩ : ↥(interior (poly.hull ℝ)))) := by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    exact ((stripPolyPointHomeomorph hpoly W).symm.continuous.comp hcont).congr fun t ↦
      stripPolyPointHomeomorph_symm_apply hpoly W _
  source' := StripPolyPoint.ext (by simp)
  target' := StripPolyPoint.ext (by simp)

private lemma stripEuclidPath_mem_segment_of_le {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    (x y : StripPolyPoint poly hpoly W) {s t u : I} (hst : s ≤ t) (htu : t ≤ u) :
    (stripEuclidPath x y t).val ∈
      segment ℝ (stripEuclidPath x y s).val (stripEuclidPath x y u).val := by
  rcases eq_or_lt_of_le (le_trans hst htu) with hsu | hsu
  · have hst' : s = t := le_antisymm hst (hsu ▸ htu)
    rw [← hst']
    exact left_mem_segment ℝ _ _
  · have hpos : 0 < (u : ℝ) - (s : ℝ) := sub_pos.mpr (show (s : ℝ) < u from hsu)
    set lam := ((t : ℝ) - (s : ℝ)) / ((u : ℝ) - (s : ℝ))
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst)) hpos.le
    have hlam1 : lam ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right (show (t : ℝ) ≤ u from htu) _)
    refine ⟨1 - lam, lam, sub_nonneg.mpr hlam1, hlam0, sub_add_cancel 1 lam, ?_⟩
    change (1 - lam) • ((1 - (s : ℝ)) • x.val + (s : ℝ) • y.val) +
        lam • ((1 - (u : ℝ)) • x.val + (u : ℝ) • y.val) =
      (1 - (t : ℝ)) • x.val + (t : ℝ) • y.val
    have hc1 : (1 - lam) * (1 - (s : ℝ)) + lam * (1 - (u : ℝ)) = 1 - (t : ℝ) := by
      dsimp only [lam]; field_simp [hpos.ne']; ring
    have hc2 : (1 - lam) * (s : ℝ) + lam * (u : ℝ) = (t : ℝ) := by
      dsimp only [lam]; field_simp [hpos.ne']; ring
    calc (1 - lam) • ((1 - (s : ℝ)) • x.val + (s : ℝ) • y.val) +
          lam • ((1 - (u : ℝ)) • x.val + (u : ℝ) • y.val)
        = ((1 - lam) * (1 - (s : ℝ)) + lam * (1 - (u : ℝ))) • x.val +
          ((1 - lam) * (s : ℝ) + lam * (u : ℝ)) • y.val := by module
      _ = (1 - (t : ℝ)) • x.val + (t : ℝ) • y.val := by rw [hc1, hc2]

private lemma eVariationOn_stripEuclidPath {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    (x y : StripPolyPoint poly hpoly W) :
    eVariationOn (stripEuclidPath x y) univ = edist x y := by
  apply le_antisymm _ (Path.edist_le_eVariationOn (stripEuclidPath x y))
  rw [eVariationOn]
  refine iSup_le ?_
  rintro ⟨m, ⟨u, hu, _⟩⟩
  have hsum : ∀ k : ℕ, ∑ i ∈ Finset.range k,
      edist (stripEuclidPath x y (u (i + 1))) (stripEuclidPath x y (u i)) =
      edist (stripEuclidPath x y (u 0)) (stripEuclidPath x y (u k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, edist_comm (stripEuclidPath x y (u (k + 1))),
        edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
      congr 1
      exact stripDist_add_of_mem_segment
        (stripEuclidPath_mem_segment_of_le x y (hu (Nat.zero_le k)) (hu (Nat.le_succ k)))
  rw [hsum m, edist_dist, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have h1 := stripDist_add_of_mem_segment
    (stripEuclidPath_mem_segment_of_le x y (s := 0) (t := u 0) (u := u m)
      (u 0).2.1 (hu (Nat.zero_le m)))
  have h2 := stripDist_add_of_mem_segment
    (stripEuclidPath_mem_segment_of_le x y (s := 0) (t := u m) (u := 1)
      (u m).2.1 (u m).2.2)
  rw [(stripEuclidPath x y).source] at h1 h2
  rw [(stripEuclidPath x y).target] at h2
  linarith [dist_nonneg (x := x) (y := stripEuclidPath x y (u 0)),
    dist_nonneg (x := stripEuclidPath x y (u m)) (y := y)]

private lemma boundedVariationOn_stripEuclidPath {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    (x y : StripPolyPoint poly hpoly W) :
    BoundedVariationOn (stripEuclidPath x y) univ := by
  rw [BoundedVariationOn, eVariationOn_stripEuclidPath]
  exact edist_ne_top x y

/-- The constant-speed geodesic segment reparametrization of the Euclidean segment `[x, y]` in
`StripPolyPoint`, constructed via `Path.constantSpeed`. -/
noncomputable def euclideanSegmentStrip {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    (x y : StripPolyPoint poly hpoly W) : ℝ → StripPolyPoint poly hpoly W :=
  IccExtend zero_le_one ((stripEuclidPath x y).constantSpeed
    (boundedVariationOn_stripEuclidPath x y))

/-- Every Euclidean segment reparametrized by constant speed is a `TauCeti.IsGeodesicSegment`
in `StripPolyPoint`, with image equal to `segment ℝ x.val y.val`. -/
theorem isGeodesicSegment_euclideanSegment_strip {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    (x y : StripPolyPoint poly hpoly W) :
    TauCeti.IsGeodesicSegment (euclideanSegmentStrip x y) x y ∧
      (fun t ↦ (euclideanSegmentStrip x y t).val) '' Icc 0 1 = segment ℝ x.val y.val := by
  have hmem := (Path.constantSpeed_mem_geodesicPaths_iff (stripEuclidPath x y)
    (boundedVariationOn_stripEuclidPath x y)).mpr (eVariationOn_stripEuclidPath x y)
  have hgeo := TauCeti.mem_geodesicPaths_iff_isGeodesicSegment.mp hmem
  simp only [ContinuousMap.coe_ofClass, Path.source, Path.target] at hgeo
  refine ⟨hgeo, ?_⟩
  have hrange : (fun t ↦ (euclideanSegmentStrip x y t).val) '' Icc 0 1 =
      StripPolyPoint.val '' range ((stripEuclidPath x y).constantSpeed
        (boundedVariationOn_stripEuclidPath x y)) := by
    ext z
    simp only [mem_image, mem_Icc, mem_range, euclideanSegmentStrip]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨⟨t, ht⟩, rfl⟩,
        by rw [Set.IccExtend_of_mem (h := zero_le_one) _ ht]⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t.1, t.2,
        by rw [Set.IccExtend_of_mem (h := zero_le_one) _ t.2]⟩
  rw [hrange, Path.range_constantSpeed]
  ext z
  simp only [mem_image, mem_range, stripEuclidPath, segment_eq_image]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t.1, t.2, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨⟨t, ht⟩, rfl⟩, rfl⟩

/-- `StripPolyPoint poly hpoly W` is a uniquely geodesic metric space
(`Metric.IsUniquelyGeodesicSpace`). -/
instance instIsUniquelyGeodesicSpaceStripPolyPoint {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly} :
    Metric.IsUniquelyGeodesicSpace (StripPolyPoint poly hpoly W) where
  exists_isGeodesicSegment x y :=
    ⟨euclideanSegmentStrip x y, (isGeodesicSegment_euclideanSegment_strip x y).1⟩
  unique_geodesic {x y γ₁ γ₂} hγ₁ hγ₂ t ht := by
    by_cases hxy : x = y
    · subst hxy
      have h1 : dist x (γ₁ t) = 0 := by rw [hγ₁.dist_source_apply ht, dist_self, mul_zero]
      have h2 : dist x (γ₂ t) = 0 := by rw [hγ₂.dist_source_apply ht, dist_self, mul_zero]
      exact (dist_eq_zero.mp h1).symm.trans (dist_eq_zero.mp h2)
    · have hmem₁ : (γ₁ t).val ∈ segment ℝ x.val y.val :=
        stripDist_add_eq_iff_mem_segment.mp (by
          rw [hγ₁.dist_source_apply ht, hγ₁.dist_apply_target ht]; ring)
      have hmem₂ : (γ₂ t).val ∈ segment ℝ x.val y.val :=
        stripDist_add_eq_iff_mem_segment.mp (by
          rw [hγ₂.dist_source_apply ht, hγ₂.dist_apply_target ht]; ring)
      rw [segment_eq_image] at hmem₁ hmem₂
      obtain ⟨s₁, hs₁, hval₁⟩ := hmem₁
      obtain ⟨s₂, hs₂, hval₂⟩ := hmem₂
      dsimp only at hval₁ hval₂
      have hdist_eq : dist x (γ₁ t) = dist x (γ₂ t) := by
        rw [hγ₁.dist_source_apply ht, hγ₂.dist_source_apply ht]
      have heq_s : s₁ = s₂ := by
        by_contra hne
        have hv_ne : y.val - x.val ≠ 0 :=
          sub_ne_zero.mpr (fun h ↦ hxy (StripPolyPoint.ext h.symm))
        have hpt_ne : γ₁ t ≠ γ₂ t := by
          intro heq
          have hv := congr_arg StripPolyPoint.val heq
          rw [← hval₁, ← hval₂] at hv
          have h0 : (s₁ - s₂) • (y.val - x.val) = 0 := by
            have : ((1 - s₁) • x.val + s₁ • y.val) - ((1 - s₂) • x.val + s₂ • y.val) =
                (s₁ - s₂) • (y.val - x.val) := by module
            rw [← this, hv, sub_self]
          exact hne (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv_ne))
        have h0_eq : (stripEuclidPath x y 0).val = x.val := by
          rw [(stripEuclidPath x y).source]
        have h1_eq : (stripEuclidPath x y ⟨s₁, hs₁⟩).val = (γ₁ t).val := hval₁
        have h2_eq : (stripEuclidPath x y ⟨s₂, hs₂⟩).val = (γ₂ t).val := hval₂
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hseg : (γ₁ t).val ∈ segment ℝ x.val (γ₂ t).val := by
            have h := stripEuclidPath_mem_segment_of_le x y (s := 0) (t := ⟨s₁, hs₁⟩)
              (u := ⟨s₂, hs₂⟩) hs₁.1 hlt.le
            rwa [h0_eq, h1_eq, h2_eq] at h
          have hadd := stripDist_add_of_mem_segment hseg
          linarith [dist_pos.mpr hpt_ne]
        · have hseg : (γ₂ t).val ∈ segment ℝ x.val (γ₁ t).val := by
            have h := stripEuclidPath_mem_segment_of_le x y (s := 0) (t := ⟨s₂, hs₂⟩)
              (u := ⟨s₁, hs₁⟩) hs₂.1 hgt.le
            rwa [h0_eq, h1_eq, h2_eq] at h
          have hadd := stripDist_add_of_mem_segment hseg
          linarith [dist_pos.mpr hpt_ne.symm]
      exact StripPolyPoint.ext (by rw [← hval₁, ← hval₂, heq_s])

/-- Conversely, every `TauCeti.IsGeodesicSegment` between `x` and `y` in `StripPolyPoint` traces
the exact Euclidean closed segment `segment ℝ x.val y.val`. -/
theorem range_isGeodesicSegment_strip_eq_segment {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    {x y : StripPolyPoint poly hpoly W} {γ : ℝ → StripPolyPoint poly hpoly W}
    (hγ : TauCeti.IsGeodesicSegment γ x y) :
    (fun t ↦ (γ t).val) '' Icc 0 1 = segment ℝ x.val y.val := by
  have huniq : EqOn γ (euclideanSegmentStrip x y) (Icc 0 1) :=
    fun t ht ↦ Metric.IsUniquelyGeodesicSpace.unique_geodesic hγ
      (isGeodesicSegment_euclideanSegment_strip x y).1 t ht
  rw [← (isGeodesicSegment_euclideanSegment_strip x y).2]
  exact image_congr fun t ht ↦ congr_arg StripPolyPoint.val (huniq ht)

end Geodesics

/-! ### Boundary Divergence, Isometric Lines, and Geodesic Completeness -/

section BoundaryAndCompleteness

variable {n : ℕ}

private lemma stripCoord_edge_eq_extremum {poly : Polygon ℂ n}
    (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
    {W : StripWeightedDirections poly hpoly} {v : ℂ} (hv : v ∈ frontier (poly.hull ℝ)) :
    ∃ k : ℕ, stripCoord (W.dir k) v = stripMin poly hpoly (W.dir k) ∨
      stripCoord (W.dir k) v = stripMax poly hpoly (W.dir k) := by
  rw [hpoly.frontier_hull_eq_boundary, Polygon.mem_boundary_iff] at hv
  obtain ⟨i, t, _, hvt⟩ := hv
  obtain ⟨k, c, hc_ne, hvec⟩ := W.contains_edge_dirs i
  refine ⟨k, ?_⟩
  set θ := W.dir k
  have hv_coord : stripCoord θ v = stripCoord θ (poly i) := by
    rw [← hvt]
    change stripCoord θ (AffineMap.lineMap (poly i) (poly (finRotate n i)) t) =
      stripCoord θ (poly i)
    rw [AffineMap.lineMap_apply_module',
      show poly (finRotate n i) - poly i = poly.edgeVec i from (Polygon.edgeVec_def poly i).symm,
      hvec, stripCoord_add, stripCoord_smul, stripCoord_smul, stripCoord_self,
      mul_zero, mul_zero, zero_add]
  have hhalf : ∀ j : Fin n, 0 ≤ c * (stripCoord θ (poly j) - stripCoord θ (poly i)) := by
    intro j
    have hj := hpoly.isWeaklyPosConvex.vertex_mem_closedEdgeHalfPlane i j
    rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub, hvec,
      map_smul, LinearMap.smul_apply, smul_eq_mul, ← stripCoord_eq_areaForm, stripCoord_sub] at hj
    exact hj
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · right
    rw [hv_coord]
    apply le_antisymm (vertex_le_stripMax poly hpoly θ i)
    exact stripMax_le_of_forall_vertex poly hpoly θ fun j ↦ by
      have := hhalf j; nlinarith
  · left
    rw [hv_coord]
    apply le_antisymm
    · exact le_stripMin_of_forall_vertex poly hpoly θ fun j ↦ by
        have := hhalf j; nlinarith
    · exact stripMin_le_vertex poly hpoly θ i

private lemma tendsto_stripDist_atTop_of_tendsto_frontier {ι : Type*} {l : Filter ι}
    {poly : Polygon ℂ n} {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly} {y : ι → StripPolyPoint poly hpoly W} {v : ℂ}
    (hv : v ∈ frontier (poly.hull ℝ)) (hy : Tendsto (fun m ↦ (y m).val) l (𝓝 v))
    (x : StripPolyPoint poly hpoly W) :
    Tendsto (fun m ↦ dist x (y m)) l atTop := by
  obtain ⟨k, hk⟩ := stripCoord_edge_eq_extremum hpoly (W := W) hv
  set θ := W.dir k
  set a := stripMin poly hpoly θ
  set b := stripMax poly hpoly θ
  have hab : 0 < b - a := sub_pos.mpr (stripMin_lt_stripMax hpoly θ)
  have hcoord : Tendsto (fun m ↦ stripCoord θ (y m).val) l (𝓝 (stripCoord θ v)) :=
    (continuous_stripCoord.comp
      (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hy
  have hpd_top : Tendsto (fun m ↦ stripPseudoDist poly hpoly θ x.toInterior (y m).toInterior)
      l atTop := by
    have hrewrite : (fun m ↦ stripPseudoDist poly hpoly θ x.toInterior (y m).toInterior) =
        fun m ↦ |stripLogCoord poly hpoly θ (y m).toInterior -
          stripLogCoord poly hpoly θ x.toInterior| := by
      ext m
      exact stripPseudoDist_eq_abs_sub_logCoord poly hpoly θ x.toInterior (y m).toInterior
    rw [hrewrite]
    rcases hk with hmin | hmax
    · rw [hmin] at hcoord
      have hnum : Tendsto (fun m ↦ stripCoord θ (y m).val - a) l (𝓝 0) := by
        simpa [sub_self] using hcoord.sub (tendsto_const_nhds (x := a))
      have hden : Tendsto (fun m ↦ b - stripCoord θ (y m).val) l (𝓝 (b - a)) :=
        tendsto_const_nhds.sub hcoord
      have hrat0 : Tendsto (fun m ↦ (stripCoord θ (y m).val - a) / (b - stripCoord θ (y m).val))
          l (𝓝 0) := by
        have hdiv := (hnum.div hden hab.ne').congr fun m ↦ Pi.div_apply _ _ m
        rwa [zero_div] at hdiv
      have hrat_pos : ∀ m, 0 < (stripCoord θ (y m).val - a) / (b - stripCoord θ (y m).val) :=
        fun m ↦ by
          simpa only [StripPolyPoint.toInterior_val] using
            stripLogCoord_ratio_pos poly hpoly θ (y m).toInterior
      have hlog : Tendsto (fun m ↦ stripLogCoord poly hpoly θ (y m).toInterior) l atBot := by
        simp_rw [stripLogCoord_def, StripPolyPoint.toInterior_val]
        exact Real.tendsto_log_nhdsGT_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrat0
            (Eventually.of_forall hrat_pos))
      have hsub : Tendsto (fun m ↦ stripLogCoord poly hpoly θ x.toInterior -
          stripLogCoord poly hpoly θ (y m).toInterior) l atTop :=
        tendsto_atTop_add_const_left l _ (tendsto_neg_atBot_atTop.comp hlog)
      refine tendsto_atTop_mono (fun m ↦ ?_) hsub
      rw [abs_sub_comm]; exact le_abs_self _
    · rw [hmax] at hcoord
      have hnum : Tendsto (fun m ↦ stripCoord θ (y m).val - a) l (𝓝 (b - a)) :=
        hcoord.sub tendsto_const_nhds
      have hden0 : Tendsto (fun m ↦ b - stripCoord θ (y m).val) l (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := b)).sub hcoord
      have hden_pos : ∀ m, 0 < b - stripCoord θ (y m).val :=
        fun m ↦ sub_pos.mpr (lt_stripMax_of_mem_interior hpoly (y m).mem θ)
      have hinv : Tendsto (fun m ↦ (b - stripCoord θ (y m).val)⁻¹) l atTop :=
        tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0
            (Eventually.of_forall hden_pos))
      have hrat : Tendsto (fun m ↦ (stripCoord θ (y m).val - a) / (b - stripCoord θ (y m).val))
          l atTop := by
        simpa only [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop hab hnum hinv
      have hlog : Tendsto (fun m ↦ stripLogCoord poly hpoly θ (y m).toInterior) l atTop := by
        simp_rw [stripLogCoord_def, StripPolyPoint.toInterior_val]
        exact Real.tendsto_log_atTop.comp hrat
      have hsub : Tendsto (fun m ↦ stripLogCoord poly hpoly θ (y m).toInterior -
          stripLogCoord poly hpoly θ x.toInterior) l atTop :=
        tendsto_atTop_add_const_right l _ hlog
      exact tendsto_atTop_mono (fun m ↦ le_abs_self _) hsub
  refine tendsto_atTop_mono (fun m ↦ weight_mul_stripPseudoDist_le_dist k x (y m)) ?_
  exact Filter.Tendsto.const_mul_atTop (W.weight_pos k) hpd_top

/-- Any sequence in `StripPolyPoint` converging in $\mathbb{C}$ to a boundary point
$v \in \partial P$ diverges to $+\infty$ in the parallel-strip metric. -/
theorem tendsto_stripDist_atTop_of_tendsto_boundary {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly} {y : ℕ → StripPolyPoint poly hpoly W} {v : ℂ}
    (hv : v ∈ frontier (poly.hull ℝ)) (hy : Tendsto (fun m ↦ (y m).val) atTop (𝓝 v))
    (x : StripPolyPoint poly hpoly W) :
    Tendsto (fun m ↦ dist x (y m)) atTop atTop :=
  tendsto_stripDist_atTop_of_tendsto_frontier hv hy x

private lemma exists_chord_isIsometricLine {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    {a b : ℂ} (ha : a ∈ frontier (poly.hull ℝ)) (hb : b ∈ frontier (poly.hull ℝ)) (hab : a ≠ b)
    (hchord : openSegment ℝ a b ⊆ interior (poly.hull ℝ))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ c : ℝ → StripPolyPoint poly hpoly W,
      Metric.IsIsometricLine c ∧
      (c 0).val = (1 - u₀) • a + u₀ • b ∧
      (fun s ↦ (c s).val) '' univ = openSegment ℝ a b ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, ∃ s : ℝ, (c s).val = (1 - u) • a + u • b ∧
        (u₀ ≤ u → s = dist (c 0) (c s)) := by
  let q : Ioo (0 : ℝ) 1 → StripPolyPoint poly hpoly W := fun u ↦
    ⟨(1 - (u : ℝ)) • a + (u : ℝ) • b, hchord ⟨1 - (u : ℝ), (u : ℝ), sub_pos.mpr u.2.2, u.2.1,
      sub_add_cancel 1 _, rfl⟩⟩
  have hq_cont : Continuous q := by
    have h1 : Continuous (fun u : Ioo (0 : ℝ) 1 ↦
        (⟨(1 - (u : ℝ)) • a + (u : ℝ) • b, hchord ⟨1 - (u : ℝ), (u : ℝ), sub_pos.mpr u.2.2, u.2.1,
          sub_add_cancel 1 _, rfl⟩⟩ : ↥(interior (poly.hull ℝ)))) := by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    exact ((stripPolyPointHomeomorph hpoly W).symm.continuous.comp h1).congr fun u ↦
      stripPolyPointHomeomorph_symm_apply hpoly W _
  let u₀' : Ioo (0 : ℝ) 1 := ⟨u₀, hu₀⟩
  let S : Ioo (0 : ℝ) 1 → ℝ := fun u ↦
    if u₀ ≤ (u : ℝ) then dist (q u₀') (q u) else -dist (q u₀') (q u)
  have hseg_ord : ∀ u₁ u₂ u₃ : Ioo (0 : ℝ) 1, (u₁ : ℝ) ≤ u₂ → (u₂ : ℝ) ≤ u₃ →
      (q u₂).val ∈ segment ℝ (q u₁).val (q u₃).val := by
    intro u₁ u₂ u₃ h12 h23
    rcases eq_or_lt_of_le (le_trans h12 h23) with h13 | h13
    · have h12' : u₁ = u₂ := Subtype.ext (le_antisymm h12 (h13 ▸ h23))
      rw [← h12']; exact left_mem_segment ℝ _ _
    · have hpos : 0 < (u₃ : ℝ) - (u₁ : ℝ) := sub_pos.mpr h13
      set lam := ((u₂ : ℝ) - (u₁ : ℝ)) / ((u₃ : ℝ) - (u₁ : ℝ))
      refine ⟨1 - lam, lam, sub_nonneg.mpr ((div_le_one hpos).mpr (sub_le_sub_right h23 _)),
        div_nonneg (sub_nonneg.mpr h12) hpos.le, sub_add_cancel 1 lam, ?_⟩
      change (1 - lam) • ((1 - (u₁ : ℝ)) • a + (u₁ : ℝ) • b) +
          lam • ((1 - (u₃ : ℝ)) • a + (u₃ : ℝ) • b) =
        (1 - (u₂ : ℝ)) • a + (u₂ : ℝ) • b
      have hc1 : (1 - lam) * (1 - (u₁ : ℝ)) + lam * (1 - (u₃ : ℝ)) = 1 - (u₂ : ℝ) := by
        dsimp only [lam]; field_simp [hpos.ne']; ring
      have hc2 : (1 - lam) * (u₁ : ℝ) + lam * (u₃ : ℝ) = (u₂ : ℝ) := by
        dsimp only [lam]; field_simp [hpos.ne']; ring
      calc (1 - lam) • ((1 - (u₁ : ℝ)) • a + (u₁ : ℝ) • b) +
            lam • ((1 - (u₃ : ℝ)) • a + (u₃ : ℝ) • b)
          = ((1 - lam) * (1 - (u₁ : ℝ)) + lam * (1 - (u₃ : ℝ))) • a +
            ((1 - lam) * (u₁ : ℝ) + lam * (u₃ : ℝ)) • b := by module
        _ = (1 - (u₂ : ℝ)) • a + (u₂ : ℝ) • b := by rw [hc1, hc2]
  have hS_sub : ∀ u₁ u₂ : Ioo (0 : ℝ) 1, (u₁ : ℝ) ≤ u₂ → S u₂ - S u₁ = dist (q u₁) (q u₂) := by
    intro u₁ u₂ h12
    dsimp only [S]
    split_ifs with h2 h1 h1
    · have := stripDist_add_of_mem_segment (hseg_ord u₀' u₁ u₂ h1 h12); linarith
    · have := stripDist_add_of_mem_segment (hseg_ord u₁ u₀' u₂ (not_le.mp h1).le h2)
      rw [dist_comm (q u₀') (q u₁)]; linarith
    · linarith
    · have := stripDist_add_of_mem_segment (hseg_ord u₁ u₂ u₀' h12 (not_le.mp h2).le)
      rw [dist_comm (q u₀') (q u₁), dist_comm (q u₀') (q u₂)]; linarith
  have hS_abs : ∀ u₁ u₂ : Ioo (0 : ℝ) 1, |S u₁ - S u₂| = dist (q u₁) (q u₂) := by
    intro u₁ u₂
    rcases le_total (u₁ : ℝ) u₂ with h | h
    · rw [abs_sub_comm, hS_sub u₁ u₂ h, abs_of_nonneg dist_nonneg]
    · rw [hS_sub u₂ u₁ h, abs_of_nonneg dist_nonneg, dist_comm]
  have hS_cont : Continuous S := by
    rw [Metric.continuous_iff]
    intro u₁ ε hε
    obtain ⟨δ, hδ, hqδ⟩ := Metric.continuous_iff.mp hq_cont u₁ ε hε
    refine ⟨δ, hδ, fun u₂ hu₂ ↦ ?_⟩
    rw [Real.dist_eq, hS_abs]
    exact hqδ u₂ hu₂
  have hS_strict : StrictMono S := by
    intro u₁ u₂ hlt
    have hlt' : (u₁ : ℝ) < u₂ := hlt
    have hne : q u₁ ≠ q u₂ := by
      intro heq
      have hv := congr_arg StripPolyPoint.val heq
      dsimp only [q] at hv
      have h0 : ((u₂ : ℝ) - (u₁ : ℝ)) • (b - a) = 0 := by
        have : ((1 - (u₂ : ℝ)) • a + (u₂ : ℝ) • b) - ((1 - (u₁ : ℝ)) • a + (u₁ : ℝ) • b) =
            ((u₂ : ℝ) - (u₁ : ℝ)) • (b - a) := by module
        rw [← this, hv, sub_self]
      rcases smul_eq_zero.mp h0 with h | h
      · exact (sub_pos.mpr hlt').ne' h
      · exact hab (sub_eq_zero.mp h).symm
    linarith [hS_sub u₁ u₂ hlt'.le, dist_pos.mpr hne]
  have hS_surj : Function.Surjective S := by
    have hval_tend_b : Tendsto (fun u : Ioo (0 : ℝ) 1 ↦ (q u).val)
        (comap Subtype.val (𝓝[<] 1)) (𝓝 b) := by
      have hlin : Tendsto (fun t : ℝ ↦ (1 - t) • a + t • b) (𝓝[<] 1) (𝓝 b) := by
        have hcont : Continuous (fun t : ℝ ↦ (1 - t) • a + t • b) :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        simpa using (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact hlin.comp tendsto_comap
    have hval_tend_a : Tendsto (fun u : Ioo (0 : ℝ) 1 ↦ (q u).val)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 a) := by
      have hlin : Tendsto (fun t : ℝ ↦ (1 - t) • a + t • b) (𝓝[>] 0) (𝓝 a) := by
        have hcont : Continuous (fun t : ℝ ↦ (1 - t) • a + t • b) :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact hlin.comp tendsto_comap
    have hdist_b : Tendsto (fun u : Ioo (0 : ℝ) 1 ↦ dist (q u₀') (q u))
        (comap Subtype.val (𝓝[<] 1)) atTop :=
      tendsto_stripDist_atTop_of_tendsto_frontier hb hval_tend_b (q u₀')
    have hdist_a : Tendsto (fun u : Ioo (0 : ℝ) 1 ↦ dist (q u₀') (q u))
        (comap Subtype.val (𝓝[>] 0)) atTop :=
      tendsto_stripDist_atTop_of_tendsto_frontier ha hval_tend_a (q u₀')
    intro s
    have hlt_b : ∀ᶠ u : Ioo (0 : ℝ) 1 in comap Subtype.val (𝓝[<] 1), s ≤ S u := by
      have h1 : ∀ᶠ u : Ioo (0 : ℝ) 1 in comap Subtype.val (𝓝[<] 1), u₀ ≤ (u : ℝ) := by
        have : Ioo u₀ 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hu₀.2
        filter_upwards [preimage_mem_comap this] with u hu using hu.1.le
      have h2 := hdist_b.eventually_ge_atTop s
      filter_upwards [h1, h2] with u h1u h2u
      simp only [S, h1u, ↓reduceIte]
      exact h2u
    have hlt_a : ∀ᶠ u : Ioo (0 : ℝ) 1 in comap Subtype.val (𝓝[>] 0), S u ≤ s := by
      have h1 : ∀ᶠ u : Ioo (0 : ℝ) 1 in comap Subtype.val (𝓝[>] 0), (u : ℝ) < u₀ := by
        have : Ioo 0 u₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hu₀.1
        filter_upwards [preimage_mem_comap this] with u hu using hu.2
      have h2 := hdist_a.eventually_ge_atTop (-s)
      filter_upwards [h1, h2] with u h1u h2u
      simp only [S, not_le.mpr h1u, ↓reduceIte]
      linarith
    have : NeBot (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝[<] 1)) := by
      rw [comap_neBot_iff]
      intro t ht
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
      set δ := min (1 / 2 : ℝ) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ_le1 : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      refine ⟨⟨1 - δ, ⟨by linarith, by linarith⟩⟩, hsub ⟨?_, mem_Iio.mpr (by linarith)⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, show (1 - δ) - 1 = -δ by ring, abs_neg,
        abs_of_pos hδ_pos]
      exact hδ_lt
    have : NeBot (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝[>] 0)) := by
      rw [comap_neBot_iff]
      intro t ht
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
      set δ := min (1 / 2 : ℝ) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ_le1 : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      refine ⟨⟨δ, ⟨hδ_pos, by linarith⟩⟩, hsub ⟨?_, mem_Ioi.mpr hδ_pos⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact hδ_lt
    obtain ⟨u₁, hu₁⟩ := hlt_a.exists
    obtain ⟨u₂, hu₂⟩ := hlt_b.exists
    have : PreconnectedSpace (Ioo (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    have hconn : IsConnected (range S) := by
      rw [← image_univ]
      exact ⟨⟨S u₀', mem_image_of_mem S (mem_univ _)⟩,
        isPreconnected_univ.image S hS_cont.continuousOn⟩
    exact hconn.Icc_subset ⟨u₁, rfl⟩ ⟨u₂, rfl⟩ ⟨hu₁, hu₂⟩
  let e : Ioo (0 : ℝ) 1 ≃ ℝ := Equiv.ofBijective S ⟨hS_strict.injective, hS_surj⟩
  let c : ℝ → StripPolyPoint poly hpoly W := fun s ↦ q (e.symm s)
  have he0 : e u₀' = 0 := by
    simp only [e, Equiv.ofBijective_apply, S, u₀', le_refl, ↓reduceIte, dist_self]
  have hc0 : c 0 = q u₀' := congr_arg q (e.symm_apply_eq.mpr he0.symm)
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · rw [Metric.isIsometricLine_iff]
    intro s₁ s₂
    dsimp only [c]
    rw [← hS_abs, show S (e.symm s₁) = s₁ from e.apply_symm_apply s₁,
      show S (e.symm s₂) = s₂ from e.apply_symm_apply s₂]
  · rw [hc0]
  · ext z
    simp only [mem_image, mem_univ, true_and, c, openSegment_eq_image]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(e.symm s).1, (e.symm s).2, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨e ⟨u, hu⟩, by simp [q]⟩
  · intro u hu
    refine ⟨e ⟨u, hu⟩, ?_, fun hle ↦ ?_⟩
    · dsimp only [c]; rw [Equiv.symm_apply_apply]
    · rw [hc0]; dsimp only [c]; rw [Equiv.symm_apply_apply]
      simp [e, S, hle]

/-- Every open Euclidean chord `openSegment ℝ a b ⊆ interior (poly.hull ℝ)` with endpoints
$a, b \in \partial P$ is the image of an isometric geodesic line (`Metric.IsIsometricLine`)
in `StripPolyPoint`. -/
theorem stripLine_isIsometricLine {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    {a b : ℂ} (ha : a ∈ frontier (poly.hull ℝ)) (hb : b ∈ frontier (poly.hull ℝ)) (hab : a ≠ b)
    (hchord : openSegment ℝ a b ⊆ interior (poly.hull ℝ)) :
    ∃ c : ℝ → StripPolyPoint poly hpoly W,
      Metric.IsIsometricLine c ∧ (fun s ↦ (c s).val) '' univ = openSegment ℝ a b := by
  obtain ⟨c, hc, _, hrange, _⟩ :=
    exists_chord_isIsometricLine ha hb hab hchord (u₀ := 1 / 2) (by norm_num)
  exact ⟨c, hc, hrange⟩

private lemma exists_chord_endpoints {poly : Polygon ℂ n}
    {x y : ℂ} (hx : x ∈ interior (poly.hull ℝ)) (hy : y ∈ interior (poly.hull ℝ)) (hxy : x ≠ y) :
    ∃ a b : ℂ, a ∈ frontier (poly.hull ℝ) ∧ b ∈ frontier (poly.hull ℝ) ∧ a ≠ b ∧
      openSegment ℝ a b ⊆ interior (poly.hull ℝ) ∧
      ∃ u₀ u₁ : ℝ, u₀ ∈ Ioo (0 : ℝ) 1 ∧ u₁ ∈ Ioo (0 : ℝ) 1 ∧ u₀ < u₁ ∧
        x = (1 - u₀) • a + u₀ • b ∧ y = (1 - u₁) • a + u₁ • b := by
  set v := y - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have exit_lemma : ∀ (w : ℂ) (hw : w ≠ 0),
      ∃ t : ℝ, 0 < t ∧ x + t • w ∈ frontier (poly.hull ℝ) ∧
        ∀ s : ℝ, 0 ≤ s → s < t → x + s • w ∈ interior (poly.hull ℝ) := by
    intro w hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set T := {t : ℝ | 0 ≤ t ∧ x + t • w ∈ interior (poly.hull ℝ)}
    have h0T : (0 : ℝ) ∈ T := ⟨le_rfl, by simpa using hx⟩
    have hbdd : BddAbove T := by
      obtain ⟨R, hR⟩ := poly.isBounded_hull.subset_closedBall x
      refine ⟨R / ‖w‖, fun t ht ↦ ?_⟩
      have hmem : x + t • w ∈ Metric.closedBall x R := hR (interior_subset ht.2)
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1] at hmem
      exact (le_div_iff₀ hw_pos).mpr hmem
    set t := sSup T
    have ht_pos : 0 < t := by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hmem : r / (2 * ‖w‖) ∈ T := by
        refine ⟨by positivity, hball ?_⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have : r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp [hw_pos.ne']
        linarith
      exact lt_of_lt_of_le (by positivity) (le_csSup hbdd hmem)
    have hmem_int : ∀ s : ℝ, 0 ≤ s → s < t → x + s • w ∈ interior (poly.hull ℝ) := by
      intro s hs hst
      obtain ⟨t', ht'T, hst'⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩ hst
      have ht'_pos : 0 < t' := lt_of_le_of_lt hs hst'
      have hcomb : x + s • w = (1 - s / t') • x + (s / t') • (x + t' • w) := by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ ht'_pos.ne']; module
      rw [hcomb]
      exact (poly.convex_hull (R := ℝ)).interior hx ht'T.2
        (sub_nonneg.mpr ((div_le_one ht'_pos).mpr hst'.le))
        (div_nonneg hs ht'_pos.le) (sub_add_cancel 1 _)
    have hnot_int : x + t • w ∉ interior (poly.hull ℝ) := by
      intro hint
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
      have hmem : t + r / (2 * ‖w‖) ∈ T := by
        refine ⟨by linarith [ht_pos, div_pos hr (by positivity : (0 : ℝ) < 2 * ‖w‖)], hball ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : (x + (t + r / (2 * ‖w‖)) • w) - (x + t • w) = (r / (2 * ‖w‖)) • w := by
          module
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp [hw_pos.ne']
        linarith
      have hle := le_csSup hbdd hmem
      have : 0 < r / (2 * ‖w‖) := by positivity
      linarith
    have hcl : x + t • w ∈ closure (poly.hull ℝ) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set δ := min (t / 2) (ε / (2 * ‖w‖))
      have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
      refine ⟨x + (t - δ) • w, interior_subset (hmem_int (t - δ)
        (by linarith [min_le_left (t / 2) (ε / (2 * ‖w‖))]) (by linarith)), ?_⟩
      rw [dist_eq_norm]
      have hdiff : (x + t • w) - (x + (t - δ) • w) = δ • w := by module
      rw [hdiff, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      calc δ * ‖w‖ ≤ (ε / (2 * ‖w‖)) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hw_pos.le
        _ = ε / 2 := by field_simp [hw_pos.ne']
        _ < ε := by linarith
    exact ⟨t, ht_pos, ⟨hcl, hnot_int⟩, hmem_int⟩
  obtain ⟨tPos, htPos_pos, hb_fr, hpos_int⟩ := exit_lemma v hv
  obtain ⟨tNeg, htNeg_pos, ha_fr, hneg_int⟩ := exit_lemma (-v) (neg_ne_zero.mpr hv)
  have htPos_gt1 : 1 < tPos := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hb_fr.2 (by simpa [v] using hy)
    · have hcomb : x + tPos • v = (1 - tPos) • x + tPos • y := by simp only [v]; module
      exact hb_fr.2 (hcomb ▸ (poly.convex_hull (R := ℝ)).interior hx hy (sub_nonneg.mpr hlt.le)
        htPos_pos.le (sub_add_cancel 1 _))
  set a := x + tNeg • (-v)
  set b := x + tPos • v
  have hsum_pos : 0 < tNeg + tPos := by linarith
  have hab : a ≠ b := by
    intro h
    have h0 : (tNeg + tPos) • v = 0 := by
      have : b - a = (tNeg + tPos) • v := by simp only [a, b]; module
      rw [← this, h, sub_self]
    exact hv ((smul_eq_zero.mp h0).resolve_left hsum_pos.ne')
  have hchord : openSegment ℝ a b ⊆ interior (poly.hull ℝ) := by
    rintro z ⟨α, β, hα, hβ, hαβ, rfl⟩
    set s := β * (tNeg + tPos) - tNeg
    have hz_eq : α • a + β • b = x + s • v := by
      have hα_eq : α = 1 - β := by linarith
      rw [hα_eq]; simp only [a, b, s]; module
    rw [hz_eq]
    rcases le_or_gt 0 s with hs | hs
    · exact hpos_int s hs (by dsimp only [s]; nlinarith)
    · have : x + s • v = x + (-s) • (-v) := by module
      rw [this]
      exact hneg_int (-s) (by linarith) (by dsimp only [s]; nlinarith)
  refine ⟨a, b, ha_fr, hb_fr, hab, hchord, tNeg / (tNeg + tPos), (tNeg + 1) / (tNeg + tPos),
    ⟨div_pos htNeg_pos hsum_pos, (div_lt_one hsum_pos).mpr (by linarith)⟩,
    ⟨div_pos (by linarith) hsum_pos, (div_lt_one hsum_pos).mpr (by linarith)⟩,
    div_lt_div_of_pos_right (by linarith) hsum_pos, ?_, ?_⟩
  · have h1 : 1 - tNeg / (tNeg + tPos) = tPos / (tNeg + tPos) := by
      field_simp [hsum_pos.ne']; ring
    rw [h1]; simp only [a, b]
    calc x = ((tPos + tNeg) / (tNeg + tPos)) • x +
            ((tNeg * tPos - tPos * tNeg) / (tNeg + tPos)) • v := by
          rw [show tPos + tNeg = tNeg + tPos by ring, div_self hsum_pos.ne',
            show tNeg * tPos - tPos * tNeg = 0 by ring, zero_div, one_smul, zero_smul, add_zero]
      _ = (tPos / (tNeg + tPos)) • (x + tNeg • -v) + (tNeg / (tNeg + tPos)) • (x + tPos • v) := by
          module
  · have h1 : 1 - (tNeg + 1) / (tNeg + tPos) = (tPos - 1) / (tNeg + tPos) := by
      field_simp [hsum_pos.ne']; ring
    rw [h1]; simp only [a, b, v]
    have hden : tNeg + tPos ≠ 0 := hsum_pos.ne'
    calc y = x + (1 : ℝ) • (y - x) := by module
      _ = ((tPos - 1 + (tNeg + 1)) / (tNeg + tPos)) • x +
          (((tNeg + 1) * tPos - (tPos - 1) * tNeg) / (tNeg + tPos)) • (y - x) := by
          rw [show tPos - 1 + (tNeg + 1) = tNeg + tPos by ring,
            show (tNeg + 1) * tPos - (tPos - 1) * tNeg = tNeg + tPos by ring,
            div_self hden]; module
      _ = ((tPos - 1) / (tNeg + tPos)) • (x + tNeg • -(y - x)) +
          ((tNeg + 1) / (tNeg + tPos)) • (x + tPos • (y - x)) := by module

private lemma exists_isIsometricLine_through {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    {x y : StripPolyPoint poly hpoly W} (hxy : x ≠ y) :
    ∃ c : ℝ → StripPolyPoint poly hpoly W,
      Metric.IsIsometricLine c ∧ c 0 = x ∧ c (dist x y) = y ∧
      ∃ a b : ℂ, a ∈ frontier (poly.hull ℝ) ∧ b ∈ frontier (poly.hull ℝ) ∧ a ≠ b ∧
        (fun s ↦ (c s).val) '' univ = openSegment ℝ a b := by
  have hxy_val : x.val ≠ y.val := fun h ↦ hxy (StripPolyPoint.ext h)
  obtain ⟨a, b, ha, hb, hab, hchord, u₀, u₁, hu₀, hu₁, hu01, hx_eq, hy_eq⟩ :=
    exists_chord_endpoints x.mem y.mem hxy_val
  obtain ⟨c, hc_line, hc0_val, hrange, hall⟩ :=
    exists_chord_isIsometricLine (W := W) ha hb hab hchord hu₀
  have hc0 : c 0 = x := StripPolyPoint.ext (hc0_val.trans hx_eq.symm)
  obtain ⟨s₁, hs₁_val, hs₁_eq⟩ := hall u₁ hu₁
  have hcs₁ : c s₁ = y := StripPolyPoint.ext (hs₁_val.trans hy_eq.symm)
  have hs₁ : s₁ = dist x y := by rw [hs₁_eq hu01.le, hc0, hcs₁]
  exact ⟨c, hc_line, hc0, hs₁ ▸ hcs₁, a, b, ha, hb, hab, hrange⟩

/-- `StripPolyPoint poly hpoly W` is a straight space (`Metric.IsStraightSpace`): every pair of
distinct points lies on a unique isometric line. -/
instance instIsStraightSpaceStripPolyPoint {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly} :
    Metric.IsStraightSpace (StripPolyPoint poly hpoly W) where
  exists_isIsometricLine {x y} hxy := by
    obtain ⟨c, hc, hc0, hcd, _⟩ := exists_isIsometricLine_through hxy
    exact ⟨c, hc, hc0, hcd⟩
  unique_isIsometricLine {x y γ₁ γ₂} hxy hγ₁ hγ₂ h0₁ hd₁ h0₂ hd₂ := by
    funext s
    have hd_pos : 0 < dist x y := dist_pos.mpr hxy
    set M := max (dist x y) (|s| + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le hd_pos (le_max_left _ _)
    have hseg_line : ∀ {γ : ℝ → StripPolyPoint poly hpoly W}, Metric.IsIsometricLine γ →
        γ 0 = x → γ (dist x y) = y →
        ∀ t ∈ Icc (-M) M, (γ t).val ∈ affineSpan ℝ ({x.val, y.val} : Set ℂ) := by
      intro γ hγ hγ0 hγd t ht
      rw [Metric.isIsometricLine_iff] at hγ
      have hseg : TauCeti.IsGeodesicSegment (fun u ↦ γ (-M + u * (2 * M))) (γ (-M)) (γ M) := by
        refine ⟨by simp, by simp [show -M + 2 * M = M by ring], fun u₁ _ u₂ _ ↦ ?_⟩
        rw [hγ, hγ]
        have h1 : -M + u₁ * (2 * M) - (-M + u₂ * (2 * M)) = (u₁ - u₂) * (2 * M) := by ring
        have h2 : -M - M = -(2 * M) := by ring
        rw [h1, h2, abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 2 * M)]
      have h0_mem : (γ 0).val ∈ segment ℝ (γ (-M)).val (γ M).val := by
        have h := range_isGeodesicSegment_strip_eq_segment hseg
        rw [← h]
        refine ⟨1 / 2, by norm_num, ?_⟩
        dsimp only
        rw [show -M + 1 / 2 * (2 * M) = 0 by ring]
      have hd_mem : (γ (dist x y)).val ∈ segment ℝ (γ (-M)).val (γ M).val := by
        have h := range_isGeodesicSegment_strip_eq_segment hseg
        rw [← h]
        refine ⟨(dist x y + M) / (2 * M), ⟨by positivity, (div_le_one (by linarith)).mpr
          (by linarith [le_max_left (dist x y) (|s| + 1)])⟩, ?_⟩
        dsimp only
        have : -M + (dist x y + M) / (2 * M) * (2 * M) = dist x y := by
          field_simp [hM_pos.ne']; ring
        rw [this]
      have ht_mem : (γ t).val ∈ segment ℝ (γ (-M)).val (γ M).val := by
        have h := range_isGeodesicSegment_strip_eq_segment hseg
        rw [← h]
        refine ⟨(t + M) / (2 * M), ⟨div_nonneg (by linarith [ht.1]) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith [ht.2])⟩, ?_⟩
        dsimp only
        have : -M + (t + M) / (2 * M) * (2 * M) = t := by field_simp [hM_pos.ne']; ring
        rw [this]
      rw [hγ0] at h0_mem; rw [hγd] at hd_mem
      have hne_end : (γ (-M)).val ≠ (γ M).val := by
        intro heq
        have := congr_arg (fun p ↦ dist p (γ M)) (StripPolyPoint.ext heq)
        rw [dist_self, hγ] at this
        have h2 : |-M - M| = 2 * M := by
          rw [show -M - M = -(2 * M) by ring, abs_neg, abs_of_pos (by linarith)]
        linarith
      have hseg_sub : ∀ {p : ℂ}, p ∈ segment ℝ (γ (-M)).val (γ M).val →
          p ∈ affineSpan ℝ ({(γ (-M)).val, (γ M).val} : Set ℂ) := by
        intro p hp
        exact affineSegment_subset_affineSpan ℝ (γ (-M)).val (γ M).val
          (affineSegment_eq_segment ℝ (γ (-M)).val (γ M).val ▸ hp)
      have hspan_le : affineSpan ℝ ({x.val, y.val} : Set ℂ) ≤
          affineSpan ℝ ({(γ (-M)).val, (γ M).val} : Set ℂ) := by
        rw [affineSpan_le]
        rintro p (rfl | rfl)
        · exact hseg_sub h0_mem
        · exact hseg_sub hd_mem
      have hfin1 : Module.finrank ℝ (affineSpan ℝ ({x.val, y.val} : Set ℂ)).direction = 1 := by
        rw [direction_affineSpan, vectorSpan_pair]
        exact finrank_span_singleton (sub_ne_zero.mpr (fun h ↦ hxy (StripPolyPoint.ext h)))
      have hfin2 : Module.finrank ℝ
          (affineSpan ℝ ({(γ (-M)).val, (γ M).val} : Set ℂ)).direction = 1 := by
        rw [direction_affineSpan, vectorSpan_pair]
        exact finrank_span_singleton (sub_ne_zero.mpr hne_end)
      have hdir_eq : (affineSpan ℝ ({x.val, y.val} : Set ℂ)).direction =
          (affineSpan ℝ ({(γ (-M)).val, (γ M).val} : Set ℂ)).direction :=
        Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hspan_le)
          (hfin1.trans hfin2.symm)
      have hspan_eq : affineSpan ℝ ({x.val, y.val} : Set ℂ) =
          affineSpan ℝ ({(γ (-M)).val, (γ M).val} : Set ℂ) :=
        AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir_eq
          ⟨x.val, subset_affineSpan ℝ _ (by simp)⟩ hspan_le
      rw [hspan_eq]
      exact hseg_sub ht_mem
    have hs_mem : s ∈ Icc (-M) M := by
      have hle : |s| ≤ M := le_trans (by linarith) (le_max_right (dist x y) (|s| + 1))
      exact abs_le.mp hle
    have h1 := hseg_line hγ₁ h0₁ hd₁ s hs_mem
    have h2 := hseg_line hγ₂ h0₂ hd₂ s hs_mem
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h1 h2
    obtain ⟨t₁, ht₁⟩ := h1
    obtain ⟨t₂, ht₂⟩ := h2
    have hlin_dist : ∀ (u₁ u₂ : ℝ) (p₁ p₂ : StripPolyPoint poly hpoly W),
        AffineMap.lineMap x.val y.val u₁ = p₁.val →
        AffineMap.lineMap x.val y.val u₂ = p₂.val →
        dist x p₁ = dist x p₂ → dist y p₁ = dist y p₂ → p₁ = p₂ := by
      intro u₁ u₂ p₁ p₂ hp₁ hp₂ hdx hdy
      have hsame_sign : (0 ≤ u₁ ∧ 0 ≤ u₂) ∨ (u₁ ≤ 0 ∧ u₂ ≤ 0) := by
        by_contra hnot
        push Not at hnot
        have hcase : ∀ (a b : ℝ) (pa pb : StripPolyPoint poly hpoly W),
            AffineMap.lineMap x.val y.val a = pa.val →
            AffineMap.lineMap x.val y.val b = pb.val →
            a < 0 → 0 < b → dist x pa = dist x pb → dist y pa = dist y pb → False := by
          intro a b pa pb hpa hpb ha hb hdx' hdy'
          have hx_seg : x.val ∈ segment ℝ pa.val y.val := by
            refine ⟨1 / (1 - a), -a / (1 - a), div_nonneg zero_le_one (by linarith),
              div_nonneg (by linarith) (by linarith),
              by field_simp [show 1 - a ≠ 0 by linarith]; ring, ?_⟩
            rw [← hpa, AffineMap.lineMap_apply_module']
            have h1a : 1 - a ≠ 0 := by linarith
            calc (1 / (1 - a)) • (a • (y.val - x.val) + x.val) + (-a / (1 - a)) • y.val
                = ((1 - a) / (1 - a)) • x.val + ((a - a) / (1 - a)) • y.val := by module
              _ = x.val := by
                  rw [div_self h1a, sub_self, zero_div, one_smul, zero_smul, add_zero]
          have hadd_a := stripDist_add_of_mem_segment (x := pa) (y := y) (z := x) hx_seg
          rw [dist_comm pa x, dist_comm pa y] at hadd_a
          rcases le_or_gt b 1 with hb1 | hb1
          · have hb_seg : pb.val ∈ segment ℝ x.val y.val := by
              rw [← hpb, AffineMap.lineMap_apply_module']
              refine ⟨1 - b, b, by linarith, hb.le, sub_add_cancel 1 b, by module⟩
            have hadd_b := stripDist_add_of_mem_segment (x := x) (y := y) (z := pb) hb_seg
            rw [dist_comm pb y] at hadd_b
            have hpb_pos : 0 < dist x pb := dist_pos.mpr (fun heq ↦ by
              have hv := congr_arg StripPolyPoint.val heq
              rw [← hpb, AffineMap.lineMap_apply_module'] at hv
              have h0 : b • (y.val - x.val) = 0 := by
                have := sub_eq_zero.mpr hv.symm; simpa using this
              exact (sub_ne_zero.mpr (fun h ↦ hxy (StripPolyPoint.ext h.symm)))
                ((smul_eq_zero.mp h0).resolve_left hb.ne'))
            linarith
          · have hy_seg : y.val ∈ segment ℝ x.val pb.val := by
              refine ⟨(b - 1) / b, 1 / b, div_nonneg (by linarith) hb.le,
                div_nonneg zero_le_one hb.le,
                by field_simp [hb.ne']; ring, ?_⟩
              rw [← hpb, AffineMap.lineMap_apply_module']
              calc ((b - 1) / b) • x.val + (1 / b) • (b • (y.val - x.val) + x.val)
                  = ((b - 1 + 1 - b) / b) • x.val + (b / b) • y.val := by module
                _ = y.val := by rw [show b - 1 + 1 - b = 0 by ring, zero_div, zero_smul,
                    div_self hb.ne', one_smul, zero_add]
            have hadd_b := stripDist_add_of_mem_segment (x := x) (y := pb) (z := y) hy_seg
            linarith
        rcases lt_trichotomy u₁ 0 with h1 | rfl | h1
        · rcases lt_trichotomy u₂ 0 with h2 | rfl | h2
          · exact (hnot.2 h1.le).not_ge h2.le
          · exact (hnot.2 h1.le).not_ge le_rfl
          · exact hcase u₁ u₂ p₁ p₂ hp₁ hp₂ h1 h2 hdx hdy
        · rcases le_total 0 u₂ with h2 | h2
          · exact (hnot.1 le_rfl).not_ge h2
          · exact (hnot.2 le_rfl).not_ge h2
        · rcases lt_trichotomy u₂ 0 with h2 | rfl | h2
          · exact hcase u₂ u₁ p₂ p₁ hp₂ hp₁ h2 h1 hdx.symm hdy.symm
          · exact (hnot.1 h1.le).not_ge le_rfl
          · exact (hnot.1 h1.le).not_ge h2.le
      have hseg_order : ∀ (a b : ℝ) (pa pb : StripPolyPoint poly hpoly W),
          AffineMap.lineMap x.val y.val a = pa.val →
          AffineMap.lineMap x.val y.val b = pb.val →
          0 ≤ a → a < b → dist x pa < dist x pb := by
        intro a b pa pb hpa hpb ha hab
        have hseg : pa.val ∈ segment ℝ x.val pb.val := by
          have hb_pos : 0 < b := lt_of_le_of_lt ha hab
          refine ⟨1 - a / b, a / b, sub_nonneg.mpr ((div_le_one hb_pos).mpr hab.le),
            div_nonneg ha hb_pos.le, sub_add_cancel 1 _, ?_⟩
          rw [← hpa, ← hpb, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
          have hmul : (a / b) * b = a := div_mul_cancel₀ a hb_pos.ne'
          calc (1 - a / b) • x.val + (a / b) • (b • (y.val - x.val) + x.val)
              = ((a / b) * b) • (y.val - x.val) + x.val := by module
            _ = a • (y.val - x.val) + x.val := by rw [hmul]
        have hadd := stripDist_add_of_mem_segment hseg
        have hne : pa ≠ pb := fun heq ↦ by
          have hv := congr_arg StripPolyPoint.val heq
          rw [← hpa, ← hpb, AffineMap.lineMap_apply_module',
            AffineMap.lineMap_apply_module'] at hv
          have h0 : (b - a) • (y.val - x.val) = 0 := by
            have : (b • (y.val - x.val) + x.val) - (a • (y.val - x.val) + x.val) =
                (b - a) • (y.val - x.val) := by module
            rw [← this, hv, sub_self]
          exact (sub_ne_zero.mpr (fun h ↦ hxy (StripPolyPoint.ext h.symm)))
            ((smul_eq_zero.mp h0).resolve_left (sub_pos.mpr hab).ne')
        linarith [dist_pos.mpr hne]
      have hseg_order_neg : ∀ (a b : ℝ) (pa pb : StripPolyPoint poly hpoly W),
          AffineMap.lineMap x.val y.val a = pa.val →
          AffineMap.lineMap x.val y.val b = pb.val →
          b ≤ 0 → a < b → dist x pb < dist x pa := by
        intro a b pa pb hpa hpb hb hab
        have hseg : pb.val ∈ segment ℝ pa.val x.val := by
          have ha_neg : a < 0 := lt_of_lt_of_le hab hb
          have hna : 0 < -a := neg_pos.mpr ha_neg
          refine ⟨(-b) / (-a), 1 - (-b) / (-a), div_nonneg (neg_nonneg.mpr hb) hna.le,
            sub_nonneg.mpr ((div_le_one hna).mpr (neg_le_neg hab.le)), by ring, ?_⟩
          rw [← hpa, ← hpb, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
          have hmul : ((-b) / (-a)) * a = b := by
            rw [neg_div_neg_eq, div_mul_cancel₀ b ha_neg.ne]
          calc ((-b) / (-a)) • (a • (y.val - x.val) + x.val) + (1 - (-b) / (-a)) • x.val
              = (((-b) / (-a)) * a) • (y.val - x.val) + x.val := by module
            _ = b • (y.val - x.val) + x.val := by rw [hmul]
        have hadd := stripDist_add_of_mem_segment hseg
        have hne : pa ≠ pb := fun heq ↦ by
          have hv := congr_arg StripPolyPoint.val heq
          rw [← hpa, ← hpb, AffineMap.lineMap_apply_module',
            AffineMap.lineMap_apply_module'] at hv
          have h0 : (b - a) • (y.val - x.val) = 0 := by
            have : (b • (y.val - x.val) + x.val) - (a • (y.val - x.val) + x.val) =
                (b - a) • (y.val - x.val) := by module
            rw [← this, hv, sub_self]
          exact (sub_ne_zero.mpr (fun h ↦ hxy (StripPolyPoint.ext h.symm)))
            ((smul_eq_zero.mp h0).resolve_left (sub_pos.mpr hab).ne')
        rw [dist_comm pa pb, dist_comm pb x, dist_comm pa x] at hadd
        linarith [dist_pos.mpr hne.symm]
      have hu_eq : u₁ = u₂ := by
        rcases hsame_sign with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
        · rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
          · exact absurd hdx (ne_of_lt (hseg_order u₁ u₂ p₁ p₂ hp₁ hp₂ hu1 hlt))
          · exact heq
          · exact absurd hdx (ne_of_gt (hseg_order u₂ u₁ p₂ p₁ hp₂ hp₁ hu2 hgt))
        · rcases lt_trichotomy u₁ u₂ with hlt | heq | hgt
          · exact absurd hdx (ne_of_gt (hseg_order_neg u₁ u₂ p₁ p₂ hp₁ hp₂ hu2 hlt))
          · exact heq
          · exact absurd hdx (ne_of_lt (hseg_order_neg u₂ u₁ p₂ p₁ hp₂ hp₁ hu1 hgt))
      exact StripPolyPoint.ext (by rw [← hp₁, ← hp₂, hu_eq])
    rw [Metric.isIsometricLine_iff] at hγ₁ hγ₂
    refine hlin_dist t₁ t₂ (γ₁ s) (γ₂ s) ht₁ ht₂ ?_ ?_
    · calc dist x (γ₁ s) = dist (γ₁ 0) (γ₁ s) := by rw [h0₁]
        _ = |0 - s| := hγ₁ 0 s
        _ = dist (γ₂ 0) (γ₂ s) := (hγ₂ 0 s).symm
        _ = dist x (γ₂ s) := by rw [h0₂]
    · calc dist y (γ₁ s) = dist (γ₁ (dist x y)) (γ₁ s) := by rw [hd₁]
        _ = |dist x y - s| := hγ₁ (dist x y) s
        _ = dist (γ₂ (dist x y)) (γ₂ s) := (hγ₂ (dist x y) s).symm
        _ = dist y (γ₂ s) := by rw [hd₂]

/-- `StripPolyPoint poly hpoly W` is geodesically complete (`TauCeti.IsGeodesicallyComplete`). -/
theorem isGeodesicallyComplete_stripPolyPoint {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly} :
    TauCeti.IsGeodesicallyComplete (StripPolyPoint poly hpoly W) := by
  rw [TauCeti.isGeodesicallyComplete_iff]
  intro x y γ hγ
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x.val x.mem
    let y' : StripPolyPoint poly hpoly W := ⟨x.val + (r / 2 : ℝ), hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith)⟩
    have hxy' : x ≠ y' := fun h ↦ by
      have hv := congr_arg StripPolyPoint.val h
      simp only [y'] at hv
      have : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination -hv
      have hr2 : r / 2 = 0 := Complex.ofReal_eq_zero.mp this
      linarith
    obtain ⟨c, hc_line, hc0, _⟩ := exists_isIsometricLine_through hxy'
    refine ⟨c, hc_line, fun t ht ↦ ?_⟩
    have hγt : γ t = x := dist_eq_zero.mp
      (by rw [dist_comm, hγ.dist_source_apply ht, dist_self, mul_zero])
    rw [dist_self, mul_zero, hc0, hγt]
  · obtain ⟨c, hc_line, hc0, hcd, _⟩ := exists_isIsometricLine_through hxy
    refine ⟨c, hc_line, fun t ht ↦ ?_⟩
    have hseg : TauCeti.IsGeodesicSegment (fun u ↦ c (u * dist x y)) x y := by
      refine ⟨by rw [zero_mul, hc0], by rw [one_mul, hcd], fun u₁ _ u₂ _ ↦ ?_⟩
      rw [Metric.isIsometricLine_iff.mp hc_line, ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg]
    exact Metric.IsUniquelyGeodesicSpace.unique_geodesic hseg hγ t ht

/-- Conversely, the image in $\mathbb{C}$ of every isometric geodesic line in `StripPolyPoint`
is an open Euclidean chord `openSegment ℝ a b` with $a, b \in \partial P$. -/
theorem isIsometricLine_strip_range_eq_openSegment {poly : Polygon ℂ n}
    {hpoly : poly.IsStrictlyPosConvex Complex.orientation}
    {W : StripWeightedDirections poly hpoly}
    {c : ℝ → StripPolyPoint poly hpoly W} (hc : Metric.IsIsometricLine c) :
    ∃ a b : ℂ, a ∈ frontier (poly.hull ℝ) ∧ b ∈ frontier (poly.hull ℝ) ∧ a ≠ b ∧
      (fun s ↦ (c s).val) '' univ = openSegment ℝ a b := by
  have hc' := Metric.isIsometricLine_iff.mp hc
  have h01 : c 0 ≠ c 1 := by
    intro h
    have := hc' 0 1
    rw [h, dist_self] at this
    norm_num at this
  obtain ⟨c', hc'_line, hc'0, hc'd, a, b, ha, hb, hab, hrange⟩ :=
    exists_isIsometricLine_through h01
  have hd1 : dist (c 0) (c 1) = 1 := by rw [hc']; norm_num
  have hce : c = c' :=
    Metric.IsStraightSpace.unique_isIsometricLine h01 hc hc'_line rfl (by rw [hd1]) hc'0 hc'd
  exact ⟨a, b, ha, hb, hab, hce ▸ hrange⟩

end BoundaryAndCompleteness

/-! ### Non-Vacuity Instantiation for `StripPolyPoint` -/

section NonVacuity

private def stripSquarePolygon : Polygon ℂ 4 where
  vertices := ![⟨-1, -1⟩, ⟨1, -1⟩, ⟨1, 1⟩, ⟨-1, 1⟩]

private lemma stripSquarePolygon_apply (i : Fin 4) :
    stripSquarePolygon i =
      if i.val = 0 then ⟨-1, -1⟩
      else if i.val = 1 then ⟨1, -1⟩
      else if i.val = 2 then ⟨1, 1⟩
      else ⟨-1, 1⟩ := by
  fin_cases i <;> rfl

private lemma stripSquarePolygon_isStrictlyPosConvex :
    stripSquarePolygon.IsStrictlyPosConvex Complex.orientation := by
  rw [Polygon.isStrictlyPosConvex_iff]
  refine ⟨by omega, fun i k hki hkrot ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
  change 0 < Complex.orientation.areaForm
    (stripSquarePolygon (finRotate 4 i) - stripSquarePolygon i)
    (stripSquarePolygon k - stripSquarePolygon i)
  rw [Complex.areaForm]
  fin_cases i <;> fin_cases k
  all_goals first
    | exact absurd rfl hki
    | exact absurd (by decide) hkrot
    | (simp only [stripSquarePolygon_apply, finRotate_apply]; norm_num)

/-- Unconditional non-vacuity witness for `Polygon.IsStrictlyPosConvex Complex.orientation`,
`StripWeightedDirections`, and `StripPolyPoint` on the Euclidean square
$[-1, 1]^2 \subset \mathbb{C}$. -/
theorem nonempty_stripPolyPoint_square :
    ∃ (poly : Polygon ℂ 4) (hpoly : poly.IsStrictlyPosConvex Complex.orientation)
      (W : StripWeightedDirections poly hpoly), Nonempty (StripPolyPoint poly hpoly W) := by
  obtain ⟨W⟩ := nonempty_stripWeightedDirections stripSquarePolygon
    stripSquarePolygon_isStrictlyPosConvex
  have h0 : (0 : ℂ) ∈ interior (stripSquarePolygon.hull ℝ) := by
    rw [stripSquarePolygon_isStrictlyPosConvex.interior_hull_eq_iInter_openEdgeHalfPlane,
      mem_iInter]
    intro i
    rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def]
    change 0 < Complex.orientation.areaForm
      (stripSquarePolygon (finRotate 4 i) - stripSquarePolygon i)
      ((0 : ℂ) - stripSquarePolygon i)
    rw [Complex.areaForm]
    fin_cases i <;> simp only [stripSquarePolygon_apply, finRotate_apply] <;> norm_num
  exact ⟨stripSquarePolygon, stripSquarePolygon_isStrictlyPosConvex, W, ⟨⟨0, h0⟩⟩⟩

end NonVacuity

end Papers.arxiv_2311_05968
