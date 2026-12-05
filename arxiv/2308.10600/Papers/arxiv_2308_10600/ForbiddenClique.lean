module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2308_10600.Defs

import Papers.arxiv_2308_10600.StraightLineNonplanar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Forbidden Complete Subgraph `K_6` for Straight-Line RAC Drawings

Establishes the fundamental straight-line RAC crossing exclusions and proves that the complete
graph `K_6` does not admit a straight-line RAC drawing (`main.tex:609, 773`), accompanied by an
explicit straight-line RAC drawing of `K_5` showing sharpness.

## Main results

* `StraightLineDrawing.IsRAC.not_cross_fan`: no straight-line edge crosses two edges sharing an
  endpoint.
* `acute_wedge_not_both_perp`: a point in the opposite exterior wedge of an acute/right angle
  cannot project perpendicularly onto both open bounding segments.
* `completeGraph_edge_crossings_le_one`: in any straight-line RAC drawing of a complete graph,
  every edge is crossed by at most one other edge.
* `not_hasStraightLineRACDrawing_completeGraph_six`: `completeGraph (Fin 6)` admits no
  straight-line RAC drawing.
* `hasStraightLineRACDrawing_completeGraph_five`: explicit straight-line RAC witness for `K_5`.
-/

public section

namespace Papers.arxiv_2308_10600

open SimpleGraph

/-! ### 1. General Straight-Line RAC Crossing Exclusions -/

/-- Fan Lemma: in any straight-line RAC drawing, no edge crosses two distinct edges sharing a
common endpoint. -/
theorem StraightLineDrawing.IsRAC.not_cross_fan {V : Type*} {G : SimpleGraph V}
    {D : StraightLineDrawing G} (hD : D.IsRAC)
    {a b c d f : V} (hab : G.Adj a b) (hcd : G.Adj c d) (hcf : G.Adj c f) (hdf : d ≠ f)
    (h1 : s(a, b) ≠ s(c, d)) (h2 : s(a, b) ≠ s(c, f))
    (hc1 : SegProperCrosses (D.vertex a) (D.vertex b) (D.vertex c) (D.vertex d))
    (hc2 : SegProperCrosses (D.vertex a) (D.vertex b) (D.vertex c) (D.vertex f)) : False := by
  have hD' := D.isRAC_iff.mp hD
  have horth1 := hD' hab hcd h1 hc1
  have horth2 := hD' hab hcf h2 hc2
  have hba_ne : D.vertex b - D.vertex a ≠ 0 :=
    sub_ne_zero.mpr (fun h => hab.ne (D.vertex_injective h).symm)
  have hpar : cross2 (D.vertex d - D.vertex c) (D.vertex f - D.vertex c) = 0 :=
    cross2_eq_zero_of_orthogonal hba_ne horth1.symm horth2.symm
  obtain ⟨s₁, hs₁, t₁, ht₁, heq₁⟩ := (segProperCrosses_iff _ _ _ _).mp hc1
  obtain ⟨s₂, hs₂, t₂, ht₂, heq₂⟩ := (segProperCrosses_iff _ _ _ _).mp hc2
  -- Both crossing points lie on line `a b` and the same perpendicular through `c`, so they match.
  have hp_eq : segPt (D.vertex a) (D.vertex b) s₁ = segPt (D.vertex a) (D.vertex b) s₂ := by
    have hdiff : segPt (D.vertex a) (D.vertex b) s₁ - segPt (D.vertex a) (D.vertex b) s₂ =
        (s₁ - s₂) • (D.vertex b - D.vertex a) := by
      rw [segPt_eq, segPt_eq, Complex.real_smul, Complex.real_smul, Complex.real_smul]
      push_cast; ring
    have hperp : Orthogonal
        (segPt (D.vertex a) (D.vertex b) s₁ - segPt (D.vertex a) (D.vertex b) s₂)
        (D.vertex b - D.vertex a) := by
      rw [heq₁, heq₂, segPt_eq, segPt_eq]
      have hsub : D.vertex c + t₁ • (D.vertex d - D.vertex c) -
          (D.vertex c + t₂ • (D.vertex f - D.vertex c)) =
          t₁ • (D.vertex d - D.vertex c) + (-t₂) • (D.vertex f - D.vertex c) := by
        simp only [Complex.real_smul]; push_cast; ring
      rw [hsub, orthogonal_iff, dot2_add_left, dot2_smul_left, dot2_smul_left,
        dot2_comm (D.vertex d - D.vertex c), (orthogonal_iff _ _).mp horth1,
        dot2_comm (D.vertex f - D.vertex c), (orthogonal_iff _ _).mp horth2]
      ring
    rw [hdiff, orthogonal_iff, dot2_smul_left] at hperp
    have hs_eq : s₁ = s₂ := sub_eq_zero.mp ((mul_eq_zero.mp hperp).resolve_right
      (dot2_self_pos hba_ne).ne')
    rw [hs_eq]
  -- Hence `t₁ • (d - c) = t₂ • (f - c)` with `t₁, t₂ ∈ (0, 1)`
  have hvec : t₁ • (D.vertex d - D.vertex c) = t₂ • (D.vertex f - D.vertex c) := by
    have := heq₁.symm.trans (hp_eq.trans heq₂)
    rw [segPt_eq, segPt_eq] at this
    exact add_left_cancel this
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · apply D.vertex_notMem_openSeg hcd f
    refine (onOpenSeg_iff _ _ _).mpr
      ⟨t₁ / t₂, ⟨div_pos ht₁.1 ht₂.1, (div_lt_one ht₂.1).mpr hlt⟩, ?_⟩
    rw [segPt_eq]
    have hf : D.vertex f - D.vertex c = (t₁ / t₂) • (D.vertex d - D.vertex c) := by
      have h1 : (t₂⁻¹ : ℝ) • (t₁ • (D.vertex d - D.vertex c)) =
          (t₂⁻¹ : ℝ) • (t₂ • (D.vertex f - D.vertex c)) := congrArg (t₂⁻¹ • ·) hvec
      rw [smul_smul, smul_smul, inv_mul_cancel₀ ht₂.1.ne', one_smul, inv_mul_eq_div] at h1
      exact h1.symm
    rw [← hf]; ring
  · subst heq
    have : D.vertex d - D.vertex c = D.vertex f - D.vertex c :=
      smul_right_injective ℂ ht₁.1.ne' hvec
    exact hdf (D.vertex_injective (sub_left_inj.mp this))
  · apply D.vertex_notMem_openSeg hcf d
    refine (onOpenSeg_iff _ _ _).mpr
      ⟨t₂ / t₁, ⟨div_pos ht₂.1 ht₁.1, (div_lt_one ht₁.1).mpr hgt⟩, ?_⟩
    rw [segPt_eq]
    have hd : D.vertex d - D.vertex c = (t₂ / t₁) • (D.vertex f - D.vertex c) := by
      have h1 : (t₁⁻¹ : ℝ) • (t₁ • (D.vertex d - D.vertex c)) =
          (t₁⁻¹ : ℝ) • (t₂ • (D.vertex f - D.vertex c)) := congrArg (t₁⁻¹ • ·) hvec
      rw [smul_smul, smul_smul, inv_mul_cancel₀ ht₁.1.ne', one_smul, inv_mul_eq_div] at h1
      exact h1
    rw [← hd]; ring

/-- Acute Wedge Identity: if `0 ≤ dot2 u₁ u₂` (angle at apex is `≤ 90°`) and `0 < cross2 u₁ u₂`,
then any vector `w` in the opposite exterior wedge (`cross2 u₁ w < 0 ∧ cross2 w u₂ < 0`) satisfies
`dot2 w u₁ < 0` and `dot2 w u₂ < 0`, hence cannot project onto the open ray along `u₁` or `u₂`. -/
theorem acute_wedge_dot2_neg {u₁ u₂ w : ℂ} (hu₁ : u₁ ≠ 0)
    (hdot : 0 ≤ dot2 u₁ u₂) (hcr : 0 < cross2 u₁ u₂)
    (hw1 : cross2 u₁ w < 0) (hw2 : cross2 w u₂ < 0) :
    dot2 w u₁ < 0 := by
  have hid : cross2 u₁ u₂ * dot2 w u₁ =
      cross2 w u₂ * dot2 u₁ u₁ + cross2 u₁ w * dot2 u₁ u₂ := by
    rw [cross2_eq, cross2_eq, cross2_eq, dot2_eq, dot2_eq, dot2_eq]
    ring
  have h1 : cross2 w u₂ * dot2 u₁ u₁ < 0 := mul_neg_of_neg_of_pos hw2 (dot2_self_pos hu₁)
  have h2 : cross2 u₁ w * dot2 u₁ u₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw1.le hdot
  nlinarith

/-- In any straight-line RAC drawing of a complete graph `completeGraph V`, no edge crosses two
distinct edges. -/
theorem completeGraph_edge_crossings_le_one {V : Type*}
    {D : StraightLineDrawing (completeGraph V)} (hD : D.IsRAC)
    {a b c d e f : V} (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (h1 : s(a, b) ≠ s(c, d)) (h2 : s(a, b) ≠ s(e, f)) (h3 : s(c, d) ≠ s(e, f))
    (hc1 : SegProperCrosses (D.vertex a) (D.vertex b) (D.vertex c) (D.vertex d))
    (hc2 : SegProperCrosses (D.vertex a) (D.vertex b) (D.vertex e) (D.vertex f)) : False := by
  -- Disjointness of `{a, b}`, `{c, d}`, `{e, f}` via `not_cross_of_shared_vertex` and
  -- `not_cross_fan`
  have hrev2 : ∀ {p q r w : ℂ}, SegProperCrosses p q r w → SegProperCrosses p q w r := fun hc => by
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hc
    exact (segProperCrosses_iff _ _ _ _).mpr
      ⟨s, hs, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [segPt_one_sub]; exact heq⟩
  have hdisj_cf : c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hce; subst hce
      exact hD.not_cross_fan hab hcd hef (fun h => h3 (by rw [h])) h1 h2 hc1 hc2
    · intro hcf; subst hcf
      exact hD.not_cross_fan hab hcd hef.symm (fun h => h3 (by rw [h, Sym2.eq_swap])) h1
        (fun h => h2 (by rwa [Sym2.eq_swap (a := e)])) hc1 (hrev2 hc2)
    · intro hde; subst hde
      exact hD.not_cross_fan hab hcd.symm hef (fun h => h3 (by rw [h, Sym2.eq_swap]))
        (fun h => h1 (by rwa [Sym2.eq_swap (a := c)])) h2 (hrev2 hc1) hc2
    · intro hdf; subst hdf
      exact hD.not_cross_fan hab hcd.symm hef.symm (fun h => h3 (by rw [h]))
        (fun h => h1 (by rwa [Sym2.eq_swap (a := c)]))
        (fun h => h2 (by rwa [Sym2.eq_swap (a := e)])) (hrev2 hc1) (hrev2 hc2)
  -- Normalize `a ↦ 0`, `b ↦ 1`
  let φ := PlanarSim.normalizeZeroOne (fun h => hab (D.vertex_injective h))
  let D' := D.mapSim φ
  have hD' : D'.IsRAC := hD.mapSim φ
  have hD'_iff := D'.isRAC_iff.mp hD'
  have ha0 : D'.vertex a = 0 := by
    rw [D.mapSim_vertex]; exact PlanarSim.normalizeZeroOne_left _
  have hb1 : D'.vertex b = 1 := by
    rw [D.mapSim_vertex]; exact PlanarSim.normalizeZeroOne_right _
  have hc1' : SegProperCrosses (D'.vertex a) (D'.vertex b) (D'.vertex c) (D'.vertex d) := by
    simp only [D', StraightLineDrawing.mapSim_vertex]; exact φ.segProperCrosses_iff.mpr hc1
  have hc2' : SegProperCrosses (D'.vertex a) (D'.vertex b) (D'.vertex e) (D'.vertex f) := by
    simp only [D', StraightLineDrawing.mapSim_vertex]; exact φ.segProperCrosses_iff.mpr hc2
  -- Extract vertical coordinates for `c d` and `e f`
  have hver : ∀ {u v : V}, u ≠ v → s(a, b) ≠ s(u, v) →
      SegProperCrosses (D'.vertex a) (D'.vertex b) (D'.vertex u) (D'.vertex v) →
      ∃ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧ (D'.vertex u).re = x ∧ (D'.vertex v).re = x ∧
        ((0 < (D'.vertex u).im ∧ (D'.vertex v).im < 0) ∨
         ((D'.vertex u).im < 0 ∧ 0 < (D'.vertex v).im)) := by
    intro u v huv hne hcr
    have horth := (orthogonal_iff _ _).mp (hD'_iff hab huv hne hcr)
    rw [ha0, hb1, sub_zero, dot2_eq] at horth
    simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero, Complex.sub_re] at horth
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
    rw [ha0, hb1, segPt_eq, segPt_eq] at heq
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [Complex.add_re, zero_add, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, sub_zero,
      mul_one, zero_mul, add_zero, Complex.add_im, Complex.mul_im] at hre him
    have hre_eq : (D'.vertex u).re = (D'.vertex v).re := by linarith
    have hx_eq : (D'.vertex u).re = s := by
      rw [hre_eq, sub_self, mul_zero, add_zero] at hre
      exact hre_eq.trans hre.symm
    refine ⟨s, hs, hx_eq, by linarith, ?_⟩
    have hu_ne : (D'.vertex u).im ≠ 0 := by
      intro h0
      have hv0 : (D'.vertex v).im = 0 := by nlinarith [ht.1]
      apply huv
      apply D'.vertex_injective
      apply Complex.ext <;> linarith
    rcases lt_or_gt_of_ne hu_ne with hneg | hpos
    · right; exact ⟨hneg, by nlinarith [ht.1, ht.2]⟩
    · left; exact ⟨hpos, by nlinarith [ht.1, ht.2]⟩
  obtain ⟨x₁, hx₁, hcre, hdre, hcim⟩ := hver hcd h1 hc1'
  obtain ⟨x₂, hx₂, here, hfre, heim⟩ := hver hef h2 hc2'
  -- Helper: two vertical segments at `x₁ < x₂` in `(0, 1)` with `u₁.im > 0 > v₁.im` and `u₂.im > 0
  -- > v₂.im` contradict RAC
  have hcontra : ∀ {u₁ v₁ u₂ v₂ : V} {x y : ℝ},
      u₁ ≠ v₁ → u₂ ≠ v₂ → u₁ ≠ a → u₂ ≠ a → u₁ ≠ b → u₂ ≠ b →
      u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
      0 < x → x < y → y < 1 →
      (D'.vertex u₁).re = x → (D'.vertex v₁).re = x →
      (D'.vertex u₂).re = y → (D'.vertex v₂).re = y →
      0 < (D'.vertex u₁).im → (D'.vertex v₁).im < 0 →
      0 < (D'.vertex u₂).im → (D'.vertex v₂).im < 0 → False := by
    intro u₁ v₁ u₂ v₂ x y huv₁ huv₂ hu₁a hu₂a hu₁b hu₂b h12 h13 h22 h23
      hx0 hxy hy1 hu1r hv1r hu2r hv2r hu1i hv1i hu2i hv2i
    -- Edge `a u₂` at `x` has height `(x / y) * u₂.im > u₁.im`
    have hlt1 : (D'.vertex u₁).im < (x / y) * (D'.vertex u₂).im := by
      by_contra hle
      push Not at hle
      set hval := (x / y) * (D'.vertex u₂).im
      have hpos_val : 0 < hval := mul_pos (div_pos hx0 (hx0.trans hxy)) hu2i
      by_cases heq : hval = (D'.vertex u₁).im
      · apply D'.vertex_notMem_openSeg hu₂a.symm u₁
        refine (onOpenSeg_iff _ _ _).mpr ⟨x / y, ⟨div_pos hx0 (hx0.trans hxy),
          (div_lt_one (hx0.trans hxy)).mpr hxy⟩, ?_⟩
        rw [ha0, segPt_eq]; apply Complex.ext
        · simp only [zero_add, sub_zero, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, hu2r, hu1r]
          field_simp [(hx0.trans hxy).ne']
        · simp only [zero_add, sub_zero, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          exact heq
      · have hlt_v : hval < (D'.vertex u₁).im := lt_of_le_of_ne hle heq
        have hcross : SegProperCrosses (D'.vertex a) (D'.vertex u₂) (D'.vertex v₁) (D'.vertex u₁)
          := by
          refine (segProperCrosses_iff _ _ _ _).mpr
            ⟨x / y, ⟨div_pos hx0 (hx0.trans hxy), (div_lt_one (hx0.trans hxy)).mpr hxy⟩,
             (hval - (D'.vertex v₁).im) / ((D'.vertex u₁).im - (D'.vertex v₁).im),
             ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
               ?_⟩
          rw [ha0, segPt_eq, segPt_eq]; apply Complex.ext
          · simp only [zero_add, sub_zero, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.sub_re, hu2r, hu1r,
                hv1r]
            field_simp [(hx0.trans hxy).ne']
            ring
          · simp only [zero_add, sub_zero, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, Complex.add_im, Complex.sub_im]
            have hne_i : (D'.vertex u₁).im - (D'.vertex v₁).im ≠ 0 := by linarith
            field_simp [hne_i]
            ring
        have hne_e : s(a, u₂) ≠ s(v₁, u₁) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact h12 h'.symm
          · exact h22 h'.symm
        have horth := (orthogonal_iff _ _).mp (hD'_iff hu₂a.symm huv₁.symm hne_e hcross)
        rw [ha0, sub_zero, dot2_eq] at horth
        simp only [Complex.sub_re, Complex.sub_im, hu1r, hv1r, sub_self, mul_zero,
          zero_add] at horth
        have hne_i : (D'.vertex u₁).im - (D'.vertex v₁).im ≠ 0 := by linarith
        exact hu2i.ne' ((mul_eq_zero.mp horth).resolve_right hne_i)
    -- Edge `b u₁` at `y` has height `((1 - y) / (1 - x)) * u₁.im > u₂.im`
    have hlt2 : (D'.vertex u₂).im < ((1 - y) / (1 - x)) * (D'.vertex u₁).im := by
      by_contra hle
      push Not at hle
      set hval := ((1 - y) / (1 - x)) * (D'.vertex u₁).im
      have hpos_val : 0 < hval := mul_pos (div_pos (by linarith) (by linarith)) hu1i
      by_cases heq : hval = (D'.vertex u₂).im
      · apply D'.vertex_notMem_openSeg hu₁b.symm u₂
        refine (onOpenSeg_iff _ _ _).mpr ⟨(1 - y) / (1 - x),
          ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [hb1, segPt_eq]; apply Complex.ext
        · simp only [Complex.add_re, Complex.one_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero, hu1r, hu2r]
          have hne_x : 1 - x ≠ 0 := by linarith
          field_simp [hne_x]; ring
        · simp only [Complex.add_im, Complex.one_im, zero_add, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, sub_zero, zero_mul, add_zero]
          exact heq
      · have hlt_v : hval < (D'.vertex u₂).im := lt_of_le_of_ne hle heq
        have hcross : SegProperCrosses (D'.vertex b) (D'.vertex u₁) (D'.vertex v₂) (D'.vertex u₂)
          := by
          refine (segProperCrosses_iff _ _ _ _).mpr
            ⟨(1 - y) / (1 - x),
             ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
             (hval - (D'.vertex v₂).im) / ((D'.vertex u₂).im - (D'.vertex v₂).im),
             ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
               ?_⟩
          rw [hb1, segPt_eq, segPt_eq]; apply Complex.ext
          · simp only [Complex.add_re, Complex.one_re, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero,
              hu1r, hu2r, hv2r]
            have hne_x : 1 - x ≠ 0 := by linarith
            field_simp [hne_x]; ring
          · simp only [Complex.add_im, Complex.one_im, zero_add, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, sub_zero, zero_mul, add_zero]
            have hne_i : (D'.vertex u₂).im - (D'.vertex v₂).im ≠ 0 := by linarith
            field_simp [hne_i]; ring
        have hne_e : s(b, u₁) ≠ s(v₂, u₂) := by
          intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact h12 h'
          · exact h13 h'
        have horth := (orthogonal_iff _ _).mp (hD'_iff hu₁b.symm huv₂.symm hne_e hcross)
        rw [hb1, dot2_eq] at horth
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_im, sub_zero, hu2r, hv2r, sub_self,
          mul_zero, zero_add] at horth
        have hne_i : (D'.vertex u₂).im - (D'.vertex v₂).im ≠ 0 := by linarith
        exact hu1i.ne' ((mul_eq_zero.mp horth).resolve_right hne_i)
    have hmul : (D'.vertex u₁).im * (y * (1 - x)) < (x * (1 - y)) * (D'.vertex u₁).im := by
      have h1' : (D'.vertex u₁).im * y < x * (D'.vertex u₂).im := by
        rwa [div_mul_eq_mul_div, lt_div_iff₀ (hx0.trans hxy)] at hlt1
      have h2' : (D'.vertex u₂).im * (1 - x) < (1 - y) * (D'.vertex u₁).im := by
        rwa [div_mul_eq_mul_div, lt_div_iff₀ (by linarith : 0 < 1 - x)] at hlt2
      nlinarith
    have hdiff : 0 < (y - x) * (D'.vertex u₁).im := mul_pos (by linarith) hu1i
    nlinarith
  have hne_ab : ∀ {u : V}, (D'.vertex u).re ∈ Set.Ioo (0 : ℝ) 1 → u ≠ a ∧ u ≠ b := by
    intro u hu
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h; rw [ha0] at hu; simp at hu
    · subst h; rw [hb1] at hu; simp at hu
  have hca := (hne_ab (hcre ▸ hx₁)).1; have hcb := (hne_ab (hcre ▸ hx₁)).2
  have hda := (hne_ab (hdre ▸ hx₁)).1; have hdb := (hne_ab (hdre ▸ hx₁)).2
  have hea := (hne_ab (here ▸ hx₂)).1; have heb := (hne_ab (here ▸ hx₂)).2
  have hfa := (hne_ab (hfre ▸ hx₂)).1; have hfb := (hne_ab (hfre ▸ hx₂)).2
  -- Eliminate `x₁ = x₂`
  have hne_x : x₁ ≠ x₂ := by
    intro heqx
    subst heqx
    have hcol : ∀ {u₁ v₁ u₂ v₂ : V}, u₁ ≠ v₁ → u₂ ≠ v₂ → u₁ ≠ u₂ →
        (D'.vertex u₁).re = x₁ → (D'.vertex v₁).re = x₁ →
        (D'.vertex u₂).re = x₁ → (D'.vertex v₂).re = x₁ →
        0 < (D'.vertex u₁).im → (D'.vertex v₁).im < 0 →
        0 < (D'.vertex u₂).im → (D'.vertex v₂).im < 0 → False := by
      intro u₁ v₁ u₂ v₂ huv₁ huv₂ h12 hu1r hv1r hu2r hv2r hu1i hv1i hu2i hv2i
      rcases lt_trichotomy (D'.vertex u₁).im (D'.vertex u₂).im with hlt | heq | hgt
      · apply D'.vertex_notMem_openSeg huv₂.symm u₁
        refine (onOpenSeg_iff _ _ _).mpr
          ⟨((D'.vertex u₁).im - (D'.vertex v₂).im) / ((D'.vertex u₂).im - (D'.vertex v₂).im),
           ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [segPt_eq]; apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_re, zero_mul, hu1r, hu2r, hv2r, sub_self,
            mul_zero, add_zero]
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
          have hne_i : (D'.vertex u₂).im - (D'.vertex v₂).im ≠ 0 := by linarith
          field_simp [hne_i]; ring
      · exact h12 (D'.vertex_injective (Complex.ext (hu1r.trans hu2r.symm) heq))
      · apply D'.vertex_notMem_openSeg huv₁.symm u₂
        refine (onOpenSeg_iff _ _ _).mpr
          ⟨((D'.vertex u₂).im - (D'.vertex v₁).im) / ((D'.vertex u₁).im - (D'.vertex v₁).im),
           ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [segPt_eq]; apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_re, zero_mul, hu1r, hu2r, hv1r, sub_self,
            mul_zero, add_zero]
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero]
          have hne_i : (D'.vertex u₁).im - (D'.vertex v₁).im ≠ 0 := by linarith
          field_simp [hne_i]; ring
    rcases hcim with ⟨hc_p, hd_n⟩ | ⟨hc_n, hd_p⟩ <;> rcases heim with ⟨he_p, hf_n⟩ | ⟨he_n, hf_p⟩
    · exact hcol hcd hef hdisj_cf.1 hcre hdre here hfre hc_p hd_n he_p hf_n
    · exact hcol hcd hef.symm hdisj_cf.2.1 hcre hdre hfre here hc_p hd_n hf_p he_n
    · exact hcol hcd.symm hef hdisj_cf.2.2.1 hdre hcre here hfre hd_p hc_n he_p hf_n
    · exact hcol hcd.symm hef.symm hdisj_cf.2.2.2 hdre hcre hfre here hd_p hc_n hf_p he_n
  rcases lt_or_gt_of_ne hne_x with hlt | hgt <;>
    rcases hcim with ⟨hc_p, hd_n⟩ | ⟨hc_n, hd_p⟩ <;>
    rcases heim with ⟨he_p, hf_n⟩ | ⟨he_n, hf_p⟩
  · exact hcontra hcd hef hca hea hcb heb hdisj_cf.1 hdisj_cf.2.1 hdisj_cf.2.2.1
      hdisj_cf.2.2.2 hx₁.1 hlt hx₂.2 hcre hdre here hfre hc_p hd_n he_p hf_n
  · exact hcontra hcd hef.symm hca hfa hcb hfb hdisj_cf.2.1 hdisj_cf.1 hdisj_cf.2.2.2
      hdisj_cf.2.2.1 hx₁.1 hlt hx₂.2 hcre hdre hfre here hc_p hd_n hf_p he_n
  · exact hcontra hcd.symm hef hda hea hdb heb hdisj_cf.2.2.1 hdisj_cf.2.2.2 hdisj_cf.1
      hdisj_cf.2.1 hx₁.1 hlt hx₂.2 hdre hcre here hfre hd_p hc_n he_p hf_n
  · exact hcontra hcd.symm hef.symm hda hfa hdb hfb hdisj_cf.2.2.2 hdisj_cf.2.2.1
      hdisj_cf.2.1 hdisj_cf.1 hx₁.1 hlt hx₂.2 hdre hcre hfre here hd_p hc_n hf_p he_n
  · exact hcontra hef hcd hea hca heb hcb hdisj_cf.1.symm hdisj_cf.2.2.1.symm
      hdisj_cf.2.1.symm hdisj_cf.2.2.2.symm hx₂.1 hgt hx₁.2 here hfre hcre hdre he_p hf_n hc_p hd_n
  · exact hcontra hef.symm hcd hfa hca hfb hcb hdisj_cf.2.1.symm hdisj_cf.2.2.2.symm
      hdisj_cf.1.symm hdisj_cf.2.2.1.symm hx₂.1 hgt hx₁.2 hfre here hcre hdre hf_p he_n hc_p hd_n
  · exact hcontra hef hcd.symm hea hda heb hdb hdisj_cf.2.2.1.symm hdisj_cf.1.symm
      hdisj_cf.2.2.2.symm hdisj_cf.2.1.symm hx₂.1 hgt hx₁.2 here hfre hdre hcre he_p hf_n hd_p hc_n
  · exact hcontra hef.symm hcd.symm hfa hda hfb hdb hdisj_cf.2.2.2.symm hdisj_cf.2.1.symm
      hdisj_cf.2.2.1.symm hdisj_cf.1.symm hx₂.1 hgt hx₁.2 hfre here hdre hcre hf_p he_n hd_p hc_n

/-! ### 2. `K_6` Admits No Straight-Line RAC Drawing (`main.tex:609, 773`) -/

/-- Helper: in a normalized crossing `a = (-u, 0), b = (v, 0), c = (0, -w), d = (0, z)`,
a remaining vertex `e` in the open first quadrant (`x > 0, y > 0`) satisfies the strict product
inequalities `z * (u + x) < u * y` and `v * (w + y) < w * x`. -/
private theorem k6_quadrant_Q1_bounds {V : Type*}
    {D : StraightLineDrawing (completeGraph V)} (hD : D.IsRAC)
    {a b c d e : V} (hab : a ≠ b) (hcd : c ≠ d) (hdisj : s(a, b) ≠ s(c, d))
    (hcross : SegProperCrosses (D.vertex a) (D.vertex b) (D.vertex c) (D.vertex d))
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d)
    {u v w z : ℝ} (hu : 0 < u) (_hv : 0 < v) (hw : 0 < w) (_hz : 0 < z)
    (ha : D.vertex a = (-u : ℝ)) (hb : D.vertex b = (v : ℝ))
    (hc : D.vertex c = Complex.I * (-w : ℝ)) (hd : D.vertex d = Complex.I * (z : ℝ))
    (hxpos : 0 < (D.vertex e).re) (hypos : 0 < (D.vertex e).im) :
    z * (u + (D.vertex e).re) < u * (D.vertex e).im ∧
      v * (w + (D.vertex e).im) < w * (D.vertex e).re := by
  set x := (D.vertex e).re
  set y := (D.vertex e).im
  have hno_cd : ∀ {p : V}, p ≠ e → s(e, p) ≠ s(a, b) → s(e, p) ≠ s(c, d) →
      ¬ SegProperCrosses (D.vertex c) (D.vertex d) (D.vertex e) (D.vertex p) := by
    intro p hpe hne1 hne2 hcr
    exact completeGraph_edge_crossings_le_one hD hcd hab hpe.symm hdisj.symm hne2.symm hne1.symm
      ((segProperCrosses_iff _ _ _ _).mpr (by
        obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross
        exact ⟨t, ht, s, hs, heq.symm⟩)) hcr
  have hno_ab : ∀ {p : V}, p ≠ e → s(e, p) ≠ s(a, b) → s(e, p) ≠ s(c, d) →
      ¬ SegProperCrosses (D.vertex a) (D.vertex b) (D.vertex e) (D.vertex p) := by
    intro p hpe hne1 hne2 hcr
    exact completeGraph_edge_crossings_le_one hD hab hcd hpe.symm hdisj hne1.symm hne2.symm
      hcross hcr
  have hne_pair : ∀ {p : V}, p ≠ e → p = a ∨ p = b ∨ p = c ∨ p = d →
      s(e, p) ≠ s(a, b) ∧ s(e, p) ≠ s(c, d) := by
    intro p _ _
    constructor <;> intro h <;> rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hea h1
    · exact heb h1
    · exact hec h1
    · exact hed h1
  constructor
  · -- `e a` avoids `d` and `(c, d)`: at `x = 0`, `y' = u * y / (u + x) > z`
    by_contra hle; push Not at hle
    set y' := (u * y) / (u + x)
    have hy'pos : 0 < y' := div_pos (mul_pos hu hypos) (by linarith)
    have hle_z : y' ≤ z := by rw [div_le_iff₀ (by linarith : 0 < u + x)]; nlinarith
    by_cases heqz : y' = z
    · apply D.vertex_notMem_openSeg hea d
      refine (onOpenSeg_iff _ _ _).mpr ⟨x / (u + x),
        ⟨div_pos hxpos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      rw [segPt_eq, ha, hd]; apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
          sub_zero]
        have hne : u + x ≠ 0 := by linarith
        change x + x / (u + x) * (-u - x) = 0; field_simp [hne]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
          zero_add, add_zero]
        have hne : u + x ≠ 0 := by linarith
        change y + x / (u + x) * (0 - y) = z
        have : y + x / (u + x) * (0 - y) = y' := by dsimp [y']; field_simp [hne]; ring
        rw [this, heqz]
    · have hlt_z : y' < z := lt_of_le_of_ne hle_z heqz
      apply hno_cd hea.symm (hne_pair hea.symm (Or.inl rfl)).1
        (hne_pair hea.symm (Or.inl rfl)).2
      refine (segProperCrosses_iff _ _ _ _).mpr
        ⟨(y' + w) / (z + w),
         ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
         x / (u + x),
         ⟨div_pos hxpos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      rw [segPt_eq, segPt_eq, ha, hc, hd]; apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
          sub_zero, add_zero]
        have hne : u + x ≠ 0 := by linarith
        change 0 = x + x / (u + x) * (-u - x); field_simp [hne]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
          zero_add, add_zero]
        have hne1 : z + w ≠ 0 := by linarith
        have hne2 : u + x ≠ 0 := by linarith
        change -w + (y' + w) / (z + w) * (z - -w) = y + x / (u + x) * (0 - y)
        dsimp [y']; field_simp [hne1, hne2]; ring
  · -- `e c` avoids `b` and `(a, b)`: at `y = 0`, `x' = w * x / (w + y) > v`
    by_contra hle; push Not at hle
    set x' := (w * x) / (w + y)
    have hx'pos : 0 < x' := div_pos (mul_pos hw hxpos) (by linarith)
    have hle_v : x' ≤ v := by rw [div_le_iff₀ (by linarith : 0 < w + y)]; nlinarith
    by_cases heqv : x' = v
    · apply D.vertex_notMem_openSeg hec b
      refine (onOpenSeg_iff _ _ _).mpr ⟨y / (w + y),
        ⟨div_pos hypos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      rw [segPt_eq, hb, hc]; apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
          sub_zero]
        have hne : w + y ≠ 0 := by linarith
        change x + y / (w + y) * (0 - x) = v
        have : x + y / (w + y) * (0 - x) = x' := by dsimp [x']; field_simp [hne]; ring
        rw [this, heqv]
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
          zero_add, add_zero]
        have hne : w + y ≠ 0 := by linarith
        change y + y / (w + y) * (-w - y) = 0; field_simp [hne]; ring
    · have hlt_v : x' < v := lt_of_le_of_ne hle_v heqv
      apply hno_ab hec.symm (hne_pair hec.symm (Or.inr (Or.inr (Or.inl rfl)))).1
        (hne_pair hec.symm (Or.inr (Or.inr (Or.inl rfl)))).2
      refine (segProperCrosses_iff _ _ _ _).mpr
        ⟨(x' + u) / (v + u),
         ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
         y / (w + y),
         ⟨div_pos hypos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      rw [segPt_eq, segPt_eq, ha, hb, hc]; apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
          sub_zero]
        have hne1 : v + u ≠ 0 := by linarith
        have hne2 : w + y ≠ 0 := by linarith
        change -u + (x' + u) / (v + u) * (v - -u) = x + y / (w + y) * (0 - x)
        dsimp [x']; field_simp [hne1, hne2]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
          one_mul, zero_add, add_zero, sub_zero]
        have hne2 : w + y ≠ 0 := by linarith
        change 0 = y + y / (w + y) * (-w - y); field_simp [hne2]; ring

/-- Helper: given a crossing `a b ⊥ c d` in a straight-line RAC drawing of `completeGraph V`
normalized so `a = (-u, 0), b = (v, 0), c = (0, -w), d = (0, z)` (`u, v, w, z > 0`), every
remaining vertex `e ∉ {a, b, c, d}` lies in one of the four open quadrants with strict product
inequalities. -/
private theorem k6_quadrant_of_crossing {V : Type*}
    {D : StraightLineDrawing (completeGraph V)} (hD : D.IsRAC)
    {a b c d e : V} (hab : a ≠ b) (hcd : c ≠ d) (hdisj : s(a, b) ≠ s(c, d))
    (hcross : SegProperCrosses (D.vertex a) (D.vertex b) (D.vertex c) (D.vertex d))
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hed : e ≠ d)
    {u v w z : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (ha : D.vertex a = (-u : ℝ)) (hb : D.vertex b = (v : ℝ))
    (hc : D.vertex c = Complex.I * (-w : ℝ)) (hd : D.vertex d = Complex.I * (z : ℝ)) :
    (0 < (D.vertex e).re ∧ 0 < (D.vertex e).im ∧
      z * (u + (D.vertex e).re) < u * (D.vertex e).im ∧
      v * (w + (D.vertex e).im) < w * (D.vertex e).re) ∨
    ((D.vertex e).re < 0 ∧ 0 < (D.vertex e).im ∧
      z * (v - (D.vertex e).re) < v * (D.vertex e).im ∧
      u * (w + (D.vertex e).im) < w * (-(D.vertex e).re)) ∨
    ((D.vertex e).re < 0 ∧ (D.vertex e).im < 0 ∧
      w * (v - (D.vertex e).re) < v * (-(D.vertex e).im) ∧
      u * (z - (D.vertex e).im) < z * (-(D.vertex e).re)) ∨
    (0 < (D.vertex e).re ∧ (D.vertex e).im < 0 ∧
      w * (u + (D.vertex e).re) < u * (-(D.vertex e).im) ∧
      v * (z - (D.vertex e).im) < z * (D.vertex e).re) := by
  set x := (D.vertex e).re
  set y := (D.vertex e).im
  have hx0 : x ≠ 0 := by
    intro hx
    rcases lt_trichotomy y (-w) with h1 | h1 | h1
    · apply D.vertex_notMem_openSeg hed c
      refine (onOpenSeg_iff _ _ _).mpr ⟨(-w - y) / (z - y),
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      rw [segPt_eq, hc, hd]; apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
          sub_zero, add_zero, show (D.vertex e).re = 0 from hx]
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
          zero_add, add_zero]
        have hne : z - y ≠ 0 := by linarith
        change y + (-w - y) / (z - y) * (z - y) = -w; field_simp [hne]; ring
    · exact hec (D.vertex_injective (Complex.ext (by simp [hc, x, hx]) (by simp [hc, y, h1])))
    · rcases lt_trichotomy y z with h2 | h2 | h2
      · apply D.vertex_notMem_openSeg hcd e
        refine (onOpenSeg_iff _ _ _).mpr ⟨(y + w) / (z + w),
          ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [segPt_eq, hc, hd]; apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
            sub_zero, add_zero, show (D.vertex e).re = 0 from hx]
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
            zero_add, add_zero]
          have hne : z + w ≠ 0 := by linarith
          change -w + (y + w) / (z + w) * (z - -w) = y; field_simp [hne]; ring
      · exact hed (D.vertex_injective (Complex.ext (by simp [hd, x, hx]) (by simp [hd, y, h2])))
      · apply D.vertex_notMem_openSeg hec d
        refine (onOpenSeg_iff _ _ _).mpr ⟨(y - z) / (y + w),
          ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [segPt_eq, hc, hd]; apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
            sub_zero, add_zero, show (D.vertex e).re = 0 from hx]
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
            zero_add, add_zero]
          have hne : y + w ≠ 0 := by linarith
          change y + (y - z) / (y + w) * (-w - y) = z; field_simp [hne]; ring
  have hy0 : y ≠ 0 := by
    intro hy
    rcases lt_trichotomy x (-u) with h1 | h1 | h1
    · apply D.vertex_notMem_openSeg heb a
      refine (onOpenSeg_iff _ _ _).mpr ⟨(-u - x) / (v - x),
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      rw [segPt_eq, ha, hb]; apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
        have hne : v - x ≠ 0 := by linarith
        change x + (-u - x) / (v - x) * (v - x) = -u; field_simp [hne]; ring
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, zero_mul, mul_zero, sub_zero, add_zero,
          show (D.vertex e).im = 0 from hy]
    · exact hea (D.vertex_injective (Complex.ext (by simp [ha, x, h1]) (by simp [ha, y, hy])))
    · rcases lt_trichotomy x v with h2 | h2 | h2
      · apply D.vertex_notMem_openSeg hab e
        refine (onOpenSeg_iff _ _ _).mpr ⟨(x + u) / (v + u),
          ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [segPt_eq, ha, hb]; apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
          have hne : v + u ≠ 0 := by linarith
          change -u + (x + u) / (v + u) * (v - -u) = x; field_simp [hne]; ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_im, zero_mul, mul_zero, sub_zero, add_zero,
            show (D.vertex e).im = 0 from hy]
      · exact heb (D.vertex_injective (Complex.ext (by simp [hb, x, h2]) (by simp [hb, y, hy])))
      · apply D.vertex_notMem_openSeg hea b
        refine (onOpenSeg_iff _ _ _).mpr ⟨(x - v) / (x + u),
          ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        rw [segPt_eq, ha, hb]; apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
          have hne : x + u ≠ 0 := by linarith
          change x + (x - v) / (x + u) * (-u - x) = v; field_simp [hne]; ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_im, zero_mul, mul_zero, sub_zero, add_zero,
            show (D.vertex e).im = 0 from hy]
  have hcross_symm : SegProperCrosses (D.vertex c) (D.vertex d) (D.vertex a) (D.vertex b) := by
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross
    exact (segProperCrosses_iff _ _ _ _).mpr ⟨t, ht, s, hs, heq.symm⟩
  have hcross_rev1 : SegProperCrosses (D.vertex b) (D.vertex a) (D.vertex d) (D.vertex c) := by
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross
    exact (segProperCrosses_iff _ _ _ _).mpr
      ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
       1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
       by rw [segPt_one_sub, segPt_one_sub]; exact heq⟩
  have hcross_rotI : SegProperCrosses (D.vertex d) (D.vertex c) (D.vertex a) (D.vertex b) := by
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross
    exact (segProperCrosses_iff _ _ _ _).mpr
      ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, s, hs,
       by rw [segPt_one_sub]; exact heq.symm⟩
  have hcross_rotNegI : SegProperCrosses (D.vertex c) (D.vertex d) (D.vertex b) (D.vertex a) := by
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross
    exact (segProperCrosses_iff _ _ _ _).mpr
      ⟨t, ht, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
       by rw [segPt_one_sub]; exact heq.symm⟩
  let rotI : PlanarSim := ⟨Complex.I, 0, Complex.I_ne_zero⟩
  let rotNeg1 : PlanarSim := ⟨-1, 0, by norm_num⟩
  let rotNegI : PlanarSim := ⟨-Complex.I, 0, neg_ne_zero.mpr Complex.I_ne_zero⟩
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos <;> rcases lt_or_gt_of_ne hy0 with hyneg | hypos
  · right; right; left
    have hq := k6_quadrant_Q1_bounds (hD.mapSim rotNeg1) hab.symm hcd.symm
      (by rwa [Sym2.eq_swap (a := b), Sym2.eq_swap (a := d)])
      (by simp only [StraightLineDrawing.mapSim_vertex]
          exact rotNeg1.segProperCrosses_iff.mpr hcross_rev1)
      heb hea hed hec hv hu hz hw
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq, hb]; simp [rotNeg1])
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq, ha]; simp [rotNeg1])
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq, hd]; simp [rotNeg1])
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq, hc]; simp [rotNeg1])
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq]; simp [rotNeg1]; linarith)
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq]; simp [rotNeg1]; linarith)
    simp only [D.mapSim_vertex, PlanarSim.apply_eq, rotNeg1, neg_mul, one_mul, add_zero,
      Complex.neg_re, Complex.neg_im] at hq
    exact ⟨hxneg, hyneg, by linarith [hq.1], by linarith [hq.2]⟩
  · right; left
    have hq := k6_quadrant_Q1_bounds (hD.mapSim rotNegI) hcd hab.symm
      (by rw [Sym2.eq_swap (a := b)]; exact hdisj.symm)
      (by simp only [StraightLineDrawing.mapSim_vertex]
          exact rotNegI.segProperCrosses_iff.mpr hcross_rotNegI)
      hec hed heb hea hw hz hv hu
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq, hc]; simp [rotNegI, ← mul_assoc])
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq, hd]; simp [rotNegI, ← mul_assoc])
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq, hb]; simp [rotNegI])
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq, ha]; simp [rotNegI])
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq]; simp [rotNegI]; linarith)
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq]; simp [rotNegI]; linarith)
    simp only [D.mapSim_vertex, PlanarSim.apply_eq, rotNegI, neg_mul, add_zero,
      Complex.neg_re, Complex.neg_im, Complex.I_mul_re, Complex.I_mul_im] at hq
    exact ⟨hxneg, hypos, by linarith [hq.2], by linarith [hq.1]⟩
  · right; right; right
    have hq := k6_quadrant_Q1_bounds (hD.mapSim rotI) hcd.symm hab
      (by rw [Sym2.eq_swap (a := d)]; exact hdisj.symm)
      (by simp only [StraightLineDrawing.mapSim_vertex]
          exact rotI.segProperCrosses_iff.mpr hcross_rotI)
      hed hec hea heb hz hw hu hv
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq, hd]; simp [rotI, ← mul_assoc])
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq, hc]; simp [rotI, ← mul_assoc])
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq, ha]; simp [rotI])
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq, hb]; simp [rotI])
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq]; simp [rotI]; linarith)
      (by rw [D.mapSim_vertex, PlanarSim.apply_eq]; simp [rotI]; linarith)
    simp only [D.mapSim_vertex, PlanarSim.apply_eq, rotI, add_zero,
      Complex.I_mul_re, Complex.I_mul_im] at hq
    exact ⟨hxpos, hyneg, by linarith [hq.2], by linarith [hq.1]⟩
  · left
    have hq := k6_quadrant_Q1_bounds hD hab hcd hdisj hcross hea heb hec hed hu hv hw hz
      ha hb hc hd hxpos hypos
    exact ⟨hxpos, hypos, hq.1, hq.2⟩

/-- Helper: two vertices `e₁, e₂` in adjacent quadrants `Q1` and `Q2` around a normalized crossing
`a b ⊥ c d` produce two crossings on `e₂ b`, contradicting `completeGraph_edge_crossings_le_one`. -/
private theorem k6_not_adj_quadrants {V : Type*}
    {D : StraightLineDrawing (completeGraph V)} (hD : D.IsRAC)
    {a b c d e₁ e₂ : V} (_ha_ne : a ≠ b) (_hc_ne : c ≠ d)
    (he₁a : e₁ ≠ a) (_he₁b : e₁ ≠ b) (he₁d : e₁ ≠ d) (he₂a : e₂ ≠ a) (he₂b : e₂ ≠ b)
    (he₂d : e₂ ≠ d) (he12 : e₁ ≠ e₂) (had : a ≠ d) (_hbd : b ≠ d)
    {u v w z : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (ha : D.vertex a = (-u : ℝ)) (hb : D.vertex b = (v : ℝ))
    (hd : D.vertex d = Complex.I * (z : ℝ))
    (hx1 : 0 < (D.vertex e₁).re) (hy1 : 0 < (D.vertex e₁).im)
    (h1a : z * (u + (D.vertex e₁).re) < u * (D.vertex e₁).im)
    (h1c : v * (w + (D.vertex e₁).im) < w * (D.vertex e₁).re)
    (hx2 : (D.vertex e₂).re < 0) (hy2 : 0 < (D.vertex e₂).im)
    (h2b : z * (v - (D.vertex e₂).re) < v * (D.vertex e₂).im)
    (h2c : u * (w + (D.vertex e₂).im) < w * (-(D.vertex e₂).re)) : False := by
  set x₁ := (D.vertex e₁).re; set y₁ := (D.vertex e₁).im
  set x₂ := (D.vertex e₂).re; set y₂ := (D.vertex e₂).im
  have hx1v : v < x₁ := by nlinarith
  have hx2u : x₂ < -u := by nlinarith
  have hcross1 : SegProperCrosses (D.vertex e₂) (D.vertex b) (D.vertex a) (D.vertex e₁) := by
    have hdet : cross2 (D.vertex b - D.vertex e₂) (D.vertex e₁ - D.vertex a) ≠ 0 := by
      rw [cross2_eq, ha, hb]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub,
        sub_zero]
      change (v - x₂) * y₁ - (-y₂) * (x₁ - -u) ≠ 0
      nlinarith
    rw [segProperCrosses_iff_sign_of_cross2_ne_zero hdet]
    constructor
    · rw [cross2_eq, cross2_eq, ha, hb]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub]
      change ((v - x₂) * (-y₂) - (-y₂) * (-u - x₂)) *
        ((v - x₂) * (y₁ - y₂) - (-y₂) * (x₁ - x₂)) < 0
      have hf1 : (v - x₂) * (-y₂) - (-y₂) * (-u - x₂) = -(v + u) * y₂ := by ring
      have hf2 : (v - x₂) * (y₁ - y₂) - (-y₂) * (x₁ - x₂) =
          (v - x₂) * y₁ + y₂ * (x₁ - v) := by ring
      rw [hf1, hf2]
      have hp1 : 0 < (v + u) * y₂ := by nlinarith
      have hp2 : 0 < (v - x₂) * y₁ + y₂ * (x₁ - v) := by nlinarith
      nlinarith
    · rw [cross2_eq, cross2_eq, ha, hb]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      change ((x₁ - -u) * y₂ - y₁ * (x₂ - -u)) *
        ((x₁ - -u) * 0 - y₁ * (v - -u)) < 0
      have hf1 : (x₁ - -u) * y₂ - y₁ * (x₂ - -u) =
          (x₁ + u) * y₂ + y₁ * (-u - x₂) := by ring
      have hf2 : (x₁ - -u) * 0 - y₁ * (v - -u) = -(v + u) * y₁ := by ring
      rw [hf1, hf2]
      have hp1 : 0 < (x₁ + u) * y₂ + y₁ * (-u - x₂) := by nlinarith
      have hp2 : 0 < (v + u) * y₁ := by nlinarith
      nlinarith
  have hcross2 : SegProperCrosses (D.vertex e₂) (D.vertex b) (D.vertex d) (D.vertex e₁) := by
    have hdet : cross2 (D.vertex b - D.vertex e₂) (D.vertex e₁ - D.vertex d) ≠ 0 := by
      rw [cross2_eq, hb, hd]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_mul_re, Complex.I_mul_im, neg_zero, sub_zero, zero_sub]
      change (v - x₂) * (y₁ - z) - (-y₂) * x₁ ≠ 0
      have hy1z : z < y₁ := by nlinarith
      nlinarith
    rw [segProperCrosses_iff_sign_of_cross2_ne_zero hdet]
    constructor
    · rw [cross2_eq, cross2_eq, hb, hd]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_mul_re, Complex.I_mul_im, neg_zero, zero_sub]
      change ((v - x₂) * (z - y₂) - (-y₂) * (-x₂)) *
        ((v - x₂) * (y₁ - y₂) - (-y₂) * (x₁ - x₂)) < 0
      have hf1 : (v - x₂) * (z - y₂) - (-y₂) * (-x₂) = z * (v - x₂) - v * y₂ := by ring
      have hf2 : (v - x₂) * (y₁ - y₂) - (-y₂) * (x₁ - x₂) =
          (v - x₂) * y₁ + y₂ * (x₁ - v) := by ring
      rw [hf1, hf2]
      have hn1 : z * (v - x₂) - v * y₂ < 0 := by linarith
      have hp2 : 0 < (v - x₂) * y₁ + y₂ * (x₁ - v) := by nlinarith
      nlinarith
    · rw [cross2_eq, cross2_eq, hb, hd]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_mul_re, Complex.I_mul_im, neg_zero, sub_zero, zero_sub]
      change (x₁ * (y₂ - z) - (y₁ - z) * x₂) *
        (x₁ * (-z) - (y₁ - z) * v) < 0
      have hy1z : z < y₁ := by nlinarith
      have hy2z : z < y₂ := by nlinarith
      have hp1 : 0 < x₁ * (y₂ - z) - (y₁ - z) * x₂ := by nlinarith
      have hn2 : x₁ * (-z) - (y₁ - z) * v < 0 := by nlinarith
      nlinarith
  have hne1 : s(e₂, b) ≠ s(a, e₁) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact he₂a h1
    · exact he12 h1.symm
  have hne2 : s(e₂, b) ≠ s(d, e₁) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact he₂d h1
    · exact he12 h1.symm
  have hne3 : s(a, e₁) ≠ s(d, e₁) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact had h1
    · exact he₁a h1.symm
  exact completeGraph_edge_crossings_le_one hD he₂b he₁a.symm he₁d.symm hne1 hne2 hne3
    hcross1 hcross2

/-- Sub-helper for `k6_not_same_quadrant_Q1`: crossing case (`a p₁`, `d p₁` both cross `c p₂`). -/
private theorem k6_not_same_quadrant_Q1_cross {V : Type*}
    {D : StraightLineDrawing (completeGraph V)} (hD : D.IsRAC)
    {a c d p₁ p₂ : V} (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
    (hp1a : p₁ ≠ a) (hp1c : p₁ ≠ c) (hp1d : p₁ ≠ d) (hp2c : p₂ ≠ c)
    {u w z : ℝ} (hu : 0 < u) (hw : 0 < w) (hz : 0 < z)
    (ha : D.vertex a = (-u : ℝ)) (hc : D.vertex c = Complex.I * (-w : ℝ))
    (hd : D.vertex d = Complex.I * (z : ℝ))
    (hpx1 : 0 < (D.vertex p₁).re) (hpy1 : 0 < (D.vertex p₁).im)
    (hp1_a : z * (u + (D.vertex p₁).re) < u * (D.vertex p₁).im)
    (hpx2 : 0 < (D.vertex p₂).re) (hpy2 : 0 < (D.vertex p₂).im)
    (hca : 0 < cross2 (D.vertex p₁ - D.vertex a) (D.vertex p₂ - D.vertex a))
    (hcc : cross2 (D.vertex p₂ - D.vertex c) (D.vertex p₁ - D.vertex c) < 0) : False := by
  have hc_side : cross2 (D.vertex p₁ - D.vertex a) (D.vertex c - D.vertex a) < 0 := by
    rw [cross2_eq, ha, hc]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_mul_re, Complex.I_mul_im, neg_zero, sub_zero, zero_sub]
    nlinarith [mul_pos (show 0 < (D.vertex p₁).re + u by linarith) hw, mul_pos hpy1 hu]
  have hd_side : cross2 (D.vertex p₁ - D.vertex a) (D.vertex d - D.vertex a) < 0 := by
    rw [cross2_eq, ha, hd]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_mul_re, Complex.I_mul_im, neg_zero, sub_zero]
    linarith [hp1_a]
  have ha_side : 0 < cross2 (D.vertex p₂ - D.vertex c) (D.vertex a - D.vertex c) := by
    rw [cross2_eq, ha, hc]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_mul_re, Complex.I_mul_im, neg_zero, sub_zero, zero_sub]
    nlinarith [mul_pos hpx2 hw, mul_pos (show 0 < (D.vertex p₂).im + w by linarith) hu]
  have hd_side2 : 0 < cross2 (D.vertex p₂ - D.vertex c) (D.vertex d - D.vertex c) := by
    rw [cross2_eq, hc, hd]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_mul_re, Complex.I_mul_im, neg_zero, sub_zero]
    nlinarith [mul_pos hpx2 (show 0 < z + w by linarith)]
  have hcr1 : SegProperCrosses (D.vertex c) (D.vertex p₂) (D.vertex a) (D.vertex p₁) := by
    have hdet : cross2 (D.vertex p₂ - D.vertex c) (D.vertex p₁ - D.vertex a) ≠ 0 := by
      have : cross2 (D.vertex p₂ - D.vertex c) (D.vertex p₁ - D.vertex a) =
          cross2 (D.vertex p₂ - D.vertex c) (D.vertex p₁ - D.vertex c) -
          cross2 (D.vertex p₂ - D.vertex c) (D.vertex a - D.vertex c) := by
        rw [cross2_eq, cross2_eq, cross2_eq]; simp; ring
      linarith
    rw [segProperCrosses_iff_sign_of_cross2_ne_zero hdet]
    exact ⟨mul_neg_of_pos_of_neg ha_side hcc, mul_neg_of_neg_of_pos hc_side hca⟩
  have hcr2 : SegProperCrosses (D.vertex c) (D.vertex p₂) (D.vertex d) (D.vertex p₁) := by
    have hdet : cross2 (D.vertex p₂ - D.vertex c) (D.vertex p₁ - D.vertex d) ≠ 0 := by
      have : cross2 (D.vertex p₂ - D.vertex c) (D.vertex p₁ - D.vertex d) =
          cross2 (D.vertex p₂ - D.vertex c) (D.vertex p₁ - D.vertex c) -
          cross2 (D.vertex p₂ - D.vertex c) (D.vertex d - D.vertex c) := by
        rw [cross2_eq, cross2_eq, cross2_eq]; simp; ring
      linarith
    rw [segProperCrosses_iff_sign_of_cross2_ne_zero hdet]
    refine ⟨mul_neg_of_pos_of_neg hd_side2 hcc, ?_⟩
    have hc_dp1 : cross2 (D.vertex p₁ - D.vertex d) (D.vertex c - D.vertex d) < 0 := by
      rw [cross2_eq, hc, hd]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_mul_re, Complex.I_mul_im, neg_zero, sub_zero]
      nlinarith [mul_pos hpx1 (show 0 < z + w by linarith)]
    have hp2_dp1 : 0 < cross2 (D.vertex p₁ - D.vertex d) (D.vertex p₂ - D.vertex d) := by
      rw [cross2_eq, hd]
      simp only [Complex.sub_re, Complex.sub_im, Complex.I_mul_re, Complex.I_mul_im,
        Complex.ofReal_re, Complex.ofReal_im, neg_zero, sub_zero]
      have hca' : 0 < ((D.vertex p₁).re + u) * (D.vertex p₂).im -
          (D.vertex p₁).im * ((D.vertex p₂).re + u) := by
        rw [cross2_eq, ha] at hca
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          sub_zero] at hca
        linarith
      have hcc' : (D.vertex p₂).re * ((D.vertex p₁).im + w) -
          ((D.vertex p₂).im + w) * (D.vertex p₁).re < 0 := by
        rw [cross2_eq, hc] at hcc
        simp only [Complex.sub_re, Complex.sub_im, Complex.I_mul_re, Complex.I_mul_im,
          Complex.ofReal_re, Complex.ofReal_im, neg_zero, sub_zero] at hcc
        linarith
      by_cases hxx : (D.vertex p₁).re ≤ (D.vertex p₂).re
      · nlinarith
      · push Not at hxx
        have hid : (D.vertex p₁).re * ((D.vertex p₂).im - z) -
            ((D.vertex p₁).im - z) * (D.vertex p₂).re =
            (((D.vertex p₁).re + u) * (D.vertex p₂).im -
              (D.vertex p₁).im * ((D.vertex p₂).re + u)) *
              ((D.vertex p₁).re / ((D.vertex p₁).re + u)) +
            ((D.vertex p₁).re - (D.vertex p₂).re) *
              (u * (D.vertex p₁).im - z * (u + (D.vertex p₁).re)) / ((D.vertex p₁).re + u) := by
          have hne : (D.vertex p₁).re + u ≠ 0 := by linarith
          field_simp [hne]; ring
        rw [hid]
        have t1 := mul_pos hca' (div_pos hpx1 (by linarith : 0 < (D.vertex p₁).re + u))
        have t2 := div_pos
          (mul_pos (by linarith : 0 < (D.vertex p₁).re - (D.vertex p₂).re)
            (by linarith : 0 < u * (D.vertex p₁).im - z * (u + (D.vertex p₁).re)))
          (by linarith : 0 < (D.vertex p₁).re + u)
        linarith
    exact mul_neg_of_neg_of_pos hc_dp1 hp2_dp1
  have hne1 : s(c, p₂) ≠ s(a, p₁) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hac h1.symm
    · exact hp1c h1.symm
  have hne2 : s(c, p₂) ≠ s(d, p₁) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hcd h1
    · exact hp1c h1.symm
  have hne3 : s(a, p₁) ≠ s(d, p₁) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact had h1
    · exact hp1a h1.symm
  exact completeGraph_edge_crossings_le_one hD hp2c.symm hp1a.symm hp1d.symm hne1 hne2 hne3
    hcr1 hcr2

/-- Sub-helper for `k6_not_same_quadrant_Q1`: nested case (`p₁` lies in the opposite exterior wedge
of `p₂` relative to `a` and `c`). -/
private theorem k6_not_same_quadrant_Q1_nested {V : Type*}
    {D : StraightLineDrawing (completeGraph V)} (hD : D.IsRAC)
    {a c d p₁ p₂ : V} (had : a ≠ d) (hcd : c ≠ d)
    (hp1a : p₁ ≠ a) (hp1c : p₁ ≠ c) (hp1d : p₁ ≠ d)
    (hp2a : p₂ ≠ a) (hp2c : p₂ ≠ c) (hp2d : p₂ ≠ d) (hp12 : p₁ ≠ p₂)
    {u w z : ℝ} (hu : 0 < u) (hw : 0 < w) (hz : 0 < z)
    (ha : D.vertex a = (-u : ℝ)) (hc : D.vertex c = Complex.I * (-w : ℝ))
    (hd : D.vertex d = Complex.I * (z : ℝ))
    (hpx1 : 0 < (D.vertex p₁).re)
    (hp1_a : z * (u + (D.vertex p₁).re) < u * (D.vertex p₁).im)
    (hpx2 : 0 < (D.vertex p₂).re) (hpy2 : 0 < (D.vertex p₂).im)
    (hp2_a : z * (u + (D.vertex p₂).re) < u * (D.vertex p₂).im)
    (hcr_a : cross2 (D.vertex a - D.vertex p₂) (D.vertex p₁ - D.vertex p₂) < 0)
    (hcr_c : cross2 (D.vertex p₁ - D.vertex p₂) (D.vertex c - D.vertex p₂) < 0) : False := by
  have hD' := D.isRAC_iff.mp hD
  have hcr_ac : 0 < cross2 (D.vertex a - D.vertex p₂) (D.vertex c - D.vertex p₂) := by
    rw [cross2_eq, ha, hc]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_mul_re, Complex.I_mul_im, neg_zero, zero_sub]
    nlinarith [mul_pos (show 0 < u + (D.vertex p₂).re by linarith) hw,
      mul_pos hpy2 (show 0 < u by linarith), mul_pos hpx2 hpy2]
  have hdot_ac : 0 < dot2 (D.vertex a - D.vertex p₂) (D.vertex c - D.vertex p₂) := by
    rw [dot2_eq, ha, hc]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_mul_re, Complex.I_mul_im, neg_zero, zero_sub]
    nlinarith [mul_pos (show 0 < u + (D.vertex p₂).re by linarith) hpx2,
      mul_pos hpy2 (show 0 < w + (D.vertex p₂).im by linarith)]
  have hu1_ne : D.vertex a - D.vertex p₂ ≠ 0 :=
    sub_ne_zero.mpr (fun h => hp2a.symm (D.vertex_injective h))
  have hu2_ne : D.vertex c - D.vertex p₂ ≠ 0 :=
    sub_ne_zero.mpr (fun h => hp2c.symm (D.vertex_injective h))
  have hdot_w1 : dot2 (D.vertex p₁ - D.vertex p₂) (D.vertex a - D.vertex p₂) < 0 :=
    acute_wedge_dot2_neg hu1_ne hdot_ac.le hcr_ac hcr_a hcr_c
  have hdot_w2 : dot2 (D.vertex p₁ - D.vertex p₂) (D.vertex c - D.vertex p₂) < 0 := by
    have hid : cross2 (D.vertex a - D.vertex p₂) (D.vertex c - D.vertex p₂) *
          dot2 (D.vertex p₁ - D.vertex p₂) (D.vertex c - D.vertex p₂) =
        cross2 (D.vertex p₁ - D.vertex p₂) (D.vertex c - D.vertex p₂) *
          dot2 (D.vertex a - D.vertex p₂) (D.vertex c - D.vertex p₂) +
        cross2 (D.vertex a - D.vertex p₂) (D.vertex p₁ - D.vertex p₂) *
          dot2 (D.vertex c - D.vertex p₂) (D.vertex c - D.vertex p₂) := by
      rw [cross2_eq, cross2_eq, cross2_eq, dot2_eq, dot2_eq, dot2_eq]; ring
    have hpos2 := dot2_self_pos hu2_ne
    nlinarith
  have hno_cross_ap2 : ∀ {q : V}, q ≠ p₁ → q ≠ a → q ≠ p₂ →
      ¬ SegProperCrosses (D.vertex p₁) (D.vertex q) (D.vertex p₂) (D.vertex a) := by
    intro q hqp1 _ _ hcr
    have hne_e : s(p₁, q) ≠ s(p₂, a) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hp12 h1
      · exact hp1a h1
    have horth := (orthogonal_iff _ _).mp (hD' hqp1.symm hp2a hne_e hcr)
    obtain ⟨s, _, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
    rw [segPt_eq, segPt_eq] at heq
    have hsub : D.vertex p₁ - D.vertex p₂ =
        t • (D.vertex a - D.vertex p₂) + (-s) • (D.vertex q - D.vertex p₁) := by
      have h1 : D.vertex p₁ + s • (D.vertex q - D.vertex p₁) =
          D.vertex p₂ + t • (D.vertex a - D.vertex p₂) := heq
      simp only [Complex.real_smul] at h1 ⊢; push_cast; linear_combination h1
    have hd_pos : dot2 (D.vertex p₁ - D.vertex p₂) (D.vertex a - D.vertex p₂) =
        t * dot2 (D.vertex a - D.vertex p₂) (D.vertex a - D.vertex p₂) := by
      rw [hsub, dot2_add_left, dot2_smul_left, dot2_smul_left, horth, mul_zero, add_zero]
    have := mul_pos ht.1 (dot2_self_pos hu1_ne)
    linarith
  have hno_cross_cp2 : ∀ {q : V}, q ≠ p₁ → q ≠ c → q ≠ p₂ →
      ¬ SegProperCrosses (D.vertex p₁) (D.vertex q) (D.vertex p₂) (D.vertex c) := by
    intro q hqp1 _ _ hcr
    have hne_e : s(p₁, q) ≠ s(p₂, c) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hp12 h1
      · exact hp1c h1
    have horth := (orthogonal_iff _ _).mp (hD' hqp1.symm hp2c hne_e hcr)
    obtain ⟨s, _, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr
    rw [segPt_eq, segPt_eq] at heq
    have hsub : D.vertex p₁ - D.vertex p₂ =
        t • (D.vertex c - D.vertex p₂) + (-s) • (D.vertex q - D.vertex p₁) := by
      have h1 : D.vertex p₁ + s • (D.vertex q - D.vertex p₁) =
          D.vertex p₂ + t • (D.vertex c - D.vertex p₂) := heq
      simp only [Complex.real_smul] at h1 ⊢; push_cast; linear_combination h1
    have hd_pos : dot2 (D.vertex p₁ - D.vertex p₂) (D.vertex c - D.vertex p₂) =
        t * dot2 (D.vertex c - D.vertex p₂) (D.vertex c - D.vertex p₂) := by
      rw [hsub, dot2_add_left, dot2_smul_left, dot2_smul_left, horth, mul_zero, add_zero]
    have := mul_pos ht.1 (dot2_self_pos hu2_ne)
    linarith
  have hd_a : 0 < cross2 (D.vertex a - D.vertex p₂) (D.vertex d - D.vertex p₂) := by
    rw [cross2_eq, ha, hd]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_mul_re, Complex.I_mul_im, neg_zero, zero_sub]
    have : (-u - (D.vertex p₂).re) * (z - (D.vertex p₂).im) -
        -(D.vertex p₂).im * -(D.vertex p₂).re =
        u * (D.vertex p₂).im - z * (u + (D.vertex p₂).re) := by ring
    linarith [hp2_a]
  have hd_c : 0 < cross2 (D.vertex d - D.vertex p₂) (D.vertex c - D.vertex p₂) := by
    rw [cross2_eq, hc, hd]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_mul_re, Complex.I_mul_im, neg_zero, zero_sub]
    nlinarith [mul_pos hpx2 (show 0 < z + w by linarith)]
  rcases lt_trichotomy (cross2 (D.vertex d - D.vertex p₁) (D.vertex p₂ - D.vertex p₁)) 0 with
    hsign | hsign | hsign
  · apply hno_cross_cp2 hp1d.symm hcd.symm hp2d.symm
    have hdet : cross2 (D.vertex d - D.vertex p₁) (D.vertex c - D.vertex p₂) ≠ 0 := by
      have : cross2 (D.vertex d - D.vertex p₁) (D.vertex c - D.vertex p₂) =
          cross2 (D.vertex d - D.vertex p₂) (D.vertex c - D.vertex p₂) -
          cross2 (D.vertex p₁ - D.vertex p₂) (D.vertex c - D.vertex p₂) := by
        rw [cross2_eq, cross2_eq, cross2_eq]; simp; ring
      linarith
    rw [segProperCrosses_iff_sign_of_cross2_ne_zero hdet]
    constructor
    · have hdc_p1 : 0 < cross2 (D.vertex d - D.vertex p₁) (D.vertex c - D.vertex p₁) := by
        rw [cross2_eq, hc, hd]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_mul_re, Complex.I_mul_im, neg_zero, zero_sub]
        nlinarith [mul_pos hpx1 (show 0 < z + w by linarith)]
      exact mul_neg_of_neg_of_pos hsign hdc_p1
    · rw [cross2_antisymm (D.vertex c - D.vertex p₂),
        cross2_antisymm (D.vertex c - D.vertex p₂), neg_mul_neg]
      exact mul_neg_of_neg_of_pos hcr_c hd_c
  · apply D.vertex_notMem_openSeg hp1d p₂
    have hne_dp : D.vertex d - D.vertex p₁ ≠ 0 :=
      sub_ne_zero.mpr (fun h => hp1d (D.vertex_injective h).symm)
    obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne_dp hsign
    have hcr_dp : cross2 (D.vertex a - D.vertex p₂) (D.vertex d - D.vertex p₁) =
        cross2 (D.vertex a - D.vertex p₂) (D.vertex d - D.vertex p₂) -
        cross2 (D.vertex a - D.vertex p₂) (D.vertex p₁ - D.vertex p₂) := by
      rw [cross2_eq, cross2_eq, cross2_eq]; simp; ring
    have hpos_dp : 0 < cross2 (D.vertex a - D.vertex p₂) (D.vertex d - D.vertex p₁) := by
      linarith [hd_a, hcr_a]
    have ht0 : 0 < t := by
      have h1 : D.vertex p₁ - D.vertex p₂ = (-t) • (D.vertex d - D.vertex p₁) := by
        have := eq_add_of_sub_eq' ht
        rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
      have h2 : cross2 (D.vertex a - D.vertex p₂) (D.vertex p₁ - D.vertex p₂) =
          -t * cross2 (D.vertex a - D.vertex p₂) (D.vertex d - D.vertex p₁) := by
        rw [h1, cross2_smul_right]
      nlinarith [hpos_dp, hcr_a, h2]
    have hsub : D.vertex d - D.vertex p₂ = (1 - t) • (D.vertex d - D.vertex p₁) := by
      have := eq_add_of_sub_eq' ht
      rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
    have ht1 : t < 1 := by
      have h2 : cross2 (D.vertex a - D.vertex p₂) (D.vertex d - D.vertex p₂) =
          (1 - t) * cross2 (D.vertex a - D.vertex p₂) (D.vertex d - D.vertex p₁) := by
        rw [hsub, cross2_smul_right]
      nlinarith [hpos_dp, hd_a, h2]
    refine (onOpenSeg_iff _ _ _).mpr ⟨t, ⟨ht0, ht1⟩, by rw [segPt_eq, ← ht]; ring⟩
  · apply hno_cross_ap2 hp1d.symm had.symm hp2d.symm
    have hdet : cross2 (D.vertex d - D.vertex p₁) (D.vertex a - D.vertex p₂) ≠ 0 := by
      have : cross2 (D.vertex d - D.vertex p₁) (D.vertex a - D.vertex p₂) =
          cross2 (D.vertex a - D.vertex p₂) (D.vertex p₁ - D.vertex p₂) -
          cross2 (D.vertex a - D.vertex p₂) (D.vertex d - D.vertex p₂) := by
        rw [cross2_eq, cross2_eq, cross2_eq]; simp; ring
      linarith
    rw [segProperCrosses_iff_sign_of_cross2_ne_zero hdet]
    constructor
    · have hda_p1 : cross2 (D.vertex d - D.vertex p₁) (D.vertex a - D.vertex p₁) < 0 := by
        rw [cross2_eq, ha, hd]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_mul_re, Complex.I_mul_im, neg_zero, zero_sub]
        have : -(D.vertex p₁).re * -(D.vertex p₁).im -
            (z - (D.vertex p₁).im) * (-u - (D.vertex p₁).re) =
            z * (u + (D.vertex p₁).re) - u * (D.vertex p₁).im := by ring
        linarith [hp1_a]
      exact mul_neg_of_pos_of_neg hsign hda_p1
    · exact mul_neg_of_neg_of_pos hcr_a hd_a

/-- Helper: two vertices `e₁, e₂` in the same quadrant `Q1` around a normalized crossing
`a b ⊥ c d` contradict `IsRAC` (via nested Acute Wedge Identity or double crossing on `c e₂`). -/
private theorem k6_not_same_quadrant_Q1 {V : Type*}
    {D : StraightLineDrawing (completeGraph V)} (hD : D.IsRAC)
    {a b c d e₁ e₂ : V} (_hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (_hbc : b ≠ c) (_hbd : b ≠ d)
    (hcd : c ≠ d) (he₁a : e₁ ≠ a) (_he₁b : e₁ ≠ b) (he₁c : e₁ ≠ c) (he₁d : e₁ ≠ d)
    (he₂a : e₂ ≠ a) (_he₂b : e₂ ≠ b) (he₂c : e₂ ≠ c) (he₂d : e₂ ≠ d) (he12 : e₁ ≠ e₂)
    {u v w z : ℝ} (hu : 0 < u) (_hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (ha : D.vertex a = (-u : ℝ)) (_hb : D.vertex b = (v : ℝ))
    (hc : D.vertex c = Complex.I * (-w : ℝ)) (hd : D.vertex d = Complex.I * (z : ℝ))
    (hx1 : 0 < (D.vertex e₁).re) (hy1 : 0 < (D.vertex e₁).im)
    (h1a : z * (u + (D.vertex e₁).re) < u * (D.vertex e₁).im)
    (_h1c : v * (w + (D.vertex e₁).im) < w * (D.vertex e₁).re)
    (hx2 : 0 < (D.vertex e₂).re) (hy2 : 0 < (D.vertex e₂).im)
    (h2a : z * (u + (D.vertex e₂).re) < u * (D.vertex e₂).im)
    (_h2c : v * (w + (D.vertex e₂).im) < w * (D.vertex e₂).re) : False := by
  -- Compare `e₁, e₂` wrt rays from `a` and `c` (handling collinearity via `vertex_notMem_openSeg`)
  have hcol_a : cross2 (D.vertex e₁ - D.vertex a) (D.vertex e₂ - D.vertex a) ≠ 0 := by
    intro h0
    have hne : D.vertex e₁ - D.vertex a ≠ 0 :=
      sub_ne_zero.mpr (fun h => he₁a (D.vertex_injective h))
    obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne h0
    have htpos : 0 < t := by
      have him := congrArg Complex.im ht
      simp only [ha, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, zero_mul, add_zero] at him
      nlinarith
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · apply D.vertex_notMem_openSeg he₁a.symm e₂
      refine (onOpenSeg_iff _ _ _).mpr ⟨t, ⟨htpos, hlt⟩, ?_⟩
      rw [segPt_eq, ← ht]; ring
    · exact he12 (D.vertex_injective (by simp at ht; linear_combination -ht))
    · apply D.vertex_notMem_openSeg he₂a.symm e₁
      refine (onOpenSeg_iff _ _ _).mpr ⟨t⁻¹, ⟨inv_pos.mpr htpos, inv_lt_one_of_one_lt₀ hgt⟩, ?_⟩
      rw [segPt_eq, ht, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]; ring
  have hcol_c : cross2 (D.vertex e₁ - D.vertex c) (D.vertex e₂ - D.vertex c) ≠ 0 := by
    intro h0
    have hne : D.vertex e₁ - D.vertex c ≠ 0 :=
      sub_ne_zero.mpr (fun h => he₁c (D.vertex_injective h))
    obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne h0
    have htpos : 0 < t := by
      have hre := congrArg Complex.re ht
      simp only [hc, Complex.sub_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.real_smul, Complex.mul_re] at hre
      nlinarith
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · apply D.vertex_notMem_openSeg he₁c.symm e₂
      refine (onOpenSeg_iff _ _ _).mpr ⟨t, ⟨htpos, hlt⟩, ?_⟩
      rw [segPt_eq, ← ht]; ring
    · exact he12 (D.vertex_injective (by simp at ht; linear_combination -ht))
    · apply D.vertex_notMem_openSeg he₂c.symm e₁
      refine (onOpenSeg_iff _ _ _).mpr ⟨t⁻¹, ⟨inv_pos.mpr htpos, inv_lt_one_of_one_lt₀ hgt⟩, ?_⟩
      rw [segPt_eq, ht, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]; ring
  rcases lt_or_gt_of_ne hcol_a with ha_neg | ha_pos <;>
    rcases lt_or_gt_of_ne hcol_c with hc_neg | hc_pos
  · -- Crossing case: `a e₂` crosses `c e₁`.
    have h1 : 0 < cross2 (D.vertex e₂ - D.vertex a) (D.vertex e₁ - D.vertex a) := by
      rw [cross2_antisymm]; linarith
    exact k6_not_same_quadrant_Q1_cross hD hac had hcd he₂a he₂c he₂d he₁c
      hu hw hz ha hc hd hx2 hy2 h2a hx1 hy1 h1 hc_neg
  · -- `ha_neg` + `hc_pos`: `e₂` is nested inside `△ a c e₁`!
    have h1 : cross2 (D.vertex a - D.vertex e₂) (D.vertex e₁ - D.vertex e₂) < 0 := by
      have : cross2 (D.vertex a - D.vertex e₂) (D.vertex e₁ - D.vertex e₂) =
          cross2 (D.vertex e₁ - D.vertex a) (D.vertex e₂ - D.vertex a) := by
        rw [cross2_eq, cross2_eq]; simp; ring
      linarith
    have h2 : cross2 (D.vertex e₁ - D.vertex e₂) (D.vertex c - D.vertex e₂) < 0 := by
      have : cross2 (D.vertex e₁ - D.vertex e₂) (D.vertex c - D.vertex e₂) =
          -cross2 (D.vertex e₁ - D.vertex c) (D.vertex e₂ - D.vertex c) := by
        rw [cross2_eq, cross2_eq]; simp; ring
      linarith
    exact k6_not_same_quadrant_Q1_nested hD had hcd he₁a he₁c he₁d he₂a he₂c he₂d he12
      hu hw hz ha hc hd hx1 h1a hx2 hy2 h2a h1 h2
  · -- `ha_pos` + `hc_neg`: `e₁` is nested inside `△ a c e₂`!
    have h1 : cross2 (D.vertex a - D.vertex e₁) (D.vertex e₂ - D.vertex e₁) < 0 := by
      have : cross2 (D.vertex a - D.vertex e₁) (D.vertex e₂ - D.vertex e₁) =
          -cross2 (D.vertex e₁ - D.vertex a) (D.vertex e₂ - D.vertex a) := by
        rw [cross2_eq, cross2_eq]; simp; ring
      linarith
    have h2 : cross2 (D.vertex e₂ - D.vertex e₁) (D.vertex c - D.vertex e₁) < 0 := by
      have : cross2 (D.vertex e₂ - D.vertex e₁) (D.vertex c - D.vertex e₁) =
          cross2 (D.vertex e₁ - D.vertex c) (D.vertex e₂ - D.vertex c) := by
        rw [cross2_eq, cross2_eq]; simp; ring
      linarith
    exact k6_not_same_quadrant_Q1_nested hD had hcd he₂a he₂c he₂d he₁a he₁c he₁d he12.symm
      hu hw hz ha hc hd hx2 h2a hx1 hy1 h1a h1 h2
  · -- `ha_pos` + `hc_pos`: `a e₁` crosses `c e₂`!
    have h2 : cross2 (D.vertex e₂ - D.vertex c) (D.vertex e₁ - D.vertex c) < 0 := by
      rw [cross2_antisymm]; linarith
    exact k6_not_same_quadrant_Q1_cross hD hac had hcd he₁a he₁c he₁d he₂c
      hu hw hz ha hc hd hx1 hy1 h1a hx2 hy2 ha_pos h2

/-- The complete graph `K_6` does not admit a straight-line RAC drawing (`main.tex:609, 773`). -/
theorem not_hasStraightLineRACDrawing_completeGraph_six :
    ¬ HasStraightLineRACDrawing (completeGraph (Fin 6)) := by
  intro h
  obtain ⟨D, hD⟩ := (hasStraightLineRACDrawing_iff _).mp h
  have hex_cross : ∃ (a b c d : Fin 6), a ≠ b ∧ c ≠ d ∧ s(a, b) ≠ s(c, d) ∧
      SegProperCrosses (D.vertex a) (D.vertex b) (D.vertex c) (D.vertex d) :=
    exists_crossing_completeGraph_five D 0 1 2 3 4
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨a, b, c, d, hab, hcd, hdisj, hcross⟩ := hex_cross
  have hdisj_v : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    have hflip_r : ∀ {x y z w : ℂ}, SegProperCrosses x y z w → SegProperCrosses x y w z := by
      intro x y z w hc; obtain ⟨s, hs, t, ht, he⟩ := (segProperCrosses_iff _ _ _ _).mp hc
      exact (segProperCrosses_iff _ _ _ _).mpr
        ⟨s, hs, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [segPt_one_sub]; exact he⟩
    have hflip_l : ∀ {x y z w : ℂ}, SegProperCrosses x y z w → SegProperCrosses y x z w := by
      intro x y z w hc; obtain ⟨s, hs, t, ht, he⟩ := (segProperCrosses_iff _ _ _ _).mp hc
      exact (segProperCrosses_iff _ _ _ _).mpr
        ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, t, ht, by rw [segPt_one_sub]; exact he⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; exact hD.not_cross_of_shared_vertex hab hcd (fun h => hdisj (by rw [h])) hcross
    · rintro rfl
      exact hD.not_cross_of_shared_vertex hab hcd.symm
        (fun h => hdisj (by rw [h, Sym2.eq_swap])) (hflip_r hcross)
    · rintro rfl
      exact hD.not_cross_of_shared_vertex hab.symm hcd
        (fun h => hdisj (by rw [h, Sym2.eq_swap])) (hflip_l hcross)
    · rintro rfl
      exact hD.not_cross_of_shared_vertex hab.symm hcd.symm
        (fun h => hdisj (by rw [h])) (hflip_r (hflip_l hcross))
  -- Pick the two remaining vertices `e₁, e₂ ∈ Fin 6 \ {a, b, c, d}`
  have hex_rem : ∃ e₁ e₂ : Fin 6, e₁ ≠ e₂ ∧
      e₁ ≠ a ∧ e₁ ≠ b ∧ e₁ ≠ c ∧ e₁ ≠ d ∧ e₂ ≠ a ∧ e₂ ≠ b ∧ e₂ ≠ c ∧ e₂ ≠ d := by
    let S : Finset (Fin 6) := Finset.univ \ {a, b, c, d}
    have hcard : 2 ≤ S.card := by
      have hsub : ({a, b, c, d} : Finset (Fin 6)).card ≤ 4 := by
        calc ({a, b, c, d} : Finset (Fin 6)).card
            ≤ ({b, c, d} : Finset (Fin 6)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({c, d} : Finset (Fin 6)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({d} : Finset (Fin 6)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 4 := by simp
      have hsc : S.card =
        (Finset.univ : Finset (Fin 6)).card - ({a, b, c, d} : Finset (Fin 6)).card := by
        rw [Finset.card_sdiff, Finset.inter_univ]
      simp only [Finset.card_univ, Fintype.card_fin] at hsc
      omega
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at he₁ he₂
    exact ⟨e₁, e₂, hne, he₁.1, he₁.2.1, he₁.2.2.1, he₁.2.2.2,
      he₂.1, he₂.2.1, he₂.2.2.1, he₂.2.2.2⟩
  obtain ⟨e₁, e₂, he12, he₁a, he₁b, he₁c, he₁d, he₂a, he₂b, he₂c, he₂d⟩ := hex_rem
  -- Normalize the crossing point `p` to `0`, `a b` to the real axis (`a = -u, b = v`), and `c d` to
  -- the imaginary axis (`c = -w*I, d = z*I`)
  obtain ⟨s₀, hs₀, t₀, ht₀, hpeq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross
  let p := segPt (D.vertex a) (D.vertex b) s₀
  let φ : PlanarSim :=
    { scale := (D.vertex b - D.vertex a)⁻¹
      shift := -((D.vertex b - D.vertex a)⁻¹ * p)
      scale_ne_zero := inv_ne_zero (sub_ne_zero.mpr (fun h => hab (D.vertex_injective h).symm)) }
  let D₀ := D.mapSim φ
  have hD₀ : D₀.IsRAC := hD.mapSim φ
  have hcross₀ : SegProperCrosses (D₀.vertex a) (D₀.vertex b) (D₀.vertex c) (D₀.vertex d) := by
    simp only [D₀, StraightLineDrawing.mapSim_vertex]; exact φ.segProperCrosses_iff.mpr hcross
  have ha₀ : D₀.vertex a = (-s₀ : ℝ) := by
    rw [D.mapSim_vertex, PlanarSim.apply_eq]
    have hba : D.vertex b - D.vertex a ≠ 0 :=
      sub_ne_zero.mpr (fun h => hab (D.vertex_injective h).symm)
    have hpa : D.vertex a - p = (-s₀) • (D.vertex b - D.vertex a) := by
      simp only [p, segPt_eq, Complex.real_smul]; push_cast; ring
    calc (D.vertex b - D.vertex a)⁻¹ * D.vertex a + -((D.vertex b - D.vertex a)⁻¹ * p)
        = (D.vertex b - D.vertex a)⁻¹ * (D.vertex a - p) := by ring
      _ = (D.vertex b - D.vertex a)⁻¹ * ((-s₀ : ℂ) * (D.vertex b - D.vertex a)) := by
          rw [hpa, Complex.real_smul]; push_cast; rfl
      _ = (-s₀ : ℝ) := by
          push_cast; rw [mul_left_comm, inv_mul_cancel₀ hba, mul_one]
  have hb₀ : D₀.vertex b = ((1 - s₀ : ℝ) : ℂ) := by
    rw [D.mapSim_vertex, PlanarSim.apply_eq]
    have hba : D.vertex b - D.vertex a ≠ 0 :=
      sub_ne_zero.mpr (fun h => hab (D.vertex_injective h).symm)
    have hpb : D.vertex b - p = (1 - s₀) • (D.vertex b - D.vertex a) := by
      simp only [p, segPt_eq, Complex.real_smul]; push_cast; ring
    calc (D.vertex b - D.vertex a)⁻¹ * D.vertex b + -((D.vertex b - D.vertex a)⁻¹ * p)
        = (D.vertex b - D.vertex a)⁻¹ * (D.vertex b - p) := by ring
      _ = (D.vertex b - D.vertex a)⁻¹ * (((1 - s₀ : ℝ) : ℂ) * (D.vertex b - D.vertex a)) := by
          rw [hpb, Complex.real_smul]
      _ = ((1 - s₀ : ℝ) : ℂ) := by rw [mul_left_comm, inv_mul_cancel₀ hba, mul_one]
  have hp₀ : segPt (D₀.vertex c) (D₀.vertex d) t₀ = 0 := by
    have h1 : φ.apply p = 0 := by rw [PlanarSim.apply_eq]; ring
    rw [← h1]
    simp only [D₀, StraightLineDrawing.mapSim_vertex]
    rw [← φ.apply_segPt, ← hpeq]
  have horth₀ := (orthogonal_iff _ _).mp ((D₀.isRAC_iff.mp hD₀) hab hcd hdisj hcross₀)
  rw [ha₀, hb₀, dot2_eq] at horth₀
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    zero_mul, add_zero] at horth₀
  have hcd_re : (D₀.vertex d).re = (D₀.vertex c).re := by linarith
  have hre_0 : (D₀.vertex c).re = 0 := by
    have hre := congrArg Complex.re hp₀
    rw [segPt_eq] at hre
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, zero_mul, Complex.zero_re, hcd_re,
      sub_self, mul_zero, add_zero] at hre
    exact hre
  have hre_d0 : (D₀.vertex d).re = 0 := by linarith
  have him_0 : (D₀.vertex c).im + t₀ * ((D₀.vertex d).im - (D₀.vertex c).im) = 0 := by
    have him := congrArg Complex.im hp₀
    rw [segPt_eq] at him
    simpa [Complex.real_smul] using him
  have hne_ci : (D₀.vertex c).im ≠ 0 := by
    intro h0
    have hd0 : (D₀.vertex d).im = 0 := by nlinarith [ht₀.1]
    exact hcd (D₀.vertex_injective (Complex.ext (hre_0.trans hre_d0.symm) (h0.trans hd0.symm)))
  -- Helper assuming `e₁` is already in Q1 (only 4 cases for `e₂`!)
  have hQ1 : ∀ (D₁ : StraightLineDrawing (completeGraph (Fin 6))), D₁.IsRAC →
      ∀ (a' b' c' d' : Fin 6), a' ≠ b' → c' ≠ d' → s(a', b') ≠ s(c', d') →
      a' ≠ c' → a' ≠ d' → b' ≠ c' → b' ≠ d' →
      e₁ ≠ a' → e₁ ≠ b' → e₁ ≠ c' → e₁ ≠ d' →
      e₂ ≠ a' → e₂ ≠ b' → e₂ ≠ c' → e₂ ≠ d' →
      SegProperCrosses (D₁.vertex a') (D₁.vertex b') (D₁.vertex c') (D₁.vertex d') →
      ∀ {u v w z : ℝ}, 0 < u → 0 < v → 0 < w → 0 < z →
      D₁.vertex a' = (-u : ℝ) → D₁.vertex b' = (v : ℝ) →
      D₁.vertex c' = Complex.I * (-w : ℝ) → D₁.vertex d' = Complex.I * (z : ℝ) →
      0 < (D₁.vertex e₁).re → 0 < (D₁.vertex e₁).im →
      z * (u + (D₁.vertex e₁).re) < u * (D₁.vertex e₁).im →
      v * (w + (D₁.vertex e₁).im) < w * (D₁.vertex e₁).re → False := by
    intro D₁ hD₁ a' b' c' d' hab' hcd' hdisj' hac' had' hbc' hbd'
      he1a' he1b' he1c' he1d' he2a' he2b' he2c' he2d' hcr' u v w z hu hv hw hz ha' hb' hc' hd'
      h1x h1y h1a h1c
    have hq2 := k6_quadrant_of_crossing hD₁ hab' hcd' hdisj' hcr' he2a' he2b' he2c' he2d'
      hu hv hw hz ha' hb' hc' hd'
    let rotI : PlanarSim := ⟨Complex.I, 0, Complex.I_ne_zero⟩
    rcases hq2 with ⟨h2x, h2y, h2a, h2c⟩ | ⟨h2x, h2y, h2b, h2c⟩ |
        ⟨h2x, h2y, h2b, h2d⟩ | ⟨h2x, h2y, h2a, h2d⟩
    · exact k6_not_same_quadrant_Q1 hD₁ hab' hac' had' hbc' hbd' hcd'
        he1a' he1b' he1c' he1d' he2a' he2b' he2c' he2d' he12 hu hv hw hz ha' hb' hc' hd'
        h1x h1y h1a h1c h2x h2y h2a h2c
    · exact k6_not_adj_quadrants hD₁ hab' hcd' he1a' he1b' he1d' he2a' he2b' he2d' he12 had' hbd'
        hu hv hw hz ha' hb' hd' h1x h1y h1a h1c h2x h2y h2b h2c
    · have h_1 : v * z < u * w := by
        have p1 : z * (D₁.vertex e₁).re < u * (D₁.vertex e₁).im := by nlinarith
        have p2 : v * (D₁.vertex e₁).im < w * (D₁.vertex e₁).re := by nlinarith
        nlinarith [mul_pos h1x h1y]
      have h_2 : u * w < v * z := by
        have p1 : w * (-(D₁.vertex e₂).re) < v * (-(D₁.vertex e₂).im) := by nlinarith
        have p2 : u * (-(D₁.vertex e₂).im) < z * (-(D₁.vertex e₂).re) := by nlinarith
        nlinarith [mul_pos (neg_pos.mpr h2x) (neg_pos.mpr h2y)]
      linarith
    · refine k6_not_adj_quadrants (hD₁.mapSim rotI) hcd'.symm hab' he2d' he2c' he2b' he1d' he1c'
        he1b' he12.symm hbd'.symm hbc'.symm hz hw hu hv
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, hd']; simp [rotI, ← mul_assoc])
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, hc']; simp [rotI, ← mul_assoc])
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, hb']; simp [rotI]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals rw [D₁.mapSim_vertex, PlanarSim.apply_eq]; simp [rotI]; linarith
  have hmain : ∀ (D₁ : StraightLineDrawing (completeGraph (Fin 6))), D₁.IsRAC →
      ∀ (a' b' c' d' : Fin 6), a' ≠ b' → c' ≠ d' → s(a', b') ≠ s(c', d') →
      a' ≠ c' → a' ≠ d' → b' ≠ c' → b' ≠ d' →
      e₁ ≠ a' → e₁ ≠ b' → e₁ ≠ c' → e₁ ≠ d' →
      e₂ ≠ a' → e₂ ≠ b' → e₂ ≠ c' → e₂ ≠ d' →
      SegProperCrosses (D₁.vertex a') (D₁.vertex b') (D₁.vertex c') (D₁.vertex d') →
      ∀ {u v w z : ℝ}, 0 < u → 0 < v → 0 < w → 0 < z →
      D₁.vertex a' = (-u : ℝ) → D₁.vertex b' = (v : ℝ) →
      D₁.vertex c' = Complex.I * (-w : ℝ) → D₁.vertex d' = Complex.I * (z : ℝ) → False := by
    intro D₁ hD₁ a' b' c' d' hab' hcd' hdisj' hac' had' hbc' hbd'
      he1a' he1b' he1c' he1d' he2a' he2b' he2c' he2d' hcr' u v w z hu hv hw hz ha' hb' hc' hd'
    have hq1 := k6_quadrant_of_crossing hD₁ hab' hcd' hdisj' hcr' he1a' he1b' he1c' he1d'
      hu hv hw hz ha' hb' hc' hd'
    let rotI : PlanarSim := ⟨Complex.I, 0, Complex.I_ne_zero⟩
    let rotNeg1 : PlanarSim := ⟨-1, 0, by norm_num⟩
    let rotNegI : PlanarSim := ⟨-Complex.I, 0, neg_ne_zero.mpr Complex.I_ne_zero⟩
    obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcr'
    have hcr_rotNegI : SegProperCrosses (D₁.vertex c') (D₁.vertex d') (D₁.vertex b') (D₁.vertex a')
      :=
      (segProperCrosses_iff _ _ _ _).mpr ⟨t, ht, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        by rw [segPt_one_sub]; exact heq.symm⟩
    have hcr_rotNeg1 : SegProperCrosses (D₁.vertex b') (D₁.vertex a') (D₁.vertex d') (D₁.vertex c')
      :=
      (segProperCrosses_iff _ _ _ _).mpr ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
        1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        by rw [segPt_one_sub, segPt_one_sub]; exact heq⟩
    have hcr_rotI : SegProperCrosses (D₁.vertex d') (D₁.vertex c') (D₁.vertex a') (D₁.vertex b') :=
      (segProperCrosses_iff _ _ _ _).mpr ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, s, hs,
        by rw [segPt_one_sub]; exact heq.symm⟩
    rcases hq1 with ⟨h1x, h1y, h1a, h1c⟩ | ⟨h1x, h1y, h1b, h1c⟩ |
        ⟨h1x, h1y, h1b, h1d⟩ | ⟨h1x, h1y, h1a, h1d⟩
    · exact hQ1 D₁ hD₁ a' b' c' d' hab' hcd' hdisj' hac' had' hbc' hbd'
        he1a' he1b' he1c' he1d' he2a' he2b' he2c' he2d' hcr' hu hv hw hz ha' hb' hc' hd'
        h1x h1y h1a h1c
    · refine hQ1 (D₁.mapSim rotNegI) (hD₁.mapSim rotNegI) c' d' b' a' hcd' hab'.symm
        (by rw [Sym2.eq_swap (a := b')]; exact hdisj'.symm) hbc'.symm hac'.symm hbd'.symm had'.symm
        he1c' he1d' he1b' he1a' he2c' he2d' he2b' he2a'
        (by simp only [StraightLineDrawing.mapSim_vertex]
            exact rotNegI.segProperCrosses_iff.mpr hcr_rotNegI) hw hz hv hu
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, hc']; simp [rotNegI, ← mul_assoc])
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, hd']; simp [rotNegI, ← mul_assoc])
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, hb']; simp [rotNegI])
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, ha']; simp [rotNegI]) ?_ ?_ ?_ ?_
      all_goals rw [D₁.mapSim_vertex, PlanarSim.apply_eq]; simp [rotNegI]; linarith
    · refine hQ1 (D₁.mapSim rotNeg1) (hD₁.mapSim rotNeg1) b' a' d' c' hab'.symm hcd'.symm
        (by rwa [Sym2.eq_swap (a := b'), Sym2.eq_swap (a := d')]) hbd' hbc' had' hac'
        he1b' he1a' he1d' he1c' he2b' he2a' he2d' he2c'
        (by simp only [StraightLineDrawing.mapSim_vertex]
            exact rotNeg1.segProperCrosses_iff.mpr hcr_rotNeg1) hv hu hz hw
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, hb']; simp [rotNeg1])
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, ha']; simp [rotNeg1])
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, hd']; simp [rotNeg1])
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, hc']; simp [rotNeg1]) ?_ ?_ ?_ ?_
      all_goals rw [D₁.mapSim_vertex, PlanarSim.apply_eq]; simp [rotNeg1]; linarith
    · refine hQ1 (D₁.mapSim rotI) (hD₁.mapSim rotI) d' c' a' b' hcd'.symm hab'
        (by rw [Sym2.eq_swap (a := d')]; exact hdisj'.symm) had'.symm hbd'.symm hac'.symm hbc'.symm
        he1d' he1c' he1a' he1b' he2d' he2c' he2a' he2b'
        (by simp only [StraightLineDrawing.mapSim_vertex]
            exact rotI.segProperCrosses_iff.mpr hcr_rotI) hz hw hu hv
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, hd']; simp [rotI, ← mul_assoc])
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, hc']; simp [rotI, ← mul_assoc])
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, ha']; simp [rotI])
        (by rw [D₁.mapSim_vertex, PlanarSim.apply_eq, hb']; simp [rotI]) ?_ ?_ ?_ ?_
      all_goals rw [D₁.mapSim_vertex, PlanarSim.apply_eq]; simp [rotI]; linarith
  rcases lt_or_gt_of_ne hne_ci with hcn | hcp
  · exact hmain D₀ hD₀ a b c d hab hcd hdisj hdisj_v.1 hdisj_v.2.1 hdisj_v.2.2.1 hdisj_v.2.2.2
      he₁a he₁b he₁c he₁d he₂a he₂b he₂c he₂d hcross₀
      (w := -(D₀.vertex c).im) (z := (D₀.vertex d).im)
      hs₀.1 (by linarith [hs₀.2]) (neg_pos.mpr hcn) (by nlinarith [ht₀.1, ht₀.2]) ha₀ hb₀
      (Complex.ext (by simp [hre_0]) (by simp)) (Complex.ext (by simp [hre_d0]) (by simp))
  · exact hmain D₀ hD₀ a b d c hab hcd.symm (by rwa [Sym2.eq_swap (a := d)])
      hdisj_v.2.1 hdisj_v.1 hdisj_v.2.2.2 hdisj_v.2.2.1
      he₁a he₁b he₁d he₁c he₂a he₂b he₂d he₂c
      ((segProperCrosses_iff _ _ _ _).mpr (by
        obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hcross₀
        exact ⟨s, hs, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
          by rw [segPt_one_sub]; exact heq⟩))
      (w := -(D₀.vertex d).im) (z := (D₀.vertex c).im)
      hs₀.1 (by linarith [hs₀.2]) (by nlinarith [ht₀.1, ht₀.2]) hcp ha₀ hb₀
      (Complex.ext (by simp [hre_d0]) (by simp)) (Complex.ext (by simp [hre_0]) (by simp))

/-! ### 3. Sharpness Witness: Straight-Line RAC Drawing of `K_5` -/

/-- Explicit straight-line RAC drawing of `K_5` (proving sharpness of `K_6` non-existence). -/
theorem hasStraightLineRACDrawing_completeGraph_five :
    HasStraightLineRACDrawing (completeGraph (Fin 5)) := by
  let px : Fin 5 → ℤ := ![(-10), 2, 0, 0, 100]
  let py : Fin 5 → ℤ := ![0, 0, (-10), 1, 100]
  let v : Fin 5 → ℂ := fun i => (px i : ℝ) + (py i : ℝ) * Complex.I
  have hre_v : ∀ i, (v i).re = (px i : ℝ) := fun i => by simp [v]
  have him_v : ∀ i, (v i).im = (py i : ℝ) := fun i => by simp [v]
  have hinj_z : ∀ i j : Fin 5, px i = px j → py i = py j → i = j := by decide
  have hv_inj : Function.Injective v := by
    intro i j h
    have h1 : (px i : ℝ) = (px j : ℝ) := by simpa [hre_v] using congrArg Complex.re h
    have h2 : (py i : ℝ) = (py j : ℝ) := by simpa [him_v] using congrArg Complex.im h
    exact hinj_z i j (Int.cast_injective h1) (Int.cast_injective h2)
  have hno_open_z : ∀ i j k : Fin 5, i ≠ j →
      (px j - px i) * (py k - py i) - (py j - py i) * (px k - px i) ≠ 0 ∨
      (px k - px i) * (px j - px i) + (py k - py i) * (py j - py i) ≤ 0 ∨
      (px k - px j) * (px i - px j) + (py k - py j) * (py i - py j) ≤ 0 := by decide
  have hv_not_open : ∀ ⦃i j : Fin 5⦄, i ≠ j → ∀ k : Fin 5, ¬ OnOpenSeg (v i) (v j) (v k) := by
    intro i j hij k ho
    rw [onOpenSeg_iff_sign (fun h => hij (hv_inj h))] at ho
    rcases ho with ⟨hc, hd1, hd2⟩
    rw [cross2_eq] at hc; rw [dot2_eq] at hd1; rw [dot2_eq] at hd2
    simp only [Complex.sub_re, Complex.sub_im, hre_v, him_v] at hc hd1 hd2
    rcases hno_open_z i j k hij with h | h | h
    · exact h (Int.cast_injective (α := ℝ) (by push_cast; exact hc))
    · have : ((px k - px i : ℤ) * (px j - px i) + (py k - py i) * (py j - py i) : ℝ) ≤ 0 := by
        exact_mod_cast h
      push_cast at this; linarith
    · have : ((px k - px j : ℤ) * (px i - px j) + (py k - py j) * (py i - py j) : ℝ) ≤ 0 := by
        exact_mod_cast h
      push_cast at this; linarith
  let D : StraightLineDrawing (completeGraph (Fin 5)) := ⟨v, hv_inj, hv_not_open⟩
  have hrac_z : ∀ i j i' j' : Fin 5, i ≠ j → i' ≠ j' →
      i ≠ i' → i ≠ j' → j ≠ i' → j ≠ j' →
      (px j - px i) * (px j' - px i') + (py j - py i) * (py j' - py i') = 0 ∨
      ((px j - px i) * (py j' - py i') - (py j - py i) * (px j' - px i') ≠ 0 ∧
        (0 ≤ ((px j - px i) * (py i' - py i) - (py j - py i) * (px i' - px i)) *
              ((px j - px i) * (py j' - py i) - (py j - py i) * (px j' - px i)) ∨
         0 ≤ ((px j' - px i') * (py i - py i') - (py j' - py i') * (px i - px i')) *
              ((px j' - px i') * (py j - py i') - (py j' - py i') * (px j - px i')))) := by decide
  refine (hasStraightLineRACDrawing_iff _).mpr ⟨D, (D.isRAC_iff).mpr ?_⟩
  have hno_share : ∀ {a b c : Fin 5}, a ≠ b → a ≠ c → b ≠ c →
      ¬ SegProperCrosses (v a) (v b) (v a) (v c) := by
    intro a b c hab hac hbc hc
    obtain ⟨s, _, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp hc
    rw [segPt_eq, segPt_eq] at heq
    have hvec : s • (v b - v a) = t • (v c - v a) := add_left_cancel heq
    have hcr : cross2 (v b - v a) (v c - v a) = 0 := by
      have h1 := congrArg (cross2 (v b - v a)) hvec
      rw [cross2_smul_right, cross2_self, mul_zero, cross2_smul_right] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left ht.1.ne'
    exact not_collinear_complete D hab hac hbc hcr
  have hflip_l : ∀ {a b c d : ℂ}, SegProperCrosses a b c d → SegProperCrosses b a c d := by
    intro a b c d h; obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp h
    exact (segProperCrosses_iff _ _ _ _).mpr
      ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, t, ht, by rw [segPt_one_sub]; exact heq⟩
  have hflip_r : ∀ {a b c d : ℂ}, SegProperCrosses a b c d → SegProperCrosses a b d c := by
    intro a b c d h; obtain ⟨s, hs, t, ht, heq⟩ := (segProperCrosses_iff _ _ _ _).mp h
    exact (segProperCrosses_iff _ _ _ _).mpr
      ⟨s, hs, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [segPt_one_sub]; exact heq⟩
  intro i j i' j' hij hij' hne hc
  change SegProperCrosses (v i) (v j) (v i') (v j') at hc
  change Orthogonal (v j - v i) (v j' - v i')
  have hdisj : i ≠ i' ∧ i ≠ j' ∧ j ≠ i' ∧ j ≠ j' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; exact hno_share hij hij' (fun e => hne (by rw [e])) hc
    · rintro rfl
      exact hno_share hij hij'.symm (fun e => hne (by rw [e, Sym2.eq_swap])) (hflip_r hc)
    · rintro rfl
      exact hno_share hij.symm hij' (fun e => hne (by rw [e, Sym2.eq_swap])) (hflip_l hc)
    · rintro rfl
      exact hno_share hij.symm hij'.symm (fun e => hne (by rw [e])) (hflip_r (hflip_l hc))
  rcases hrac_z i j i' j' hij hij' hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2 with hd0 | ⟨hdet, hs⟩
  · rw [orthogonal_iff, dot2_eq]
    simp only [Complex.sub_re, Complex.sub_im, hre_v, him_v]
    have : ((px j - px i : ℤ) * (px j' - px i') + (py j - py i) * (py j' - py i') : ℝ) = 0 := by
      exact_mod_cast hd0
    push_cast at this; linarith
  · exfalso
    have hdet' : cross2 (v j - v i) (v j' - v i') ≠ 0 := by
      rw [cross2_eq]; simp only [Complex.sub_re, Complex.sub_im, hre_v, him_v]
      intro h0; exact hdet (Int.cast_injective (α := ℝ) (by push_cast; exact h0))
    have ⟨hs1, hs2⟩ := (segProperCrosses_iff_sign_of_cross2_ne_zero hdet').mp hc
    rw [cross2_eq, cross2_eq] at hs1 hs2
    simp only [Complex.sub_re, Complex.sub_im, hre_v, him_v] at hs1 hs2
    rcases hs with h1 | h2
    · have : (0 : ℝ) ≤ (((px j - px i : ℤ) * (py i' - py i) - (py j - py i) * (px i' - px i)) *
          ((px j - px i) * (py j' - py i) - (py j - py i) * (px j' - px i)) : ℤ) := by
        exact_mod_cast h1
      push_cast at this; linarith
    · have : (0 : ℝ) ≤ (((px j' - px i' : ℤ) * (py i - py i') - (py j' - py i') * (px i - px i')) *
          ((px j' - px i') * (py j - py i') - (py j' - py i') * (px j - px i')) : ℤ) := by
        exact_mod_cast h2
      push_cast at this; linarith

end Papers.arxiv_2308_10600
