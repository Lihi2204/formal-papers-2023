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
public import Papers.arxiv_2308_10600.BipartiteCrossing

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed Area and Region-L Ray Ordering for `K_{4,4}` Straight-Line RAC Drawings

Establishes the orientation-preserving signed-area positivity and cyclic ray-order lemmas for
normalized double crossings in straight-line RAC drawings of complete bipartite graphs:

## Main results

* `bipartite_double_crossing_area_pos`: two opposite-side crossings `(a₀, b₀) ⊥ (a₁, b₁)` and
  `(a₀, b₂) ⊥ (a₁, b₃)` yield `quadArea2 b₂ b₀ b₁ b₃ > 0` and six positive consecutive ray steps.
* `AllSixCrossPos`: predicate stating all six pairwise cross-products of four rays are positive.
* `bipartite_outer_order_L`: Region-L outer-vertex cyclic ray ordering.
-/

public section

namespace Papers.arxiv_2308_10600

open SimpleGraph

/-! ### 1. Signed Area and Ray Signs of a Normalized Double Crossing -/

/-- Given two crossings `(a₀, b₀) ⊥ (a₁, b₁)` at `p₁` (strictly on the `+` side of `a₀ → a₁`) and
`(a₀, b₂) ⊥ (a₁, b₃)` at `p₂` (strictly on the `-` side of `a₀ → a₁`) in a straight-line RAC
drawing of `completeBipartiteGraph A B`, the signed quadrilateral area `quadArea2 b₂ b₀ b₁ b₃` is
strictly positive, and three consecutive cross-products around each of `a₀` and `a₁` are strictly
positive. -/
theorem bipartite_double_crossing_area_pos {A B : Type*}
    {D : StraightLineDrawing (completeBipartiteGraph A B)} (hD : D.IsRAC)
    {a₀ a₁ : A} {b₀ b₁ b₂ b₃ : B} (ha01 : a₀ ≠ a₁)
    {s₁ t₁ s₂ t₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1) (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hp₁ : segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₀)) s₁ =
      segPt (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₁)) t₁)
    (hp₂ : segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₂)) s₂ =
      segPt (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₃)) t₂)
    (hside₁ : 0 < cross2 (D.vertex (Sum.inl a₁) - D.vertex (Sum.inl a₀))
      (segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₀)) s₁ - D.vertex (Sum.inl a₀)))
    (hside₂ : cross2 (D.vertex (Sum.inl a₁) - D.vertex (Sum.inl a₀))
      (segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₂)) s₂ - D.vertex (Sum.inl a₀)) < 0) :
    0 < quadArea2 (D.vertex (Sum.inr b₂)) (D.vertex (Sum.inr b₀))
        (D.vertex (Sum.inr b₁)) (D.vertex (Sum.inr b₃)) ∧
      0 < cross2 (D.vertex (Sum.inr b₂) - D.vertex (Sum.inl a₀))
        (D.vertex (Sum.inr b₀) - D.vertex (Sum.inl a₀)) ∧
      0 < cross2 (D.vertex (Sum.inr b₀) - D.vertex (Sum.inl a₀))
        (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₀)) ∧
      0 < cross2 (D.vertex (Sum.inr b₃) - D.vertex (Sum.inl a₀))
        (D.vertex (Sum.inr b₂) - D.vertex (Sum.inl a₀)) ∧
      0 < cross2 (D.vertex (Sum.inr b₀) - D.vertex (Sum.inl a₁))
        (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁)) ∧
      0 < cross2 (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a₁))
        (D.vertex (Sum.inr b₃) - D.vertex (Sum.inl a₁)) ∧
      0 < cross2 (D.vertex (Sum.inr b₃) - D.vertex (Sum.inl a₁))
        (D.vertex (Sum.inr b₂) - D.vertex (Sum.inl a₁)) := by
  have ha_pt : D.vertex (Sum.inl a₀) ≠ D.vertex (Sum.inl a₁) :=
    fun h => ha01 (Sum.inl.inj (D.vertex_injective h))
  let φ := PlanarSim.normalizeNegOneOne ha_pt
  let D' := D.mapSim φ
  have hD' : D'.IsRAC := hD.mapSim φ
  have hns : 0 < Complex.normSq φ.scale := Complex.normSq_pos.mpr φ.scale_ne_zero
  have ha0 : D'.vertex (Sum.inl a₀) = (-1 : ℂ) := by
    rw [D.mapSim_vertex]; exact PlanarSim.normalizeNegOneOne_left ha_pt
  have ha1 : D'.vertex (Sum.inl a₁) = (1 : ℂ) := by
    rw [D.mapSim_vertex]; exact PlanarSim.normalizeNegOneOne_right ha_pt
  set p₁ := segPt (D'.vertex (Sum.inl a₀)) (D'.vertex (Sum.inr b₀)) s₁
  set p₂ := segPt (D'.vertex (Sum.inl a₀)) (D'.vertex (Sum.inr b₂)) s₂
  have hp₁' : p₁ = segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁)) t₁ := by
    simp only [p₁, D', StraightLineDrawing.mapSim_vertex]
    rw [← φ.apply_segPt, ← φ.apply_segPt, hp₁]
  have hp₂' : p₂ = segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₃)) t₂ := by
    simp only [p₂, D', StraightLineDrawing.mapSim_vertex]
    rw [← φ.apply_segPt, ← φ.apply_segPt, hp₂]
  have hp1_im : 0 < p₁.im := by
    have hmul : cross2 (D'.vertex (Sum.inl a₁) - D'.vertex (Sum.inl a₀))
        (p₁ - D'.vertex (Sum.inl a₀)) =
        Complex.normSq φ.scale * cross2 (D.vertex (Sum.inl a₁) - D.vertex (Sum.inl a₀))
          (segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₀)) s₁ - D.vertex (Sum.inl a₀)) := by
      simp only [p₁, D', StraightLineDrawing.mapSim_vertex]
      rw [← φ.apply_segPt, φ.apply_sub, φ.apply_sub, PlanarSim.cross2_mul, dot2_self_eq_normSq]
    rw [ha0, ha1, cross2_eq] at hmul; simp at hmul; nlinarith
  have hp2_im : p₂.im < 0 := by
    have hmul : cross2 (D'.vertex (Sum.inl a₁) - D'.vertex (Sum.inl a₀))
        (p₂ - D'.vertex (Sum.inl a₀)) =
        Complex.normSq φ.scale * cross2 (D.vertex (Sum.inl a₁) - D.vertex (Sum.inl a₀))
          (segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₂)) s₂ - D.vertex (Sum.inl a₀)) := by
      simp only [p₂, D', StraightLineDrawing.mapSim_vertex]
      rw [← φ.apply_segPt, φ.apply_sub, φ.apply_sub, PlanarSim.cross2_mul, dot2_self_eq_normSq]
    rw [ha0, ha1, cross2_eq] at hmul; simp at hmul; nlinarith
  have hcirc : ∀ {u v : B} {s t : ℝ}, s ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 →
      segPt (D'.vertex (Sum.inl a₀)) (D'.vertex (Sum.inr u)) s =
        segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr v)) t →
      (segPt (D'.vertex (Sum.inl a₀)) (D'.vertex (Sum.inr u)) s).re ^ 2 +
        (segPt (D'.vertex (Sum.inl a₀)) (D'.vertex (Sum.inr u)) s).im ^ 2 = 1 := by
    intro u v s t hs ht heq
    have hne : s((Sum.inl a₀ : A ⊕ B), Sum.inr u) ≠ s(Sum.inl a₁, Sum.inr v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact ha01 (Sum.inl.inj h')
      · cases h'
    have hcr : SegProperCrosses (D'.vertex (Sum.inl a₀)) (D'.vertex (Sum.inr u))
        (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr v)) :=
      (segProperCrosses_iff _ _ _ _).mpr ⟨s, hs, t, ht, heq⟩
    have horth := (orthogonal_iff _ _).mp
      ((D'.isRAC_iff.mp hD') (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hne hcr)
    set P := segPt (D'.vertex (Sum.inl a₀)) (D'.vertex (Sum.inr u)) s
    have h1 : P - (-1 : ℂ) = s • (D'.vertex (Sum.inr u) - D'.vertex (Sum.inl a₀)) := by
      simp only [P, segPt_eq, ha0]; ring
    have h2 : P - (1 : ℂ) = t • (D'.vertex (Sum.inr v) - D'.vertex (Sum.inl a₁)) := by
      simp only [P, heq, segPt_eq, ha1]; ring
    have hd : dot2 (P - (-1 : ℂ)) (P - (1 : ℂ)) = 0 := by
      rw [h1, h2, dot2_smul_left, dot2_smul_right, horth, mul_zero, mul_zero]
    rw [dot2_eq] at hd; simp at hd; linarith
  have hp1c := hcirc hs₁ ht₁ hp₁'
  have hp2c := hcirc hs₂ ht₂ hp₂'
  have hp1x : -1 < p₁.re ∧ p₁.re < 1 := ⟨by nlinarith, by nlinarith⟩
  have hp2x : -1 < p₂.re ∧ p₂.re < 1 := ⟨by nlinarith, by nlinarith⟩
  set L₀ := s₁⁻¹; set L₁ := t₁⁻¹; set L₂ := s₂⁻¹; set L₃ := t₂⁻¹
  have hL₀ : 1 < L₀ := one_lt_inv_iff₀.mpr ⟨hs₁.1, hs₁.2⟩
  have hL₁ : 1 < L₁ := one_lt_inv_iff₀.mpr ⟨ht₁.1, ht₁.2⟩
  have hL₂ : 1 < L₂ := one_lt_inv_iff₀.mpr ⟨hs₂.1, hs₂.2⟩
  have hL₃ : 1 < L₃ := one_lt_inv_iff₀.mpr ⟨ht₂.1, ht₂.2⟩
  have hb0_eq : D'.vertex (Sum.inr b₀) - (-1 : ℂ) = L₀ • (p₁ - (-1 : ℂ)) := by
    simp only [p₁, segPt_eq, ha0, L₀, smul_smul, add_sub_cancel_left]
    rw [inv_mul_cancel₀ hs₁.1.ne', one_smul]
  have hb1_eq : D'.vertex (Sum.inr b₁) - (1 : ℂ) = L₁ • (p₁ - (1 : ℂ)) := by
    have := hp₁'; simp only [segPt_eq, ha1] at this
    rw [this, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht₁.1.ne', one_smul]
  have hb2_eq : D'.vertex (Sum.inr b₂) - (-1 : ℂ) = L₂ • (p₂ - (-1 : ℂ)) := by
    simp only [p₂, segPt_eq, ha0, L₂, smul_smul, add_sub_cancel_left]
    rw [inv_mul_cancel₀ hs₂.1.ne', one_smul]
  have hb3_eq : D'.vertex (Sum.inr b₃) - (1 : ℂ) = L₃ • (p₂ - (1 : ℂ)) := by
    have := hp₂'; simp only [segPt_eq, ha1] at this
    rw [this, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht₂.1.ne', one_smul]
  have pull_cr : ∀ {u v w : A ⊕ B},
      0 < cross2 (D'.vertex u - D'.vertex w) (D'.vertex v - D'.vertex w) →
      0 < cross2 (D.vertex u - D.vertex w) (D.vertex v - D.vertex w) := by
    intro u v w h
    simp only [D', StraightLineDrawing.mapSim_vertex] at h
    rw [φ.apply_sub, φ.apply_sub, PlanarSim.cross2_mul, dot2_self_eq_normSq] at h
    nlinarith
  have pull_area : 0 < quadArea2 (D'.vertex (Sum.inr b₂)) (D'.vertex (Sum.inr b₀))
      (D'.vertex (Sum.inr b₁)) (D'.vertex (Sum.inr b₃)) →
      0 < quadArea2 (D.vertex (Sum.inr b₂)) (D.vertex (Sum.inr b₀))
      (D.vertex (Sum.inr b₁)) (D.vertex (Sum.inr b₃)) := by
    intro h
    simp only [D', StraightLineDrawing.mapSim_vertex] at h
    rw [φ.quadArea2_mul] at h; nlinarith
  refine ⟨pull_area ?_, pull_cr ?_, pull_cr ?_, pull_cr ?_, pull_cr ?_, pull_cr ?_, pull_cr ?_⟩
  · set tX := -p₂.im / (p₁.im - p₂.im)
    set X := segPt p₂ p₁ tX
    have hX_im : X.im = 0 := by
      simp only [X, segPt_eq, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero, tX]
      field_simp [(by linarith : p₁.im - p₂.im ≠ 0)]; ring
    let hfun : ℂ → ℝ := fun z => cross2 (p₁ - p₂) (z - X)
    have hp1_h : hfun p₁ = 0 := by
      have : p₁ - X = (1 - tX) • (p₁ - p₂) := by
        simp only [X, segPt_eq, Complex.real_smul]; push_cast; ring
      simp only [hfun, this, cross2_smul_right, cross2_self, mul_zero]
    have hp2_h : hfun p₂ = 0 := by
      have : p₂ - X = (-tX) • (p₁ - p₂) := by
        simp only [X, segPt_eq, Complex.real_smul]; push_cast; ring
      simp only [hfun, this, cross2_smul_right, cross2_self, mul_zero]
    have ha0_h : 0 < hfun (-1 : ℂ) := by
      have h1 : hfun (-1 : ℂ) = cross2 (p₁ - p₂) ((-1 : ℂ) - p₂) := by
        have : (-1 : ℂ) - X = ((-1 : ℂ) - p₂) + (-tX) • (p₁ - p₂) := by
          simp only [X, segPt_eq, Complex.real_smul]; push_cast; ring
        simp only [hfun, this, cross2_add_right, cross2_smul_right, cross2_self, mul_zero, add_zero]
      rw [h1, cross2_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
        Complex.one_im, neg_zero, zero_sub]
      have hpos : 0 < (1 + p₁.re) * (-p₂.im) + (1 + p₂.re) * p₁.im :=
        add_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) hp1_im)
      nlinarith only [hpos]
    have ha1_h : hfun (1 : ℂ) < 0 := by
      have h1 : hfun (1 : ℂ) = cross2 (p₁ - p₂) ((1 : ℂ) - p₂) := by
        have : (1 : ℂ) - X = ((1 : ℂ) - p₂) + (-tX) • (p₁ - p₂) := by
          simp only [X, segPt_eq, Complex.real_smul]; push_cast; ring
        simp only [hfun, this, cross2_add_right, cross2_smul_right, cross2_self, mul_zero, add_zero]
      rw [h1, cross2_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
      have hpos : 0 < (1 - p₁.re) * (-p₂.im) + (1 - p₂.re) * p₁.im :=
        add_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) hp1_im)
      nlinarith only [hpos]
    have hfun_aff : ∀ {u w : ℂ} {L : ℝ},
        hfun (u + L • (w - u)) = (1 - L) * hfun u + L * hfun w := by
      intro u w L
      simp only [hfun, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]; ring
    have hb0_h : hfun (D'.vertex (Sum.inr b₀)) < 0 := by
      have : D'.vertex (Sum.inr b₀) = (-1 : ℂ) + L₀ • (p₁ - (-1 : ℂ)) := eq_add_of_sub_eq' hb0_eq
      rw [this, hfun_aff, hp1_h, mul_zero, add_zero]; nlinarith
    have hb2_h : hfun (D'.vertex (Sum.inr b₂)) < 0 := by
      have : D'.vertex (Sum.inr b₂) = (-1 : ℂ) + L₂ • (p₂ - (-1 : ℂ)) := eq_add_of_sub_eq' hb2_eq
      rw [this, hfun_aff, hp2_h, mul_zero, add_zero]; nlinarith
    have hb1_h : 0 < hfun (D'.vertex (Sum.inr b₁)) := by
      have : D'.vertex (Sum.inr b₁) = (1 : ℂ) + L₁ • (p₁ - (1 : ℂ)) := eq_add_of_sub_eq' hb1_eq
      rw [this, hfun_aff, hp1_h, mul_zero, add_zero]; nlinarith
    have hb3_h : 0 < hfun (D'.vertex (Sum.inr b₃)) := by
      have : D'.vertex (Sum.inr b₃) = (1 : ℂ) + L₃ • (p₂ - (1 : ℂ)) := eq_add_of_sub_eq' hb3_eq
      rw [this, hfun_aff, hp2_h, mul_zero, add_zero]; nlinarith
    have hb0_im : 0 < (D'.vertex (Sum.inr b₀)).im := by
      have := congrArg Complex.im hb0_eq; simp [Complex.real_smul] at this; nlinarith
    have hb1_im : 0 < (D'.vertex (Sum.inr b₁)).im := by
      have := congrArg Complex.im hb1_eq; simp [Complex.real_smul] at this; nlinarith
    have hb2_im : (D'.vertex (Sum.inr b₂)).im < 0 := by
      have := congrArg Complex.im hb2_eq; simp [Complex.real_smul] at this; nlinarith
    have hb3_im : (D'.vertex (Sum.inr b₃)).im < 0 := by
      have := congrArg Complex.im hb3_eq; simp [Complex.real_smul] at this; nlinarith
    have hbasis : ∀ u v : ℂ,
        (p₁.im - p₂.im) * cross2 (u - X) (v - X) = u.im * hfun v - v.im * hfun u := by
      intro u v
      simp only [hfun, cross2_eq, Complex.sub_re, Complex.sub_im, hX_im, sub_zero]; ring
    rw [quadArea2_eq_sum_cross2 X]
    have hdiff_pos : (0 : ℝ) < p₁.im - p₂.im := by linarith
    have h1 : 0 < cross2 (D'.vertex (Sum.inr b₂) - X) (D'.vertex (Sum.inr b₀) - X) := by
      refine pos_of_mul_pos_right ?_ hdiff_pos.le
      rw [hbasis]
      linarith [mul_pos_of_neg_of_neg hb2_im hb0_h, mul_neg_of_pos_of_neg hb0_im hb2_h]
    have h2 : 0 < cross2 (D'.vertex (Sum.inr b₀) - X) (D'.vertex (Sum.inr b₁) - X) := by
      refine pos_of_mul_pos_right ?_ hdiff_pos.le
      rw [hbasis]
      linarith [mul_pos hb0_im hb1_h, mul_neg_of_pos_of_neg hb1_im hb0_h]
    have h3 : 0 < cross2 (D'.vertex (Sum.inr b₁) - X) (D'.vertex (Sum.inr b₃) - X) := by
      refine pos_of_mul_pos_right ?_ hdiff_pos.le
      rw [hbasis]
      linarith [mul_pos hb1_im hb3_h, mul_neg_of_neg_of_pos hb3_im hb1_h]
    have h4 : 0 < cross2 (D'.vertex (Sum.inr b₃) - X) (D'.vertex (Sum.inr b₂) - X) := by
      refine pos_of_mul_pos_right ?_ hdiff_pos.le
      rw [hbasis]
      linarith [mul_pos_of_neg_of_neg hb3_im hb2_h, mul_neg_of_neg_of_pos hb2_im hb3_h]
    linarith
  · rw [ha0, hb2_eq, hb0_eq, cross2_smul_left, cross2_smul_right, cross2_eq]
    simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      add_zero]
    have hL : 0 < L₂ * L₀ := mul_pos (by linarith) (by linarith)
    have hcr : 0 < (p₂.re + 1) * p₁.im - p₂.im * (p₁.re + 1) := by
      linarith [mul_pos (by linarith : 0 < p₂.re + 1) hp1_im,
        mul_pos (by linarith : 0 < p₁.re + 1) (by linarith : 0 < -p₂.im)]
    nlinarith only [hL, hcr]
  · have hb1_a0 : D'.vertex (Sum.inr b₁) - (-1 : ℂ) =
        (1 - L₁) • ((1 : ℂ) - (-1 : ℂ)) + L₁ • (p₁ - (-1 : ℂ)) := by
      have : D'.vertex (Sum.inr b₁) = (1 : ℂ) + L₁ • (p₁ - (1 : ℂ)) := eq_add_of_sub_eq' hb1_eq
      rw [this]; simp only [Complex.real_smul]; push_cast; ring
    rw [ha0, hb0_eq, hb1_a0, cross2_add_right, cross2_smul_left, cross2_smul_left,
      cross2_smul_right, cross2_smul_right, cross2_self, mul_zero, mul_zero, add_zero, cross2_eq]
    simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      add_zero]
    nlinarith only [mul_pos (by linarith : 0 < L₀) (by linarith : 0 < L₁ - 1), hp1_im]
  · have hb3_a0 : D'.vertex (Sum.inr b₃) - (-1 : ℂ) =
        (1 - L₃) • ((1 : ℂ) - (-1 : ℂ)) + L₃ • (p₂ - (-1 : ℂ)) := by
      have : D'.vertex (Sum.inr b₃) = (1 : ℂ) + L₃ • (p₂ - (1 : ℂ)) := eq_add_of_sub_eq' hb3_eq
      rw [this]; simp only [Complex.real_smul]; push_cast; ring
    rw [ha0, hb3_a0, hb2_eq, cross2_add_left, cross2_smul_left, cross2_smul_left,
      cross2_smul_right, cross2_smul_right, cross2_self, mul_zero, mul_zero, add_zero, cross2_eq]
    simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      add_zero]
    nlinarith only [mul_pos (by linarith : 0 < L₂) (by linarith : 0 < L₃ - 1), hp2_im]
  · have hb0_a1 : D'.vertex (Sum.inr b₀) - (1 : ℂ) =
        (1 - L₀) • ((-1 : ℂ) - (1 : ℂ)) + L₀ • (p₁ - (1 : ℂ)) := by
      have : D'.vertex (Sum.inr b₀) = (-1 : ℂ) + L₀ • (p₁ - (-1 : ℂ)) := eq_add_of_sub_eq' hb0_eq
      rw [this]; simp only [Complex.real_smul]; push_cast; ring
    rw [ha1, hb0_a1, hb1_eq, cross2_add_left, cross2_smul_left, cross2_smul_left,
      cross2_smul_right, cross2_smul_right, cross2_self, mul_zero, mul_zero, add_zero, cross2_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, neg_zero, sub_zero]
    nlinarith only [mul_pos (by linarith : 0 < L₁) (by linarith : 0 < L₀ - 1), hp1_im]
  · rw [ha1, hb1_eq, hb3_eq, cross2_smul_left, cross2_smul_right, cross2_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    have hL : 0 < L₁ * L₃ := mul_pos (by linarith) (by linarith)
    have hcr : 0 < (p₁.re - 1) * p₂.im - p₁.im * (p₂.re - 1) := by
      linarith [mul_pos (by linarith : 0 < 1 - p₁.re) (by linarith : 0 < -p₂.im),
        mul_pos (by linarith : 0 < 1 - p₂.re) hp1_im]
    nlinarith only [hL, hcr]
  · have hb2_a1 : D'.vertex (Sum.inr b₂) - (1 : ℂ) =
        (1 - L₂) • ((-1 : ℂ) - (1 : ℂ)) + L₂ • (p₂ - (1 : ℂ)) := by
      have : D'.vertex (Sum.inr b₂) = (-1 : ℂ) + L₂ • (p₂ - (-1 : ℂ)) := eq_add_of_sub_eq' hb2_eq
      rw [this]; simp only [Complex.real_smul]; push_cast; ring
    rw [ha1, hb3_eq, hb2_a1, cross2_add_right, cross2_smul_left, cross2_smul_left,
      cross2_smul_right, cross2_smul_right, cross2_self, mul_zero, mul_zero, add_zero, cross2_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, neg_zero, sub_zero]
    nlinarith only [mul_pos (by linarith : 0 < L₃) (by linarith : 0 < L₂ - 1), hp2_im]

/-! ### 2. Ray Ordering Around Region-L Outer Vertices -/

/-- All six pairwise cross-products of `(u₀, u₁, u₂, u₃)` are strictly positive. -/
def AllSixCrossPos (u₀ u₁ u₂ u₃ : ℂ) : Prop :=
  0 < cross2 u₀ u₁ ∧ 0 < cross2 u₀ u₂ ∧ 0 < cross2 u₀ u₃ ∧
  0 < cross2 u₁ u₂ ∧ 0 < cross2 u₁ u₃ ∧ 0 < cross2 u₂ u₃

/-- Unfolding lemma for `AllSixCrossPos`. -/
theorem allSixCrossPos_iff (u₀ u₁ u₂ u₃ : ℂ) :
    AllSixCrossPos u₀ u₁ u₂ u₃ ↔
      0 < cross2 u₀ u₁ ∧ 0 < cross2 u₀ u₂ ∧ 0 < cross2 u₀ u₃ ∧
      0 < cross2 u₁ u₂ ∧ 0 < cross2 u₁ u₃ ∧ 0 < cross2 u₂ u₃ := by
  rfl

/-- Helper for `bipartite_outer_order_L`: establishes `0 < cross2 (vb3 - va) (vb1 - va)`. -/
private theorem bipartite_outer_order_L_31 {A B : Type*}
    {D : StraightLineDrawing (completeBipartiteGraph A B)}
    {a₀ a₁ a : A} {b₀ b₁ b₂ b₃ : B}
    (ha1 : D.vertex (Sum.inl a₁) = (1 : ℂ))
    (hno : ∀ (x : A) (y y' : B), x ∈ ({a₀, a₁} : Set A) → y ∈ ({b₀, b₁, b₂, b₃} : Set B) →
      y' ∈ ({b₀, b₁, b₂, b₃} : Set B) → y ≠ y' →
      ¬ SegProperCrosses (D.vertex (Sum.inl a)) (D.vertex (Sum.inr y))
        (D.vertex (Sum.inl x)) (D.vertex (Sum.inr y')))
    (ha_im : 0 ≤ (D.vertex (Sum.inl a)).im)
    {τ₃ : ℝ} (hτ₃ : τ₃ ∈ Set.Icc (0 : ℝ) 1)
    (hs3_im : (segPt (D.vertex (Sum.inl a)) (D.vertex (Sum.inr b₃)) τ₃).im = 0)
    (hx3_lt : (segPt (D.vertex (Sum.inl a)) (D.vertex (Sum.inr b₃)) τ₃).re < -1)
    (hb1_im : 0 < (D.vertex (Sum.inr b₁)).im)
    (hb3_im : (D.vertex (Sum.inr b₃)).im < 0)
    (hb31 : b₃ ≠ b₁)
    (ha1_s2 : 0 < cross2 (D.vertex (Sum.inr b₂) - D.vertex (Sum.inl a))
      ((1 : ℂ) - D.vertex (Sum.inl a)))
    (ha1_s3 : 0 < cross2 (D.vertex (Sum.inr b₃) - D.vertex (Sum.inl a))
      ((1 : ℂ) - D.vertex (Sum.inl a)))
    (hc_23 : 0 < cross2 (D.vertex (Sum.inr b₂) - D.vertex (Sum.inl a))
      (D.vertex (Sum.inr b₃) - D.vertex (Sum.inl a)))
    (hc_21 : 0 < cross2 (D.vertex (Sum.inr b₂) - D.vertex (Sum.inl a))
      (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a))) :
    0 < cross2 (D.vertex (Sum.inr b₃) - D.vertex (Sum.inl a))
      (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a)) := by
  set va := D.vertex (Sum.inl a)
  set vb1 := D.vertex (Sum.inr b₁)
  set vb2 := D.vertex (Sum.inr b₂)
  set vb3 := D.vertex (Sum.inr b₃)
  by_cases hs2p : 0 < cross2 (vb1 - (1 : ℂ)) (va - (1 : ℂ))
  · by_contra hle; push Not at hle
    set d1 := cross2 (vb3 - va) ((1 : ℂ) - va)
    set d2 := cross2 (vb3 - va) (vb1 - va)
    have ht_q : d1 / (d1 - d2) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨div_pos ha1_s3 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    set q := segPt (1 : ℂ) vb1 (d1 / (d1 - d2))
    have hq_line : cross2 (vb3 - va) (q - va) = 0 := by
      simp only [q, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have hne : d1 - d2 ≠ 0 := by linarith
      have hid : (vb3.re - va.re) * ((1 : ℂ).im + d1 / (d1 - d2) * (vb1.im - (1 : ℂ).im) - va.im) -
          (vb3.im - va.im) * ((1 : ℂ).re + d1 / (d1 - d2) * (vb1.re - (1 : ℂ).re) - va.re) =
          (1 - d1 / (d1 - d2)) * d1 + d1 / (d1 - d2) * d2 := by
        simp only [d1, d2, cross2_eq, Complex.sub_re, Complex.sub_im]; ring
      rw [hid]; field_simp [hne]; ring
    have hne_b3 : vb3 - va ≠ 0 := sub_ne_zero.mpr (fun h => by cases D.vertex_injective h)
    obtain ⟨r, hr⟩ := exists_smul_eq_of_cross2_eq_zero hne_b3 hq_line
    have hq_im : 0 < q.im := by
      simp only [q, segPt_eq, Complex.add_im, Complex.one_im, zero_add, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, sub_zero,
        zero_mul, add_zero]
      exact mul_pos ht_q.1 hb1_im
    have hr_le0 : r ≤ 0 := by
      by_contra hrp; push Not at hrp
      have hr_lt1 : r < 1 := by
        have him := congrArg Complex.im hr
        simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero] at him
        nlinarith only [him, hq_im, hb3_im, ha_im]
      rcases lt_or_eq_of_le ht_q.2 with ht_lt | ht_eq
      · exact hno a₁ b₃ b₁ (by simp) (by simp) (by simp) hb31
          ((segProperCrosses_iff _ _ _ _).mpr ⟨r, ⟨hrp, hr_lt1⟩, d1 / (d1 - d2), ⟨ht_q.1, ht_lt⟩,
            by rw [ha1]; change segPt va vb3 r = q; rw [segPt_eq, ← hr]; ring⟩)
      · have hqb1 : q = vb1 := by simp only [q, ht_eq, segPt_one]
        exact D.vertex_notMem_openSeg
          (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b₃))
          (Sum.inr b₁)
          ((onOpenSeg_iff _ _ _).mpr ⟨r, ⟨hrp, hr_lt1⟩, by rw [segPt_eq, ← hr, hqb1]; ring⟩)
    have hq_b2_pos : 0 < cross2 (vb2 - va) (q - va) := by
      have hlin : cross2 (vb2 - va) (q - va) =
          (1 - d1 / (d1 - d2)) * cross2 (vb2 - va) ((1 : ℂ) - va) +
          d1 / (d1 - d2) * cross2 (vb2 - va) (vb1 - va) := by
        simp only [q, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hlin]; nlinarith only [ht_q.1, ht_q.2, ha1_s2, hc_21]
    have hq_b2_nonpos : cross2 (vb2 - va) (q - va) ≤ 0 := by
      rw [hr, cross2_smul_right]; nlinarith only [hc_23, hr_le0]
    linarith
  · push Not at hs2p
    have hs2_s3 : 0 < cross2 (vb1 - (1 : ℂ)) (segPt va vb3 τ₃ - (1 : ℂ)) := by
      rw [cross2_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, hs3_im]
      nlinarith only [hx3_lt, hb1_im]
    set e1 := cross2 (vb1 - (1 : ℂ)) (va - (1 : ℂ))
    set e2 := cross2 (vb1 - (1 : ℂ)) (segPt va vb3 τ₃ - (1 : ℂ))
    set α := (-e1) / (e2 - e1)
    have hα : α ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    set w := segPt va (segPt va vb3 τ₃) α
    have hw_on_ab3 : w = segPt va vb3 (α * τ₃) := by
      simp only [w, segPt_eq, Complex.real_smul]; push_cast; ring
    have hw_line : cross2 (vb1 - (1 : ℂ)) (w - (1 : ℂ)) = 0 := by
      have hlin : cross2 (vb1 - (1 : ℂ)) (w - (1 : ℂ)) = (1 - α) * e1 + α * e2 := by
        simp only [w, e1, e2, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hlin]; simp only [α]; field_simp [(by linarith : e2 - e1 ≠ 0)]; ring
    have hne_b1 : vb1 - (1 : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (fun h => by rw [← ha1] at h; cases D.vertex_injective h)
    obtain ⟨lam, hlam⟩ := exists_smul_eq_of_cross2_eq_zero hne_b1 hw_line
    have hva_im_pos : 0 < va.im := by
      rcases eq_or_lt_of_le ha_im with h0 | hpos
      · exfalso
        have hτ0 : τ₃ = 0 := by
          have him := hs3_im; rw [segPt_eq] at him
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero, ← h0, zero_add, sub_zero] at him
          exact (mul_eq_zero.mp him).resolve_right hb3_im.ne
        have heq : e2 = e1 := by simp only [e1, e2, hτ0, segPt_zero]
        linarith
      · exact hpos
    have hw_im_pos : 0 < w.im := by
      have h : w.im = va.im + α * ((segPt va vb3 τ₃).im - va.im) := segPt_im va _ α
      rw [hs3_im] at h
      nlinarith only [h, hα.2, hva_im_pos]
    have hlam_pos : 0 < lam := by
      have him := congrArg Complex.im hlam
      simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
      nlinarith only [him, hw_im_pos, hb1_im]
    have hlam_gt1 : 1 < lam := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · rcases eq_or_lt_of_le hα.1 with hα0 | hαp
        · have hwa : w = va := by simp only [w, ← hα0, segPt_zero]
          exact D.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₁) (Sum.inr b₁))
            (Sum.inl a)
            ((onOpenSeg_iff _ _ _).mpr ⟨lam, ⟨hlam_pos, hlt⟩,
              by rw [ha1, segPt_eq, ← hlam, hwa]; ring⟩)
        · have hτ3_pos : 0 < τ₃ := by
            by_contra h0; push Not at h0
            have : τ₃ = 0 := le_antisymm h0 hτ₃.1
            rw [this, segPt_zero] at hs3_im; linarith
          exact hno a₁ b₃ b₁ (by simp) (by simp) (by simp) hb31
            ((segProperCrosses_iff _ _ _ _).mpr
              ⟨α * τ₃, ⟨mul_pos hαp hτ3_pos, by nlinarith only [hα.1, hα.2, hτ₃.1, hτ₃.2]⟩,
               lam, ⟨hlam_pos, hlt⟩,
               by rw [ha1, ← hw_on_ab3]; change w = segPt (1 : ℂ) vb1 lam
                  rw [segPt_eq, ← hlam]; ring⟩)
      · rw [one_smul] at hlam
        have hwb1 : w = vb1 := by linear_combination hlam
        rcases eq_or_lt_of_le hα.1 with hα0 | hαp
        · have hwa : w = va := by simp only [w, ← hα0, segPt_zero]
          cases D.vertex_injective (hwa.symm.trans hwb1)
        · have hτ3_pos : 0 < τ₃ := by
            by_contra h0; push Not at h0
            have : τ₃ = 0 := le_antisymm h0 hτ₃.1
            rw [this, segPt_zero] at hs3_im; linarith
          exact D.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b₃))
            (Sum.inr b₁)
            ((onOpenSeg_iff _ _ _).mpr
              ⟨α * τ₃, ⟨mul_pos hαp hτ3_pos, by nlinarith only [hα.1, hα.2, hτ₃.1, hτ₃.2]⟩,
               by rw [← hw_on_ab3, hwb1]⟩)
    have hvb1_conv : vb1 = (1 - lam⁻¹) • (1 : ℂ) + lam⁻¹ • w := by
      have hw' : w = (1 : ℂ) + lam • (vb1 - (1 : ℂ)) := eq_add_of_sub_eq' hlam
      rw [hw']; simp only [Complex.real_smul]; push_cast
      have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      field_simp [hne]; ring
    have hw_b3 : cross2 (vb3 - va) (w - va) = 0 := by
      rw [hw_on_ab3, segPt_eq, add_sub_cancel_left, cross2_smul_right, cross2_self, mul_zero]
    have hlin : cross2 (vb3 - va) (vb1 - va) =
        (1 - lam⁻¹) * cross2 (vb3 - va) ((1 : ℂ) - va) + lam⁻¹ * cross2 (vb3 - va) (w - va) := by
      rw [hvb1_conv, cross2_eq, cross2_eq, cross2_eq]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    rw [hlin, hw_b3, mul_zero, add_zero]
    exact mul_pos (by have := inv_lt_one_of_one_lt₀ hlam_gt1; linarith) ha1_s3

/-- Helper for `bipartite_outer_order_L`: establishes `0 < cross2 (vb1 - va) (vb0 - va)` and
`0 < cross2 (vb2 - va) (vb1 - va)`. -/
private theorem bipartite_outer_order_L_10_21 {A B : Type*}
    {D : StraightLineDrawing (completeBipartiteGraph A B)}
    {a₀ a₁ a : A} {b₀ b₁ b₂ b₃ : B} {p₁ : ℂ} {L₁ : ℝ}
    (ha1 : D.vertex (Sum.inl a₁) = (1 : ℂ)) (hL₁ : 1 < L₁)
    (hno : ∀ (x : A) (y y' : B), x ∈ ({a₀, a₁} : Set A) → y ∈ ({b₀, b₁, b₂, b₃} : Set B) →
      y' ∈ ({b₀, b₁, b₂, b₃} : Set B) → y ≠ y' →
      ¬ SegProperCrosses (D.vertex (Sum.inl a)) (D.vertex (Sum.inr y))
        (D.vertex (Sum.inl x)) (D.vertex (Sum.inr y')))
    (ha_im : 0 ≤ (D.vertex (Sum.inl a)).im)
    {τ₂ : ℝ} (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hs2_im : (segPt (D.vertex (Sum.inl a)) (D.vertex (Sum.inr b₂)) τ₂).im = 0)
    (hx2_lt : (segPt (D.vertex (Sum.inl a)) (D.vertex (Sum.inr b₂)) τ₂).re < -1)
    (hb1_im : 0 < (D.vertex (Sum.inr b₁)).im)
    (hb2_im : (D.vertex (Sum.inr b₂)).im < 0)
    (hb01 : b₀ ≠ b₁) (hb21 : b₂ ≠ b₁)
    (ha1_s2 : 0 < cross2 (D.vertex (Sum.inr b₂) - D.vertex (Sum.inl a))
      ((1 : ℂ) - D.vertex (Sum.inl a)))
    (hc_20 : 0 < cross2 (D.vertex (Sum.inr b₂) - D.vertex (Sum.inl a))
      (D.vertex (Sum.inr b₀) - D.vertex (Sum.inl a)))
    (hp1_b0 : cross2 (D.vertex (Sum.inr b₀) - D.vertex (Sum.inl a))
      (p₁ - D.vertex (Sum.inl a)) < 0)
    (hp1_b2 : 0 < cross2 (D.vertex (Sum.inr b₂) - D.vertex (Sum.inl a))
      (p₁ - D.vertex (Sum.inl a)))
    (hs2_vb0 : cross2 (D.vertex (Sum.inr b₁) - (1 : ℂ)) (D.vertex (Sum.inr b₀) - (1 : ℂ)) < 0)
    (hp1_eq_b1 : p₁ = (1 - L₁⁻¹) • (1 : ℂ) + L₁⁻¹ • D.vertex (Sum.inr b₁)) :
    0 < cross2 (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a))
        (D.vertex (Sum.inr b₀) - D.vertex (Sum.inl a)) ∧
      0 < cross2 (D.vertex (Sum.inr b₂) - D.vertex (Sum.inl a))
        (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a)) := by
  set va := D.vertex (Sum.inl a)
  set vb0 := D.vertex (Sum.inr b₀)
  set vb1 := D.vertex (Sum.inr b₁)
  set vb2 := D.vertex (Sum.inr b₂)
  by_cases hs2p : 0 < cross2 (vb1 - (1 : ℂ)) (va - (1 : ℂ))
  · have hb0_both : cross2 (vb0 - va) ((1 : ℂ) - va) < 0 ∧
        cross2 (vb0 - va) (vb1 - va) < 0 := by
      have hsame : 0 ≤ cross2 (vb0 - va) ((1 : ℂ) - va) * cross2 (vb0 - va) (vb1 - va) := by
        by_contra hneg; push Not at hneg
        have hdet : cross2 (vb0 - va) (vb1 - (1 : ℂ)) ≠ 0 := by
          have : cross2 (vb0 - va) (vb1 - (1 : ℂ)) =
              cross2 (vb0 - va) (vb1 - va) - cross2 (vb0 - va) ((1 : ℂ) - va) := by
            rw [cross2_eq, cross2_eq, cross2_eq]; simp; ring
          rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
        have hcr := (segProperCrosses_iff_sign_of_cross2_ne_zero hdet).mpr
          ⟨hneg, mul_neg_of_pos_of_neg hs2p hs2_vb0⟩
        rw [← ha1] at hcr
        exact hno a₁ b₀ b₁ (by simp) (by simp) (by simp) hb01 hcr
      have hlin : cross2 (vb0 - va) (p₁ - va) =
          (1 - L₁⁻¹) * cross2 (vb0 - va) ((1 : ℂ) - va) +
          L₁⁻¹ * cross2 (vb0 - va) (vb1 - va) := by
        rw [hp1_eq_b1, cross2_eq, cross2_eq, cross2_eq]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      have hinv : 0 < L₁⁻¹ ∧ L₁⁻¹ < 1 := ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hL₁⟩
      have hne1 : cross2 (vb0 - va) ((1 : ℂ) - va) ≠ 0 := by
        intro h0
        have hne_b0 : vb0 - va ≠ 0 := sub_ne_zero.mpr (fun h => by cases D.vertex_injective h)
        obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne_b0 h0
        have hlin' : (0 : ℝ) =
            (1 - t) * cross2 (vb1 - (1 : ℂ)) (va - (1 : ℂ)) +
            t * cross2 (vb1 - (1 : ℂ)) (vb0 - (1 : ℂ)) := by
          have hpt : (1 : ℂ) = va + t • (vb0 - va) := eq_add_of_sub_eq' ht
          have h := congrArg (fun z => cross2 (vb1 - (1 : ℂ)) (z - (1 : ℂ))) hpt
          simp only [cross2_eq, sub_self, Complex.zero_re, Complex.zero_im, mul_zero,
            Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im] at h ⊢
          linarith
        exact D.vertex_notMem_openSeg
          (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b₀))
          (Sum.inl a₁)
          ((onOpenSeg_iff _ _ _).mpr ⟨t,
            ⟨by nlinarith only [hlin', hs2p, hs2_vb0], by nlinarith only [hlin', hs2p, hs2_vb0]⟩,
            by rw [ha1, segPt_eq, ← ht]; ring⟩)
      have hneb1 : cross2 (vb0 - va) (vb1 - va) ≠ 0 := by
        intro h0
        have hne_b0 : vb0 - va ≠ 0 := sub_ne_zero.mpr (fun h => by cases D.vertex_injective h)
        obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne_b0 h0
        have hlin' : (0 : ℝ) =
            (1 - t) * cross2 (vb1 - (1 : ℂ)) (va - (1 : ℂ)) +
            t * cross2 (vb1 - (1 : ℂ)) (vb0 - (1 : ℂ)) := by
          have hpt : vb1 = va + t • (vb0 - va) := eq_add_of_sub_eq' ht
          have h := congrArg (fun z => cross2 (vb1 - (1 : ℂ)) (z - (1 : ℂ))) hpt
          rw [cross2_self] at h
          simp only [cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h ⊢
          linarith
        exact D.vertex_notMem_openSeg
          (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b₀))
          (Sum.inr b₁)
          ((onOpenSeg_iff _ _ _).mpr ⟨t,
            ⟨by nlinarith only [hlin', hs2p, hs2_vb0], by nlinarith only [hlin', hs2p, hs2_vb0]⟩,
            by rw [segPt_eq, ← ht]; ring⟩)
      rcases lt_or_gt_of_ne hne1 with h1n | h1p
      · exact ⟨h1n, lt_of_le_of_ne (by nlinarith only [hsame, h1n]) hneb1⟩
      · have hnonneg : 0 ≤ cross2 (vb0 - va) (vb1 - va) := by nlinarith only [hsame, h1p]
        nlinarith only [hlin, hp1_b0, hinv.1, hinv.2, h1p, hnonneg]
    refine ⟨by rw [cross2_antisymm]; linarith [hb0_both.2], ?_⟩
    by_contra hle; push Not at hle
    set d1 := cross2 (vb2 - va) ((1 : ℂ) - va)
    set d2 := cross2 (vb2 - va) (vb1 - va)
    have ht_q : d1 / (d1 - d2) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨div_pos ha1_s2 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    set q := segPt (1 : ℂ) vb1 (d1 / (d1 - d2))
    have hq_line : cross2 (vb2 - va) (q - va) = 0 := by
      simp only [q, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have hne : d1 - d2 ≠ 0 := by linarith
      have hid : (vb2.re - va.re) * ((1 : ℂ).im + d1 / (d1 - d2) * (vb1.im - (1 : ℂ).im) - va.im) -
          (vb2.im - va.im) * ((1 : ℂ).re + d1 / (d1 - d2) * (vb1.re - (1 : ℂ).re) - va.re) =
          (1 - d1 / (d1 - d2)) * d1 + d1 / (d1 - d2) * d2 := by
        simp only [d1, d2, cross2_eq, Complex.sub_re, Complex.sub_im]; ring
      rw [hid]; field_simp [hne]; ring
    have hne_b2 : vb2 - va ≠ 0 := sub_ne_zero.mpr (fun h => by cases D.vertex_injective h)
    obtain ⟨r, hr⟩ := exists_smul_eq_of_cross2_eq_zero hne_b2 hq_line
    have hq_im : 0 < q.im := by
      simp only [q, segPt_eq, Complex.add_im, Complex.one_im, zero_add, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, sub_zero,
        zero_mul, add_zero]
      exact mul_pos ht_q.1 hb1_im
    have hr_le0 : r ≤ 0 := by
      by_contra hrp; push Not at hrp
      have hr_lt1 : r < 1 := by
        have him := congrArg Complex.im hr
        simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero] at him
        nlinarith only [him, hq_im, hb2_im, ha_im]
      rcases lt_or_eq_of_le ht_q.2 with ht_lt | ht_eq
      · exact hno a₁ b₂ b₁ (by simp) (by simp) (by simp) hb21
          ((segProperCrosses_iff _ _ _ _).mpr ⟨r, ⟨hrp, hr_lt1⟩, d1 / (d1 - d2), ⟨ht_q.1, ht_lt⟩,
            by rw [ha1]; change segPt va vb2 r = q; rw [segPt_eq, ← hr]; ring⟩)
      · have hqb1 : q = vb1 := by simp only [q, ht_eq, segPt_one]
        exact D.vertex_notMem_openSeg
          (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b₂))
          (Sum.inr b₁)
          ((onOpenSeg_iff _ _ _).mpr ⟨r, ⟨hrp, hr_lt1⟩, by rw [segPt_eq, ← hr, hqb1]; ring⟩)
    have hq_b0_neg : cross2 (vb0 - va) (q - va) < 0 := by
      have hlin : cross2 (vb0 - va) (q - va) =
          (1 - d1 / (d1 - d2)) * cross2 (vb0 - va) ((1 : ℂ) - va) +
          d1 / (d1 - d2) * cross2 (vb0 - va) (vb1 - va) := by
        simp only [q, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hlin]; nlinarith only [ht_q.1, ht_q.2, hb0_both.1, hb0_both.2]
    have hq_b0_nonneg : 0 ≤ cross2 (vb0 - va) (q - va) := by
      rw [hr, cross2_smul_right, cross2_antisymm]; nlinarith only [hc_20, hr_le0]
    linarith
  · push Not at hs2p
    have hs2_s2 : 0 < cross2 (vb1 - (1 : ℂ)) (segPt va vb2 τ₂ - (1 : ℂ)) := by
      rw [cross2_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, hs2_im]
      nlinarith only [hx2_lt, hb1_im]
    set e1 := cross2 (vb1 - (1 : ℂ)) (va - (1 : ℂ))
    set e2 := cross2 (vb1 - (1 : ℂ)) (segPt va vb2 τ₂ - (1 : ℂ))
    set α := (-e1) / (e2 - e1)
    have hα : α ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    set w := segPt va (segPt va vb2 τ₂) α
    have hw_on_ab2 : w = segPt va vb2 (α * τ₂) := by
      simp only [w, segPt_eq, Complex.real_smul]; push_cast; ring
    have hw_line : cross2 (vb1 - (1 : ℂ)) (w - (1 : ℂ)) = 0 := by
      have hlin : cross2 (vb1 - (1 : ℂ)) (w - (1 : ℂ)) = (1 - α) * e1 + α * e2 := by
        simp only [w, e1, e2, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hlin]; simp only [α]; field_simp [(by linarith : e2 - e1 ≠ 0)]; ring
    have hne_b1 : vb1 - (1 : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (fun h => by rw [← ha1] at h; cases D.vertex_injective h)
    obtain ⟨lam, hlam⟩ := exists_smul_eq_of_cross2_eq_zero hne_b1 hw_line
    have hva_im_pos : 0 < va.im := by
      rcases eq_or_lt_of_le ha_im with h0 | hpos
      · exfalso
        have hτ0 : τ₂ = 0 := by
          have him := hs2_im; rw [segPt_eq] at him
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero, ← h0, zero_add, sub_zero] at him
          exact (mul_eq_zero.mp him).resolve_right hb2_im.ne
        have heq : e2 = e1 := by simp only [e1, e2, hτ0, segPt_zero]
        linarith
      · exact hpos
    have hw_im_pos : 0 < w.im := by
      have h : w.im = va.im + α * ((segPt va vb2 τ₂).im - va.im) := segPt_im va _ α
      rw [hs2_im] at h
      nlinarith only [h, hα.2, hva_im_pos]
    have hlam_pos : 0 < lam := by
      have him := congrArg Complex.im hlam
      simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
      nlinarith only [him, hw_im_pos, hb1_im]
    have hlam_gt1 : 1 < lam := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · rcases eq_or_lt_of_le hα.1 with hα0 | hαp
        · have hwa : w = va := by simp only [w, ← hα0, segPt_zero]
          exact D.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₁) (Sum.inr b₁))
            (Sum.inl a)
            ((onOpenSeg_iff _ _ _).mpr ⟨lam, ⟨hlam_pos, hlt⟩,
              by rw [ha1, segPt_eq, ← hlam, hwa]; ring⟩)
        · have hτ2_pos : 0 < τ₂ := by
            by_contra h0; push Not at h0
            have : τ₂ = 0 := le_antisymm h0 hτ₂.1
            rw [this, segPt_zero] at hs2_im; linarith
          exact hno a₁ b₂ b₁ (by simp) (by simp) (by simp) hb21
            ((segProperCrosses_iff _ _ _ _).mpr
              ⟨α * τ₂, ⟨mul_pos hαp hτ2_pos, by nlinarith only [hα.1, hα.2, hτ₂.1, hτ₂.2]⟩,
               lam, ⟨hlam_pos, hlt⟩,
               by rw [ha1, ← hw_on_ab2]; change w = segPt (1 : ℂ) vb1 lam
                  rw [segPt_eq, ← hlam]; ring⟩)
      · rw [one_smul] at hlam
        have hwb1 : w = vb1 := by linear_combination hlam
        rcases eq_or_lt_of_le hα.1 with hα0 | hαp
        · have hwa : w = va := by simp only [w, ← hα0, segPt_zero]
          cases D.vertex_injective (hwa.symm.trans hwb1)
        · have hτ2_pos : 0 < τ₂ := by
            by_contra h0; push Not at h0
            have : τ₂ = 0 := le_antisymm h0 hτ₂.1
            rw [this, segPt_zero] at hs2_im; linarith
          exact D.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b₂))
            (Sum.inr b₁)
            ((onOpenSeg_iff _ _ _).mpr
              ⟨α * τ₂, ⟨mul_pos hαp hτ2_pos, by nlinarith only [hα.1, hα.2, hτ₂.1, hτ₂.2]⟩,
               by rw [← hw_on_ab2, hwb1]⟩)
    set μ := (1 - L₁⁻¹) / (lam - L₁⁻¹)
    have hL1inv : 0 < L₁⁻¹ ∧ L₁⁻¹ < 1 := ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hL₁⟩
    have hμ : μ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hvb1_conv : vb1 = (1 - μ) • p₁ + μ • w := by
      have hw' : w = (1 : ℂ) + lam • (vb1 - (1 : ℂ)) := eq_add_of_sub_eq' hlam
      rw [hp1_eq_b1, hw']
      simp only [Complex.real_smul]; push_cast
      have hne : (lam : ℂ) - (L₁ : ℂ)⁻¹ ≠ 0 := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      simp only [μ]; push_cast; field_simp [hne]; ring
    have hw_b0 : cross2 (vb0 - va) (w - va) ≤ 0 := by
      rw [hw_on_ab2, segPt_eq, add_sub_cancel_left, cross2_smul_right, cross2_antisymm]
      have hατ : 0 ≤ α * τ₂ := mul_nonneg hα.1 hτ₂.1
      nlinarith only [hc_20, hατ]
    have hw_b2 : cross2 (vb2 - va) (w - va) = 0 := by
      rw [hw_on_ab2, segPt_eq, add_sub_cancel_left, cross2_smul_right, cross2_self, mul_zero]
    constructor
    · have hlin : cross2 (vb0 - va) (vb1 - va) =
          (1 - μ) * cross2 (vb0 - va) (p₁ - va) + μ * cross2 (vb0 - va) (w - va) := by
        rw [hvb1_conv, cross2_eq, cross2_eq, cross2_eq]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [cross2_antisymm]; nlinarith only [hlin, hμ.1, hμ.2, hp1_b0, hw_b0]
    · have hlin : cross2 (vb2 - va) (vb1 - va) =
          (1 - μ) * cross2 (vb2 - va) (p₁ - va) + μ * cross2 (vb2 - va) (w - va) := by
        rw [hvb1_conv, cross2_eq, cross2_eq, cross2_eq]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hlin, hw_b2, mul_zero, add_zero]; exact mul_pos (by linarith [hμ.2]) hp1_b2

/-- Region-L outer-vertex ray ordering: in the normalized `(a₀ = -1, a₁ = 1)` frame (`p₁` above,
`p₂` below), an outer vertex `a` with `a.im ≥ 0` whose edges `a b₂` and `a b₃` both cross `y = 0`
strictly left of `-1` satisfies `AllSixCrossPos (b₂ - a) (b₃ - a) (b₁ - a) (b₀ - a)`. -/
theorem bipartite_outer_order_L {A B : Type*}
    {D : StraightLineDrawing (completeBipartiteGraph A B)}
    {a₀ a₁ a : A} {b₀ b₁ b₂ b₃ : B}
    {p₁ p₂ : ℂ} {L₀ L₁ L₂ L₃ : ℝ}
    (ha0 : D.vertex (Sum.inl a₀) = (-1 : ℂ)) (ha1 : D.vertex (Sum.inl a₁) = (1 : ℂ))
    (hp1y : 0 < p₁.im) (hp2y : p₂.im < 0)
    (hp1x : -1 < p₁.re ∧ p₁.re < 1) (hp2x : -1 < p₂.re ∧ p₂.re < 1)
    (hL₀ : 1 < L₀) (hL₁ : 1 < L₁) (hL₂ : 1 < L₂) (hL₃ : 1 < L₃)
    (hb0 : D.vertex (Sum.inr b₀) = (-1 : ℂ) + L₀ • (p₁ - (-1 : ℂ)))
    (hb1 : D.vertex (Sum.inr b₁) = (1 : ℂ) + L₁ • (p₁ - (1 : ℂ)))
    (hb2 : D.vertex (Sum.inr b₂) = (-1 : ℂ) + L₂ • (p₂ - (-1 : ℂ)))
    (hb3 : D.vertex (Sum.inr b₃) = (1 : ℂ) + L₃ • (p₂ - (1 : ℂ)))
    (hno : ∀ (x : A) (y y' : B), x ∈ ({a₀, a₁} : Set A) → y ∈ ({b₀, b₁, b₂, b₃} : Set B) →
      y' ∈ ({b₀, b₁, b₂, b₃} : Set B) → y ≠ y' →
      ¬ SegProperCrosses (D.vertex (Sum.inl a)) (D.vertex (Sum.inr y))
        (D.vertex (Sum.inl x)) (D.vertex (Sum.inr y')))
    (ha_im : 0 ≤ (D.vertex (Sum.inl a)).im)
    {τ₂ τ₃ : ℝ} (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1) (hτ₃ : τ₃ ∈ Set.Icc (0 : ℝ) 1)
    (hs2_im : (segPt (D.vertex (Sum.inl a)) (D.vertex (Sum.inr b₂)) τ₂).im = 0)
    (hs3_im : (segPt (D.vertex (Sum.inl a)) (D.vertex (Sum.inr b₃)) τ₃).im = 0)
    (hx2_lt : (segPt (D.vertex (Sum.inl a)) (D.vertex (Sum.inr b₂)) τ₂).re < -1)
    (hx3_lt : (segPt (D.vertex (Sum.inl a)) (D.vertex (Sum.inr b₃)) τ₃).re < -1) :
    AllSixCrossPos (D.vertex (Sum.inr b₂) - D.vertex (Sum.inl a))
      (D.vertex (Sum.inr b₃) - D.vertex (Sum.inl a))
      (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a))
      (D.vertex (Sum.inr b₀) - D.vertex (Sum.inl a)) := by
  set va := D.vertex (Sum.inl a)
  set vb0 := D.vertex (Sum.inr b₀); set vb1 := D.vertex (Sum.inr b₁)
  set vb2 := D.vertex (Sum.inr b₂); set vb3 := D.vertex (Sum.inr b₃)
  have hb0_im : 0 < vb0.im := by simp [vb0, hb0, Complex.real_smul]; nlinarith
  have hb1_im : 0 < vb1.im := by simp [vb1, hb1, Complex.real_smul]; nlinarith
  have hb2_im : vb2.im < 0 := by simp [vb2, hb2, Complex.real_smul]; nlinarith
  have hb3_im : vb3.im < 0 := by simp [vb3, hb3, Complex.real_smul]; nlinarith
  have hτ₂_lt : τ₂ < 1 := by
    by_contra h; push Not at h
    have h1 : τ₂ = 1 := le_antisymm hτ₂.2 h
    rw [h1, segPt_one] at hs2_im; linarith
  have hτ₃_lt : τ₃ < 1 := by
    by_contra h; push Not at h
    have h1 : τ₃ = 1 := le_antisymm hτ₃.2 h
    rw [h1, segPt_one] at hs3_im; linarith
  have hcr_s2 : ∀ r : ℝ, (segPt va vb2 τ₂).re < r → 0 < cross2 (vb2 - va) ((r : ℂ) - va) := by
    intro r hr
    have hsub : (r : ℂ) - va = ((r : ℂ) - segPt va vb2 τ₂) + τ₂ • (vb2 - va) := by
      rw [segPt_eq]; ring
    rw [hsub, cross2_add_right, cross2_smul_right, cross2_self, mul_zero, add_zero, cross2_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hs2_im,
      sub_zero]
    have hdy : vb2.im - va.im < 0 := by linarith
    nlinarith
  have hcr_s3 : ∀ r : ℝ, (segPt va vb3 τ₃).re < r → 0 < cross2 (vb3 - va) ((r : ℂ) - va) := by
    intro r hr
    have hsub : (r : ℂ) - va = ((r : ℂ) - segPt va vb3 τ₃) + τ₃ • (vb3 - va) := by
      rw [segPt_eq]; ring
    rw [hsub, cross2_add_right, cross2_smul_right, cross2_self, mul_zero, add_zero, cross2_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hs3_im,
      sub_zero]
    have hdy : vb3.im - va.im < 0 := by linarith
    nlinarith
  have ha0_s2 : 0 < cross2 (vb2 - va) ((-1 : ℂ) - va) := by simpa using hcr_s2 (-1) hx2_lt
  have ha1_s2 : 0 < cross2 (vb2 - va) ((1 : ℂ) - va) := by simpa using hcr_s2 1 (by linarith)
  have ha1_s3 : 0 < cross2 (vb3 - va) ((1 : ℂ) - va) := by simpa using hcr_s3 1 (by linarith)
  have hsep_push : ∀ {x : A} {y y' : B},
      x ∈ ({a₀, a₁} : Set A) → y ∈ ({b₀, b₁, b₂, b₃} : Set B) →
      y' ∈ ({b₀, b₁, b₂, b₃} : Set B) → y ≠ y' →
      cross2 (D.vertex (Sum.inr y') - D.vertex (Sum.inl x)) (va - D.vertex (Sum.inl x)) *
        cross2 (D.vertex (Sum.inr y') - D.vertex (Sum.inl x))
          (D.vertex (Sum.inr y) - D.vertex (Sum.inl x)) < 0 →
      0 < cross2 (D.vertex (Sum.inr y) - va) (D.vertex (Sum.inl x) - va) →
      0 < cross2 (D.vertex (Sum.inr y) - va) (D.vertex (Sum.inr y') - va) := by
    intro x y y' hx hy hy' hyne hopp hxpos
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hneg | hzero
    · have hdet : cross2 (D.vertex (Sum.inr y) - va)
          (D.vertex (Sum.inr y') - D.vertex (Sum.inl x)) ≠ 0 := by
        have : cross2 (D.vertex (Sum.inr y) - va) (D.vertex (Sum.inr y') - D.vertex (Sum.inl x)) =
            cross2 (D.vertex (Sum.inr y) - va) (D.vertex (Sum.inr y') - va) -
            cross2 (D.vertex (Sum.inr y) - va) (D.vertex (Sum.inl x) - va) := by
          rw [cross2_eq, cross2_eq, cross2_eq]; simp; ring
        linarith
      exact hno x y y' hx hy hy' hyne
        ((segProperCrosses_iff_sign_of_cross2_ne_zero hdet).mpr
          ⟨mul_neg_of_pos_of_neg hxpos hneg, hopp⟩)
    · have hne_vy : D.vertex (Sum.inr y) - va ≠ 0 :=
        sub_ne_zero.mpr (fun h => by cases D.vertex_injective h)
      obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne_vy hzero
      have hlin : cross2 (D.vertex (Sum.inr y') - D.vertex (Sum.inl x))
          (D.vertex (Sum.inr y') - D.vertex (Sum.inl x)) =
          (1 - t) * cross2 (D.vertex (Sum.inr y') - D.vertex (Sum.inl x))
            (va - D.vertex (Sum.inl x)) +
          t * cross2 (D.vertex (Sum.inr y') - D.vertex (Sum.inl x))
            (D.vertex (Sum.inr y) - D.vertex (Sum.inl x)) := by
        have hpt : D.vertex (Sum.inr y') = va + t • (D.vertex (Sum.inr y) - va) :=
          eq_add_of_sub_eq' ht
        rw [hpt]; rw [cross2_eq, cross2_eq, cross2_eq]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [cross2_self] at hlin
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := by
        rcases mul_neg_iff.mp hopp with ⟨hp, hn⟩ | ⟨hn, hp⟩
        · exact ⟨by nlinarith, by nlinarith⟩
        · exact ⟨by nlinarith, by nlinarith⟩
      exact D.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr y)) (Sum.inr y')
        ((onOpenSeg_iff _ _ _).mpr ⟨t, ht_oo, by rw [segPt_eq, ← ht]; ring⟩)
  have hb23 : b₂ ≠ b₃ := by
    intro h; have heq : vb2 = vb3 := congrArg (fun b => D.vertex (Sum.inr b)) h
    have hc : cross2 (vb3 - (1 : ℂ)) (vb2 - (1 : ℂ)) = 0 := by rw [heq, cross2_self]
    have hpos : 0 < cross2 (vb3 - (1 : ℂ)) (vb2 - (1 : ℂ)) := by
      have hb2_a1 : vb2 - (1 : ℂ) = (1 - L₂) • ((-1 : ℂ) - (1 : ℂ)) + L₂ • (p₂ - (1 : ℂ)) := by
        rw [hb2]; simp only [Complex.real_smul]; push_cast; ring
      have hb3_a1 : vb3 - (1 : ℂ) = L₃ • (p₂ - (1 : ℂ)) := by rw [hb3]; ring
      rw [hb3_a1, hb2_a1, cross2_add_right, cross2_smul_left, cross2_smul_left,
        cross2_smul_right, cross2_smul_right, cross2_self, mul_zero, mul_zero, add_zero, cross2_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
        Complex.one_im, neg_zero, sub_zero]
      nlinarith only [mul_pos (by linarith : 0 < L₃) (by linarith : 0 < L₂ - 1), hp2y]
    linarith
  have hb20 : b₂ ≠ b₀ := fun h => by
    have : vb2.im = vb0.im := congrArg (fun b => (D.vertex (Sum.inr b)).im) h; linarith
  have hb21 : b₂ ≠ b₁ := fun h => by
    have : vb2.im = vb1.im := congrArg (fun b => (D.vertex (Sum.inr b)).im) h; linarith
  have hb31 : b₃ ≠ b₁ := fun h => by
    have : vb3.im = vb1.im := congrArg (fun b => (D.vertex (Sum.inr b)).im) h; linarith
  have hb01 : b₀ ≠ b₁ := by
    intro h; have heq : vb0 = vb1 := congrArg (fun b => D.vertex (Sum.inr b)) h
    have hc : cross2 (vb0 - (-1 : ℂ)) (vb1 - (-1 : ℂ)) = 0 := by rw [heq, cross2_self]
    have hpos : 0 < cross2 (vb0 - (-1 : ℂ)) (vb1 - (-1 : ℂ)) := by
      have hb1_a0 : vb1 - (-1 : ℂ) = (1 - L₁) • ((1 : ℂ) - (-1 : ℂ)) + L₁ • (p₁ - (-1 : ℂ)) := by
        rw [hb1]; simp only [Complex.real_smul]; push_cast; ring
      have hb0_a0 : vb0 - (-1 : ℂ) = L₀ • (p₁ - (-1 : ℂ)) := by rw [hb0]; ring
      rw [hb0_a0, hb1_a0, cross2_add_right, cross2_smul_left, cross2_smul_left,
        cross2_smul_right, cross2_smul_right, cross2_self, mul_zero, mul_zero, add_zero, cross2_eq]
      simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        add_zero]
      nlinarith only [mul_pos (by linarith : 0 < L₀) (by linarith : 0 < L₁ - 1), hp1y]
    linarith
  have hc_23 : 0 < cross2 (vb2 - va) (vb3 - va) := by
    have hs3_neg : cross2 (vb3 - (-1 : ℂ)) (segPt va vb3 τ₃ - (-1 : ℂ)) < 0 := by
      rw [cross2_eq]
      simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        add_zero, hs3_im]
      nlinarith only [hx3_lt, hb3_im]
    have hva_neg : cross2 (vb3 - (-1 : ℂ)) (va - (-1 : ℂ)) < 0 := by
      have hlin : cross2 (vb3 - (-1 : ℂ)) (segPt va vb3 τ₃ - (-1 : ℂ)) =
          (1 - τ₃) * cross2 (vb3 - (-1 : ℂ)) (va - (-1 : ℂ)) := by
        rw [segPt_eq, cross2_eq, cross2_eq]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      nlinarith only [hs3_neg, hlin, hτ₃_lt]
    have hvb2_pos : 0 < cross2 (vb3 - (-1 : ℂ)) (vb2 - (-1 : ℂ)) := by
      have hb3_a0 : vb3 - (-1 : ℂ) = (1 - L₃) • ((1 : ℂ) - (-1 : ℂ)) + L₃ • (p₂ - (-1 : ℂ)) := by
        rw [hb3]; simp only [Complex.real_smul]; push_cast; ring
      have hb2_a0 : vb2 - (-1 : ℂ) = L₂ • (p₂ - (-1 : ℂ)) := by rw [hb2]; ring
      rw [hb3_a0, hb2_a0, cross2_add_left, cross2_smul_left, cross2_smul_left,
        cross2_smul_right, cross2_smul_right, cross2_self, mul_zero, mul_zero, add_zero, cross2_eq]
      simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        add_zero]
      nlinarith only [mul_pos (by linarith : 0 < L₂) (by linarith : 0 < L₃ - 1), hp2y]
    exact hsep_push (x := a₀) (y := b₂) (y' := b₃) (by simp) (by simp) (by simp) hb23
      (by rw [ha0]; exact mul_neg_of_neg_of_pos hva_neg hvb2_pos) (by rw [ha0]; exact ha0_s2)
  have hvb0_b2_neg : cross2 (vb0 - (-1 : ℂ)) (vb2 - (-1 : ℂ)) < 0 := by
    have hb0_a0 : vb0 - (-1 : ℂ) = L₀ • (p₁ - (-1 : ℂ)) := by rw [hb0]; ring
    have hb2_a0 : vb2 - (-1 : ℂ) = L₂ • (p₂ - (-1 : ℂ)) := by rw [hb2]; ring
    rw [hb0_a0, hb2_a0, cross2_smul_left, cross2_smul_right, cross2_eq]
    simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      add_zero]
    have hL : 0 < L₀ * L₂ := mul_pos (by linarith) (by linarith)
    have hcross_neg : (p₁.re + 1) * p₂.im - p₁.im * (p₂.re + 1) < 0 := by
      have h1 : (p₁.re + 1) * p₂.im < 0 := mul_neg_of_pos_of_neg (by linarith) hp2y
      have h2 : 0 < p₁.im * (p₂.re + 1) := mul_pos hp1y (by linarith)
      linarith
    nlinarith only [hL, hcross_neg]
  have hs1_va : 0 < cross2 (vb0 - (-1 : ℂ)) (va - (-1 : ℂ)) := by
    have hs2_pos : 0 < cross2 (vb0 - (-1 : ℂ)) (segPt va vb2 τ₂ - (-1 : ℂ)) := by
      rw [cross2_eq]
      simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        add_zero, hs2_im]
      nlinarith only [hx2_lt, hb0_im]
    have hlin : cross2 (vb0 - (-1 : ℂ)) (segPt va vb2 τ₂ - (-1 : ℂ)) =
        (1 - τ₂) * cross2 (vb0 - (-1 : ℂ)) (va - (-1 : ℂ)) +
        τ₂ * cross2 (vb0 - (-1 : ℂ)) (vb2 - (-1 : ℂ)) := by
      rw [segPt_eq, cross2_eq, cross2_eq, cross2_eq]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    nlinarith only [hs2_pos, hlin, hτ₂.1, hτ₂_lt, hvb0_b2_neg]
  have hc_20 : 0 < cross2 (vb2 - va) (vb0 - va) :=
    hsep_push (x := a₀) (y := b₂) (y' := b₀) (by simp) (by simp) (by simp) hb20
      (by rw [ha0]; exact mul_neg_of_pos_of_neg hs1_va hvb0_b2_neg) (by rw [ha0]; exact ha0_s2)
  have hp1_eq_b0 : p₁ = (1 - L₀⁻¹) • (-1 : ℂ) + L₀⁻¹ • vb0 := by
    rw [hb0]; simp only [Complex.real_smul]; push_cast
    have hL0ne : (L₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    field_simp [hL0ne]; ring
  have hp1_b0 : cross2 (vb0 - va) (p₁ - va) < 0 := by
    have ha0_b0 : cross2 (vb0 - va) ((-1 : ℂ) - va) < 0 := by
      have : cross2 (vb0 - va) ((-1 : ℂ) - va) = -cross2 (vb0 - (-1 : ℂ)) (va - (-1 : ℂ)) := by
        rw [cross2_eq, cross2_eq]; simp; ring
      linarith
    have hlin : cross2 (vb0 - va) (p₁ - va) = (1 - L₀⁻¹) * cross2 (vb0 - va) ((-1 : ℂ) - va) := by
      rw [hp1_eq_b0, cross2_eq, cross2_eq]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero]; ring
    have hinv : L₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL₀
    rw [hlin]; exact mul_neg_of_pos_of_neg (by linarith) ha0_b0
  have hp1_b2 : 0 < cross2 (vb2 - va) (p₁ - va) := by
    have hlin : cross2 (vb2 - va) (p₁ - va) =
        (1 - L₀⁻¹) * cross2 (vb2 - va) ((-1 : ℂ) - va) +
        L₀⁻¹ * cross2 (vb2 - va) (vb0 - va) := by
      rw [hp1_eq_b0, cross2_eq, cross2_eq, cross2_eq]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero]; ring
    have hinv : 0 < L₀⁻¹ ∧ L₀⁻¹ < 1 := ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hL₀⟩
    rw [hlin]; nlinarith only [hinv.1, hinv.2, ha0_s2, hc_20]
  have hs2_vb0 : cross2 (vb1 - (1 : ℂ)) (vb0 - (1 : ℂ)) < 0 := by
    have hb0_a1 : vb0 - (1 : ℂ) = (1 - L₀) • ((-1 : ℂ) - (1 : ℂ)) + L₀ • (p₁ - (1 : ℂ)) := by
      rw [hb0]; simp only [Complex.real_smul]; push_cast; ring
    have hb1_a1 : vb1 - (1 : ℂ) = L₁ • (p₁ - (1 : ℂ)) := by rw [hb1]; ring
    rw [hb1_a1, hb0_a1, cross2_add_right, cross2_smul_left, cross2_smul_left,
      cross2_smul_right, cross2_smul_right, cross2_self, mul_zero, mul_zero, add_zero, cross2_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, neg_zero, sub_zero]
    nlinarith only [mul_pos (by linarith : 0 < L₁) (by linarith : 0 < L₀ - 1), hp1y]
  have hp1_eq_b1 : p₁ = (1 - L₁⁻¹) • (1 : ℂ) + L₁⁻¹ • vb1 := by
    rw [hb1]; simp only [Complex.real_smul]; push_cast
    have hL1ne : (L₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    field_simp [hL1ne]; ring
  have hc_10_and_21 : 0 < cross2 (vb1 - va) (vb0 - va) ∧ 0 < cross2 (vb2 - va) (vb1 - va) :=
    bipartite_outer_order_L_10_21 ha1 hL₁ hno ha_im hτ₂ hs2_im hx2_lt hb1_im hb2_im hb01 hb21
      ha1_s2 hc_20 hp1_b0 hp1_b2 hs2_vb0 hp1_eq_b1
  have hc_31 : 0 < cross2 (vb3 - va) (vb1 - va) :=
    bipartite_outer_order_L_31 ha1 hno ha_im hτ₃ hs3_im hx3_lt hb1_im hb3_im hb31
      ha1_s2 ha1_s3 hc_23 hc_10_and_21.2
  have hc_30 : 0 < cross2 (vb3 - va) (vb0 - va) := by
    have hp := plucker_cross2 (vb2 - va) (vb3 - va) (vb1 - va) (vb0 - va)
    nlinarith only [hp, hc_23, hc_20, hc_10_and_21.1, hc_10_and_21.2, hc_31]
  exact ⟨hc_23, hc_10_and_21.2, hc_20, hc_31, hc_30, hc_10_and_21.1⟩

end Papers.arxiv_2308_10600
