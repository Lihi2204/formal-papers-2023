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

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Existence of Straight-Line RAC Drawings of `K_{3,5}` and Sharpness at `K_{3,4}`

Proves `¬ HasStraightLineRACDrawing K_{3,5}` (`main.tex:609`) and constructs an explicit integer
straight-line RAC drawing of `K_{3,4}` witnessing sharpness.

## Main results

* `k33_not_three_crossings`: a straight-line RAC drawing of `K_{3,3}` cannot contain three disjoint
  edge crossings.
* `exists_crossing_bipartite_sub33`: every `3 × 3` induced subgraph of `completeBipartiteGraph A B`
  contains a proper crossing.
* `not_hasStraightLineRACDrawing_completeBipartite_three_five`: `K_{3,5}` has no straight-line RAC
  drawing (`main.tex:609`).
* `hasStraightLineRACDrawing_completeBipartite_three_four`: explicit integer straight-line RAC
  drawing witnessing sharpness at `K_{3,4}`.
-/

public section

namespace Papers.arxiv_2308_10600

open SimpleGraph

private theorem k33_not_gt1 {A B : Type*}
    {D' : StraightLineDrawing (completeBipartiteGraph A B)} (hD' : D'.IsRAC)
    {a₁ a₂ a₃ : A} {b₁ b₂ b₃ : B} {s₁ t₁ τ₁ : ℝ}
    (ha12 : a₁ ≠ a₂) (hb23 : b₂ ≠ b₃)
    (ha₁' : D'.vertex (Sum.inl a₁) = (-1 : ℂ)) (hb₂' : D'.vertex (Sum.inr b₂) = (1 : ℂ))
    (h1 : SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁))
      (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₂)))
    (h3 : SegProperCrosses (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₃))
      (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁)))
    (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1) (hτ₁ : τ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hp1' : segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁)) s₁ =
      segPt (D'.vertex (Sum.inr b₂)) (D'.vertex (Sum.inl a₂)) t₁)
    (hb1_im : 0 < (D'.vertex (Sum.inr b₁)).im) (hb1_re : -1 < (D'.vertex (Sum.inr b₁)).re)
    (ha2_im : 0 < (D'.vertex (Sum.inl a₂)).im) (ha2_re : (D'.vertex (Sum.inl a₂)).re < 1)
    (hb3_im : (D'.vertex (Sum.inr b₃)).im < 0) (hb3_re : -1 < (D'.vertex (Sum.inr b₃)).re)
    (ha3_im : (D'.vertex (Sum.inl a₃)).im < 0) (ha3_re : (D'.vertex (Sum.inl a₃)).re < 1)
    (hx₁_im : (segPt (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₃)) τ₁).im = 0)
    (hx1_gt : 1 < (segPt (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₃)) τ₁).re) : False := by
  set x₁ := (segPt (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₃)) τ₁).re
  set p₁ := segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁)) s₁
  set dx := (D'.vertex (Sum.inr b₃)).re - (D'.vertex (Sum.inl a₂)).re
  set dy := (D'.vertex (Sum.inr b₃)).im - (D'.vertex (Sum.inl a₂)).im
  have hdy : dy < 0 := by linarith
  have hdx : 0 < dx := by
    have hre : x₁ = (D'.vertex (Sum.inl a₂)).re + τ₁ * dx := by
      simp only [x₁, segPt_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero, dx]
    nlinarith [hτ₁.1]
  have hcr_shift : ∀ z : ℂ, cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
      (z - D'.vertex (Sum.inl a₂)) = dx * z.im - dy * (z.re - x₁) := by
    intro z
    have hre : x₁ = (D'.vertex (Sum.inl a₂)).re + τ₁ * dx := by
      simp only [x₁, segPt_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero, dx]
    have him : (D'.vertex (Sum.inl a₂)).im + τ₁ * dy = 0 := by
      have := hx₁_im
      rw [segPt_eq] at this
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero] at this
      exact this
    rw [cross2_eq]; simp only [Complex.sub_re, Complex.sub_im, dx, dy] at hre him ⊢
    linear_combination -dy * hre - dx * him
  have ha1_neg : cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
      (D'.vertex (Sum.inl a₁) - D'.vertex (Sum.inl a₂)) < 0 := by
    rw [hcr_shift, ha₁']; simp; nlinarith
  have ha3_neg : cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
      (D'.vertex (Sum.inl a₃) - D'.vertex (Sum.inl a₂)) < 0 := by
    rw [hcr_shift]; nlinarith
  have hb1_pos : 0 < cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
      (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₂)) := by
    obtain ⟨u, _, v, hv, heq⟩ := (segProperCrosses_iff _ _ _ _).mp h3
    have hc0 : cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
        (segPt (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁)) v -
          D'.vertex (Sum.inl a₂)) = 0 := by
      rw [← heq, segPt_eq, add_sub_cancel_left, cross2_smul_right, cross2_self, mul_zero]
    have hlin : cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
        (segPt (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁)) v - D'.vertex (Sum.inl a₂)) =
        (1 - v) * cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
          (D'.vertex (Sum.inl a₃) - D'.vertex (Sum.inl a₂)) +
        v * cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
          (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₂)) := by
      rw [segPt_eq, cross2_eq, cross2_eq, cross2_eq]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    nlinarith [hv.1, hv.2]
  have ha2_s : 0 < cross2 (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₁))
      (D'.vertex (Sum.inl a₂) - D'.vertex (Sum.inl a₁)) := by
    have hc0 : cross2 (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₁))
        (p₁ - D'.vertex (Sum.inl a₁)) = 0 := by
      simp only [p₁, segPt_eq, add_sub_cancel_left, cross2_smul_right, cross2_self, mul_zero]
    have hb2_neg : cross2 (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₁))
        (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₁)) < 0 := by
      rw [ha₁', hb₂', cross2_eq]; simp; linarith
    have hlin : cross2 (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₁))
        (p₁ - D'.vertex (Sum.inl a₁)) =
        (1 - t₁) * cross2 (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₁))
          (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₁)) +
        t₁ * cross2 (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₁))
          (D'.vertex (Sum.inl a₂) - D'.vertex (Sum.inl a₁)) := by
      rw [show p₁ = segPt (D'.vertex (Sum.inr b₂)) (D'.vertex (Sum.inl a₂)) t₁ from hp1']
      rw [segPt_eq, cross2_eq, cross2_eq, cross2_eq]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    nlinarith [ht₁.1, ht₁.2]
  have hb3_s : cross2 (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₁))
      (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₁)) < 0 := by
    rw [ha₁', cross2_eq]; simp; nlinarith
  have hdet : cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
      (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₁)) ≠ 0 := by
    have : cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
        (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₁)) =
        cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
          (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₂)) -
        cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
          (D'.vertex (Sum.inl a₁) - D'.vertex (Sum.inl a₂)) := by
      rw [cross2_eq, cross2_eq, cross2_eq]; simp; ring
    linarith
  have hcr_new : SegProperCrosses (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₃))
      (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁)) :=
    (segProperCrosses_iff_sign_of_cross2_ne_zero hdet).mpr
      ⟨mul_neg_of_neg_of_pos ha1_neg hb1_pos, mul_neg_of_pos_of_neg ha2_s hb3_s⟩
  exact bipartite_edge_crossings_le_one hD'
    (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact ha12 (Sum.inl.inj h')
        · cases h')
    (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact ha12 (Sum.inl.inj h')
        · cases h')
    (by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hb23 (Sum.inr.inj h')
        · cases h')
    h1 (segProperCrosses_comm hcr_new)

/-- A straight-line RAC drawing of `K_{3,3}` cannot contain three disjoint crossings
`a₁ b₁ ⊥ a₂ b₂`, `a₁ b₃ ⊥ a₃ b₂`, `a₂ b₃ ⊥ a₃ b₁`. -/
theorem k33_not_three_crossings {A B : Type*}
    {D : StraightLineDrawing (completeBipartiteGraph A B)} (hD : D.IsRAC)
    {a₁ a₂ a₃ : A} {b₁ b₂ b₃ : B}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (hc1 : SegProperCrosses (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₁))
      (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr b₂)))
    (hc2 : SegProperCrosses (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₃))
      (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr b₂)))
    (hc3 : SegProperCrosses (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr b₃))
      (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr b₁))) : False := by
  have ha1b2 : D.vertex (Sum.inl a₁) ≠ D.vertex (Sum.inr b₂) :=
    fun h => by cases D.vertex_injective h
  let φ := PlanarSim.normalizeNegOneOne ha1b2
  let D₀ := D.mapSim φ
  have hD₀ : D₀.IsRAC := hD.mapSim φ
  have ha₁₀ : D₀.vertex (Sum.inl a₁) = (-1 : ℂ) := by
    rw [D.mapSim_vertex]; exact PlanarSim.normalizeNegOneOne_left ha1b2
  have hb₂₀ : D₀.vertex (Sum.inr b₂) = (1 : ℂ) := by
    rw [D.mapSim_vertex]; exact PlanarSim.normalizeNegOneOne_right ha1b2
  have hc1₀ : SegProperCrosses (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr b₁))
      (D₀.vertex (Sum.inl a₂)) (D₀.vertex (Sum.inr b₂)) := by
    simp only [D₀, StraightLineDrawing.mapSim_vertex]; exact φ.segProperCrosses_iff.mpr hc1
  have hc2₀ : SegProperCrosses (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr b₃))
      (D₀.vertex (Sum.inl a₃)) (D₀.vertex (Sum.inr b₂)) := by
    simp only [D₀, StraightLineDrawing.mapSim_vertex]; exact φ.segProperCrosses_iff.mpr hc2
  have hc3₀ : SegProperCrosses (D₀.vertex (Sum.inl a₂)) (D₀.vertex (Sum.inr b₃))
      (D₀.vertex (Sum.inl a₃)) (D₀.vertex (Sum.inr b₁)) := by
    simp only [D₀, StraightLineDrawing.mapSim_vertex]; exact φ.segProperCrosses_iff.mpr hc3
  obtain ⟨s₁, hs₁, t₁, ht₁, hp₁⟩ :=
    (segProperCrosses_iff _ _ _ _).mp (segProperCrosses_flip_right hc1₀)
  obtain ⟨s₃, hs₃, t₃, ht₃, hp₃⟩ :=
    (segProperCrosses_iff _ _ _ _).mp (segProperCrosses_flip_right hc2₀)
  have him_ne : ∀ {u : A} {v : B} {s t : ℝ}, u ≠ a₁ →
      s ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 →
      SegProperCrosses (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr v))
        (D₀.vertex (Sum.inl u)) (D₀.vertex (Sum.inr b₂)) →
      segPt (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr v)) s =
        segPt (D₀.vertex (Sum.inr b₂)) (D₀.vertex (Sum.inl u)) t →
      (segPt (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr v)) s).im ≠ 0 := by
    intro u v s t hua hs ht hcr heq h0
    set P := segPt (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr v)) s
    have horth := (orthogonal_iff _ _).mp ((D₀.isRAC_iff.mp hD₀)
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hua (Sum.inl.inj h').symm
        · cases h') hcr)
    have hp_circ : P.re ^ 2 + P.im ^ 2 = 1 := by
      have hpu : P - (-1 : ℂ) = s • (D₀.vertex (Sum.inr v) - D₀.vertex (Sum.inl a₁)) := by
        simp only [P, segPt_eq, ha₁₀]; ring
      have hpv : P - (1 : ℂ) = t • (D₀.vertex (Sum.inl u) - D₀.vertex (Sum.inr b₂)) := by
        simp only [P, heq, segPt_eq, hb₂₀]; ring
      have horth' : dot2 (D₀.vertex (Sum.inr v) - D₀.vertex (Sum.inl a₁))
          (D₀.vertex (Sum.inl u) - D₀.vertex (Sum.inr b₂)) = 0 := by
        rw [show D₀.vertex (Sum.inl u) - D₀.vertex (Sum.inr b₂) =
          -(D₀.vertex (Sum.inr b₂) - D₀.vertex (Sum.inl u)) by ring, dot2_neg_right, horth,
          neg_zero]
      have hd : dot2 (P - (-1 : ℂ)) (P - (1 : ℂ)) = 0 := by
        rw [hpu, hpv, dot2_smul_left, dot2_smul_right, horth', mul_zero, mul_zero]
      rw [dot2_eq] at hd; simp at hd; linarith
    have hre1 : P.re = 1 ∨ P.re = -1 := by
      have : (P.re - 1) * (P.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hre1 with h1 | h1
    · apply D₀.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₁) (Sum.inr v)) (Sum.inr b₂)
      exact (onOpenSeg_iff _ _ _).mpr ⟨s, hs, Complex.ext (by rw [hb₂₀]; simpa using h1)
        (by rw [hb₂₀]; simpa using h0)⟩
    · apply D₀.vertex_notMem_openSeg
        (Or.inr ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inr b₂) (Sum.inl u)) (Sum.inl a₁)
      exact (onOpenSeg_iff _ _ _).mpr ⟨t, ht, Complex.ext
        (by rw [← heq, ha₁₀]; simpa using h1) (by rw [← heq, ha₁₀]; simpa using h0)⟩
  have hp1_ne := him_ne ha12.symm hs₁ ht₁ hc1₀ hp₁
  have hp3_ne := him_ne ha13.symm hs₃ ht₃ hc2₀ hp₃
  have hopp : (segPt (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr b₁)) s₁).im *
      (segPt (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr b₃)) s₃).im < 0 := by
    by_contra hge; push Not at hge
    have hpos : 0 < (segPt (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr b₁)) s₁).im *
        (segPt (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr b₃)) s₃).im :=
      lt_of_le_of_ne hge (mul_ne_zero hp1_ne hp3_ne).symm
    have hsame : 0 < cross2 (D₀.vertex (Sum.inr b₂) - D₀.vertex (Sum.inl a₁))
        (segPt (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr b₁)) s₁ - D₀.vertex (Sum.inl a₁)) *
      cross2 (D₀.vertex (Sum.inr b₂) - D₀.vertex (Sum.inl a₁))
        (segPt (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr b₃)) s₃ - D₀.vertex (Sum.inl a₁)) := by
      rw [cross2_eq, cross2_eq]
      have h1 : (D₀.vertex (Sum.inr b₂) - D₀.vertex (Sum.inl a₁)).re = 2 := by
        rw [ha₁₀, hb₂₀]; norm_num
      have h2 : (D₀.vertex (Sum.inr b₂) - D₀.vertex (Sum.inl a₁)).im = 0 := by
        rw [ha₁₀, hb₂₀]; norm_num
      have h3 : (D₀.vertex (Sum.inl a₁)).im = 0 := by rw [ha₁₀]; norm_num
      simp only [h1, h2, zero_mul, sub_zero, Complex.sub_im, h3]
      nlinarith only [hpos]
    exact thales_semicircle_no_two_crossings hD₀ (by simp)
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (fun h => hb13 (Sum.inr.inj h)) (fun h => ha23 (Sum.inl.inj h))
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
          · cases h'
          · exact hb12 (Sum.inr.inj h'))
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
          · cases h'
          · exact hb23 (Sum.inr.inj h').symm)
      hs₁ ht₁ hs₃ ht₃ hp₁ hp₃ hsame
  have hmain : ∀ (D' : StraightLineDrawing (completeBipartiteGraph A B)), D'.IsRAC →
      D'.vertex (Sum.inl a₁) = (-1 : ℂ) → D'.vertex (Sum.inr b₂) = (1 : ℂ) →
      SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁))
        (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₂)) →
      SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₃))
        (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₂)) →
      SegProperCrosses (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₃))
        (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁)) →
      segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁)) s₁ =
        segPt (D'.vertex (Sum.inr b₂)) (D'.vertex (Sum.inl a₂)) t₁ →
      segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₃)) s₃ =
        segPt (D'.vertex (Sum.inr b₂)) (D'.vertex (Sum.inl a₃)) t₃ →
      0 < (segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁)) s₁).im →
      (segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₃)) s₃).im < 0 → False := by
    intro D' hD' ha₁' hb₂' h1 h2 h3 hp1' hp3' h1im h3im
    set p₁ := segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁)) s₁
    set p₃ := segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₃)) s₃
    have hcirc : ∀ {u : A} {v : B} {s t : ℝ}, u ≠ a₁ →
        s ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 →
        SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr v))
          (D'.vertex (Sum.inl u)) (D'.vertex (Sum.inr b₂)) →
        segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr v)) s =
          segPt (D'.vertex (Sum.inr b₂)) (D'.vertex (Sum.inl u)) t →
        (segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr v)) s).re ^ 2 +
          (segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr v)) s).im ^ 2 = 1 := by
      intro u v s t hua _ _ hcr heq
      have hne : s((Sum.inl a₁ : A ⊕ B), Sum.inr v) ≠ s(Sum.inl u, Sum.inr b₂) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hua (Sum.inl.inj h').symm
        · cases h'
      have horth := (orthogonal_iff _ _).mp
        ((D'.isRAC_iff.mp hD') (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hne hcr)
      have horth' : dot2 (D'.vertex (Sum.inr v) - D'.vertex (Sum.inl a₁))
          (D'.vertex (Sum.inl u) - D'.vertex (Sum.inr b₂)) = 0 := by
        rw [show D'.vertex (Sum.inl u) - D'.vertex (Sum.inr b₂) =
          -(D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl u)) by ring, dot2_neg_right, horth,
          neg_zero]
      set P := segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr v)) s
      have hpu : P - (-1 : ℂ) = s • (D'.vertex (Sum.inr v) - D'.vertex (Sum.inl a₁)) := by
        simp only [P, segPt_eq, ha₁']; ring
      have hpv : P - (1 : ℂ) = t • (D'.vertex (Sum.inl u) - D'.vertex (Sum.inr b₂)) := by
        simp only [P, heq, segPt_eq, hb₂']; ring
      have hd : dot2 (P - (-1 : ℂ)) (P - (1 : ℂ)) = 0 := by
        rw [hpu, hpv, dot2_smul_left, dot2_smul_right, horth', mul_zero, mul_zero]
      rw [dot2_eq] at hd; simp at hd; linarith
    have hp1c : p₁.re ^ 2 + p₁.im ^ 2 = 1 := hcirc ha12.symm hs₁ ht₁ h1 hp1'
    have hp3c : p₃.re ^ 2 + p₃.im ^ 2 = 1 := hcirc ha13.symm hs₃ ht₃ h2 hp3'
    have h1im' : 0 < p₁.im := h1im
    have h3im' : p₃.im < 0 := h3im
    have hb1_im : 0 < (D'.vertex (Sum.inr b₁)).im := by
      have him : p₁.im = s₁ * (D'.vertex (Sum.inr b₁)).im := by
        simp only [p₁, segPt_im, ha₁', Complex.neg_im, Complex.one_im]; ring
      nlinarith only [him, h1im', hs₁.1]
    have hb1_re : -1 < (D'.vertex (Sum.inr b₁)).re := by
      have hre : p₁.re = -1 + s₁ * ((D'.vertex (Sum.inr b₁)).re + 1) := by
        simp only [p₁, segPt_re, ha₁', Complex.neg_re, Complex.one_re]; ring
      have hp1r : -1 < p₁.re := by nlinarith only [hp1c, h1im']
      nlinarith only [hre, hp1r, hs₁.1]
    have ha2_im : 0 < (D'.vertex (Sum.inl a₂)).im := by
      have h : p₁.im = (1 : ℂ).im + t₁ * ((D'.vertex (Sum.inl a₂)).im - (1 : ℂ).im) := by
        rw [← hb₂', ← segPt_im]; exact congrArg Complex.im hp1'
      rw [Complex.one_im] at h; nlinarith only [h, h1im', ht₁.1]
    have ha2_re : (D'.vertex (Sum.inl a₂)).re < 1 := by
      have h : p₁.re = (1 : ℂ).re + t₁ * ((D'.vertex (Sum.inl a₂)).re - (1 : ℂ).re) := by
        rw [← hb₂', ← segPt_re]; exact congrArg Complex.re hp1'
      rw [Complex.one_re] at h
      have hp1r : p₁.re < 1 := by nlinarith only [hp1c, h1im']
      nlinarith only [h, hp1r, ht₁.1]
    have hb3_im : (D'.vertex (Sum.inr b₃)).im < 0 := by
      have him : p₃.im = s₃ * (D'.vertex (Sum.inr b₃)).im := by
        simp only [p₃, segPt_im, ha₁', Complex.neg_im, Complex.one_im]; ring
      nlinarith only [him, h3im', hs₃.1]
    have hb3_re : -1 < (D'.vertex (Sum.inr b₃)).re := by
      have hre : p₃.re = -1 + s₃ * ((D'.vertex (Sum.inr b₃)).re + 1) := by
        simp only [p₃, segPt_re, ha₁', Complex.neg_re, Complex.one_re]; ring
      have hp3r : -1 < p₃.re := by nlinarith only [hp3c, h3im']
      nlinarith only [hre, hp3r, hs₃.1]
    have ha3_im : (D'.vertex (Sum.inl a₃)).im < 0 := by
      have h : p₃.im = (1 : ℂ).im + t₃ * ((D'.vertex (Sum.inl a₃)).im - (1 : ℂ).im) := by
        rw [← hb₂', ← segPt_im]; exact congrArg Complex.im hp3'
      rw [Complex.one_im] at h; nlinarith only [h, h3im', ht₃.1]
    have ha3_re : (D'.vertex (Sum.inl a₃)).re < 1 := by
      have h : p₃.re = (1 : ℂ).re + t₃ * ((D'.vertex (Sum.inl a₃)).re - (1 : ℂ).re) := by
        rw [← hb₂', ← segPt_re]; exact congrArg Complex.re hp3'
      rw [Complex.one_re] at h
      have hp3r : p₃.re < 1 := by nlinarith only [hp3c, h3im']
      nlinarith only [h, hp3r, ht₃.1]
    set τ₁ := (D'.vertex (Sum.inl a₂)).im /
      ((D'.vertex (Sum.inl a₂)).im - (D'.vertex (Sum.inr b₃)).im)
    have hτ₁ : τ₁ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos ha2_im (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    set x₁ := (segPt (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₃)) τ₁).re
    have hx₁_im : (segPt (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₃)) τ₁).im = 0 := by
      rw [segPt_eq]; simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero, τ₁]
      field_simp [(by linarith : (D'.vertex (Sum.inl a₂)).im - (D'.vertex (Sum.inr b₃)).im ≠ 0)]
      ring
    have hx₁_out : x₁ < -1 ∨ 1 < x₁ := by
      by_contra hmem; push Not at hmem
      rcases eq_or_lt_of_le hmem.1 with heq | hgt
      · apply D'.vertex_notMem_openSeg
          (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₂) (Sum.inr b₃))
          (Sum.inl a₁)
        exact (onOpenSeg_iff _ _ _).mpr ⟨τ₁, hτ₁, Complex.ext
          (by rw [ha₁']; simpa using heq.symm) (by rw [ha₁']; simpa using hx₁_im)⟩
      · rcases eq_or_lt_of_le hmem.2 with heq | hlt
        · apply D'.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₂) (Sum.inr b₃))
            (Sum.inr b₂)
          exact (onOpenSeg_iff _ _ _).mpr ⟨τ₁, hτ₁, Complex.ext
            (by rw [hb₂']; simpa using heq) (by rw [hb₂']; simpa using hx₁_im)⟩
        · apply bipartite_paired_uncrossed hD' ha12 hb12 h1 (a₃ := a₂) (b₃ := b₃)
            (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
                · exact ha12 (Sum.inl.inj h')
                · cases h')
          refine (segProperCrosses_iff _ _ _ _).mpr
            ⟨(x₁ + 1) / 2, ⟨by linarith, by linarith⟩, τ₁, hτ₁, ?_⟩
          rw [ha₁', hb₂']; apply Complex.ext
          · change (segPt (-1 : ℂ) (1 : ℂ) ((x₁ + 1) / 2)).re = x₁
            rw [segPt_re]; norm_num
          · rw [hx₁_im, segPt_im]; norm_num
    set τ₂ := -(D'.vertex (Sum.inl a₃)).im /
      ((D'.vertex (Sum.inr b₁)).im - (D'.vertex (Sum.inl a₃)).im)
    have hτ₂ : τ₂ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    set x₂ := (segPt (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁)) τ₂).re
    have hx₂_im : (segPt (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁)) τ₂).im = 0 := by
      rw [segPt_eq]; simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero, τ₂]
      field_simp [(by linarith : (D'.vertex (Sum.inr b₁)).im - (D'.vertex (Sum.inl a₃)).im ≠ 0)]
      ring
    have hx₂_out : x₂ < -1 ∨ 1 < x₂ := by
      by_contra hmem; push Not at hmem
      rcases eq_or_lt_of_le hmem.1 with heq | hgt
      · apply D'.vertex_notMem_openSeg
          (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₃) (Sum.inr b₁))
          (Sum.inl a₁)
        exact (onOpenSeg_iff _ _ _).mpr ⟨τ₂, hτ₂, Complex.ext
          (by rw [ha₁']; simpa using heq.symm) (by rw [ha₁']; simpa using hx₂_im)⟩
      · rcases eq_or_lt_of_le hmem.2 with heq | hlt
        · apply D'.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₃) (Sum.inr b₁))
            (Sum.inr b₂)
          exact (onOpenSeg_iff _ _ _).mpr ⟨τ₂, hτ₂, Complex.ext
            (by rw [hb₂']; simpa using heq) (by rw [hb₂']; simpa using hx₂_im)⟩
        · apply bipartite_paired_uncrossed hD' ha12 hb12 h1 (a₃ := a₃) (b₃ := b₁)
            (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
                · exact ha13 (Sum.inl.inj h')
                · cases h')
          refine (segProperCrosses_iff _ _ _ _).mpr
            ⟨(x₂ + 1) / 2, ⟨by linarith, by linarith⟩, τ₂, hτ₂, ?_⟩
          rw [ha₁', hb₂']; apply Complex.ext
          · change (segPt (-1 : ℂ) (1 : ℂ) ((x₂ + 1) / 2)).re = x₂
            rw [segPt_re]; norm_num
          · rw [hx₂_im, segPt_im]; norm_num
    have hx1_lt : x₁ < -1 := hx₁_out.resolve_right (fun hgt =>
      k33_not_gt1 hD' ha12 hb23 ha₁' hb₂' h1 h3 ht₁ hτ₁ hp1'
        hb1_im hb1_re ha2_im ha2_re hb3_im hb3_re ha3_im ha3_re hx₁_im hgt)
    have hx2_lt : x₂ < -1 := hx₂_out.resolve_right (fun hgt =>
      k33_not_gt1 (s₁ := s₃) hD'.conj ha13 hb12.symm
        (by rw [D'.conj_vertex, ha₁']; simp) (by rw [D'.conj_vertex, hb₂']; simp)
        (by simp only [StraightLineDrawing.conj_vertex]; exact segProperCrosses_conj_iff.mpr h2)
        (by simp only [StraightLineDrawing.conj_vertex]
            exact segProperCrosses_conj_iff.mpr (segProperCrosses_comm h3))
        ht₃ hτ₂
        (by simp only [StraightLineDrawing.conj_vertex]; rw [← conj_segPt, ← conj_segPt]
            exact congrArg (starRingEnd ℂ) hp3')
        (by simp [StraightLineDrawing.conj_vertex]; linarith)
        (by simpa [StraightLineDrawing.conj_vertex] using hb3_re)
        (by simp [StraightLineDrawing.conj_vertex]; linarith)
        (by simpa [StraightLineDrawing.conj_vertex] using ha3_re)
        (by simp [StraightLineDrawing.conj_vertex]; linarith)
        (by simpa [StraightLineDrawing.conj_vertex] using hb1_re)
        (by simp [StraightLineDrawing.conj_vertex]; linarith)
        (by simpa [StraightLineDrawing.conj_vertex] using ha2_re)
        (by simp only [StraightLineDrawing.conj_vertex]; rw [← conj_segPt]; simp [hx₂_im])
        (by simp only [StraightLineDrawing.conj_vertex]; rw [← conj_segPt]; simpa [x₂] using hgt))
    set dx := (D'.vertex (Sum.inr b₃)).re - (D'.vertex (Sum.inl a₂)).re
    set dy := (D'.vertex (Sum.inr b₃)).im - (D'.vertex (Sum.inl a₂)).im
    have hdy : dy < 0 := by linarith
    have hdx : 0 < dx := by
      have hre : x₁ = (D'.vertex (Sum.inl a₂)).re + τ₁ * dx := by
        simp only [x₁, segPt_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero, dx]
      have : (D'.vertex (Sum.inr b₃)).re - x₁ = (1 - τ₁) * dx := by linarith
      nlinarith only [this, hτ₁.2, hb3_re, hx1_lt]
    have hcr_shift : ∀ z : ℂ, cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
        (z - D'.vertex (Sum.inl a₂)) = dx * z.im - dy * (z.re - x₁) := by
      intro z
      have hre : x₁ = (D'.vertex (Sum.inl a₂)).re + τ₁ * dx := by
        simp only [x₁, segPt_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero, dx]
      have him : (D'.vertex (Sum.inl a₂)).im + τ₁ * dy = 0 := by
        have := hx₁_im
        rw [segPt_eq] at this
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero] at this
        exact this
      rw [cross2_eq]; simp only [Complex.sub_re, Complex.sub_im, dx, dy] at hre him ⊢
      linear_combination -dy * hre - dx * him
    have hb2_pos : 0 < cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
        (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₂)) := by
      rw [hcr_shift, hb₂']; simp; nlinarith
    have hb1_pos : 0 < cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
        (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₂)) := by
      rw [hcr_shift]; nlinarith
    obtain ⟨u₄, hu₄, v₄, hv₄, hp₄⟩ := (segProperCrosses_iff _ _ _ _).mp h3
    have ha3_neg : cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
        (D'.vertex (Sum.inl a₃) - D'.vertex (Sum.inl a₂)) < 0 := by
      have hc0 : cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
          (segPt (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁)) v₄ -
            D'.vertex (Sum.inl a₂)) = 0 := by
        rw [← hp₄, segPt_eq, add_sub_cancel_left, cross2_smul_right, cross2_self, mul_zero]
      have hlin : cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
          (segPt (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁)) v₄ - D'.vertex (Sum.inl a₂)) =
          (1 - v₄) * cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
            (D'.vertex (Sum.inl a₃) - D'.vertex (Sum.inl a₂)) +
          v₄ * cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
            (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₂)) := by
        rw [segPt_eq, cross2_eq, cross2_eq, cross2_eq]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      nlinarith [hv₄.1, hv₄.2]
    have hb3_neg : cross2 (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃))
        (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₃)) < 0 := by
      have hc0 : cross2 (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃))
          (p₃ - D'.vertex (Sum.inl a₃)) = 0 := by
        rw [show p₃ = segPt (D'.vertex (Sum.inr b₂)) (D'.vertex (Sum.inl a₃)) t₃ from hp3',
          segPt_eq]
        have : D'.vertex (Sum.inr b₂) + t₃ • (D'.vertex (Sum.inl a₃) - D'.vertex (Sum.inr b₂)) -
            D'.vertex (Sum.inl a₃) =
            (1 - t₃) • (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃)) := by
          simp only [Complex.real_smul]; push_cast; ring
        rw [this, cross2_smul_right, cross2_self, mul_zero]
      have ha1_pos : 0 < cross2 (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃))
          (D'.vertex (Sum.inl a₁) - D'.vertex (Sum.inl a₃)) := by
        rw [ha₁', hb₂', cross2_eq]; simp; linarith
      have hlin : cross2 (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃))
          (p₃ - D'.vertex (Sum.inl a₃)) =
          (1 - s₃) * cross2 (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃))
            (D'.vertex (Sum.inl a₁) - D'.vertex (Sum.inl a₃)) +
          s₃ * cross2 (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃))
            (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₃)) := by
        simp only [p₃, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      nlinarith [hs₃.1, hs₃.2]
    have hb1_pos2 : 0 < cross2 (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃))
        (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₃)) := by
      have hx2_pos : 0 < cross2 (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃))
          (segPt (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁)) τ₂ -
            D'.vertex (Sum.inl a₃)) := by
        rw [hb₂', cross2_eq]; simp only [Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, zero_sub, hx₂_im]
        have : (1 - (D'.vertex (Sum.inl a₃)).re) * -(D'.vertex (Sum.inl a₃)).im -
            -(D'.vertex (Sum.inl a₃)).im * (x₂ - (D'.vertex (Sum.inl a₃)).re) =
            -(D'.vertex (Sum.inl a₃)).im * (1 - x₂) := by ring
        rw [this]; exact mul_pos (by linarith) (by linarith)
      rw [segPt_eq, add_sub_cancel_left, cross2_smul_right] at hx2_pos
      nlinarith only [hx2_pos, hτ₂.1]
    have ha2_pos2 : 0 < cross2 (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃))
        (D'.vertex (Sum.inl a₂) - D'.vertex (Sum.inl a₃)) := by
      have hp4_pos : 0 < cross2 (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃))
          (segPt (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₃)) u₄ -
            D'.vertex (Sum.inl a₃)) := by
        rw [hp₄, segPt_eq, add_sub_cancel_left, cross2_smul_right]
        exact mul_pos hv₄.1 hb1_pos2
      have hlin : cross2 (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃))
          (segPt (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₃)) u₄ - D'.vertex (Sum.inl a₃)) =
          (1 - u₄) * cross2 (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃))
            (D'.vertex (Sum.inl a₂) - D'.vertex (Sum.inl a₃)) +
          u₄ * cross2 (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃))
            (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₃)) := by
        rw [segPt_eq, cross2_eq, cross2_eq, cross2_eq]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      nlinarith only [hp4_pos, hlin, hb3_neg, hu₄.1, hu₄.2]
    have hdet : cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
        (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃)) ≠ 0 := by
      have : cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
          (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₃)) =
          cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
            (D'.vertex (Sum.inr b₂) - D'.vertex (Sum.inl a₂)) -
          cross2 (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₂))
            (D'.vertex (Sum.inl a₃) - D'.vertex (Sum.inl a₂)) := by
        rw [cross2_eq, cross2_eq, cross2_eq]; simp; ring
      linarith
    have hcr_new : SegProperCrosses (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₃))
        (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₂)) :=
      (segProperCrosses_iff_sign_of_cross2_ne_zero hdet).mpr
        ⟨mul_neg_of_neg_of_pos ha3_neg hb2_pos, mul_neg_of_pos_of_neg ha2_pos2 hb3_neg⟩
    exact bipartite_edge_crossings_le_one hD'
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha13 (Sum.inl.inj h').symm
          · cases h')
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha23 (Sum.inl.inj h').symm
          · cases h')
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha12 (Sum.inl.inj h')
          · cases h')
      (segProperCrosses_comm h2) (segProperCrosses_comm hcr_new)
  rcases mul_neg_iff.mp hopp with ⟨h1p, h3n⟩ | ⟨h1n, h3p⟩
  · exact hmain D₀ hD₀ ha₁₀ hb₂₀ hc1₀ hc2₀ hc3₀ hp₁ hp₃ h1p h3n
  · exact hmain D₀.conj hD₀.conj
      (by rw [D₀.conj_vertex, ha₁₀]; simp) (by rw [D₀.conj_vertex, hb₂₀]; simp)
      (by simp only [StraightLineDrawing.conj_vertex]; exact segProperCrosses_conj_iff.mpr hc1₀)
      (by simp only [StraightLineDrawing.conj_vertex]; exact segProperCrosses_conj_iff.mpr hc2₀)
      (by simp only [StraightLineDrawing.conj_vertex]; exact segProperCrosses_conj_iff.mpr hc3₀)
      (by simp only [StraightLineDrawing.conj_vertex]; rw [← conj_segPt, ← conj_segPt, hp₁])
      (by simp only [StraightLineDrawing.conj_vertex]; rw [← conj_segPt, ← conj_segPt, hp₃])
      (by simp only [StraightLineDrawing.conj_vertex]; rw [← conj_segPt]; simp; linarith)
      (by simp only [StraightLineDrawing.conj_vertex]; rw [← conj_segPt]; simp; linarith)

/-- Helper: every `3 × 3` induced subgraph of `completeBipartiteGraph A B` has a crossing within
that `3 × 3` subset. -/
theorem exists_crossing_bipartite_sub33 {A B : Type*}
    (D : StraightLineDrawing (completeBipartiteGraph A B))
    {fA : Fin 3 → A} {fB : Fin 3 → B}
    (hfA : Function.Injective fA) (hfB : Function.Injective fB) :
    ∃ (i₁ i₂ j₁ j₂ : Fin 3), i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      SegProperCrosses (D.vertex (Sum.inl (fA i₁))) (D.vertex (Sum.inr (fB j₁)))
        (D.vertex (Sum.inl (fA i₂))) (D.vertex (Sum.inr (fB j₂))) := by
  let f : Fin 3 ⊕ Fin 3 → A ⊕ B := Sum.map fA fB
  have hfinj : Function.Injective f := hfA.sumMap hfB
  have hfadj : ∀ ⦃x y : Fin 3 ⊕ Fin 3⦄, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj x y →
      (completeBipartiteGraph A B).Adj (f x) (f y) := by
    rintro (a | b) (a' | b') h <;> simp [completeBipartiteGraph, f] at h ⊢
  let D3 := D.comap f hfinj hfadj
  obtain ⟨u₁, u₂, v₁, v₂, hu, hv, hcr⟩ :=
    exists_crossing_completeBipartite_three_three D3 0 1 2 0 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨u₁, u₂, v₁, v₂, hu, hv, by simpa [D3, StraightLineDrawing.comap_vertex, f] using hcr⟩

/-- In a straight-line RAC drawing of `K_{A,B}`, if `a₁ b₁` crosses `a₂ b₂`, then `a₁ b₃` cannot
cross `a₃ b₁` for distinct `a₃ ∉ {a₁, a₂}` and `b₃ ∉ {b₁, b₂}`. -/
private theorem bipartite_no_shared_b_crossing {A B : Type*}
    {D : StraightLineDrawing (completeBipartiteGraph A B)} (hD : D.IsRAC)
    {a₁ a₂ a₃ : A} {b₁ b₂ b₃ : B}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃)
    (hcr1 : SegProperCrosses (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₁))
      (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr b₂)))
    (hcr2 : SegProperCrosses (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₃))
      (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr b₁))) : False := by
  have ha1b1 : D.vertex (Sum.inl a₁) ≠ D.vertex (Sum.inr b₁) := fun h => by
    cases D.vertex_injective h
  let φ := PlanarSim.normalizeNegOneOne ha1b1
  let D₀ := D.mapSim φ
  have hD₀ : D₀.IsRAC := hD.mapSim φ
  have ha₁₀ : D₀.vertex (Sum.inl a₁) = (-1 : ℂ) := by
    rw [D.mapSim_vertex]; exact PlanarSim.normalizeNegOneOne_left ha1b1
  have hb₁₀ : D₀.vertex (Sum.inr b₁) = (1 : ℂ) := by
    rw [D.mapSim_vertex]; exact PlanarSim.normalizeNegOneOne_right ha1b1
  have hc1₀ : SegProperCrosses (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr b₁))
      (D₀.vertex (Sum.inl a₂)) (D₀.vertex (Sum.inr b₂)) := by
    simp only [D₀, StraightLineDrawing.mapSim_vertex]; exact φ.segProperCrosses_iff.mpr hcr1
  have hc2₀ : SegProperCrosses (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr b₃))
      (D₀.vertex (Sum.inl a₃)) (D₀.vertex (Sum.inr b₁)) := by
    simp only [D₀, StraightLineDrawing.mapSim_vertex]; exact φ.segProperCrosses_iff.mpr hcr2
  have hmain : ∀ (D' : StraightLineDrawing (completeBipartiteGraph A B)), D'.IsRAC →
      D'.vertex (Sum.inl a₁) = (-1 : ℂ) → D'.vertex (Sum.inr b₁) = (1 : ℂ) →
      SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁))
        (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₂)) →
      SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₃))
        (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁)) →
      ∀ {s t : ℝ}, s ∈ Set.Ioo (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 →
      segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₃)) s =
        segPt (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁)) t →
      0 < (segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₃)) s).im → False := by
    intro D' hD' ha₁' hb₁' h1 h2 s t hs ht hp hPim
    set P := segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₃)) s
    have hPcirc : P.re ^ 2 + P.im ^ 2 = 1 := by
      have hne : s((Sum.inl a₁ : A ⊕ B), Sum.inr b₃) ≠ s(Sum.inl a₃, Sum.inr b₁) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact ha13 (Sum.inl.inj h')
        · cases h'
      have horth := (orthogonal_iff _ _).mp
        ((D'.isRAC_iff.mp hD') (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hne h2)
      have hpu : P - (-1 : ℂ) = s • (D'.vertex (Sum.inr b₃) - D'.vertex (Sum.inl a₁)) := by
        simp only [P, segPt_eq, ha₁']; ring
      have hpv : P - (1 : ℂ) = -(1 - t) • (D'.vertex (Sum.inr b₁) - D'.vertex (Sum.inl a₃)) := by
        have h' : P = segPt (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁)) t := hp
        rw [h', segPt_eq, hb₁', neg_smul]; simp only [Complex.real_smul]; push_cast; ring
      have hd : dot2 (P - (-1 : ℂ)) (P - (1 : ℂ)) = 0 := by
        rw [hpu, hpv, dot2_smul_left, neg_smul, dot2_neg_right, dot2_smul_right, horth,
          mul_zero, neg_zero, mul_zero]
      rw [dot2_eq] at hd; simp at hd; linarith
    have hPx : -1 < P.re ∧ P.re < 1 :=
      ⟨by nlinarith only [hPcirc, hPim], by nlinarith only [hPcirc, hPim]⟩
    obtain ⟨u₁, hu₁, v₁, hv₁, hq1⟩ := (segProperCrosses_iff _ _ _ _).mp h1
    set x₀ := (segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₁)) u₁).re
    have hx₀_eq : x₀ = -1 + 2 * u₁ := by
      simp only [x₀, segPt_re, ha₁', hb₁', Complex.neg_re, Complex.one_re]; ring
    have hx₀_range : -1 < x₀ ∧ x₀ < 1 := ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
    have hq1_im : (segPt (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₂)) v₁).im = 0 := by
      rw [← hq1, segPt_im, ha₁', hb₁']; norm_num
    have horth1 : (D'.vertex (Sum.inr b₂)).re = (D'.vertex (Sum.inl a₂)).re := by
      have hne : s((Sum.inl a₁ : A ⊕ B), Sum.inr b₁) ≠ s(Sum.inl a₂, Sum.inr b₂) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · exact ha12 (Sum.inl.inj h')
        · cases h'
      have horth := (orthogonal_iff _ _).mp
        ((D'.isRAC_iff.mp hD') (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hne h1)
      rw [ha₁', hb₁', dot2_eq] at horth; simp at horth; linarith
    have ha2_re : (D'.vertex (Sum.inl a₂)).re = x₀ := by
      have hre := congrArg Complex.re hq1
      change x₀ = _ at hre
      rw [segPt_re, horth1] at hre; linarith
    have hb2_re : (D'.vertex (Sum.inr b₂)).re = x₀ := horth1.trans ha2_re
    have h2im_0 : (1 - v₁) * (D'.vertex (Sum.inl a₂)).im +
        v₁ * (D'.vertex (Sum.inr b₂)).im = 0 := by
      have h := hq1_im; rw [segPt_im] at h; linarith
    have h2im_ne : (D'.vertex (Sum.inr b₂)).im ≠ 0 := by
      intro h0
      have ha0 : (D'.vertex (Sum.inl a₂)).im = 0 := by nlinarith only [h2im_0, h0, hv₁.2]
      cases D'.vertex_injective (Complex.ext (ha2_re.trans hb2_re.symm) (ha0.trans h0.symm))
    have htop_bound : ∀ {y_top : ℝ}, 0 < y_top →
        (D'.vertex (Sum.inl a₂)).im * (D'.vertex (Sum.inr b₂)).im < 0 →
        (y_top = (D'.vertex (Sum.inr b₂)).im ∨ y_top = (D'.vertex (Sum.inl a₂)).im) →
        y_top < (x₀ + 1) / (P.re + 1) * P.im ∧ y_top < (1 - x₀) / (1 - P.re) * P.im := by
      intro y_top hypos hopp hwhich
      have hno_cross_a2b2 : ∀ {w : ℂ}, w.re = x₀ → 0 < w.im → w.im < y_top →
          ∃ r ∈ Set.Ioo (0 : ℝ) 1,
            segPt (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₂)) r = w := by
        intro w hwx hwy hwlt
        rcases hwhich with rfl | rfl
        · have ha2n : (D'.vertex (Sum.inl a₂)).im < 0 := by nlinarith only [hopp, hypos]
          refine ⟨(w.im - (D'.vertex (Sum.inl a₂)).im) /
            ((D'.vertex (Sum.inr b₂)).im - (D'.vertex (Sum.inl a₂)).im),
            ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
            Complex.ext ?_ ?_⟩
          · rw [segPt_re, ha2_re, hb2_re, hwx]; ring
          · rw [segPt_im]; field_simp [(by linarith :
              (D'.vertex (Sum.inr b₂)).im - (D'.vertex (Sum.inl a₂)).im ≠ 0)]; ring
        · have hb2n : (D'.vertex (Sum.inr b₂)).im < 0 := by nlinarith only [hopp, hypos]
          refine ⟨((D'.vertex (Sum.inl a₂)).im - w.im) /
            ((D'.vertex (Sum.inl a₂)).im - (D'.vertex (Sum.inr b₂)).im),
            ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
            Complex.ext ?_ ?_⟩
          · rw [segPt_re, ha2_re, hb2_re, hwx]; ring
          · rw [segPt_im]; field_simp [(by linarith :
              (D'.vertex (Sum.inl a₂)).im - (D'.vertex (Sum.inr b₂)).im ≠ 0)]; ring
      have hvert_ne_top : ∀ {z : ℂ}, z.re = x₀ → z.im = y_top →
          z = D'.vertex (Sum.inr b₂) ∨ z = D'.vertex (Sum.inl a₂) := by
        intro z hzx hzy
        rcases hwhich with rfl | rfl
        · exact Or.inl (Complex.ext (hzx.trans hb2_re.symm) hzy)
        · exact Or.inr (Complex.ext (hzx.trans ha2_re.symm) hzy)
      by_cases hle : x₀ ≤ P.re
      · set u := (x₀ + 1) / (P.re + 1)
        have hu_pos : 0 < u := div_pos (by linarith) (by linarith)
        have hu_le1 : u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hus : u * s ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨mul_pos hu_pos hs.1, by nlinarith only [hu_le1, hs.2, hu_pos]⟩
        set w := segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₃)) (u * s)
        have hw_eq : w = segPt (-1 : ℂ) P u := by
          simp only [w, P, segPt_eq, ha₁', Complex.real_smul]; push_cast; ring
        have hwx : w.re = x₀ := by
          rw [hw_eq, segPt_re]; simp only [Complex.neg_re, Complex.one_re, u]
          field_simp [(by linarith : P.re + 1 ≠ 0)]; ring
        have hwy : w.im = u * P.im := by
          rw [hw_eq, segPt_im]; simp only [Complex.neg_im, Complex.one_im]; ring
        have hylt : y_top < u * P.im := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hlt
          · rcases hvert_ne_top hwx (hwy.trans heq) with hzb | hza
            · exact D'.vertex_notMem_openSeg (Or.inl ⟨rfl, rfl⟩) (Sum.inr b₂)
                ((onOpenSeg_iff _ _ _).mpr ⟨u * s, hus, hzb⟩)
            · exact D'.vertex_notMem_openSeg (Or.inl ⟨rfl, rfl⟩) (Sum.inl a₂)
                ((onOpenSeg_iff _ _ _).mpr ⟨u * s, hus, hza⟩)
          · obtain ⟨r, hr, hrw⟩ := hno_cross_a2b2 hwx (by rw [hwy]; exact mul_pos hu_pos hPim)
              (by rw [hwy]; exact hlt)
            exact bipartite_edge_crossings_le_one hD'
              (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
                  · exact ha12 (Sum.inl.inj h').symm
                  · cases h')
              (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
                  · exact ha12 (Sum.inl.inj h').symm
                  · cases h')
              (by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
                  · exact hb13 (Sum.inr.inj h')
                  · cases h')
              (segProperCrosses_comm h1)
              ((segProperCrosses_iff _ _ _ _).mpr ⟨r, hr, u * s, hus, hrw⟩)
        refine ⟨hylt, ?_⟩
        have h1 : u ≤ 1 := hu_le1
        have h2 : 1 ≤ (1 - x₀) / (1 - P.re) := (one_le_div (by linarith)).mpr (by linarith)
        nlinarith only [hylt, h1, h2, hPim]
      · push Not at hle
        set u := (1 - x₀) / (1 - P.re)
        have hu_pos : 0 < u := div_pos (by linarith) (by linarith)
        have hu_lt1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have huv : 1 - u * (1 - t) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨by nlinarith only [hu_lt1, ht.1, ht.2, hu_pos], by nlinarith only [hu_pos, ht.2]⟩
        set w := segPt (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁)) (1 - u * (1 - t))
        have hw_eq : w = segPt (1 : ℂ) P u := by
          have hp' : P = D'.vertex (Sum.inl a₃) + t • ((1 : ℂ) - D'.vertex (Sum.inl a₃)) := by
            simpa [P, segPt_eq, hb₁'] using hp
          simp only [w, segPt_eq, hb₁', hp', Complex.real_smul]; push_cast; ring
        have hwx : w.re = x₀ := by
          rw [hw_eq, segPt_re]; simp only [Complex.one_re, u]
          field_simp [(by linarith : 1 - P.re ≠ 0)]; ring
        have hwy : w.im = u * P.im := by
          rw [hw_eq, segPt_im]; simp only [Complex.one_im]; ring
        have hylt : y_top < u * P.im := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hlt
          · rcases hvert_ne_top hwx (hwy.trans heq) with hzb | hza
            · exact D'.vertex_notMem_openSeg (Or.inl ⟨rfl, rfl⟩) (Sum.inr b₂)
                ((onOpenSeg_iff _ _ _).mpr ⟨1 - u * (1 - t), huv, hzb⟩)
            · exact D'.vertex_notMem_openSeg (Or.inl ⟨rfl, rfl⟩) (Sum.inl a₂)
                ((onOpenSeg_iff _ _ _).mpr ⟨1 - u * (1 - t), huv, hza⟩)
          · obtain ⟨r, hr, hrw⟩ := hno_cross_a2b2 hwx (by rw [hwy]; exact mul_pos hu_pos hPim)
              (by rw [hwy]; exact hlt)
            exact bipartite_edge_crossings_le_one hD'
              (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
                  · exact ha12 (Sum.inl.inj h').symm
                  · cases h')
              (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
                  · exact ha23 (Sum.inl.inj h')
                  · cases h')
              (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
                  · exact ha13 (Sum.inl.inj h')
                  · cases h')
              (segProperCrosses_comm h1)
              ((segProperCrosses_iff _ _ _ _).mpr ⟨r, hr, 1 - u * (1 - t), huv, hrw⟩)
        refine ⟨?_, hylt⟩
        have h1 : u < 1 := hu_lt1
        have h2 : 1 < (x₀ + 1) / (P.re + 1) := (one_lt_div (by linarith)).mpr (by linarith)
        nlinarith only [hylt, h1, h2, hPim]
    have hopp : (D'.vertex (Sum.inl a₂)).im * (D'.vertex (Sum.inr b₂)).im < 0 := by
      have hid : (1 - v₁) * ((D'.vertex (Sum.inl a₂)).im * (D'.vertex (Sum.inr b₂)).im) =
          -v₁ * (D'.vertex (Sum.inr b₂)).im ^ 2 := by
        linear_combination (D'.vertex (Sum.inr b₂)).im * h2im_0
      nlinarith only [hid, hv₁.1, hv₁.2, mul_self_pos.mpr h2im_ne]
    rcases lt_or_gt_of_ne h2im_ne with hb2n | hb2p
    · have ha2p : 0 < (D'.vertex (Sum.inl a₂)).im := by nlinarith only [hopp, hb2n]
      have ⟨hL, hR⟩ := htop_bound ha2p hopp (Or.inr rfl)
      set β := (D'.vertex (Sum.inl a₂)).im / P.im
      set α := (1 - x₀ - β * (1 - P.re)) / 2
      set γ := (1 + x₀ - β * (1 + P.re)) / 2
      have hβp : 0 < β := div_pos ha2p hPim
      have hαp : 0 < α := by
        have : β * (1 - P.re) < 1 - x₀ := by
          have := (mul_lt_mul_of_pos_right hR (by linarith : 0 < 1 - P.re))
          rw [mul_right_comm, div_mul_cancel₀ _ (by linarith : 1 - P.re ≠ 0)] at this
          have hmul := (div_lt_iff₀ hPim).mpr (by linarith :
            (D'.vertex (Sum.inl a₂)).im * (1 - P.re) < (1 - x₀) * P.im)
          have h1 : β * (1 - P.re) = (D'.vertex (Sum.inl a₂)).im * (1 - P.re) / P.im := by
            simp only [β]; ring
          linarith
        dsimp only [α]; linarith
      have hγp : 0 < γ := by
        have : β * (1 + P.re) < 1 + x₀ := by
          have := (mul_lt_mul_of_pos_right hL (by linarith : 0 < P.re + 1))
          rw [mul_right_comm, div_mul_cancel₀ _ (by linarith : P.re + 1 ≠ 0)] at this
          have h1 : β * (1 + P.re) = (D'.vertex (Sum.inl a₂)).im * (P.re + 1) / P.im := by
            simp only [β]; ring
          have h2 := (div_lt_iff₀ hPim).mpr (by linarith :
            (D'.vertex (Sum.inl a₂)).im * (P.re + 1) < (x₀ + 1) * P.im)
          linarith
        dsimp only [γ]; linarith
      have ha2_bary : D'.vertex (Sum.inl a₂) = α • (-1 : ℂ) + β • P + γ • (1 : ℂ) := by
        apply Complex.ext
        · simp only [ha2_re, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.neg_re, Complex.one_re, zero_mul, sub_zero, α, γ]; ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.neg_im, Complex.one_im, neg_zero, mul_zero, zero_mul,
            add_zero, zero_add, β]; field_simp [hPim.ne']
      have hb3_eq : D'.vertex (Sum.inr b₃) = (1 - s⁻¹) • (-1 : ℂ) + s⁻¹ • P := by
        simp only [P, segPt_eq, ha₁', Complex.real_smul]; push_cast
        have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.1.ne'
        field_simp [hsne]; ring
      set lam := (α * s) / (1 - s + α * s)
      have hlam_oo : lam ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (mul_pos hαp hs.1) (by nlinarith only [hαp, hs.1, hs.2]),
         (div_lt_one (by nlinarith only [hαp, hs.1, hs.2])).mpr (by linarith [hs.2])⟩
      set μ := (1 - lam) * γ
      have hμ_oo : μ ∈ Set.Ioo (0 : ℝ) 1 := by
        have hsum : α + β + γ = 1 := by simp only [α, γ]; ring
        exact ⟨mul_pos (by linarith [hlam_oo.2]) hγp,
          by nlinarith only [hlam_oo.1, hlam_oo.2, hαp, hβp, hγp, hsum]⟩
      set t' := t + μ * (1 - t)
      have ht'_oo : t' ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by nlinarith only [ht.1, ht.2, hμ_oo.1], by nlinarith only [ht.2, hμ_oo.2]⟩
      have hcr_new : SegProperCrosses (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁))
          (D'.vertex (Sum.inl a₂)) (D'.vertex (Sum.inr b₃)) := by
        refine (segProperCrosses_iff _ _ _ _).mpr ⟨t', ht'_oo, lam, hlam_oo, ?_⟩
        have h1 : segPt (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₁)) t' =
            (1 - μ) • P + μ • (1 : ℂ) := by
          have hp' : P = D'.vertex (Sum.inl a₃) + t • ((1 : ℂ) - D'.vertex (Sum.inl a₃)) := by
            simpa [P, segPt_eq, hb₁'] using hp
          simp only [segPt_eq, hb₁', hp', t', Complex.real_smul]; push_cast; ring
        rw [h1, segPt_eq, ha2_bary, hb3_eq]
        simp only [Complex.real_smul]; push_cast
        have hden : (1 : ℂ) - (s : ℂ) + (α : ℂ) * (s : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
            ← Complex.ofReal_mul, ← Complex.ofReal_add]
          exact Complex.ofReal_ne_zero.mpr (by nlinarith only [hαp, hs.1, hs.2])
        have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.1.ne'
        have hβc : (β : ℂ) = 1 - (α : ℂ) - (γ : ℂ) := by
          exact_mod_cast (show β = 1 - α - γ by simp only [α, γ]; ring)
        simp only [μ, lam, hβc]; push_cast
        field_simp [hden, hsne]; ring
      exact bipartite_edge_crossings_le_one hD'
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
            · exact ha13 (Sum.inl.inj h').symm
            · cases h')
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
            · exact ha23 (Sum.inl.inj h').symm
            · cases h')
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
            · exact ha12 (Sum.inl.inj h')
            · cases h')
        (segProperCrosses_comm h2) hcr_new
    · have ⟨hL, hR⟩ := htop_bound hb2p hopp (Or.inl rfl)
      set β := (D'.vertex (Sum.inr b₂)).im / P.im
      set α := (1 - x₀ - β * (1 - P.re)) / 2
      set γ := (1 + x₀ - β * (1 + P.re)) / 2
      have hβp : 0 < β := div_pos hb2p hPim
      have hαp : 0 < α := by
        have : β * (1 - P.re) < 1 - x₀ := by
          have := (mul_lt_mul_of_pos_right hR (by linarith : 0 < 1 - P.re))
          rw [mul_right_comm, div_mul_cancel₀ _ (by linarith : 1 - P.re ≠ 0)] at this
          have h1 : β * (1 - P.re) = (D'.vertex (Sum.inr b₂)).im * (1 - P.re) / P.im := by
            simp only [β]; ring
          have h2 := (div_lt_iff₀ hPim).mpr (by linarith :
            (D'.vertex (Sum.inr b₂)).im * (1 - P.re) < (1 - x₀) * P.im)
          linarith
        dsimp only [α]; linarith
      have hγp : 0 < γ := by
        have : β * (1 + P.re) < 1 + x₀ := by
          have := (mul_lt_mul_of_pos_right hL (by linarith : 0 < P.re + 1))
          rw [mul_right_comm, div_mul_cancel₀ _ (by linarith : P.re + 1 ≠ 0)] at this
          have h1 : β * (1 + P.re) = (D'.vertex (Sum.inr b₂)).im * (P.re + 1) / P.im := by
            simp only [β]; ring
          have h2 := (div_lt_iff₀ hPim).mpr (by linarith :
            (D'.vertex (Sum.inr b₂)).im * (P.re + 1) < (x₀ + 1) * P.im)
          linarith
        dsimp only [γ]; linarith
      have hb2_bary : D'.vertex (Sum.inr b₂) = α • (-1 : ℂ) + β • P + γ • (1 : ℂ) := by
        apply Complex.ext
        · simp only [hb2_re, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.neg_re, Complex.one_re, zero_mul, sub_zero, α, γ]; ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.neg_im, Complex.one_im, neg_zero, mul_zero, zero_mul,
            add_zero, zero_add, β]; field_simp [hPim.ne']
      have ha3_eq : D'.vertex (Sum.inl a₃) = (1 - (1 - t)⁻¹) • (1 : ℂ) + (1 - t)⁻¹ • P := by
        have hp' : P = D'.vertex (Sum.inl a₃) + t • ((1 : ℂ) - D'.vertex (Sum.inl a₃)) := by
          simpa [P, segPt_eq, hb₁'] using hp
        rw [hp']; simp only [Complex.real_smul]; push_cast
        have htne : (1 : ℂ) - (t : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
          exact Complex.ofReal_ne_zero.mpr (by linarith [ht.2])
        field_simp [htne]; ring
      set lam := (γ * (1 - t)) / (t + γ * (1 - t))
      have hlam_oo : lam ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (mul_pos hγp (by linarith [ht.2])) (by nlinarith only [hγp, ht.1, ht.2]),
         (div_lt_one (by nlinarith only [hγp, ht.1, ht.2])).mpr (by linarith [ht.1])⟩
      set μ := 1 - (1 - lam) * α
      have hμ_oo : μ ∈ Set.Ioo (0 : ℝ) 1 := by
        have hsum : α + β + γ = 1 := by simp only [α, γ]; ring
        exact ⟨by nlinarith only [hlam_oo.1, hlam_oo.2, hαp, hβp, hγp, hsum],
          by nlinarith only [hlam_oo.2, hαp]⟩
      have hcr_new : SegProperCrosses (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₃))
          (D'.vertex (Sum.inl a₃)) (D'.vertex (Sum.inr b₂)) := by
        refine (segProperCrosses_iff _ _ _ _).mpr ⟨μ * s,
          ⟨mul_pos hμ_oo.1 hs.1, by nlinarith only [hμ_oo.1, hμ_oo.2, hs.1, hs.2]⟩,
          1 - lam, ⟨by linarith [hlam_oo.2], by linarith [hlam_oo.1]⟩, ?_⟩
        have h1 : segPt (D'.vertex (Sum.inl a₁)) (D'.vertex (Sum.inr b₃)) (μ * s) =
            (1 - μ) • (-1 : ℂ) + μ • P := by
          simp only [P, segPt_eq, ha₁', Complex.real_smul]; push_cast; ring
        rw [h1, segPt_eq, hb2_bary, ha3_eq]
        simp only [Complex.real_smul]; push_cast
        have hden : (t : ℂ) + (γ : ℂ) * (1 - (t : ℂ)) ≠ 0 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
            ← Complex.ofReal_mul, ← Complex.ofReal_add]
          exact Complex.ofReal_ne_zero.mpr (by nlinarith only [hγp, ht.1, ht.2])
        have htne : (1 : ℂ) - (t : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
          exact Complex.ofReal_ne_zero.mpr (by linarith [ht.2])
        have hβc : (β : ℂ) = 1 - (α : ℂ) - (γ : ℂ) := by
          exact_mod_cast (show β = 1 - α - γ by simp only [α, γ]; ring)
        simp only [μ, lam, hβc]; push_cast
        field_simp [hden, htne]; ring
      exact bipartite_edge_crossings_le_one hD'
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
            · exact ha13 (Sum.inl.inj h')
            · cases h')
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
            · exact ha13 (Sum.inl.inj h')
            · cases h')
        (by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
            · exact hb12 (Sum.inr.inj h')
            · cases h')
        h2 hcr_new
  obtain ⟨s, hs, t, ht, hp⟩ := (segProperCrosses_iff _ _ _ _).mp hc2₀
  have him_ne : (segPt (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr b₃)) s).im ≠ 0 := by
    intro h0
    set P := segPt (D₀.vertex (Sum.inl a₁)) (D₀.vertex (Sum.inr b₃)) s
    have hne : s((Sum.inl a₁ : A ⊕ B), Sum.inr b₃) ≠ s(Sum.inl a₃, Sum.inr b₁) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact ha13 (Sum.inl.inj h')
      · cases h'
    have horth := (orthogonal_iff _ _).mp
      ((D₀.isRAC_iff.mp hD₀) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hne hc2₀)
    have hpu : P - (-1 : ℂ) = s • (D₀.vertex (Sum.inr b₃) - D₀.vertex (Sum.inl a₁)) := by
      simp only [P, segPt_eq, ha₁₀]; ring
    have hpv : P - (1 : ℂ) = -(1 - t) • (D₀.vertex (Sum.inr b₁) - D₀.vertex (Sum.inl a₃)) := by
      have h' : P = segPt (D₀.vertex (Sum.inl a₃)) (D₀.vertex (Sum.inr b₁)) t := hp
      rw [h', segPt_eq, hb₁₀, neg_smul]; simp only [Complex.real_smul]; push_cast; ring
    have hd : dot2 (P - (-1 : ℂ)) (P - (1 : ℂ)) = 0 := by
      rw [hpu, hpv, dot2_smul_left, neg_smul, dot2_neg_right, dot2_smul_right, horth,
        mul_zero, neg_zero, mul_zero]
    have hre_sq : (P.re + 1) * (P.re - 1) = 0 := by
      rw [dot2_eq] at hd
      simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, h0, add_zero, sub_zero, mul_zero] at hd
      exact hd
    rcases mul_eq_zero.mp hre_sq with h1 | h1
    · exact D₀.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₃) (Sum.inr b₁))
        (Sum.inl a₁)
        ((onOpenSeg_iff _ _ _).mpr ⟨t, ht, Complex.ext
          (by rw [← hp, ha₁₀]; simp; linarith) (by rw [← hp, ha₁₀]; simpa using h0)⟩)
    · exact D₀.vertex_notMem_openSeg
        (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₁) (Sum.inr b₃))
        (Sum.inr b₁)
        ((onOpenSeg_iff _ _ _).mpr ⟨s, hs, Complex.ext
          (by rw [hb₁₀]; change P.re = _; simp; linarith)
          (by rw [hb₁₀]; change P.im = _; simpa using h0)⟩)
  rcases lt_or_gt_of_ne him_ne with hn | hp'
  · exact hmain D₀.conj hD₀.conj
      (by rw [D₀.conj_vertex, ha₁₀]; simp) (by rw [D₀.conj_vertex, hb₁₀]; simp)
      (by simp only [StraightLineDrawing.conj_vertex]; exact segProperCrosses_conj_iff.mpr hc1₀)
      (by simp only [StraightLineDrawing.conj_vertex]; exact segProperCrosses_conj_iff.mpr hc2₀)
      hs ht
      (by simp only [StraightLineDrawing.conj_vertex]
          rw [← conj_segPt, ← conj_segPt]; exact congrArg (starRingEnd ℂ) hp)
      (by simp only [StraightLineDrawing.conj_vertex]; rw [← conj_segPt]; simp; linarith)
  · exact hmain D₀ hD₀ ha₁₀ hb₁₀ hc1₀ hc2₀ hs ht hp hp'

/-- The complete bipartite graph `K_{3,5}` does not admit a straight-line RAC drawing
(`main.tex:609`). -/
theorem not_hasStraightLineRACDrawing_completeBipartite_three_five :
    ¬ HasStraightLineRACDrawing (completeBipartiteGraph (Fin 3) (Fin 5)) := by
  classical
  intro hDraw
  obtain ⟨D, hD⟩ := (hasStraightLineRACDrawing_iff _).mp hDraw
  let C : Finset ((Fin 3 × Fin 5) × (Fin 3 × Fin 5)) :=
    Finset.univ.filter fun p =>
      p.1.1 < p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      SegProperCrosses (D.vertex (Sum.inl p.1.1)) (D.vertex (Sum.inr p.1.2))
        (D.vertex (Sum.inl p.2.1)) (D.vertex (Sum.inr p.2.2))
  have hsub3 : ∀ (b₁ b₂ b₃ : Fin 5), b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      ∃ p ∈ C, p.1.2 ∈ ({b₁, b₂, b₃} : Finset (Fin 5)) ∧
        p.2.2 ∈ ({b₁, b₂, b₃} : Finset (Fin 5)) := by
    intro b₁ b₂ b₃ h12 h13 h23
    let fB : Fin 3 → Fin 5 := ![b₁, b₂, b₃]
    have hfB : Function.Injective fB := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [fB]
    obtain ⟨u₁, u₂, j₁, j₂, hu, hj, hcr⟩ :=
      exists_crossing_bipartite_sub33 D Function.injective_id hfB
    have hmem : ∀ j : Fin 3, fB j ∈ ({b₁, b₂, b₃} : Finset (Fin 5)) := fun j => by
      fin_cases j <;> simp [fB]
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · exact ⟨((u₁, fB j₁), (u₂, fB j₂)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, fun h => hj (hfB h), hcr⟩, hmem j₁, hmem j₂⟩
    · exact ⟨((u₂, fB j₂), (u₁, fB j₁)),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, fun h => hj (hfB h).symm,
          segProperCrosses_comm hcr⟩, hmem j₂, hmem j₁⟩
  have huniq_edge : ∀ {p q : (Fin 3 × Fin 5) × (Fin 3 × Fin 5)}, p ∈ C → q ∈ C →
      (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) → p = q := by
    intro p q hp hq hsh
    by_contra hne
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hneq_e : ∀ {e₁ e₂ : Fin 3 × Fin 5}, e₁ ≠ e₂ →
        s((Sum.inl e₁.1 : Fin 3 ⊕ Fin 5), Sum.inr e₁.2) ≠ s(Sum.inl e₂.1, Sum.inr e₂.2) := by
      intro e₁ e₂ h he
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact h (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      · cases h1
    rcases hsh with h | h | h | h
    · have h2 : p.2 ≠ q.2 := fun h' => hne (Prod.ext h h')
      exact bipartite_edge_crossings_le_one hD
        (hneq_e (fun e => hp.1.ne (congrArg Prod.fst e)))
        (hneq_e (fun e => hq.1.ne (congrArg Prod.fst (h.symm.trans e))))
        (hneq_e h2) hp.2.2 (h ▸ hq.2.2)
    · have h2 : p.2 ≠ q.1 := fun h' => by
        have := congrArg Prod.fst h; have := congrArg Prod.fst h'; omega
      exact bipartite_edge_crossings_le_one hD
        (hneq_e (fun e => hp.1.ne (congrArg Prod.fst e)))
        (hneq_e (fun e => hq.1.ne (congrArg Prod.fst (h.symm.trans e)).symm))
        (hneq_e h2) hp.2.2 (segProperCrosses_comm (h ▸ hq.2.2))
    · have h2 : p.1 ≠ q.2 := fun h' => by
        have := congrArg Prod.fst h; have := congrArg Prod.fst h'; omega
      exact bipartite_edge_crossings_le_one hD
        (hneq_e (fun e => hp.1.ne (congrArg Prod.fst e).symm))
        (hneq_e (fun e => hq.1.ne (congrArg Prod.fst (h.symm.trans e))))
        (hneq_e h2) (segProperCrosses_comm hp.2.2) (h ▸ hq.2.2)
    · have h2 : p.1 ≠ q.1 := fun h' => hne (Prod.ext h' h)
      exact bipartite_edge_crossings_le_one hD
        (hneq_e (fun e => hp.1.ne (congrArg Prod.fst e).symm))
        (hneq_e (fun e => hq.1.ne (congrArg Prod.fst (h.symm.trans e)).symm))
        (hneq_e h2) (segProperCrosses_comm hp.2.2) (segProperCrosses_comm (h ▸ hq.2.2))
  have hcard_ge4 : 4 ≤ C.card := by
    let T3 : Finset (Finset (Fin 5)) := Finset.powersetCard 3 Finset.univ
    have hT3 : T3.card = 10 := by decide
    have hcov : ∀ S ∈ T3, 1 ≤ (C.filter fun p => p.1.2 ∈ S ∧ p.2.2 ∈ S).card := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      obtain ⟨b₁, b₂, b₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hS.2
      obtain ⟨p, hpC, h1, h2⟩ := hsub3 b₁ b₂ b₃ h12 h13 h23
      exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpC, h1, h2⟩⟩
    have hsum_lo : 10 ≤ ∑ S ∈ T3, (C.filter fun p => p.1.2 ∈ S ∧ p.2.2 ∈ S).card := by
      calc 10 = ∑ _S ∈ T3, 1 := by simp [hT3]
        _ ≤ _ := Finset.sum_le_sum hcov
    have hsum_eq : (∑ S ∈ T3, (C.filter fun p => p.1.2 ∈ S ∧ p.2.2 ∈ S).card) =
        ∑ p ∈ C, (T3.filter fun S => p.1.2 ∈ S ∧ p.2.2 ∈ S).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hper : ∀ p ∈ C, (T3.filter fun S => p.1.2 ∈ S ∧ p.2.2 ∈ S).card = 3 := by
      intro p hp
      have hne : p.1.2 ≠ p.2.2 := (Finset.mem_filter.mp hp).2.2.1
      have : ∀ x y : Fin 5, x ≠ y →
          ((Finset.powersetCard 3 (Finset.univ : Finset (Fin 5))).filter
            fun S => x ∈ S ∧ y ∈ S).card = 3 := by decide
      exact this p.1.2 p.2.2 hne
    have hsum_hi : (∑ p ∈ C, (T3.filter fun S => p.1.2 ∈ S ∧ p.2.2 ∈ S).card) = 3 * C.card := by
      rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hex_pair : ∃ (a₁ a₂ a₃ : Fin 3), a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      ∃ (b₁ b₂ b₃ b₄ : Fin 5), b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ ∧
      SegProperCrosses (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₁))
        (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr b₂)) ∧
      SegProperCrosses (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₃))
        (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr b₄)) := by
    let C01 := C.filter fun p => p.1.1 = 0 ∧ p.2.1 = 1
    let C02 := C.filter fun p => p.1.1 = 0 ∧ p.2.1 = 2
    let C12 := C.filter fun p => p.1.1 = 1 ∧ p.2.1 = 2
    have hpart : C.card ≤ C01.card + C02.card + C12.card := by
      have hsub : C ⊆ C01 ∪ C02 ∪ C12 := by
        intro p hp
        have hlt := (Finset.mem_filter.mp hp).2.1
        have hcases : (p.1.1 = 0 ∧ p.2.1 = 1) ∨ (p.1.1 = 0 ∧ p.2.1 = 2) ∨
            (p.1.1 = 1 ∧ p.2.1 = 2) := by
          have hlt' : p.1.1.val < p.2.1.val := hlt
          have h1 : p.1.1.val < 3 := p.1.1.isLt
          have h2 : p.2.1.val < 3 := p.2.1.isLt
          by_cases hx0 : p.1.1 = 0
          · by_cases hy1 : p.2.1 = 1
            · exact Or.inl ⟨hx0, hy1⟩
            · exact Or.inr (Or.inl ⟨hx0, Fin.ext (by
                have : p.1.1.val = 0 := congrArg Fin.val hx0
                have : p.2.1.val ≠ 1 := fun h => hy1 (Fin.ext h); omega)⟩)
          · exact Or.inr (Or.inr ⟨Fin.ext (by
              have : p.1.1.val ≠ 0 := fun h => hx0 (Fin.ext h); omega), Fin.ext (by
              have : p.1.1.val ≠ 0 := fun h => hx0 (Fin.ext h); omega)⟩)
        rcases hcases with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      calc C.card ≤ (C01 ∪ C02 ∪ C12).card := Finset.card_le_card hsub
        _ ≤ (C01 ∪ C02).card + C12.card := Finset.card_union_le _ _
        _ ≤ C01.card + C02.card + C12.card := by gcongr; exact Finset.card_union_le _ _
    have hex_ge2 : ∀ (x y z : Fin 3), x < y → x ≠ z → y ≠ z →
        2 ≤ (C.filter fun p => p.1.1 = x ∧ p.2.1 = y).card →
        ∃ (b₁ b₂ b₃ b₄ : Fin 5), b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ ∧
        SegProperCrosses (D.vertex (Sum.inl x)) (D.vertex (Sum.inr b₁))
          (D.vertex (Sum.inl y)) (D.vertex (Sum.inr b₂)) ∧
        SegProperCrosses (D.vertex (Sum.inl x)) (D.vertex (Sum.inr b₃))
          (D.vertex (Sum.inl y)) (D.vertex (Sum.inr b₄)) := by
      intro x y z hxy _ _ h2
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) h2)
      obtain ⟨hpC, hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqC, hq1, hq2⟩ := Finset.mem_filter.mp hq
      have hcrp := (Finset.mem_filter.mp hpC).2.2.2
      have hcrq := (Finset.mem_filter.mp hqC).2.2.2
      have hb12 : p.1.2 ≠ p.2.2 := (Finset.mem_filter.mp hpC).2.2.1
      have hb34 : q.1.2 ≠ q.2.2 := (Finset.mem_filter.mp hqC).2.2.1
      rw [hp1, hp2] at hcrp; rw [hq1, hq2] at hcrq
      have hb13 : p.1.2 ≠ q.1.2 :=
        fun h => hpq (huniq_edge hpC hqC (Or.inl (Prod.ext (hp1.trans hq1.symm) h)))
      have hb24 : p.2.2 ≠ q.2.2 :=
        fun h => hpq (huniq_edge hpC hqC
          (Or.inr (Or.inr (Or.inr (Prod.ext (hp2.trans hq2.symm) h)))))
      have hb14 : p.1.2 ≠ q.2.2 := by
        intro h
        exact bipartite_paired_uncrossed hD hxy.ne.symm hb12.symm (segProperCrosses_comm hcrp)
          (by intro he; rcases Sym2.eq_iff.mp he with ⟨he1, _⟩ | ⟨he1, _⟩
              · exact hxy.ne.symm (Sum.inl.inj he1)
              · cases he1)
          (by rw [← h] at hcrq; exact segProperCrosses_comm hcrq)
      have hb23 : p.2.2 ≠ q.1.2 := by
        intro h
        exact bipartite_paired_uncrossed hD hxy.ne hb12 hcrp
          (by intro he; rcases Sym2.eq_iff.mp he with ⟨he1, _⟩ | ⟨he1, _⟩
              · exact hxy.ne (Sum.inl.inj he1)
              · cases he1)
          (by rw [← h] at hcrq; exact hcrq)
      exact ⟨p.1.2, p.2.2, q.1.2, q.2.2, hb12, hb13, hb14, hb23, hb24, hb34, hcrp, hcrq⟩
    by_cases h01 : 2 ≤ C01.card
    · exact ⟨0, 1, 2, by decide, by decide, by decide,
      hex_ge2 0 1 2 (by decide) (by decide) (by decide) h01⟩
    · by_cases h02 : 2 ≤ C02.card
      · exact ⟨0, 2, 1, by decide, by decide, by decide,
        hex_ge2 0 2 1 (by decide) (by decide) (by decide) h02⟩
      · have h12 : 2 ≤ C12.card := by omega
        exact ⟨1, 2, 0, by decide, by decide, by decide,
          hex_ge2 1 2 0 (by decide) (by decide) (by decide) h12⟩
  obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, b₁, b₂, b₃, b₄,
    hb12, hb13, hb14, hb23, hb24, hb34, hc12, hc34⟩ := hex_pair
  have hex5 : ∃ b₅ : Fin 5, b₅ ≠ b₁ ∧ b₅ ≠ b₂ ∧ b₅ ≠ b₃ ∧ b₅ ≠ b₄ := by
    have hcard : ({b₁, b₂, b₃, b₄} : Finset (Fin 5)).card ≤ 4 := by
      calc ({b₁, b₂, b₃, b₄} : Finset (Fin 5)).card
          ≤ ({b₂, b₃, b₄} : Finset (Fin 5)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({b₃, b₄} : Finset (Fin 5)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({b₄} : Finset (Fin 5)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    have hpos : 0 < (Finset.univ \ ({b₁, b₂, b₃, b₄} : Finset (Fin 5))).card := by
      rw [Finset.card_sdiff, Finset.inter_univ]; simp; omega
    obtain ⟨b₅, hb₅⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hb₅
    exact ⟨b₅, hb₅.1, hb₅.2.1, hb₅.2.2.1, hb₅.2.2.2⟩
  obtain ⟨b₅, hb51, hb52, hb53, hb54⟩ := hex5
  have hno_cross_used : ∀ {u u' : Fin 3} {v v' : Fin 5}, u ≠ u' → v ≠ v' →
      SegProperCrosses (D.vertex (Sum.inl u)) (D.vertex (Sum.inr v))
        (D.vertex (Sum.inl u')) (D.vertex (Sum.inr v')) →
      ((u = a₁ ∧ v = b₁) → u' = a₂ ∧ v' = b₂) ∧
      ((u = a₂ ∧ v = b₂) → u' = a₁ ∧ v' = b₁) ∧
      ((u = a₁ ∧ v = b₃) → u' = a₂ ∧ v' = b₄) ∧
      ((u = a₂ ∧ v = b₄) → u' = a₁ ∧ v' = b₃) ∧
      ¬ (u = a₁ ∧ v = b₂) ∧ ¬ (u = a₂ ∧ v = b₁) ∧
      ¬ (u = a₁ ∧ v = b₄) ∧ ¬ (u = a₂ ∧ v = b₃) := by
    intro u u' v v' hu _ hcr
    have hneq : ∀ {x y : Fin 3} {p q : Fin 5}, (x ≠ y ∨ p ≠ q) →
        s((Sum.inl x : Fin 3 ⊕ Fin 5), Sum.inr p) ≠ s(Sum.inl y, Sum.inr q) := by
      intro x y p q h he
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, _⟩
      · rcases h with h | h
        · exact h (Sum.inl.inj h1)
        · exact h (Sum.inr.inj h2)
      · cases h1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩
      by_contra h; push Not at h
      exact bipartite_edge_crossings_le_one hD (hneq (Or.inl ha12)) (hneq (Or.inl hu))
        (hneq (by tauto)) hc12 hcr
    · rintro ⟨rfl, rfl⟩
      by_contra h; push Not at h
      exact bipartite_edge_crossings_le_one hD (hneq (Or.inl ha12.symm)) (hneq (Or.inl hu))
        (hneq (by tauto)) (segProperCrosses_comm hc12) hcr
    · rintro ⟨rfl, rfl⟩
      by_contra h; push Not at h
      exact bipartite_edge_crossings_le_one hD (hneq (Or.inl ha12)) (hneq (Or.inl hu))
        (hneq (by tauto)) hc34 hcr
    · rintro ⟨rfl, rfl⟩
      by_contra h; push Not at h
      exact bipartite_edge_crossings_le_one hD (hneq (Or.inl ha12.symm)) (hneq (Or.inl hu))
        (hneq (by tauto)) (segProperCrosses_comm hc34) hcr
    · rintro ⟨rfl, rfl⟩
      exact bipartite_paired_uncrossed hD ha12 hb12 hc12 (hneq (Or.inl hu)) hcr
    · rintro ⟨rfl, rfl⟩
      exact bipartite_paired_uncrossed hD ha12.symm hb12.symm (segProperCrosses_comm hc12)
        (hneq (Or.inl hu)) hcr
    · rintro ⟨rfl, rfl⟩
      exact bipartite_paired_uncrossed hD ha12 hb34 hc34 (hneq (Or.inl hu)) hcr
    · rintro ⟨rfl, rfl⟩
      exact bipartite_paired_uncrossed hD ha12.symm hb34.symm (segProperCrosses_comm hc34)
        (hneq (Or.inl hu)) hcr
  have hA : ∀ x : Fin 3, x = a₁ ∨ x = a₂ ∨ x = a₃ := fun x => by
    have : ({a₁, a₂, a₃} : Finset (Fin 3)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [ha12, ha13]),
        Finset.card_insert_of_notMem (by simp [ha23]), Finset.card_singleton, Fintype.card_fin]
    have hx : x ∈ ({a₁, a₂, a₃} : Finset (Fin 3)) := this ▸ Finset.mem_univ x
    simpa using hx
  have hno_a1b5_a3b1 : ¬ SegProperCrosses (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₅))
      (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr b₁)) := fun h =>
    bipartite_no_shared_b_crossing hD ha12 ha13 ha23 hb12 hb51.symm hc12 h
  have hno_a2b5_a3b4 : ¬ SegProperCrosses (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr b₅))
      (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr b₄)) := fun h =>
    bipartite_no_shared_b_crossing hD ha12.symm ha23 ha13 hb34.symm hb54.symm
      (segProperCrosses_comm hc34) h
  have hno_a2b5_a3b2 : ¬ SegProperCrosses (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr b₅))
      (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr b₂)) := fun h =>
    bipartite_no_shared_b_crossing hD ha12.symm ha23 ha13 hb12.symm hb52.symm
      (segProperCrosses_comm hc12) h
  have hno_a1b5_a3b3 : ¬ SegProperCrosses (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₅))
      (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr b₃)) := fun h =>
    bipartite_no_shared_b_crossing hD ha12 ha13 ha23 hb34 hb53.symm hc34 h
  have h145 : SegProperCrosses (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₅))
        (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr b₄)) ∨
      SegProperCrosses (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr b₅))
        (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr b₁)) := by
    obtain ⟨p, hpC, h1, h2⟩ := hsub3 b₁ b₄ b₅ hb14 hb51.symm hb54.symm
    obtain ⟨hlt, hvb, hcr⟩ := (Finset.mem_filter.mp hpC).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hL := hno_cross_used hlt.ne hvb hcr
    have hR := hno_cross_used hlt.ne.symm hvb.symm (segProperCrosses_comm hcr)
    rcases hA p.1.1 with hpa | hpa | hpa <;> rcases hA p.2.1 with hqa | hqa | hqa <;>
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    all_goals
      try (exfalso; (first
        | exact hlt.ne (hpa.trans hqa.symm)
        | exact hvb (h1.trans h2.symm)
        | (have := hL.1 ⟨hpa, h1⟩; (first
            | exact ha23 (this.1.symm.trans hqa)
            | exact hb24 (this.2.symm.trans h2)
            | exact hb52 (h2.symm.trans this.2)))
        | (have := hL.2.2.2.1 ⟨hpa, h1⟩; (first
            | exact ha13 (this.1.symm.trans hqa)
            | exact hb13 (h2.symm.trans this.2)
            | exact hb53 (h2.symm.trans this.2)))
        | (have := hR.1 ⟨hqa, h2⟩; (first
            | exact ha23 (this.1.symm.trans hpa)
            | exact hb52 (h1.symm.trans this.2)))
        | (have := hR.2.2.2.1 ⟨hqa, h2⟩; (first
            | exact ha13 (this.1.symm.trans hpa)
            | exact hb53 (h1.symm.trans this.2)))
        | exact hL.2.2.2.2.2.1 ⟨hpa, h1⟩
        | exact hL.2.2.2.2.2.2.1 ⟨hpa, h1⟩
        | exact hR.2.2.2.2.2.1 ⟨hqa, h2⟩
        | exact hR.2.2.2.2.2.2.1 ⟨hqa, h2⟩
        | (rw [hpa, h1, hqa, h2] at hcr; (first
            | exact hno_a1b5_a3b1 hcr
            | exact hno_a2b5_a3b4 hcr
            | exact hno_a1b5_a3b1 (segProperCrosses_comm hcr)
            | exact hno_a2b5_a3b4 (segProperCrosses_comm hcr)))))
    · left; rw [← hpa, ← h1, ← hqa, ← h2]; exact hcr
    · right; rw [← hpa, ← h1, ← hqa, ← h2]; exact hcr
    · left; rw [← hqa, ← h2, ← hpa, ← h1]; exact segProperCrosses_comm hcr
    · right; rw [← hqa, ← h2, ← hpa, ← h1]; exact segProperCrosses_comm hcr
  have h235 : SegProperCrosses (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₅))
        (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr b₂)) ∨
      SegProperCrosses (D.vertex (Sum.inl a₂)) (D.vertex (Sum.inr b₅))
        (D.vertex (Sum.inl a₃)) (D.vertex (Sum.inr b₃)) := by
    obtain ⟨p, hpC, h1, h2⟩ := hsub3 b₂ b₃ b₅ hb23 hb52.symm hb53.symm
    obtain ⟨hlt, hvb, hcr⟩ := (Finset.mem_filter.mp hpC).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hL := hno_cross_used hlt.ne hvb hcr
    have hR := hno_cross_used hlt.ne.symm hvb.symm (segProperCrosses_comm hcr)
    rcases hA p.1.1 with hpa | hpa | hpa <;> rcases hA p.2.1 with hqa | hqa | hqa <;>
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    all_goals
      try (exfalso; (first
        | exact hlt.ne (hpa.trans hqa.symm)
        | exact hvb (h1.trans h2.symm)
        | (have := hL.2.1 ⟨hpa, h1⟩; (first
            | exact ha13 (this.1.symm.trans hqa)
            | exact hb13 (this.2.symm.trans h2)
            | exact hb51 (h2.symm.trans this.2)))
        | (have := hL.2.2.1 ⟨hpa, h1⟩; (first
            | exact ha23 (this.1.symm.trans hqa)
            | exact hb24 (h2.symm.trans this.2)
            | exact hb54 (h2.symm.trans this.2)))
        | (have := hR.2.1 ⟨hqa, h2⟩; (first
            | exact ha13 (this.1.symm.trans hpa)
            | exact hb51 (h1.symm.trans this.2)))
        | (have := hR.2.2.1 ⟨hqa, h2⟩; (first
            | exact ha23 (this.1.symm.trans hpa)
            | exact hb54 (h1.symm.trans this.2)))
        | exact hL.2.2.2.2.1 ⟨hpa, h1⟩
        | exact hL.2.2.2.2.2.2.2 ⟨hpa, h1⟩
        | exact hR.2.2.2.2.1 ⟨hqa, h2⟩
        | exact hR.2.2.2.2.2.2.2 ⟨hqa, h2⟩
        | (rw [hpa, h1, hqa, h2] at hcr; (first
            | exact hno_a2b5_a3b2 hcr
            | exact hno_a1b5_a3b3 hcr
            | exact hno_a2b5_a3b2 (segProperCrosses_comm hcr)
            | exact hno_a1b5_a3b3 (segProperCrosses_comm hcr)))))
    · left; rw [← hpa, ← h1, ← hqa, ← h2]; exact hcr
    · right; rw [← hpa, ← h1, ← hqa, ← h2]; exact hcr
    · left; rw [← hqa, ← h2, ← hpa, ← h1]; exact segProperCrosses_comm hcr
    · right; rw [← hqa, ← h2, ← hpa, ← h1]; exact segProperCrosses_comm hcr
  rcases h145 with h14 | h21 <;> rcases h235 with h12' | h23'
  · exact bipartite_edge_crossings_le_one hD
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha13 (Sum.inl.inj h')
          · cases h')
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha13 (Sum.inl.inj h')
          · cases h')
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hb24 (Sum.inr.inj h').symm
          · cases h')
      h14 h12'
  · exact k33_not_three_crossings hD ha12 ha13 ha23 hb34 hb53.symm hb54.symm hc34 h14 h23'
  · exact k33_not_three_crossings hD ha12 ha13 ha23 hb12 hb51.symm hb52.symm hc12 h12' h21
  · exact bipartite_edge_crossings_le_one hD
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha23 (Sum.inl.inj h')
          · cases h')
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact ha23 (Sum.inl.inj h')
          · cases h')
      (by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
          · exact hb13 (Sum.inr.inj h')
          · cases h')
      h21 h23'

end Papers.arxiv_2308_10600
