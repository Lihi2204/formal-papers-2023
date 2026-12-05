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
public import Papers.arxiv_2308_10600.K44AreaAndRegionL

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full Outer-Vertex Cyclic Ray Ordering for `K_{4,4}` Straight-Line RAC Drawings

Proves the Region-T ray ordering and combines Regions L, T, R (plus lower half-plane conjugation)
to establish the full outer-vertex cyclic ordering theorem:

## Main results

* `bipartite_outer_order_T`: Region-T outer-vertex cyclic ray ordering.
* `bipartite_outer_vertex_order`: any outer vertex `a ∈ A \ {a₀, a₁}` avoiding `{a₀, a₁} × B` sees
  all six pairwise cross-products of one of the four cyclic shifts of `(b₀, b₂, b₃, b₁)` strictly
  positive.
-/

public section

namespace Papers.arxiv_2308_10600

open SimpleGraph

/-- Region-T outer-vertex ray ordering: in the normalized `(a₀ = -1, a₁ = 1)` frame (`p₁` above,
`p₂` below), an outer vertex `a` with `a.im > 0` whose edge `a b₂` crosses `y = 0` at `x₂ > 1` and
`a b₃` crosses `y = 0` at `x₃ < -1` satisfies
`AllSixCrossPos (b₃ - a) (b₁ - a) (b₀ - a) (b₂ - a)`. -/
private theorem bipartite_outer_order_T {A B : Type*}
    {D : StraightLineDrawing (completeBipartiteGraph A B)}
    {a₀ a₁ a : A} {b₀ b₁ b₂ b₃ : B}
    {p₁ p₂ : ℂ} {L₀ L₁ L₂ L₃ : ℝ}
    (ha0 : D.vertex (Sum.inl a₀) = (-1 : ℂ)) (ha1 : D.vertex (Sum.inl a₁) = (1 : ℂ))
    (hp1y : 0 < p₁.im) (hp2y : p₂.im < 0)
    (hL₀ : 1 < L₀) (hL₁ : 1 < L₁) (hL₂ : 1 < L₂) (hL₃ : 1 < L₃)
    (hb0 : D.vertex (Sum.inr b₀) = (-1 : ℂ) + L₀ • (p₁ - (-1 : ℂ)))
    (hb1 : D.vertex (Sum.inr b₁) = (1 : ℂ) + L₁ • (p₁ - (1 : ℂ)))
    (hb2 : D.vertex (Sum.inr b₂) = (-1 : ℂ) + L₂ • (p₂ - (-1 : ℂ)))
    (hb3 : D.vertex (Sum.inr b₃) = (1 : ℂ) + L₃ • (p₂ - (1 : ℂ)))
    (hno : ∀ (x : A) (y y' : B), x ∈ ({a₀, a₁} : Set A) → y ∈ ({b₀, b₁, b₂, b₃} : Set B) →
      y' ∈ ({b₀, b₁, b₂, b₃} : Set B) → y ≠ y' →
      ¬ SegProperCrosses (D.vertex (Sum.inl a)) (D.vertex (Sum.inr y))
        (D.vertex (Sum.inl x)) (D.vertex (Sum.inr y')))
    (ha_im : 0 < (D.vertex (Sum.inl a)).im)
    {τ₂ τ₃ : ℝ} (hτ₂ : τ₂ ∈ Set.Ioo (0 : ℝ) 1) (hτ₃ : τ₃ ∈ Set.Ioo (0 : ℝ) 1)
    (hs2_im : (segPt (D.vertex (Sum.inl a)) (D.vertex (Sum.inr b₂)) τ₂).im = 0)
    (hs3_im : (segPt (D.vertex (Sum.inl a)) (D.vertex (Sum.inr b₃)) τ₃).im = 0)
    (hx2_gt : 1 < (segPt (D.vertex (Sum.inl a)) (D.vertex (Sum.inr b₂)) τ₂).re)
    (hx3_lt : (segPt (D.vertex (Sum.inl a)) (D.vertex (Sum.inr b₃)) τ₃).re < -1) :
    AllSixCrossPos (D.vertex (Sum.inr b₃) - D.vertex (Sum.inl a))
      (D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a))
      (D.vertex (Sum.inr b₀) - D.vertex (Sum.inl a))
      (D.vertex (Sum.inr b₂) - D.vertex (Sum.inl a)) := by
  set va := D.vertex (Sum.inl a)
  set vb0 := D.vertex (Sum.inr b₀); set vb1 := D.vertex (Sum.inr b₁)
  set vb2 := D.vertex (Sum.inr b₂); set vb3 := D.vertex (Sum.inr b₃)
  set s₂ := segPt va vb2 τ₂; set s₃ := segPt va vb3 τ₃
  have hb0_im : 0 < vb0.im := by simp [vb0, hb0, Complex.real_smul]; nlinarith
  have hb1_im : 0 < vb1.im := by simp [vb1, hb1, Complex.real_smul]; nlinarith
  have hb2_im : vb2.im < 0 := by simp [vb2, hb2, Complex.real_smul]; nlinarith
  have hb3_im : vb3.im < 0 := by simp [vb3, hb3, Complex.real_smul]; nlinarith
  have hb30 : b₃ ≠ b₀ := fun h => by
    have : vb3.im = vb0.im := congrArg (fun b => (D.vertex (Sum.inr b)).im) h; linarith
  have hb31 : b₃ ≠ b₁ := fun h => by
    have : vb3.im = vb1.im := congrArg (fun b => (D.vertex (Sum.inr b)).im) h; linarith
  have hb20 : b₂ ≠ b₀ := fun h => by
    have : vb2.im = vb0.im := congrArg (fun b => (D.vertex (Sum.inr b)).im) h; linarith
  have hb21 : b₂ ≠ b₁ := fun h => by
    have : vb2.im = vb1.im := congrArg (fun b => (D.vertex (Sum.inr b)).im) h; linarith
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
  have hc_32 : 0 < cross2 (vb3 - va) (vb2 - va) := by
    have hs : 0 < cross2 (s₃ - va) (s₂ - va) := by
      rw [cross2_eq]; simp only [Complex.sub_re, Complex.sub_im, hs2_im, hs3_im, zero_sub]
      nlinarith only [mul_pos ha_im (by linarith : 0 < s₂.re - s₃.re)]
    have hs3' : s₃ - va = τ₃ • (vb3 - va) := by simp only [s₃, segPt_eq, add_sub_cancel_left]
    have hs2' : s₂ - va = τ₂ • (vb2 - va) := by simp only [s₂, segPt_eq, add_sub_cancel_left]
    rw [hs3', hs2', cross2_smul_left, cross2_smul_right] at hs
    nlinarith only [hs, mul_pos hτ₃.1 hτ₂.1]
  have hleft_y : ∀ {y : B}, y ∈ ({b₀, b₁} : Set B) → b₃ ≠ y → b₂ ≠ y →
      0 < (D.vertex (Sum.inr y)).im → 0 < cross2 (vb3 - va) (D.vertex (Sum.inr y) - va) := by
    intro y hy hy3 hy2 hy_im
    have ha0_s3 : 0 < cross2 (vb3 - va) ((-1 : ℂ) - va) := by
      have hsub : (-1 : ℂ) - va = ((-1 : ℂ) - s₃) + τ₃ • (vb3 - va) := by
        simp only [s₃, segPt_eq]; ring
      rw [hsub, cross2_add_right, cross2_smul_right, cross2_self, mul_zero, add_zero, cross2_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
        Complex.one_im, hs3_im, neg_zero, sub_zero]
      nlinarith only [hb3_im, ha_im, hx3_lt]
    by_contra hle; push Not at hle
    set vy := D.vertex (Sum.inr y)
    set d1 := cross2 (vb3 - va) ((-1 : ℂ) - va)
    set d2 := cross2 (vb3 - va) (vy - va)
    set tq := d1 / (d1 - d2)
    have htq : tq ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨div_pos ha0_s3 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    set q := segPt (-1 : ℂ) vy tq
    have hq_line : cross2 (vb3 - va) (q - va) = 0 := by
      have hlin : cross2 (vb3 - va) (q - va) = (1 - tq) * d1 + tq * d2 := by
        simp only [q, d1, d2, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hlin]; simp only [tq]; field_simp [(by linarith : d1 - d2 ≠ 0)]; ring
    have hne_b3 : vb3 - va ≠ 0 := sub_ne_zero.mpr (fun h => by cases D.vertex_injective h)
    obtain ⟨r, hr⟩ := exists_smul_eq_of_cross2_eq_zero hne_b3 hq_line
    have hq_im : 0 < q.im := by
      simp only [q, segPt_eq, Complex.add_im, Complex.neg_im, Complex.one_im, neg_zero, zero_add,
        Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
        sub_zero, zero_mul, add_zero]
      exact mul_pos htq.1 hy_im
    have hr_lt0 : r < 0 := by
      by_contra hr0; push Not at hr0
      rcases eq_or_lt_of_le hr0 with rfl | hrp
      · rw [zero_smul] at hr
        have hqa : q = va := sub_eq_zero.mp hr
        rcases lt_or_eq_of_le htq.2 with htlt | hteq
        · exact D.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₀) (Sum.inr y))
            (Sum.inl a)
            ((onOpenSeg_iff _ _ _).mpr ⟨tq, ⟨htq.1, htlt⟩, by rw [ha0]; exact hqa⟩)
        · have : q = vy := by simp only [q, hteq, segPt_one]
          cases D.vertex_injective (hqa.symm.trans this)
      · have hr_lt1 : r < 1 := by
          have him := congrArg Complex.im hr
          simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero] at him
          nlinarith only [him, hq_im, ha_im, hb3_im]
        rcases lt_or_eq_of_le htq.2 with htlt | hteq
        · exact hno a₀ b₃ y (by simp) (by simp) (by rcases hy with rfl | rfl <;> simp) hy3
            ((segProperCrosses_iff _ _ _ _).mpr ⟨r, ⟨hrp, hr_lt1⟩, tq, ⟨htq.1, htlt⟩,
              by rw [ha0]; change segPt va vb3 r = q; rw [segPt_eq, ← hr]; ring⟩)
        · have : q = vy := by simp only [q, hteq, segPt_one]
          exact D.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b₃))
            (Sum.inr y)
            ((onOpenSeg_iff _ _ _).mpr ⟨r, ⟨hrp, hr_lt1⟩, by rw [segPt_eq, ← hr, this]; ring⟩)
    set μ := (-r) / (τ₃ - r)
    have hμ : μ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by linarith [hτ₃.1]),
       (div_lt_one (by linarith [hτ₃.1])).mpr (by linarith [hτ₃.1])⟩
    have hva_conv : va = (1 - μ) • q + μ • s₃ := by
      have hq' : q = va + r • (vb3 - va) := eq_add_of_sub_eq' hr
      have hs3' : s₃ = va + τ₃ • (vb3 - va) := by simp only [s₃, segPt_eq]
      rw [hq', hs3']; simp only [Complex.real_smul]; push_cast
      have hne : (τ₃ : ℂ) - (r : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith [hτ₃.1])
      simp only [μ]; push_cast; field_simp [hne]; ring
    have hs3_side : 0 < cross2 (vy - (-1 : ℂ)) (s₃ - (-1 : ℂ)) := by
      rw [cross2_eq]
      simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        hs3_im, add_zero]
      nlinarith only [hy_im, hx3_lt]
    have hs2_side : cross2 (vy - (-1 : ℂ)) (s₂ - (-1 : ℂ)) < 0 := by
      rw [cross2_eq]
      simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        hs2_im, add_zero]
      nlinarith only [hy_im, hx2_gt]
    have hq_side : cross2 (vy - (-1 : ℂ)) (q - (-1 : ℂ)) = 0 := by
      simp only [q, segPt_eq, add_sub_cancel_left, cross2_smul_right, cross2_self, mul_zero]
    have hva_side : 0 < cross2 (vy - (-1 : ℂ)) (va - (-1 : ℂ)) := by
      have hlin : cross2 (vy - (-1 : ℂ)) (va - (-1 : ℂ)) =
          (1 - μ) * cross2 (vy - (-1 : ℂ)) (q - (-1 : ℂ)) +
          μ * cross2 (vy - (-1 : ℂ)) (s₃ - (-1 : ℂ)) := by
        rw [hva_conv, cross2_eq, cross2_eq, cross2_eq]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero]; ring
      rw [hlin, hq_side, mul_zero, zero_add]; exact mul_pos hμ.1 hs3_side
    set f1 := cross2 (vy - (-1 : ℂ)) (va - (-1 : ℂ))
    set f2 := cross2 (vy - (-1 : ℂ)) (s₂ - (-1 : ℂ))
    set u := f1 / (f1 - f2)
    have hu : u ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hva_side (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    set w := segPt va s₂ u
    have hw_line : cross2 (vy - (-1 : ℂ)) (w - (-1 : ℂ)) = 0 := by
      have hlin : cross2 (vy - (-1 : ℂ)) (w - (-1 : ℂ)) = (1 - u) * f1 + u * f2 := by
        simp only [w, f1, f2, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hlin]; simp only [u]; field_simp [(by linarith : f1 - f2 ≠ 0)]; ring
    have hne_vy : vy - (-1 : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (fun h => by rw [← ha0] at h; cases D.vertex_injective h)
    obtain ⟨v, hv⟩ := exists_smul_eq_of_cross2_eq_zero hne_vy hw_line
    have hw_im : 0 < w.im ∧ w.im < vy.im := by
      have h1 : w.im = (1 - u) * va.im := by
        simp only [w, segPt_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, hs2_im, zero_sub, zero_mul, add_zero]; ring
      have hva_lt_q : va.im < q.im := by
        have him := congrArg Complex.im hva_conv
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, hs3_im, mul_zero, zero_mul, add_zero] at him
        nlinarith only [him, hμ.1, hμ.2, hq_im]
      have hq_le_vy : q.im ≤ vy.im := by
        simp only [q, segPt_eq, Complex.add_im, Complex.neg_im, Complex.one_im, neg_zero, zero_add,
          Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
          sub_zero, zero_mul, add_zero]
        nlinarith only [htq.2, hy_im]
      exact ⟨by rw [h1]; exact mul_pos (by linarith [hu.2]) ha_im,
        by rw [h1]; nlinarith only [hu.1, ha_im, hva_lt_q, hq_le_vy]⟩
    have hv_oo : v ∈ Set.Ioo (0 : ℝ) 1 := by
      have him := congrArg Complex.im hv
      simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, sub_zero,
        Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at him
      exact ⟨by nlinarith only [him, hw_im.1, hy_im], by nlinarith only [him, hw_im.2, hy_im]⟩
    exact hno a₀ b₂ y (by simp) (by simp) (by rcases hy with rfl | rfl <;> simp) hy2
      ((segProperCrosses_iff _ _ _ _).mpr
        ⟨u * τ₂, ⟨mul_pos hu.1 hτ₂.1, by nlinarith only [hu.1, hu.2, hτ₂.1, hτ₂.2]⟩, v, hv_oo,
         by rw [ha0]
            have hw1 : segPt va vb2 (u * τ₂) = w := by
              simp only [w, s₂, segPt_eq, Complex.real_smul]; push_cast; ring
            rw [hw1, segPt_eq, ← hv]; ring⟩)
  have hright_y : ∀ {y : B}, y ∈ ({b₀, b₁} : Set B) → b₂ ≠ y → b₃ ≠ y →
      0 < (D.vertex (Sum.inr y)).im → 0 < cross2 (D.vertex (Sum.inr y) - va) (vb2 - va) := by
    intro y hy hy2 hy3 hy_im
    have ha1_s2 : 0 < cross2 ((1 : ℂ) - va) (vb2 - va) := by
      have hsub : (1 : ℂ) - va = ((1 : ℂ) - s₂) + τ₂ • (vb2 - va) := by
        simp only [s₂, segPt_eq]; ring
      rw [hsub, cross2_add_left, cross2_smul_left, cross2_self, mul_zero, add_zero, cross2_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hs2_im, sub_zero]
      nlinarith only [hb2_im, ha_im, hx2_gt]
    by_contra hle; push Not at hle
    set vy := D.vertex (Sum.inr y)
    set d1 := cross2 ((1 : ℂ) - va) (vb2 - va)
    set d2 := cross2 (vy - va) (vb2 - va)
    set tq := d1 / (d1 - d2)
    have htq : tq ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨div_pos ha1_s2 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    set q := segPt (1 : ℂ) vy tq
    have hq_line : cross2 (vb2 - va) (q - va) = 0 := by
      have hlin : cross2 (q - va) (vb2 - va) = (1 - tq) * d1 + tq * d2 := by
        simp only [q, d1, d2, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [cross2_antisymm, hlin]; simp only [tq]; field_simp [(by linarith : d1 - d2 ≠ 0)]; ring
    have hne_b2 : vb2 - va ≠ 0 := sub_ne_zero.mpr (fun h => by cases D.vertex_injective h)
    obtain ⟨r, hr⟩ := exists_smul_eq_of_cross2_eq_zero hne_b2 hq_line
    have hq_im : 0 < q.im := by
      simp only [q, segPt_eq, Complex.add_im, Complex.one_im, zero_add, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, sub_zero,
        zero_mul, add_zero]
      exact mul_pos htq.1 hy_im
    have hr_lt0 : r < 0 := by
      by_contra hr0; push Not at hr0
      rcases eq_or_lt_of_le hr0 with rfl | hrp
      · rw [zero_smul] at hr
        have hqa : q = va := sub_eq_zero.mp hr
        rcases lt_or_eq_of_le htq.2 with htlt | hteq
        · exact D.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₁) (Sum.inr y))
            (Sum.inl a)
            ((onOpenSeg_iff _ _ _).mpr ⟨tq, ⟨htq.1, htlt⟩, by rw [ha1]; exact hqa⟩)
        · have : q = vy := by simp only [q, hteq, segPt_one]
          cases D.vertex_injective (hqa.symm.trans this)
      · have hr_lt1 : r < 1 := by
          have him := congrArg Complex.im hr
          simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero] at him
          nlinarith only [him, hq_im, ha_im, hb2_im]
        rcases lt_or_eq_of_le htq.2 with htlt | hteq
        · exact hno a₁ b₂ y (by simp) (by simp) (by rcases hy with rfl | rfl <;> simp) hy2
            ((segProperCrosses_iff _ _ _ _).mpr ⟨r, ⟨hrp, hr_lt1⟩, tq, ⟨htq.1, htlt⟩,
              by rw [ha1]; change segPt va vb2 r = q; rw [segPt_eq, ← hr]; ring⟩)
        · have : q = vy := by simp only [q, hteq, segPt_one]
          exact D.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b₂))
            (Sum.inr y)
            ((onOpenSeg_iff _ _ _).mpr ⟨r, ⟨hrp, hr_lt1⟩, by rw [segPt_eq, ← hr, this]; ring⟩)
    set μ := (-r) / (τ₂ - r)
    have hμ : μ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by linarith [hτ₂.1]),
       (div_lt_one (by linarith [hτ₂.1])).mpr (by linarith [hτ₂.1])⟩
    have hva_conv : va = (1 - μ) • q + μ • s₂ := by
      have hq' : q = va + r • (vb2 - va) := eq_add_of_sub_eq' hr
      have hs2' : s₂ = va + τ₂ • (vb2 - va) := by simp only [s₂, segPt_eq]
      rw [hq', hs2']; simp only [Complex.real_smul]; push_cast
      have hne : (τ₂ : ℂ) - (r : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (by linarith [hτ₂.1])
      simp only [μ]; push_cast; field_simp [hne]; ring
    have hs2_side : cross2 (vy - (1 : ℂ)) (s₂ - (1 : ℂ)) < 0 := by
      rw [cross2_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hs2_im, sub_zero]
      nlinarith only [hy_im, hx2_gt]
    have hs3_side : 0 < cross2 (vy - (1 : ℂ)) (s₃ - (1 : ℂ)) := by
      rw [cross2_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hs3_im, sub_zero]
      nlinarith only [hy_im, hx3_lt]
    have hq_side : cross2 (vy - (1 : ℂ)) (q - (1 : ℂ)) = 0 := by
      simp only [q, segPt_eq, add_sub_cancel_left, cross2_smul_right, cross2_self, mul_zero]
    have hva_side : cross2 (vy - (1 : ℂ)) (va - (1 : ℂ)) < 0 := by
      have hlin : cross2 (vy - (1 : ℂ)) (va - (1 : ℂ)) =
          (1 - μ) * cross2 (vy - (1 : ℂ)) (q - (1 : ℂ)) +
          μ * cross2 (vy - (1 : ℂ)) (s₂ - (1 : ℂ)) := by
        rw [hva_conv, cross2_eq, cross2_eq, cross2_eq]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero]; ring
      rw [hlin, hq_side, mul_zero, zero_add]; exact mul_neg_of_pos_of_neg hμ.1 hs2_side
    set f1 := cross2 (vy - (1 : ℂ)) (va - (1 : ℂ))
    set f2 := cross2 (vy - (1 : ℂ)) (s₃ - (1 : ℂ))
    set u := (-f1) / (f2 - f1)
    have hu : u ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    set w := segPt va s₃ u
    have hw_line : cross2 (vy - (1 : ℂ)) (w - (1 : ℂ)) = 0 := by
      have hlin : cross2 (vy - (1 : ℂ)) (w - (1 : ℂ)) = (1 - u) * f1 + u * f2 := by
        simp only [w, f1, f2, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
          Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      rw [hlin]; simp only [u]; field_simp [(by linarith : f2 - f1 ≠ 0)]; ring
    have hne_vy : vy - (1 : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (fun h => by rw [← ha1] at h; cases D.vertex_injective h)
    obtain ⟨v, hv⟩ := exists_smul_eq_of_cross2_eq_zero hne_vy hw_line
    have hw_im : 0 < w.im ∧ w.im < vy.im := by
      have h1 : w.im = (1 - u) * va.im := by
        simp only [w, segPt_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_im, hs3_im, zero_sub, zero_mul, add_zero]; ring
      have hva_lt_q : va.im < q.im := by
        have him := congrArg Complex.im hva_conv
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, hs2_im, mul_zero, zero_mul, add_zero] at him
        nlinarith only [him, hμ.1, hμ.2, hq_im]
      have hq_le_vy : q.im ≤ vy.im := by
        simp only [q, segPt_eq, Complex.add_im, Complex.one_im, zero_add,
          Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
          sub_zero, zero_mul, add_zero]
        nlinarith only [htq.2, hy_im]
      exact ⟨by rw [h1]; exact mul_pos (by linarith [hu.2]) ha_im,
        by rw [h1]; nlinarith only [hu.1, ha_im, hva_lt_q, hq_le_vy]⟩
    have hv_oo : v ∈ Set.Ioo (0 : ℝ) 1 := by
      have him := congrArg Complex.im hv
      simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
      exact ⟨by nlinarith only [him, hw_im.1, hy_im], by nlinarith only [him, hw_im.2, hy_im]⟩
    exact hno a₁ b₃ y (by simp) (by simp) (by rcases hy with rfl | rfl <;> simp) hy3
      ((segProperCrosses_iff _ _ _ _).mpr
        ⟨u * τ₃, ⟨mul_pos hu.1 hτ₃.1, by nlinarith only [hu.1, hu.2, hτ₃.1, hτ₃.2]⟩, v, hv_oo,
         by rw [ha1]
            have hw1 : segPt va vb3 (u * τ₃) = w := by
              simp only [w, s₃, segPt_eq, Complex.real_smul]; push_cast; ring
            rw [hw1, segPt_eq, ← hv]; ring⟩)
  have hc_31 := hleft_y (y := b₁) (by simp) hb31 hb21 hb1_im
  have hc_30 := hleft_y (y := b₀) (by simp) hb30 hb20 hb0_im
  have hc_02 := hright_y (y := b₀) (by simp) hb20 hb30 hb0_im
  have hc_12 := hright_y (y := b₁) (by simp) hb21 hb31 hb1_im
  have hp1_eq_b0 : p₁ = (1 - L₀⁻¹) • (-1 : ℂ) + L₀⁻¹ • vb0 := by
    rw [hb0]; simp only [Complex.real_smul]; push_cast
    have hL0ne : (L₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    field_simp [hL0ne]; ring
  have hp1_eq_b1 : p₁ = (1 - L₁⁻¹) • (1 : ℂ) + L₁⁻¹ • vb1 := by
    rw [hb1]; simp only [Complex.real_smul]; push_cast
    have hL1ne : (L₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    field_simp [hL1ne]; ring
  have hs1_vb1 : 0 < cross2 (vb0 - (-1 : ℂ)) (vb1 - (-1 : ℂ)) := by
    have hb1_a0 : vb1 - (-1 : ℂ) = (1 - L₁) • ((1 : ℂ) - (-1 : ℂ)) + L₁ • (p₁ - (-1 : ℂ)) := by
      rw [hb1]; simp only [Complex.real_smul]; push_cast; ring
    have hb0_a0 : vb0 - (-1 : ℂ) = L₀ • (p₁ - (-1 : ℂ)) := by rw [hb0]; ring
    rw [hb0_a0, hb1_a0, cross2_add_right, cross2_smul_left, cross2_smul_left,
      cross2_smul_right, cross2_smul_right, cross2_self, mul_zero, mul_zero, add_zero, cross2_eq]
    simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      add_zero]
    nlinarith only [mul_pos (by linarith : 0 < L₀) (by linarith : 0 < L₁ - 1), hp1y]
  have hs2_vb0 : cross2 (vb1 - (1 : ℂ)) (vb0 - (1 : ℂ)) < 0 := by
    have hb0_a1 : vb0 - (1 : ℂ) = (1 - L₀) • ((-1 : ℂ) - (1 : ℂ)) + L₀ • (p₁ - (1 : ℂ)) := by
      rw [hb0]; simp only [Complex.real_smul]; push_cast; ring
    have hb1_a1 : vb1 - (1 : ℂ) = L₁ • (p₁ - (1 : ℂ)) := by rw [hb1]; ring
    rw [hb1_a1, hb0_a1, cross2_add_right, cross2_smul_left, cross2_smul_left,
      cross2_smul_right, cross2_smul_right, cross2_self, mul_zero, mul_zero, add_zero, cross2_eq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, neg_zero, sub_zero]
    nlinarith only [mul_pos (by linarith : 0 < L₁) (by linarith : 0 < L₀ - 1), hp1y]
  have hL0inv : 0 < L₀⁻¹ ∧ L₀⁻¹ < 1 := ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hL₀⟩
  have hL1inv : 0 < L₁⁻¹ ∧ L₁⁻¹ < 1 := ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hL₁⟩
  have hc_10 : 0 < cross2 (vb1 - va) (vb0 - va) := by
    set s1 := cross2 (vb0 - (-1 : ℂ)) (va - (-1 : ℂ))
    set s2 := cross2 (vb1 - (1 : ℂ)) (va - (1 : ℂ))
    by_cases h1p : 0 < s1
    · have hp1_b0 : cross2 (vb0 - va) (p₁ - va) < 0 := by
        have ha0_b0 : cross2 (vb0 - va) ((-1 : ℂ) - va) < 0 := by
          have : cross2 (vb0 - va) ((-1 : ℂ) - va) = -s1 := by
            simp only [s1, cross2_eq]; simp; ring
          linarith
        have hlin : cross2 (vb0 - va) (p₁ - va) =
            (1 - L₀⁻¹) * cross2 (vb0 - va) ((-1 : ℂ) - va) := by
          rw [hp1_eq_b0, cross2_eq, cross2_eq]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
        rw [hlin]; exact mul_neg_of_pos_of_neg (by linarith [hL0inv.2]) ha0_b0
      by_cases h2p : 0 < s2
      · have hsame : 0 ≤ cross2 (vb0 - va) ((1 : ℂ) - va) * cross2 (vb0 - va) (vb1 - va) := by
          by_contra hneg; push Not at hneg
          have hdet : cross2 (vb0 - va) (vb1 - (1 : ℂ)) ≠ 0 := by
            have : cross2 (vb0 - va) (vb1 - (1 : ℂ)) =
                cross2 (vb0 - va) (vb1 - va) - cross2 (vb0 - va) ((1 : ℂ) - va) := by
              rw [cross2_eq, cross2_eq, cross2_eq]; simp; ring
            rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
          have hcr : SegProperCrosses va vb0 (1 : ℂ) vb1 :=
            (segProperCrosses_iff_sign_of_cross2_ne_zero hdet).mpr
              ⟨hneg, mul_neg_of_pos_of_neg h2p hs2_vb0⟩
          rw [← ha1] at hcr
          exact hno a₁ b₀ b₁ (by simp) (by simp) (by simp) hb01 hcr
        have hlin : cross2 (vb0 - va) (p₁ - va) =
            (1 - L₁⁻¹) * cross2 (vb0 - va) ((1 : ℂ) - va) +
            L₁⁻¹ * cross2 (vb0 - va) (vb1 - va) := by
          rw [hp1_eq_b1, cross2_eq, cross2_eq, cross2_eq]
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
        have hneb1 : cross2 (vb0 - va) (vb1 - va) ≠ 0 := by
          intro h0
          have hne_b0 : vb0 - va ≠ 0 := sub_ne_zero.mpr (fun h => by cases D.vertex_injective h)
          obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne_b0 h0
          have hlin' : cross2 (vb1 - (1 : ℂ)) (vb1 - (1 : ℂ)) =
              (1 - t) * s2 + t * cross2 (vb1 - (1 : ℂ)) (vb0 - (1 : ℂ)) := by
            have hpt : vb1 = va + t • (vb0 - va) := eq_add_of_sub_eq' ht
            have := congrArg (fun z => cross2 (vb1 - (1 : ℂ)) (z - (1 : ℂ))) hpt
            simp only [s2, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
              Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at this ⊢
            linarith
          rw [cross2_self] at hlin'
          exact D.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b₀))
            (Sum.inr b₁)
            ((onOpenSeg_iff _ _ _).mpr ⟨t,
              ⟨by nlinarith only [hlin', h2p, hs2_vb0],
               by nlinarith only [hlin', h2p, hs2_vb0]⟩,
              by rw [segPt_eq, ← ht]; ring⟩)
        rw [cross2_antisymm]
        have : cross2 (vb0 - va) (vb1 - va) ≤ 0 := by
          by_contra hpos; push Not at hpos
          have h1 : 0 ≤ cross2 (vb0 - va) ((1 : ℂ) - va) := by nlinarith only [hsame, hpos]
          nlinarith only [hlin, hp1_b0, h1, hpos, hL1inv.1, hL1inv.2]
        have := lt_of_le_of_ne this hneb1; linarith
      · push Not at h2p
        have hp1_b1 : 0 ≤ cross2 (vb1 - va) (p₁ - va) := by
          have ha1_b1 : 0 ≤ cross2 (vb1 - va) ((1 : ℂ) - va) := by
            have : cross2 (vb1 - va) ((1 : ℂ) - va) = -s2 := by
              simp only [s2, cross2_eq]; simp; ring
            linarith
          have hlin : cross2 (vb1 - va) (p₁ - va) =
              (1 - L₁⁻¹) * cross2 (vb1 - va) ((1 : ℂ) - va) := by
            rw [hp1_eq_b1, cross2_eq, cross2_eq]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
          rw [hlin]; exact mul_nonneg (by linarith [hL1inv.2]) ha1_b1
        have hp1_b3 : 0 < cross2 (vb3 - va) (p₁ - va) := by
          have ha0_s3 : 0 < cross2 (vb3 - va) ((-1 : ℂ) - va) := by
            have hsub : (-1 : ℂ) - va = ((-1 : ℂ) - s₃) + τ₃ • (vb3 - va) := by
              simp only [s₃, segPt_eq]; ring
            rw [hsub, cross2_add_right, cross2_smul_right, cross2_self, mul_zero, add_zero,
              cross2_eq]
            simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
              Complex.one_re, Complex.one_im, hs3_im, neg_zero, sub_zero]
            nlinarith only [hb3_im, ha_im, hx3_lt]
          have hlin : cross2 (vb3 - va) (p₁ - va) =
              (1 - L₀⁻¹) * cross2 (vb3 - va) ((-1 : ℂ) - va) +
              L₀⁻¹ * cross2 (vb3 - va) (vb0 - va) := by
            rw [hp1_eq_b0, cross2_eq, cross2_eq, cross2_eq]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
          have hc_30' : 0 < cross2 (vb3 - va) (vb0 - va) := hc_30
          rw [hlin]; nlinarith only [ha0_s3, hc_30', hL0inv.1, hL0inv.2]
        have hp := plucker_cross2 (vb3 - va) (vb1 - va) (p₁ - va) (vb0 - va)
        have hp1_b0' : 0 < cross2 (p₁ - va) (vb0 - va) := by rw [cross2_antisymm]; linarith
        have hc_31' : 0 < cross2 (vb3 - va) (vb1 - va) := hc_31
        have hc_30' : 0 < cross2 (vb3 - va) (vb0 - va) := hc_30
        nlinarith only [hp, hc_31', hc_30', hp1_b1, hp1_b3, hp1_b0']
    · push Not at h1p
      by_cases h2n : s2 < 0
      · have hp1_b1 : 0 < cross2 (vb1 - va) (p₁ - va) := by
          have ha1_b1 : 0 < cross2 (vb1 - va) ((1 : ℂ) - va) := by
            have : cross2 (vb1 - va) ((1 : ℂ) - va) = -s2 := by
              simp only [s2, cross2_eq]; simp; ring
            linarith
          have hlin : cross2 (vb1 - va) (p₁ - va) =
              (1 - L₁⁻¹) * cross2 (vb1 - va) ((1 : ℂ) - va) := by
            rw [hp1_eq_b1, cross2_eq, cross2_eq]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
          rw [hlin]; exact mul_pos (by linarith [hL1inv.2]) ha1_b1
        rcases eq_or_lt_of_le h1p with h1z | h1n
        · have hp1_b0 : cross2 (p₁ - va) (vb0 - va) = 0 := by
            have hlin : cross2 (vb0 - va) (p₁ - va) = (1 - L₀⁻¹) * (-s1) := by
              rw [hp1_eq_b0]; simp only [s1, cross2_eq]
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
            rw [cross2_antisymm, hlin, h1z]; ring
          have hp1_b3 : 0 < cross2 (vb3 - va) (p₁ - va) := by
            have ha0_s3 : 0 < cross2 (vb3 - va) ((-1 : ℂ) - va) := by
              have hsub : (-1 : ℂ) - va = ((-1 : ℂ) - s₃) + τ₃ • (vb3 - va) := by
                simp only [s₃, segPt_eq]; ring
              rw [hsub, cross2_add_right, cross2_smul_right, cross2_self, mul_zero, add_zero,
                cross2_eq]
              simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
                Complex.one_re, Complex.one_im, hs3_im, neg_zero, sub_zero]
              nlinarith only [hb3_im, ha_im, hx3_lt]
            have hlin : cross2 (vb3 - va) (p₁ - va) =
                (1 - L₀⁻¹) * cross2 (vb3 - va) ((-1 : ℂ) - va) +
                L₀⁻¹ * cross2 (vb3 - va) (vb0 - va) := by
              rw [hp1_eq_b0, cross2_eq, cross2_eq, cross2_eq]
              simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
            have hc_30' : 0 < cross2 (vb3 - va) (vb0 - va) := hc_30
            rw [hlin]; nlinarith only [ha0_s3, hc_30', hL0inv.1, hL0inv.2]
          have hp := plucker_cross2 (vb3 - va) (vb1 - va) (p₁ - va) (vb0 - va)
          rw [hp1_b0, mul_zero, zero_add] at hp
          have hc_30' : 0 < cross2 (vb3 - va) (vb0 - va) := hc_30
          nlinarith only [hp, hc_30', hp1_b1, hp1_b3]
        · have hsame : 0 ≤ cross2 (vb1 - va) ((-1 : ℂ) - va) * cross2 (vb1 - va) (vb0 - va) := by
            by_contra hneg; push Not at hneg
            have hdet : cross2 (vb1 - va) (vb0 - (-1 : ℂ)) ≠ 0 := by
              have : cross2 (vb1 - va) (vb0 - (-1 : ℂ)) =
                  cross2 (vb1 - va) (vb0 - va) - cross2 (vb1 - va) ((-1 : ℂ) - va) := by
                rw [cross2_eq, cross2_eq, cross2_eq]; simp; ring
              rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
            have hcr : SegProperCrosses va vb1 (-1 : ℂ) vb0 :=
              (segProperCrosses_iff_sign_of_cross2_ne_zero hdet).mpr
                ⟨hneg, mul_neg_of_neg_of_pos h1n hs1_vb1⟩
            rw [← ha0] at hcr
            exact hno a₀ b₁ b₀ (by simp) (by simp) (by simp) hb01.symm hcr
          have hlin : cross2 (vb1 - va) (p₁ - va) =
              (1 - L₀⁻¹) * cross2 (vb1 - va) ((-1 : ℂ) - va) +
              L₀⁻¹ * cross2 (vb1 - va) (vb0 - va) := by
            rw [hp1_eq_b0, cross2_eq, cross2_eq, cross2_eq]
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
          have hneb0 : cross2 (vb1 - va) (vb0 - va) ≠ 0 := by
            intro h0
            have hne_b1 : vb1 - va ≠ 0 := sub_ne_zero.mpr (fun h => by cases D.vertex_injective h)
            obtain ⟨t, ht⟩ := exists_smul_eq_of_cross2_eq_zero hne_b1 h0
            have hlin' : cross2 (vb0 - (-1 : ℂ)) (vb0 - (-1 : ℂ)) =
                (1 - t) * s1 + t * cross2 (vb0 - (-1 : ℂ)) (vb1 - (-1 : ℂ)) := by
              have hpt : vb0 = va + t • (vb1 - va) := eq_add_of_sub_eq' ht
              have := congrArg (fun z => cross2 (vb0 - (-1 : ℂ)) (z - (-1 : ℂ))) hpt
              simp only [s1, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
                Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at this ⊢
              linarith
            rw [cross2_self] at hlin'
            exact D.vertex_notMem_openSeg
              (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b₁))
              (Sum.inr b₀)
              ((onOpenSeg_iff _ _ _).mpr ⟨t,
                ⟨by nlinarith only [hlin', h1n, hs1_vb1],
                 by nlinarith only [hlin', h1n, hs1_vb1]⟩,
                by rw [segPt_eq, ← ht]; ring⟩)
          have : 0 ≤ cross2 (vb1 - va) (vb0 - va) := by
            by_contra hneg; push Not at hneg
            have h1 : cross2 (vb1 - va) ((-1 : ℂ) - va) ≤ 0 := by nlinarith only [hsame, hneg]
            nlinarith only [hlin, hp1_b1, h1, hneg, hL0inv.1, hL0inv.2]
          exact lt_of_le_of_ne this hneb0.symm
      · push Not at h2n; exfalso
        have hva_le_p1 : va.im ≤ p₁.im := by
          have hs1' : (p₁.re + 1) * va.im ≤ p₁.im * (va.re + 1) := by
            have h1 : s1 = L₀ * ((p₁.re + 1) * va.im - p₁.im * (va.re + 1)) := by
              simp only [s1, hb0, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
                Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
                Complex.one_re, Complex.one_im, neg_zero, zero_mul, sub_zero, add_zero]; ring
            nlinarith only [h1, h1p, hL₀]
          have hs2' : (1 - p₁.re) * va.im ≤ p₁.im * (1 - va.re) := by
            have h2 : s2 = L₁ * (p₁.im * (1 - va.re) - (1 - p₁.re) * va.im) := by
              simp only [s2, hb1, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
                Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
                zero_mul, sub_zero, add_zero]; ring
            nlinarith only [h2, h2n, hL₁]
          linarith
        have hs2_s2 : cross2 (vb1 - (1 : ℂ)) (s₂ - (1 : ℂ)) < 0 := by
          rw [cross2_eq]
          simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hs2_im,
            sub_zero]
          nlinarith only [hb1_im, hx2_gt]
        set u := s2 / (s2 - cross2 (vb1 - (1 : ℂ)) (s₂ - (1 : ℂ)))
        have hu : u ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨div_nonneg h2n (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
        set w := segPt va s₂ u
        have hw_line : cross2 (vb1 - (1 : ℂ)) (w - (1 : ℂ)) = 0 := by
          have hlin : cross2 (vb1 - (1 : ℂ)) (w - (1 : ℂ)) =
              (1 - u) * s2 + u * cross2 (vb1 - (1 : ℂ)) (s₂ - (1 : ℂ)) := by
            simp only [w, s2, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
              Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
          rw [hlin]; simp only [u]
          field_simp [(by linarith : s2 - cross2 (vb1 - (1 : ℂ)) (s₂ - (1 : ℂ)) ≠ 0)]; ring
        have hne_b1 : vb1 - (1 : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (fun h => by rw [← ha1] at h; cases D.vertex_injective h)
        obtain ⟨v, hv⟩ := exists_smul_eq_of_cross2_eq_zero hne_b1 hw_line
        have hw_im : 0 < w.im ∧ w.im < vb1.im := by
          have h1 : w.im = (1 - u) * va.im := by
            simp only [w, segPt_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, hs2_im, zero_sub,
              zero_mul, add_zero]; ring
          have hp1_lt_b1 : p₁.im < vb1.im := by
            simp only [vb1, hb1, Complex.add_im, Complex.one_im, zero_add, Complex.real_smul,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, sub_zero,
              zero_mul, add_zero]
            nlinarith only [hL₁, hp1y]
          exact ⟨by rw [h1]; exact mul_pos (by linarith [hu.2]) ha_im,
            by rw [h1]; nlinarith only [hu.1, ha_im, hva_le_p1, hp1_lt_b1]⟩
        have hv_oo : v ∈ Set.Ioo (0 : ℝ) 1 := by
          have him := congrArg Complex.im hv
          simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
          exact ⟨by nlinarith only [him, hw_im.1, hb1_im],
            by nlinarith only [him, hw_im.2, hb1_im]⟩
        rcases eq_or_lt_of_le hu.1 with hu0 | hup
        · have hwa : w = va := by simp only [w, ← hu0, segPt_zero]
          exact D.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a₁) (Sum.inr b₁))
            (Sum.inl a)
            ((onOpenSeg_iff _ _ _).mpr ⟨v, hv_oo, by rw [ha1, segPt_eq, ← hv, hwa]; ring⟩)
        · exact hno a₁ b₂ b₁ (by simp) (by simp) (by simp) hb21
            ((segProperCrosses_iff _ _ _ _).mpr
              ⟨u * τ₂, ⟨mul_pos hup hτ₂.1, by nlinarith only [hu.1, hu.2, hτ₂.1, hτ₂.2]⟩, v, hv_oo,
               by rw [ha1]
                  have hw1 : segPt va vb2 (u * τ₂) = w := by
                    simp only [w, s₂, segPt_eq, Complex.real_smul]; push_cast; ring
                  rw [hw1, segPt_eq, ← hv]; ring⟩)
  exact (allSixCrossPos_iff _ _ _ _).mpr ⟨hc_31, hc_30, hc_32, hc_10, hc_12, hc_02⟩

private theorem bipartite_outer_top {A B : Type*}
    {D₁ : StraightLineDrawing (completeBipartiteGraph A B)}
    {a₀' a₁' a : A} {b₀' b₁' b₂' b₃' : B} {q₁ q₂ : ℂ} {K₀ K₁ K₂ K₃ : ℝ}
    (ha0' : a ≠ a₀') (ha1' : a ≠ a₁')
    (h0 : D₁.vertex (Sum.inl a₀') = (-1 : ℂ)) (h1 : D₁.vertex (Sum.inl a₁') = (1 : ℂ))
    (hq1y : 0 < q₁.im) (hq2y : q₂.im < 0)
    (hq1x : -1 < q₁.re ∧ q₁.re < 1) (hq2x : -1 < q₂.re ∧ q₂.re < 1)
    (hK0 : 1 < K₀) (hK1 : 1 < K₁) (hK2 : 1 < K₂) (hK3 : 1 < K₃)
    (hqb0 : D₁.vertex (Sum.inr b₀') = (-1 : ℂ) + K₀ • (q₁ - (-1 : ℂ)))
    (hqb1 : D₁.vertex (Sum.inr b₁') = (1 : ℂ) + K₁ • (q₁ - (1 : ℂ)))
    (hqb2 : D₁.vertex (Sum.inr b₂') = (-1 : ℂ) + K₂ • (q₂ - (-1 : ℂ)))
    (hqb3 : D₁.vertex (Sum.inr b₃') = (1 : ℂ) + K₃ • (q₂ - (1 : ℂ)))
    (hno1 : ∀ (x : A) (y y' : B), x ∈ ({a₀', a₁'} : Set A) → y ∈ ({b₀', b₁', b₂', b₃'} : Set B) →
      y' ∈ ({b₀', b₁', b₂', b₃'} : Set B) → y ≠ y' →
      ¬ SegProperCrosses (D₁.vertex (Sum.inl a)) (D₁.vertex (Sum.inr y))
        (D₁.vertex (Sum.inl x)) (D₁.vertex (Sum.inr y')))
    (him1 : 0 ≤ (D₁.vertex (Sum.inl a)).im) :
    AllSixCrossPos (D₁.vertex (Sum.inr b₂') - D₁.vertex (Sum.inl a))
      (D₁.vertex (Sum.inr b₃') - D₁.vertex (Sum.inl a))
      (D₁.vertex (Sum.inr b₁') - D₁.vertex (Sum.inl a))
      (D₁.vertex (Sum.inr b₀') - D₁.vertex (Sum.inl a)) ∨
    AllSixCrossPos (D₁.vertex (Sum.inr b₃') - D₁.vertex (Sum.inl a))
      (D₁.vertex (Sum.inr b₁') - D₁.vertex (Sum.inl a))
      (D₁.vertex (Sum.inr b₀') - D₁.vertex (Sum.inl a))
      (D₁.vertex (Sum.inr b₂') - D₁.vertex (Sum.inl a)) ∨
    AllSixCrossPos (D₁.vertex (Sum.inr b₁') - D₁.vertex (Sum.inl a))
      (D₁.vertex (Sum.inr b₀') - D₁.vertex (Sum.inl a))
      (D₁.vertex (Sum.inr b₂') - D₁.vertex (Sum.inl a))
      (D₁.vertex (Sum.inr b₃') - D₁.vertex (Sum.inl a)) := by
  set va1 := D₁.vertex (Sum.inl a)
  set w2 := D₁.vertex (Sum.inr b₂'); set w3 := D₁.vertex (Sum.inr b₃')
  have hw2_im : w2.im < 0 := by simp [w2, hqb2, Complex.real_smul]; nlinarith
  have hw3_im : w3.im < 0 := by simp [w3, hqb3, Complex.real_smul]; nlinarith
  have hw2_re : -1 < w2.re := by simp [w2, hqb2, Complex.real_smul]; nlinarith
  have hw3_re : w3.re < 1 := by simp [w3, hqb3, Complex.real_smul]; nlinarith
  have hb23' : b₂' ≠ b₃' := by
    intro h; have heq : w2 = w3 := congrArg (fun b => D₁.vertex (Sum.inr b)) h
    have hc : cross2 (w3 - (1 : ℂ)) (w2 - (1 : ℂ)) = 0 := by rw [heq, cross2_self]
    have hpos : 0 < cross2 (w3 - (1 : ℂ)) (w2 - (1 : ℂ)) := by
      have h2a1 : w2 - (1 : ℂ) = (1 - K₂) • ((-1 : ℂ) - (1 : ℂ)) + K₂ • (q₂ - (1 : ℂ)) := by
        rw [hqb2]; simp only [Complex.real_smul]; push_cast; ring
      have h3a1 : w3 - (1 : ℂ) = K₃ • (q₂ - (1 : ℂ)) := by rw [hqb3]; ring
      rw [h3a1, h2a1, cross2_add_right, cross2_smul_left, cross2_smul_left,
        cross2_smul_right, cross2_smul_right, cross2_self, mul_zero, mul_zero, add_zero, cross2_eq]
      simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
        Complex.one_im, neg_zero, sub_zero]
      nlinarith only [mul_pos (by linarith : 0 < K₃) (by linarith : 0 < K₂ - 1), hq2y]
    linarith
  set τ₂ := va1.im / (va1.im - w2.im)
  set τ₃ := va1.im / (va1.im - w3.im)
  have hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg him1 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hτ₃ : τ₃ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg him1 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hτ₂_lt : τ₂ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hτ₃_lt : τ₃ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set x₂ := (segPt va1 w2 τ₂).re; set x₃ := (segPt va1 w3 τ₃).re
  have hs2_im : (segPt va1 w2 τ₂).im = 0 := by
    rw [segPt_eq]; simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero, τ₂]
    field_simp [(by linarith : va1.im - w2.im ≠ 0)]; ring
  have hs3_im : (segPt va1 w3 τ₃).im = 0 := by
    rw [segPt_eq]; simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, zero_mul, add_zero, τ₃]
    field_simp [(by linarith : va1.im - w3.im ≠ 0)]; ring
  have hx2_out : x₂ < -1 ∨ 1 < x₂ := by
    by_contra hmem; push Not at hmem
    rcases eq_or_lt_of_le hmem.1 with heq | hgt
    · rcases eq_or_lt_of_le him1 with h0' | hp'
      · have hτ0 : τ₂ = 0 := by simp [τ₂, ← h0']
        simp only [x₂, hτ0, segPt_zero] at heq
        exact ha0' (Sum.inl.inj (D₁.vertex_injective
          (Complex.ext (by rw [h0]; simpa using heq.symm) (by rw [h0]; simpa using h0'.symm))))
      · exact D₁.vertex_notMem_openSeg
          (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b₂'))
          (Sum.inl a₀')
          ((onOpenSeg_iff _ _ _).mpr ⟨τ₂, ⟨div_pos hp' (by linarith), hτ₂_lt⟩,
            Complex.ext (by rw [h0]; simpa using heq.symm) (by rw [h0]; simpa using hs2_im)⟩)
    · rcases eq_or_lt_of_le hmem.2 with heq | hlt
      · rcases eq_or_lt_of_le him1 with h0' | hp'
        · have hτ0 : τ₂ = 0 := by simp [τ₂, ← h0']
          simp only [x₂, hτ0, segPt_zero] at heq
          exact ha1' (Sum.inl.inj (D₁.vertex_injective
            (Complex.ext (by rw [h1]; simpa using heq) (by rw [h1]; simpa using h0'.symm))))
        · exact D₁.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b₂'))
            (Sum.inl a₁')
            ((onOpenSeg_iff _ _ _).mpr ⟨τ₂, ⟨div_pos hp' (by linarith), hτ₂_lt⟩,
              Complex.ext (by rw [h1]; simpa using heq) (by rw [h1]; simpa using hs2_im)⟩)
      · have hs2_neg : cross2 (w3 - (1 : ℂ)) (segPt va1 w2 τ₂ - (1 : ℂ)) < 0 := by
          rw [cross2_eq]
          simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hs2_im,
            sub_zero]
          nlinarith only [hw3_im, hlt]
        have hw2_pos : 0 < cross2 (w3 - (1 : ℂ)) (w2 - (1 : ℂ)) := by
          have h2a1 : w2 - (1 : ℂ) = (1 - K₂) • ((-1 : ℂ) - (1 : ℂ)) + K₂ • (q₂ - (1 : ℂ)) := by
            rw [hqb2]; simp only [Complex.real_smul]; push_cast; ring
          have h3a1 : w3 - (1 : ℂ) = K₃ • (q₂ - (1 : ℂ)) := by rw [hqb3]; ring
          rw [h3a1, h2a1, cross2_add_right, cross2_smul_left, cross2_smul_left,
            cross2_smul_right, cross2_smul_right, cross2_self, mul_zero, mul_zero, add_zero,
            cross2_eq]
          simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
            Complex.one_im, neg_zero, sub_zero]
          nlinarith only [mul_pos (by linarith : 0 < K₃) (by linarith : 0 < K₂ - 1), hq2y]
        set g1 := cross2 (w3 - (1 : ℂ)) (segPt va1 w2 τ₂ - (1 : ℂ))
        set g2 := cross2 (w3 - (1 : ℂ)) (w2 - (1 : ℂ))
        set α := (-g1) / (g2 - g1)
        have hα : α ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
        set c := segPt (segPt va1 w2 τ₂) w2 α
        have hc_line : cross2 (w3 - (1 : ℂ)) (c - (1 : ℂ)) = 0 := by
          have hlin : cross2 (w3 - (1 : ℂ)) (c - (1 : ℂ)) = (1 - α) * g1 + α * g2 := by
            simp only [c, g1, g2, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im,
              Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
          rw [hlin]; simp only [α]; field_simp [(by linarith : g2 - g1 ≠ 0)]; ring
        have hne_w3 : w3 - (1 : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (fun h => by rw [← h1] at h; cases D₁.vertex_injective h)
        obtain ⟨v, hv⟩ := exists_smul_eq_of_cross2_eq_zero hne_w3 hc_line
        have hc_im_neg : c.im < 0 := by
          have h := segPt_im (segPt va1 w2 τ₂) w2 α
          change c.im = _ at h; rw [hs2_im] at h; nlinarith only [h, hα.1, hw2_im]
        have hc_im_gt : w3.im < c.im := by
          have hcq : 0 < cross2 (w2 - (-1 : ℂ)) (c - (-1 : ℂ)) := by
            have hs2_a0 : 0 < cross2 (w2 - (-1 : ℂ)) (segPt va1 w2 τ₂ - (-1 : ℂ)) := by
              rw [cross2_eq]
              simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re,
                Complex.one_im, hs2_im, add_zero]
              have hgt' : -1 < (segPt va1 w2 τ₂).re := hgt
              nlinarith only [hw2_im, hgt']
            have hlin : cross2 (w2 - (-1 : ℂ)) (c - (-1 : ℂ)) =
                (1 - α) * cross2 (w2 - (-1 : ℂ)) (segPt va1 w2 τ₂ - (-1 : ℂ)) := by
              simp only [c, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
                Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
            rw [hlin]; exact mul_pos (by linarith [hα.2]) hs2_a0
          have hv_lt : v < K₃⁻¹ := by
            have h1' : cross2 (w2 - (-1 : ℂ)) (c - (-1 : ℂ)) =
                (1 - v * K₃) * cross2 (w2 - (-1 : ℂ)) ((1 : ℂ) - (-1 : ℂ)) := by
              have hc' : c = (1 : ℂ) + (v * K₃) • (q₂ - (1 : ℂ)) := by
                have := eq_add_of_sub_eq' hv; rw [this, hqb3, add_sub_cancel_left, smul_smul]
              have hw2' : w2 - (-1 : ℂ) = K₂ • (q₂ - (-1 : ℂ)) := by rw [hqb2]; ring
              rw [hc', hw2']; simp only [cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
                Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
                Complex.one_re, Complex.one_im, neg_zero, zero_mul, sub_zero, add_zero]; ring
            have ha1_pos : 0 < cross2 (w2 - (-1 : ℂ)) ((1 : ℂ) - (-1 : ℂ)) := by
              rw [cross2_eq]
              simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re,
                Complex.one_im, add_zero]
              nlinarith only [hw2_im]
            have hvk : v * K₃ < 1 := by nlinarith only [h1', hcq, ha1_pos]
            rw [inv_eq_one_div]; exact (lt_div_iff₀ (by linarith)).mpr hvk
          have him := congrArg Complex.im hv
          simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
          have hv1 : v < 1 := lt_trans hv_lt (inv_lt_one_of_one_lt₀ hK3)
          nlinarith only [him, hv1, hw3_im]
        have hv_oo : v ∈ Set.Ioo (0 : ℝ) 1 := by
          have him := congrArg Complex.im hv
          simp only [Complex.sub_im, Complex.one_im, sub_zero, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
          exact ⟨by nlinarith only [him, hc_im_neg, hw3_im],
            by nlinarith only [him, hc_im_gt, hw3_im]⟩
        exact hno1 a₁' b₂' b₃' (by simp) (by simp) (by simp) hb23'
          ((segProperCrosses_iff _ _ _ _).mpr
            ⟨τ₂ + α * (1 - τ₂), ⟨by nlinarith only [hτ₂.1, hτ₂_lt, hα.1],
              by nlinarith only [hτ₂.1, hτ₂_lt, hα.1, hα.2]⟩, v, hv_oo,
             by rw [h1]
                have hc1 : segPt va1 w2 (τ₂ + α * (1 - τ₂)) = c := by
                  simp only [c, segPt_eq, Complex.real_smul]; push_cast; ring
                rw [hc1, segPt_eq, ← hv]; ring⟩)
  have hx3_out : x₃ < -1 ∨ 1 < x₃ := by
    by_contra hmem; push Not at hmem
    rcases eq_or_lt_of_le hmem.1 with heq | hgt
    · rcases eq_or_lt_of_le him1 with h0' | hp'
      · have hτ0 : τ₃ = 0 := by simp [τ₃, ← h0']
        simp only [x₃, hτ0, segPt_zero] at heq
        exact ha0' (Sum.inl.inj (D₁.vertex_injective
          (Complex.ext (by rw [h0]; simpa using heq.symm) (by rw [h0]; simpa using h0'.symm))))
      · exact D₁.vertex_notMem_openSeg
          (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b₃'))
          (Sum.inl a₀')
          ((onOpenSeg_iff _ _ _).mpr ⟨τ₃, ⟨div_pos hp' (by linarith), hτ₃_lt⟩,
            Complex.ext (by rw [h0]; simpa using heq.symm) (by rw [h0]; simpa using hs3_im)⟩)
    · rcases eq_or_lt_of_le hmem.2 with heq | hlt
      · rcases eq_or_lt_of_le him1 with h0' | hp'
        · have hτ0 : τ₃ = 0 := by simp [τ₃, ← h0']
          simp only [x₃, hτ0, segPt_zero] at heq
          exact ha1' (Sum.inl.inj (D₁.vertex_injective
            (Complex.ext (by rw [h1]; simpa using heq) (by rw [h1]; simpa using h0'.symm))))
        · exact D₁.vertex_notMem_openSeg
            (Or.inl ⟨rfl, rfl⟩ : (completeBipartiteGraph A B).Adj (Sum.inl a) (Sum.inr b₃'))
            (Sum.inl a₁')
            ((onOpenSeg_iff _ _ _).mpr ⟨τ₃, ⟨div_pos hp' (by linarith), hτ₃_lt⟩,
              Complex.ext (by rw [h1]; simpa using heq) (by rw [h1]; simpa using hs3_im)⟩)
      · have hs3_pos : 0 < cross2 (w2 - (-1 : ℂ)) (segPt va1 w3 τ₃ - (-1 : ℂ)) := by
          rw [cross2_eq]
          simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re,
            Complex.one_im, hs3_im, add_zero]
          have hgt' : -1 < (segPt va1 w3 τ₃).re := hgt
          nlinarith only [hw2_im, hgt']
        have hw3_neg : cross2 (w2 - (-1 : ℂ)) (w3 - (-1 : ℂ)) < 0 := by
          have h3a0 : w3 - (-1 : ℂ) = (1 - K₃) • ((1 : ℂ) - (-1 : ℂ)) + K₃ • (q₂ - (-1 : ℂ)) := by
            rw [hqb3]; simp only [Complex.real_smul]; push_cast; ring
          have h2a0 : w2 - (-1 : ℂ) = K₂ • (q₂ - (-1 : ℂ)) := by rw [hqb2]; ring
          rw [h2a0, h3a0, cross2_add_right, cross2_smul_left, cross2_smul_left,
            cross2_smul_right, cross2_smul_right, cross2_self, mul_zero, mul_zero, add_zero,
            cross2_eq]
          simp only [sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
            add_zero]
          nlinarith only [mul_pos (by linarith : 0 < K₂) (by linarith : 0 < K₃ - 1), hq2y]
        set g1 := cross2 (w2 - (-1 : ℂ)) (segPt va1 w3 τ₃ - (-1 : ℂ))
        set g2 := cross2 (w2 - (-1 : ℂ)) (w3 - (-1 : ℂ))
        set α := g1 / (g1 - g2)
        have hα : α ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos hs3_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
        set c := segPt (segPt va1 w3 τ₃) w3 α
        have hc_line : cross2 (w2 - (-1 : ℂ)) (c - (-1 : ℂ)) = 0 := by
          have hlin : cross2 (w2 - (-1 : ℂ)) (c - (-1 : ℂ)) = (1 - α) * g1 + α * g2 := by
            simp only [c, g1, g2, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im,
              Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
          rw [hlin]; simp only [α]; field_simp [(by linarith : g1 - g2 ≠ 0)]; ring
        have hne_w2 : w2 - (-1 : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (fun h => by rw [← h0] at h; cases D₁.vertex_injective h)
        obtain ⟨v, hv⟩ := exists_smul_eq_of_cross2_eq_zero hne_w2 hc_line
        have hc_im_neg : c.im < 0 := by
          have h := segPt_im (segPt va1 w3 τ₃) w3 α
          change c.im = _ at h; rw [hs3_im] at h; nlinarith only [h, hα.1, hw3_im]
        have hc_im_gt : w2.im < c.im := by
          have hcq : cross2 (w3 - (1 : ℂ)) (c - (1 : ℂ)) < 0 := by
            have hs3_a1 : cross2 (w3 - (1 : ℂ)) (segPt va1 w3 τ₃ - (1 : ℂ)) < 0 := by
              rw [cross2_eq]
              simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hs3_im,
                sub_zero]
              have hlt' : (segPt va1 w3 τ₃).re < 1 := hlt
              nlinarith only [hw3_im, hlt']
            have hlin : cross2 (w3 - (1 : ℂ)) (c - (1 : ℂ)) =
                (1 - α) * cross2 (w3 - (1 : ℂ)) (segPt va1 w3 τ₃ - (1 : ℂ)) := by
              simp only [c, segPt_eq, cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
                Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
            rw [hlin]; exact mul_neg_of_pos_of_neg (by linarith [hα.2]) hs3_a1
          have hv_lt : v < K₂⁻¹ := by
            have h1' : cross2 (w3 - (1 : ℂ)) (c - (1 : ℂ)) =
                (1 - v * K₂) * cross2 (w3 - (1 : ℂ)) ((-1 : ℂ) - (1 : ℂ)) := by
              have hc' : c = (-1 : ℂ) + (v * K₂) • (q₂ - (-1 : ℂ)) := by
                have := eq_add_of_sub_eq' hv; rw [this, hqb2, add_sub_cancel_left, smul_smul]
              have hw3' : w3 - (1 : ℂ) = K₃ • (q₂ - (1 : ℂ)) := by rw [hqb3]; ring
              rw [hc', hw3']; simp only [cross2_eq, Complex.add_re, Complex.add_im, Complex.sub_re,
                Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
                Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
                Complex.one_re, Complex.one_im, neg_zero, zero_mul, sub_zero, add_zero]; ring
            have ha0_neg : cross2 (w3 - (1 : ℂ)) ((-1 : ℂ) - (1 : ℂ)) < 0 := by
              rw [cross2_eq]
              simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
                Complex.one_re, Complex.one_im, neg_zero, sub_zero]
              nlinarith only [hw3_im]
            have hvk : v * K₂ < 1 := by nlinarith only [h1', hcq, ha0_neg]
            rw [inv_eq_one_div]; exact (lt_div_iff₀ (by linarith)).mpr hvk
          have him := congrArg Complex.im hv
          simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, sub_zero,
            Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero] at him
          have hv1 : v < 1 := lt_trans hv_lt (inv_lt_one_of_one_lt₀ hK2)
          nlinarith only [him, hv1, hw2_im]
        have hv_oo : v ∈ Set.Ioo (0 : ℝ) 1 := by
          have him := congrArg Complex.im hv
          simp only [Complex.sub_im, Complex.neg_im, Complex.one_im, neg_zero, sub_zero,
            Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero] at him
          exact ⟨by nlinarith only [him, hc_im_neg, hw2_im],
            by nlinarith only [him, hc_im_gt, hw2_im]⟩
        exact hno1 a₀' b₃' b₂' (by simp) (by simp) (by simp) hb23'.symm
          ((segProperCrosses_iff _ _ _ _).mpr
            ⟨τ₃ + α * (1 - τ₃), ⟨by nlinarith only [hτ₃.1, hτ₃_lt, hα.1],
              by nlinarith only [hτ₃.1, hτ₃_lt, hα.1, hα.2]⟩, v, hv_oo,
             by rw [h0]
                have hc1 : segPt va1 w3 (τ₃ + α * (1 - τ₃)) = c := by
                  simp only [c, segPt_eq, Complex.real_smul]; push_cast; ring
                rw [hc1, segPt_eq, ← hv]; ring⟩)
  rcases hx2_out with hx2l | hx2r <;> rcases hx3_out with hx3l | hx3r
  · exact Or.inl (bipartite_outer_order_L h0 h1 hq1y hq2y hq1x hq2x hK0 hK1 hK2 hK3
      hqb0 hqb1 hqb2 hqb3 hno1 him1 hτ₂ hτ₃ hs2_im hs3_im hx2l hx3l)
  · exfalso
    have hre2 : x₂ = (1 - τ₂) * va1.re + τ₂ * w2.re := by
      simp only [x₂, segPt_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]; ring
    have hre3 : x₃ = (1 - τ₃) * va1.re + τ₃ * w3.re := by
      simp only [x₃, segPt_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]; ring
    have hlt : va1.re < -1 := by nlinarith [hτ₂.1, hτ₂_lt, hw2_re]
    have hgt : 1 < va1.re := by nlinarith [hτ₃.1, hτ₃_lt, hw3_re]
    linarith
  · have him_pos : 0 < va1.im := by
      rcases eq_or_lt_of_le him1 with h0' | hp'
      · have hτ20 : τ₂ = 0 := by simp [τ₂, ← h0']
        have hτ30 : τ₃ = 0 := by simp [τ₃, ← h0']
        have : x₂ = x₃ := by simp only [x₂, x₃, hτ20, hτ30, segPt_zero]
        linarith
      · exact hp'
    exact Or.inr (Or.inl (bipartite_outer_order_T h0 h1 hq1y hq2y hK0 hK1 hK2 hK3
      hqb0 hqb1 hqb2 hqb3 hno1 him_pos ⟨div_pos him_pos (by linarith), hτ₂_lt⟩
      ⟨div_pos him_pos (by linarith), hτ₃_lt⟩ hs2_im hs3_im hx2r hx3l))
  · let reflY : PlanarSim := ⟨-1, 0, by norm_num⟩
    let D₂ := D₁.conj.mapSim reflY
    have hD2_v : ∀ x, D₂.vertex x = -(starRingEnd ℂ (D₁.vertex x)) := fun x => by
      simp [D₂, StraightLineDrawing.mapSim_vertex, StraightLineDrawing.conj_vertex,
        PlanarSim.apply_eq, reflY]
    have hD2_re : ∀ x, (D₂.vertex x).re = -(D₁.vertex x).re := fun x => by rw [hD2_v]; simp
    have hD2_im : ∀ x, (D₂.vertex x).im = (D₁.vertex x).im := fun x => by rw [hD2_v]; simp
    have hcr_neg : ∀ u v : ℂ,
        cross2 (-(starRingEnd ℂ u)) (-(starRingEnd ℂ v)) = -cross2 u v := fun u v => by
      rw [cross2_eq, cross2_eq]; simp; ring
    have hL_res := bipartite_outer_order_L (D := D₂) (a₀ := a₁') (a₁ := a₀') (a := a)
      (b₀ := b₁') (b₁ := b₀') (b₂ := b₃') (b₃ := b₂')
      (p₁ := -(starRingEnd ℂ q₁)) (p₂ := -(starRingEnd ℂ q₂))
      (L₀ := K₁) (L₁ := K₀) (L₂ := K₃) (L₃ := K₂)
      (by rw [hD2_v, h1]; simp) (by rw [hD2_v, h0]; simp)
      (by simp only [Complex.neg_im, Complex.conj_im, neg_neg]; exact hq1y)
      (by simp only [Complex.neg_im, Complex.conj_im, neg_neg]; exact hq2y)
      (by simp only [Complex.neg_re, Complex.conj_re]
          exact ⟨by linarith [hq1x.2], by linarith [hq1x.1]⟩)
      (by simp only [Complex.neg_re, Complex.conj_re]
          exact ⟨by linarith [hq2x.2], by linarith [hq2x.1]⟩)
      hK1 hK0 hK3 hK2
      (by rw [hD2_v, hqb1]; apply Complex.ext <;> simp [Complex.real_smul]; ring)
      (by rw [hD2_v, hqb0]; apply Complex.ext <;> simp [Complex.real_smul]; ring)
      (by rw [hD2_v]; change -(starRingEnd ℂ) w3 = _; rw [hqb3]; apply Complex.ext <;>
            simp [Complex.real_smul]; ring)
      (by rw [hD2_v]; change -(starRingEnd ℂ) w2 = _; rw [hqb2]; apply Complex.ext <;>
            simp [Complex.real_smul]; ring)
      (by intro x y y' hx hy hy' hne hcr
          have hcr1 : SegProperCrosses (D₁.vertex (Sum.inl a)) (D₁.vertex (Sum.inr y))
              (D₁.vertex (Sum.inl x)) (D₁.vertex (Sum.inr y')) := by
            simp only [D₂, StraightLineDrawing.mapSim_vertex,
              StraightLineDrawing.conj_vertex] at hcr
            exact segProperCrosses_conj_iff.mp (reflY.segProperCrosses_iff.mp hcr)
          exact hno1 x y y' (by rcases hx with rfl | rfl <;> simp)
            (by rcases hy with rfl | rfl | rfl | rfl <;> simp)
            (by rcases hy' with rfl | rfl | rfl | rfl <;> simp) hne hcr1)
      (by rw [hD2_im]; exact him1) hτ₃ hτ₂
      (by rw [segPt_im, hD2_im, hD2_im]; simpa only [segPt_im] using hs3_im)
      (by rw [segPt_im, hD2_im, hD2_im]; simpa only [segPt_im] using hs2_im)
      (by rw [segPt_re, hD2_re, hD2_re]
          have : x₃ = va1.re + τ₃ * (w3.re - va1.re) := segPt_re va1 w3 τ₃
          linarith)
      (by rw [segPt_re, hD2_re, hD2_re]
          have : x₂ = va1.re + τ₂ * (w2.re - va1.re) := segPt_re va1 w2 τ₂
          linarith)
    have hrev : ∀ u v : A ⊕ B,
        0 < cross2 (D₂.vertex u - D₂.vertex (Sum.inl a)) (D₂.vertex v - D₂.vertex (Sum.inl a)) →
        0 < cross2 (D₁.vertex v - D₁.vertex (Sum.inl a)) (D₁.vertex u - D₁.vertex (Sum.inl a)) := by
      intro u v h
      rw [hD2_v, hD2_v, hD2_v] at h
      have h1' : -(starRingEnd ℂ (D₁.vertex u)) - -(starRingEnd ℂ (D₁.vertex (Sum.inl a))) =
          -(starRingEnd ℂ (D₁.vertex u - D₁.vertex (Sum.inl a))) := by rw [map_sub]; ring
      have h2' : -(starRingEnd ℂ (D₁.vertex v)) - -(starRingEnd ℂ (D₁.vertex (Sum.inl a))) =
          -(starRingEnd ℂ (D₁.vertex v - D₁.vertex (Sum.inl a))) := by rw [map_sub]; ring
      rw [h1', h2', hcr_neg, cross2_antisymm] at h; linarith
    have hL := (allSixCrossPos_iff _ _ _ _).mp hL_res
    exact Or.inr (Or.inr ((allSixCrossPos_iff _ _ _ _).mpr
      ⟨hrev _ _ hL.2.2.2.2.2, hrev _ _ hL.2.2.2.2.1,
       hrev _ _ hL.2.2.1, hrev _ _ hL.2.2.2.1, hrev _ _ hL.2.1, hrev _ _ hL.1⟩))

/-- Full Outer-Vertex Ordering Theorem: given two crossings `(a₀, b₀) ⊥ (a₁, b₁)` at `p₁` (`+` side
of `a₀ → a₁`) and `(a₀, b₂) ⊥ (a₁, b₃)` at `p₂` (`-` side of `a₀ → a₁`), any `a ∈ A \ {a₀, a₁}`
whose four edges to `{b₀, b₁, b₂, b₃}` do not cross any edge of `{a₀, a₁} × {b₀, b₁, b₂, b₃}` sees
all six pairwise cross-products of one of the four cyclic shifts of `(b₀, b₂, b₃, b₁)` strictly
positive. -/
theorem bipartite_outer_vertex_order {A B : Type*}
    {D : StraightLineDrawing (completeBipartiteGraph A B)} (hD : D.IsRAC)
    {a₀ a₁ a : A} {b₀ b₁ b₂ b₃ : B} (ha01 : a₀ ≠ a₁) (haa0 : a ≠ a₀) (haa1 : a ≠ a₁)
    {s₁ t₁ s₂ t₂ : ℝ} (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1) (ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hp₁ : segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₀)) s₁ =
      segPt (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₁)) t₁)
    (hp₂ : segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₂)) s₂ =
      segPt (D.vertex (Sum.inl a₁)) (D.vertex (Sum.inr b₃)) t₂)
    (hside₁ : 0 < cross2 (D.vertex (Sum.inl a₁) - D.vertex (Sum.inl a₀))
      (segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₀)) s₁ - D.vertex (Sum.inl a₀)))
    (hside₂ : cross2 (D.vertex (Sum.inl a₁) - D.vertex (Sum.inl a₀))
      (segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₂)) s₂ - D.vertex (Sum.inl a₀)) < 0)
    (hno : ∀ (x : A) (y y' : B), x ∈ ({a₀, a₁} : Set A) → y ∈ ({b₀, b₁, b₂, b₃} : Set B) →
      y' ∈ ({b₀, b₁, b₂, b₃} : Set B) → y ≠ y' →
      ¬ SegProperCrosses (D.vertex (Sum.inl a)) (D.vertex (Sum.inr y))
        (D.vertex (Sum.inl x)) (D.vertex (Sum.inr y'))) :
    let v0 := D.vertex (Sum.inr b₀) - D.vertex (Sum.inl a)
    let v2 := D.vertex (Sum.inr b₂) - D.vertex (Sum.inl a)
    let v3 := D.vertex (Sum.inr b₃) - D.vertex (Sum.inl a)
    let v1 := D.vertex (Sum.inr b₁) - D.vertex (Sum.inl a)
    AllSixCrossPos v0 v2 v3 v1 ∨ AllSixCrossPos v2 v3 v1 v0 ∨
    AllSixCrossPos v3 v1 v0 v2 ∨ AllSixCrossPos v1 v0 v2 v3 := by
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
  have hp1y : 0 < p₁.im := by
    have hmul : cross2 (D'.vertex (Sum.inl a₁) - D'.vertex (Sum.inl a₀))
        (p₁ - D'.vertex (Sum.inl a₀)) =
        Complex.normSq φ.scale * cross2 (D.vertex (Sum.inl a₁) - D.vertex (Sum.inl a₀))
          (segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₀)) s₁ - D.vertex (Sum.inl a₀)) := by
      simp only [p₁, D', StraightLineDrawing.mapSim_vertex]
      rw [← φ.apply_segPt, φ.apply_sub, φ.apply_sub, PlanarSim.cross2_mul, dot2_self_eq_normSq]
    rw [ha0, ha1, cross2_eq] at hmul; simp at hmul; nlinarith only [hmul, hns, hside₁]
  have hp2y : p₂.im < 0 := by
    have hmul : cross2 (D'.vertex (Sum.inl a₁) - D'.vertex (Sum.inl a₀))
        (p₂ - D'.vertex (Sum.inl a₀)) =
        Complex.normSq φ.scale * cross2 (D.vertex (Sum.inl a₁) - D.vertex (Sum.inl a₀))
          (segPt (D.vertex (Sum.inl a₀)) (D.vertex (Sum.inr b₂)) s₂ - D.vertex (Sum.inl a₀)) := by
      simp only [p₂, D', StraightLineDrawing.mapSim_vertex]
      rw [← φ.apply_segPt, φ.apply_sub, φ.apply_sub, PlanarSim.cross2_mul, dot2_self_eq_normSq]
    rw [ha0, ha1, cross2_eq] at hmul; simp at hmul; nlinarith only [hmul, hns, hside₂]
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
  have hb0 : D'.vertex (Sum.inr b₀) = (-1 : ℂ) + L₀ • (p₁ - (-1 : ℂ)) := by
    have : D'.vertex (Sum.inr b₀) - (-1 : ℂ) = L₀ • (p₁ - (-1 : ℂ)) := by
      simp only [p₁, segPt_eq, ha0, L₀, smul_smul, add_sub_cancel_left]
      rw [inv_mul_cancel₀ hs₁.1.ne', one_smul]
    exact eq_add_of_sub_eq' this
  have hb1 : D'.vertex (Sum.inr b₁) = (1 : ℂ) + L₁ • (p₁ - (1 : ℂ)) := by
    have : D'.vertex (Sum.inr b₁) - (1 : ℂ) = L₁ • (p₁ - (1 : ℂ)) := by
      have := hp₁'; simp only [segPt_eq, ha1] at this
      rw [this, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht₁.1.ne', one_smul]
    exact eq_add_of_sub_eq' this
  have hb2 : D'.vertex (Sum.inr b₂) = (-1 : ℂ) + L₂ • (p₂ - (-1 : ℂ)) := by
    have : D'.vertex (Sum.inr b₂) - (-1 : ℂ) = L₂ • (p₂ - (-1 : ℂ)) := by
      simp only [p₂, segPt_eq, ha0, L₂, smul_smul, add_sub_cancel_left]
      rw [inv_mul_cancel₀ hs₂.1.ne', one_smul]
    exact eq_add_of_sub_eq' this
  have hb3 : D'.vertex (Sum.inr b₃) = (1 : ℂ) + L₃ • (p₂ - (1 : ℂ)) := by
    have : D'.vertex (Sum.inr b₃) - (1 : ℂ) = L₃ • (p₂ - (1 : ℂ)) := by
      have := hp₂'; simp only [segPt_eq, ha1] at this
      rw [this, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht₂.1.ne', one_smul]
    exact eq_add_of_sub_eq' this
  have hno' : ∀ (x : A) (y y' : B), x ∈ ({a₀, a₁} : Set A) → y ∈ ({b₀, b₁, b₂, b₃} : Set B) →
      y' ∈ ({b₀, b₁, b₂, b₃} : Set B) → y ≠ y' →
      ¬ SegProperCrosses (D'.vertex (Sum.inl a)) (D'.vertex (Sum.inr y))
        (D'.vertex (Sum.inl x)) (D'.vertex (Sum.inr y')) := by
    intro x y y' hx hy hy' hne hcr
    simp only [D', StraightLineDrawing.mapSim_vertex] at hcr
    exact hno x y y' hx hy hy' hne (φ.segProperCrosses_iff.mp hcr)
  have pull6 : ∀ {u₀ u₁ u₂ u₃ : B},
      AllSixCrossPos (D'.vertex (Sum.inr u₀) - D'.vertex (Sum.inl a))
        (D'.vertex (Sum.inr u₁) - D'.vertex (Sum.inl a))
        (D'.vertex (Sum.inr u₂) - D'.vertex (Sum.inl a))
        (D'.vertex (Sum.inr u₃) - D'.vertex (Sum.inl a)) →
      AllSixCrossPos (D.vertex (Sum.inr u₀) - D.vertex (Sum.inl a))
        (D.vertex (Sum.inr u₁) - D.vertex (Sum.inl a))
        (D.vertex (Sum.inr u₂) - D.vertex (Sum.inl a))
        (D.vertex (Sum.inr u₃) - D.vertex (Sum.inl a)) := by
    intro u₀ u₁ u₂ u₃ h
    have p1 : ∀ {x y : B},
        0 < cross2 (D'.vertex (Sum.inr x) - D'.vertex (Sum.inl a))
          (D'.vertex (Sum.inr y) - D'.vertex (Sum.inl a)) →
        0 < cross2 (D.vertex (Sum.inr x) - D.vertex (Sum.inl a))
          (D.vertex (Sum.inr y) - D.vertex (Sum.inl a)) := by
      intro x y hc
      simp only [D', StraightLineDrawing.mapSim_vertex] at hc
      rw [φ.apply_sub, φ.apply_sub, PlanarSim.cross2_mul, dot2_self_eq_normSq] at hc
      nlinarith only [hc, hns]
    have h' := (allSixCrossPos_iff _ _ _ _).mp h
    exact (allSixCrossPos_iff _ _ _ _).mpr
      ⟨p1 h'.1, p1 h'.2.1, p1 h'.2.2.1, p1 h'.2.2.2.1, p1 h'.2.2.2.2.1, p1 h'.2.2.2.2.2⟩
  by_cases him : 0 ≤ (D'.vertex (Sum.inl a)).im
  · rcases bipartite_outer_top haa0 haa1 ha0 ha1 hp1y hp2y hp1x hp2x
      hL₀ hL₁ hL₂ hL₃ hb0 hb1 hb2 hb3 hno' him with h | h | h
    · exact Or.inr (Or.inl (pull6 h))
    · exact Or.inr (Or.inr (Or.inl (pull6 h)))
    · exact Or.inr (Or.inr (Or.inr (pull6 h)))
  · push Not at him
    have hconj_res := bipartite_outer_top (D₁ := D'.conj) (a₀' := a₀) (a₁' := a₁) (a := a)
      (b₀' := b₂) (b₁' := b₃) (b₂' := b₀) (b₃' := b₁)
      (q₁ := starRingEnd ℂ p₂) (q₂ := starRingEnd ℂ p₁) (K₀ := L₂) (K₁ := L₃) (K₂ := L₀) (K₃ := L₁)
      haa0 haa1 (by rw [D'.conj_vertex, ha0]; simp) (by rw [D'.conj_vertex, ha1]; simp)
      (by simp only [Complex.conj_im, Left.neg_pos_iff]; exact hp2y)
      (by simp only [Complex.conj_im, Left.neg_neg_iff]; exact hp1y)
      (by simp only [Complex.conj_re]; exact hp2x)
      (by simp only [Complex.conj_re]; exact hp1x) hL₂ hL₃ hL₀ hL₁
      (by rw [D'.conj_vertex, hb2]; apply Complex.ext <;> simp [Complex.real_smul])
      (by rw [D'.conj_vertex, hb3]; apply Complex.ext <;> simp [Complex.real_smul])
      (by rw [D'.conj_vertex, hb0]; apply Complex.ext <;> simp [Complex.real_smul])
      (by rw [D'.conj_vertex, hb1]; apply Complex.ext <;> simp [Complex.real_smul])
      (by intro x y y' hx hy hy' hne hcr
          simp only [StraightLineDrawing.conj_vertex] at hcr
          exact hno' x y y' hx (by rcases hy with rfl | rfl | rfl | rfl <;> simp)
            (by rcases hy' with rfl | rfl | rfl | rfl <;> simp) hne
            (segProperCrosses_conj_iff.mp hcr))
      (by rw [D'.conj_vertex]; simp; linarith)
    have hrev : ∀ u v : B,
        0 < cross2 (D'.conj.vertex (Sum.inr u) - D'.conj.vertex (Sum.inl a))
          (D'.conj.vertex (Sum.inr v) - D'.conj.vertex (Sum.inl a)) →
        0 < cross2 (D'.vertex (Sum.inr v) - D'.vertex (Sum.inl a))
          (D'.vertex (Sum.inr u) - D'.vertex (Sum.inl a)) := by
      intro u v h
      simp only [StraightLineDrawing.conj_vertex] at h
      rw [cross2_eq] at h; rw [cross2_eq]; simp at h ⊢; linarith
    rcases hconj_res with h | h | h
    · have h' := (allSixCrossPos_iff _ _ _ _).mp h
      exact Or.inr (Or.inl (pull6 ((allSixCrossPos_iff _ _ _ _).mpr
        ⟨hrev _ _ h'.2.2.2.2.2, hrev _ _ h'.2.2.2.2.1, hrev _ _ h'.2.2.1,
         hrev _ _ h'.2.2.2.1, hrev _ _ h'.2.1, hrev _ _ h'.1⟩)))
    · have h' := (allSixCrossPos_iff _ _ _ _).mp h
      exact Or.inl (pull6 ((allSixCrossPos_iff _ _ _ _).mpr
        ⟨hrev _ _ h'.2.2.2.2.2, hrev _ _ h'.2.2.2.2.1, hrev _ _ h'.2.2.1,
         hrev _ _ h'.2.2.2.1, hrev _ _ h'.2.1, hrev _ _ h'.1⟩))
    · have h' := (allSixCrossPos_iff _ _ _ _).mp h
      exact Or.inr (Or.inr (Or.inr (pull6 ((allSixCrossPos_iff _ _ _ _).mpr
        ⟨hrev _ _ h'.2.2.2.2.2, hrev _ _ h'.2.2.2.2.1,
         hrev _ _ h'.2.2.1, hrev _ _ h'.2.2.2.1, hrev _ _ h'.2.1, hrev _ _ h'.1⟩))))

end Papers.arxiv_2308_10600
