module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PolygonGeometry
public import Papers.arxiv_2303_00147.CrossingFreeDefs
public import Papers.arxiv_2303_00147.CrossingFreeLeftEdge
public import Papers.arxiv_2303_00147.CrossingFreeTriangulation

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Triangle Angles and Tiling for Maximal Crossing-Free Graphs

Establishes planar triangle angle identities (`triAngle_mem_Ioo`, `triAngle_sum_eq_pi`) and proves
that the closed convex hulls of the empty triangles of a maximal crossing-free straight-line graph
`E` on `P ∪ {A, B, C}` tile `convexHull ℝ {A, B, C}`.

## Main definitions

* `triAngle`: counter-clockwise angle in `(0, π)` at `u` from `v - u` to `w - u`.

## Main results

* `triAngle_mem_Ioo`: interior angles of positively oriented triangles lie in `(0, π)`.
* `triAngle_sum_eq_pi`: the three interior angles of a positively oriented triangle sum to `π`.
* `exists_outer_left_of_interior`: every ray from an interior point of `Δ(A, B, C)` has an outer
  vertex strictly to its left.
* `union_emptyTriangles_eq_convexHull`: `⋃ t ∈ emptyTriangles A B C P E, convexHull ℝ t = Δ(A,B,C)`.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-- Counter-clockwise angle at `u` from ray `u → v` to ray `u → w`, measured via `Complex.arg`. -/
noncomputable def triAngle (u v w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg (toComplex (w - u) / toComplex (v - u))

/-- Defining equation for `triAngle`. -/
theorem triAngle_eq (u v w : EuclideanSpace ℝ (Fin 2)) :
    triAngle u v w = Complex.arg (toComplex (w - u) / toComplex (v - u)) := by
  unfold triAngle; rfl

/-- Imaginary part of `toComplex (w - u) / toComplex (v - u)` equals
`orient2D u v w / Complex.normSq (toComplex (v - u))`. -/
theorem im_div_toComplex_eq (u v w : EuclideanSpace ℝ (Fin 2)) :
    (toComplex (w - u) / toComplex (v - u)).im =
      orient2D u v w / Complex.normSq (toComplex (v - u)) := by
  rw [Complex.div_im, orient2D_eq]
  simp only [toComplex_re, toComplex_im, PiLp.sub_apply]
  ring

/-- Nonzero `toComplex (v - u)` iff `v ≠ u`. -/
theorem toComplex_sub_ne_zero {u v : EuclideanSpace ℝ (Fin 2)} (h : v ≠ u) :
    toComplex (v - u) ≠ 0 := by
  intro h0
  exact h (sub_eq_zero.mp (toComplex.injective (by simpa using h0)))

/-- `0 < orient2D u v w` iff `0 < (toComplex (w - u) / toComplex (v - u)).im` when `v ≠ u`. -/
theorem im_div_toComplex_pos_iff {u v w : EuclideanSpace ℝ (Fin 2)} (huv : v ≠ u) :
    0 < (toComplex (w - u) / toComplex (v - u)).im ↔ 0 < orient2D u v w := by
  rw [im_div_toComplex_eq]
  have hns : 0 < Complex.normSq (toComplex (v - u)) :=
    Complex.normSq_pos.mpr (toComplex_sub_ne_zero huv)
  exact div_pos_iff_of_pos_right hns

/-- For a positively oriented triple `(u, v, w)`, `triAngle u v w ∈ (0, π)`. -/
theorem triAngle_mem_Ioo {u v w : EuclideanSpace ℝ (Fin 2)} (h : 0 < orient2D u v w) :
    0 < triAngle u v w ∧ triAngle u v w < Real.pi := by
  have huv : v ≠ u := fun heq ↦ by rw [heq, orient2D_self_left] at h; exact lt_irrefl 0 h
  have him : 0 < (toComplex (w - u) / toComplex (v - u)).im := (im_div_toComplex_pos_iff huv).mpr h
  dsimp only [triAngle]
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h0 ↦ ?_,
    Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩
  exact him.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2

/-- The three interior angles of a positively oriented planar triangle sum to `π`. -/
theorem triAngle_sum_eq_pi {u v w : EuclideanSpace ℝ (Fin 2)} (h : 0 < orient2D u v w) :
    triAngle u v w + triAngle v w u + triAngle w u v = Real.pi := by
  have h2 : 0 < orient2D v w u := by rw [orient2D_eq] at h ⊢; linarith
  have h3 : 0 < orient2D w u v := by rw [orient2D_eq] at h ⊢; linarith
  have ha := triAngle_mem_Ioo h
  have hb := triAngle_mem_Ioo h2
  have hc := triAngle_mem_Ioo h3
  have huv : v ≠ u := fun heq ↦ by rw [heq, orient2D_self_left] at h; exact lt_irrefl 0 h
  have hvw : w ≠ v := fun heq ↦ by rw [heq, orient2D_self_right] at h; exact lt_irrefl 0 h
  have hwu : u ≠ w := fun heq ↦ by rw [heq, orient2D_self_outer] at h; exact lt_irrefl 0 h
  let q₁ : ℂ := toComplex (w - u) / toComplex (v - u)
  let q₂ : ℂ := toComplex (u - v) / toComplex (w - v)
  let q₃ : ℂ := toComplex (v - w) / toComplex (u - w)
  have hne1 : toComplex (v - u) ≠ 0 := toComplex_sub_ne_zero huv
  have hne2 : toComplex (w - v) ≠ 0 := toComplex_sub_ne_zero hvw
  have hne3 : toComplex (u - w) ≠ 0 := toComplex_sub_ne_zero hwu
  have hneg1 : toComplex (w - u) = -toComplex (u - w) := by rw [← map_neg, neg_sub]
  have hneg2 : toComplex (u - v) = -toComplex (v - u) := by rw [← map_neg, neg_sub]
  have hneg3 : toComplex (v - w) = -toComplex (w - v) := by rw [← map_neg, neg_sub]
  have hprod : q₁ * q₂ * q₃ = -1 := by
    dsimp only [q₁, q₂, q₃]; rw [hneg1, hneg2, hneg3]; field_simp [hne1, hne2, hne3]
  have hnorm_prod : ‖q₁‖ * ‖q₂‖ * ‖q₃‖ = 1 := by
    have := congrArg norm hprod
    simp only [norm_mul, norm_neg, norm_one] at this; exact this
  let s : ℝ := triAngle u v w + triAngle v w u + triAngle w u v
  have hpolar : (‖q₁‖ * ‖q₂‖ * ‖q₃‖ : ℂ) * Complex.exp ((s : ℂ) * Complex.I) = -1 := by
    dsimp only [s]; push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add]
    have e1 := Complex.norm_mul_exp_arg_mul_I q₁
    have e2 := Complex.norm_mul_exp_arg_mul_I q₂
    have e3 := Complex.norm_mul_exp_arg_mul_I q₃
    change (‖q₁‖ : ℂ) * Complex.exp ((triAngle u v w : ℂ) * Complex.I) = q₁ at e1
    change (‖q₂‖ : ℂ) * Complex.exp ((triAngle v w u : ℂ) * Complex.I) = q₂ at e2
    change (‖q₃‖ : ℂ) * Complex.exp ((triAngle w u v : ℂ) * Complex.I) = q₃ at e3
    calc (‖q₁‖ * ‖q₂‖ * ‖q₃‖ : ℂ) * (Complex.exp ((triAngle u v w : ℂ) * Complex.I) *
            Complex.exp ((triAngle v w u : ℂ) * Complex.I) *
            Complex.exp ((triAngle w u v : ℂ) * Complex.I))
        = ((‖q₁‖ : ℂ) * Complex.exp ((triAngle u v w : ℂ) * Complex.I)) *
          ((‖q₂‖ : ℂ) * Complex.exp ((triAngle v w u : ℂ) * Complex.I)) *
          ((‖q₃‖ : ℂ) * Complex.exp ((triAngle w u v : ℂ) * Complex.I)) := by ring
      _ = q₁ * q₂ * q₃ := by rw [e1, e2, e3]
      _ = -1 := hprod
  have hexp : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    have hn : (‖q₁‖ * ‖q₂‖ * ‖q₃‖ : ℂ) = 1 := by exact_mod_cast hnorm_prod
    rw [hn, one_mul] at hpolar; rw [hpolar, Complex.exp_pi_mul_I]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk' : ((s : ℝ) : ℂ) * Complex.I =
      ((Real.pi + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    rw [hk]; push_cast; ring
  have him := congrArg Complex.im hk'
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him
  have hpi := Real.pi_pos
  have hk_lt : (k : ℝ) < 1 := by nlinarith only [him, ha.2, hb.2, hc.2, hpi]
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith only [him, ha.1, hb.1, hc.1, hpi]
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk_lt
    have h2 : -1 < k := by exact_mod_cast hk_gt
    omega
  rw [hk0] at him; simp only [Int.cast_zero, zero_mul, add_zero] at him
  exact him

/-- If `z₁, z₂ ≠ 0` and `0 < (z₂ / z₁).im`, then `(z₂ / z₁).arg` equals `z₂.arg - z₁.arg` when
`z₁.arg < z₂.arg`, and equals `z₂.arg - z₁.arg + 2 * π` when `z₂.arg < z₁.arg`. -/
theorem arg_div_eq_of_im_pos {z₁ z₂ : ℂ} (h1 : z₁ ≠ 0) (h2 : z₂ ≠ 0)
    (him : 0 < (z₂ / z₁).im) :
    (z₁.arg < z₂.arg → (z₂ / z₁).arg = z₂.arg - z₁.arg) ∧
    (z₂.arg < z₁.arg → (z₂ / z₁).arg = z₂.arg - z₁.arg + 2 * Real.pi) := by
  have hpos : 0 < (z₂ / z₁).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le)
    fun h0 ↦ him.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
  have hlt : (z₂ / z₁).arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
  have hn1 : ‖z₁‖ ≠ 0 := norm_ne_zero_iff.mpr h1
  have hn2 : ‖z₂‖ ≠ 0 := norm_ne_zero_iff.mpr h2
  have hexp : Complex.exp (((z₂ / z₁).arg : ℂ) * Complex.I) =
      Complex.exp (((z₂.arg - z₁.arg : ℝ) : ℂ) * Complex.I) := by
    have hq : z₂ / z₁ = ((‖z₂‖ / ‖z₁‖ : ℝ) : ℂ) *
        Complex.exp (((z₂.arg - z₁.arg : ℝ) : ℂ) * Complex.I) := by
      calc z₂ / z₁
          = ((‖z₂‖ : ℂ) * Complex.exp ((z₂.arg : ℂ) * Complex.I)) /
              ((‖z₁‖ : ℂ) * Complex.exp ((z₁.arg : ℂ) * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I z₂, Complex.norm_mul_exp_arg_mul_I z₁]
        _ = ((‖z₂‖ / ‖z₁‖ : ℝ) : ℂ) *
              Complex.exp (((z₂.arg - z₁.arg : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.ofReal_div, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
            field_simp [show (‖z₁‖ : ℂ) ≠ 0 by exact_mod_cast hn1, Complex.exp_ne_zero]
    have hq2 : z₂ / z₁ = ((‖z₂‖ / ‖z₁‖ : ℝ) : ℂ) *
        Complex.exp (((z₂ / z₁).arg : ℂ) * Complex.I) := by
      have e12 := Complex.norm_mul_exp_arg_mul_I (z₂ / z₁)
      rw [norm_div] at e12
      exact e12.symm
    have hdiv_ne : ((‖z₂‖ / ‖z₁‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast div_ne_zero hn2 hn1
    exact mul_left_cancel₀ hdiv_ne (hq2.symm.trans hq)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hk' : (((z₂ / z₁).arg : ℝ) : ℂ) * Complex.I =
      ((z₂.arg - z₁.arg + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    rw [hk]; push_cast; ring
  have him_eq := congrArg Complex.im hk'
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him_eq
  have h1m := Complex.arg_mem_Ioc z₁
  have h2m := Complex.arg_mem_Ioc z₂
  have hpi := Real.pi_pos
  refine ⟨fun hlt_arg ↦ ?_, fun hlt_arg ↦ ?_⟩
  · have hk_lt : (k : ℝ) < 1 := by nlinarith only [him_eq, hlt, hlt_arg, hpi]
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith only [him_eq, hpos, h1m.1, h2m.2, hpi]
    have hk0 : k = 0 := by
      have : k < 1 := by exact_mod_cast hk_lt
      have : -1 < k := by exact_mod_cast hk_gt
      omega
    rw [hk0] at him_eq; simp only [Int.cast_zero, zero_mul, add_zero] at him_eq; exact him_eq
  · have hk_lt : (k : ℝ) < 2 := by nlinarith only [him_eq, hlt, h1m.2, h2m.1, hpi]
    have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith only [him_eq, hpos, hlt_arg, hpi]
    have hk1 : k = 1 := by
      have : k < 2 := by exact_mod_cast hk_lt
      have : 0 < k := by exact_mod_cast hk_gt
      omega
    rw [hk1] at him_eq; simp only [Int.cast_one, one_mul] at him_eq; exact him_eq

/-- Converse sign criterion for `0 < (z₂ / z₁).im` from cyclic angle differences in `(0, π)`. -/
theorem im_div_pos_of_arg_diff {z₁ z₂ : ℂ} (h1 : z₁ ≠ 0) (h2 : z₂ ≠ 0)
    (hdiff : (0 < z₂.arg - z₁.arg ∧ z₂.arg - z₁.arg < Real.pi) ∨
      (0 < z₂.arg - z₁.arg + 2 * Real.pi ∧ z₂.arg - z₁.arg + 2 * Real.pi < Real.pi)) :
    0 < (z₂ / z₁).im := by
  have hn1 : 0 < ‖z₁‖ := norm_pos_iff.mpr h1
  have hn2 : 0 < ‖z₂‖ := norm_pos_iff.mpr h2
  have hq : z₂ / z₁ = ((‖z₂‖ / ‖z₁‖ : ℝ) : ℂ) *
      Complex.exp (((z₂.arg - z₁.arg : ℝ) : ℂ) * Complex.I) := by
    calc z₂ / z₁
        = ((‖z₂‖ : ℂ) * Complex.exp ((z₂.arg : ℂ) * Complex.I)) /
            ((‖z₁‖ : ℂ) * Complex.exp ((z₁.arg : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I z₂, Complex.norm_mul_exp_arg_mul_I z₁]
      _ = ((‖z₂‖ / ‖z₁‖ : ℝ) : ℂ) *
            Complex.exp (((z₂.arg - z₁.arg : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_div, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
          field_simp [show (‖z₁‖ : ℂ) ≠ 0 by exact_mod_cast hn1.ne', Complex.exp_ne_zero]
  rw [hq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  refine mul_pos (div_pos hn2 hn1) ?_
  rcases hdiff with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Real.sin_pos_of_pos_of_lt_pi ha hb
  · rw [← Real.sin_add_two_pi]; exact Real.sin_pos_of_pos_of_lt_pi ha hb

/-- Helper: a non-identically-zero quadratic polynomial has finitely many real roots. -/
private theorem finite_quad_roots {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    {s : ℝ | a * s ^ 2 + b * s + c = 0}.Finite := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    refine (Set.finite_singleton (-c / b)).subset fun s hs ↦ ?_
    change a * s ^ 2 + b * s + c = 0 at hs
    rw [ha, zero_mul, zero_add] at hs
    simp only [Set.mem_singleton_iff]
    field_simp [hb]; linarith
  · by_cases hne : ({s : ℝ | a * s ^ 2 + b * s + c = 0} : Set ℝ).Nonempty
    · obtain ⟨s₀, hs₀⟩ := hne
      change a * s₀ ^ 2 + b * s₀ + c = 0 at hs₀
      refine ((Set.finite_singleton s₀).union (Set.finite_singleton (-s₀ - b / a))).subset
        fun s hs ↦ ?_
      change a * s ^ 2 + b * s + c = 0 at hs
      have hfac : a * (s - s₀) * (s + s₀ + b / a) = 0 := by
        have h1 : a * (s - s₀) * (s + s₀ + b / a) =
            (a * s ^ 2 + b * s + c) - (a * s₀ ^ 2 + b * s₀ + c) := by
          field_simp [ha]; ring
        rw [h1, hs, hs₀, sub_self]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rcases mul_eq_zero.mp h1 with h0 | h0
        · exact False.elim (ha h0)
        · exact Or.inl (by simp only [Set.mem_singleton_iff]; linarith)
      · exact Or.inr (by simp only [Set.mem_singleton_iff]; linarith)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-- Linearity of `orient2D x y ·` under 3-term affine combinations (`α + β + γ = 1`). -/
theorem orient2D_right_affine_comb (x y A B C : EuclideanSpace ℝ (Fin 2))
    {α β γ : ℝ} (hsum : α + β + γ = 1) :
    orient2D x y (α • A + β • B + γ • C) =
      α * orient2D x y A + β * orient2D x y B + γ * orient2D x y C := by
  simp only [orient2D_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hm0 : α * A 0 + β * B 0 + γ * C 0 - x 0 =
      α * (A 0 - x 0) + β * (B 0 - x 0) + γ * (C 0 - x 0) := by
    linear_combination hsum * x 0
  have hm1 : α * A 1 + β * B 1 + γ * C 1 - x 1 =
      α * (A 1 - x 1) + β * (B 1 - x 1) + γ * (C 1 - x 1) := by
    linear_combination hsum * x 1
  rw [hm0, hm1]; ring

/-- If `x ∈ interior (convexHull ℝ {A, B, C})` (with `0 < orient2D A B C`) and `y ≠ x`, then some
outer vertex `q ∈ {A, B, C}` lies strictly to the left of `(x, y)` (`0 < orient2D x y q`). -/
theorem exists_outer_left_of_interior {A B C x y : EuclideanSpace ℝ (Fin 2)}
    (hABC : 0 < orient2D A B C)
    (hx : x ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))))
    (hxy : y ≠ x) :
    ∃ q ∈ ({A, B, C} : Finset (EuclideanSpace ℝ (Fin 2))), 0 < orient2D x y q := by
  by_contra hnone; push Not at hnone
  have hA : orient2D x y A ≤ 0 := hnone A (by simp)
  have hB : orient2D x y B ≤ 0 := hnone B (by simp)
  have hC : orient2D x y C ≤ 0 := hnone C (by simp)
  have hbw := (mem_interior_convexHull_triple_iff hABC.ne').mp hx
  have hlin := orient2D_right_affine_comb x y A B C (baryWeight_sum hABC.ne' x)
  rw [baryWeight_reconstruct hABC.ne' x, orient2D_self_outer] at hlin
  have hA0 : orient2D x y A = 0 := by nlinarith only [hbw.1, hbw.2.1, hbw.2.2, hA, hB, hC, hlin]
  have hB0 : orient2D x y B = 0 := by nlinarith only [hbw.1, hbw.2.1, hbw.2.2, hA, hB, hC, hlin]
  have hC0 : orient2D x y C = 0 := by nlinarith only [hbw.1, hbw.2.1, hbw.2.2, hA, hB, hC, hlin]
  rw [orient2D_eq] at hA0 hB0 hC0
  have hdx_or_dy : y 0 - x 0 ≠ 0 ∨ y 1 - x 1 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hxy (eq_of_coord_eq (by linarith) (by linarith))
  have hdet0 : orient2D A B C = 0 := by
    rw [orient2D_eq]
    rcases hdx_or_dy with hdx | hdy
    · apply mul_left_cancel₀ hdx; rw [mul_zero]
      linear_combination (B 0 - A 0) * (hC0 - hA0) - (C 0 - A 0) * (hB0 - hA0)
    · apply mul_left_cancel₀ hdy; rw [mul_zero]
      linear_combination (B 1 - A 1) * (hC0 - hA0) - (C 1 - A 1) * (hB0 - hA0)
  linarith

/-- Helper: if `x₀ ∈ U_T` and `y ∈ interior Δ(A, B, C) \ U_T` avoids every ray from `x₀` through
`V = enclosedVerts A B C P`, derive a contradiction by stepping past the last point `z` along
`x₀ → y` inside `U_T`. -/
private theorem not_avoid_ray_exit_of_maxCF {A B C x₀ y : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hABC : 0 < orient2D A B C)
    (hmax : IsMaxCF A B C P E)
    (hx₀_U : x₀ ∈ ⋃ t ∈ emptyTriangles A B C P E,
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))))
    (hy_int : y ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))))
    (hy_notU : y ∉ ⋃ t ∈ emptyTriangles A B C P E,
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))))
    (hy_avoid : ∀ v ∈ enclosedVerts A B C P, orient2D x₀ v y ≠ 0) : False := by
  classical
  let V := enclosedVerts A B C P
  let T := emptyTriangles A B C P E
  let U_T : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ t ∈ T, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))
  have hU_cl : IsClosed U_T :=
    T.finite_toSet.isClosed_biUnion fun t _ ↦ (isCompact_convexHull_finset t).isClosed
  let K : Set ℝ := {τ ∈ Set.Icc (0 : ℝ) 1 | AffineMap.lineMap x₀ y τ ∈ U_T}
  have hK_comp : IsCompact K :=
    isCompact_Icc.inter_right (hU_cl.preimage (AffineMap.lineMap_continuous (p := x₀) (q := y)))
  have hK_ne : K.Nonempty := ⟨0, ⟨le_rfl, by norm_num⟩, by rwa [AffineMap.lineMap_apply_zero]⟩
  obtain ⟨τ, hτ_mem, hτ_max⟩ := hK_comp.exists_isMaxOn hK_ne continuousOn_id
  have hτ_lt1 : τ < 1 := lt_of_le_of_ne hτ_mem.1.2 fun h1 ↦ by
    have hm := hτ_mem.2; rw [h1, AffineMap.lineMap_apply_one] at hm; exact hy_notU hm
  obtain ⟨z, hz_eq⟩ : ∃ z, z = AffineMap.lineMap x₀ y τ := ⟨_, rfl⟩
  have hz_U : z ∈ U_T := hz_eq.symm ▸ hτ_mem.2
  simp only [U_T, Set.mem_iUnion] at hz_U
  obtain ⟨t, ht_T, hz_t⟩ := hz_U
  have ht_spec := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_T)
  obtain ⟨a, b, c, _, _, _, ht_eq⟩ := Finset.card_eq_three.mp ht_spec.1
  have hcoe_t : (t : Set _) = {a, b, c} := by rw [ht_eq]; simp
  have habc_ne : orient2D a b c ≠ 0 := by
    have := ht_spec.2.2.1; rwa [hcoe_t, collinear_triple_iff_orient2D_eq_zero] at this
  have hex_pos : ∃ u v w : EuclideanSpace ℝ (Fin 2), t = {u, v, w} ∧ 0 < orient2D u v w := by
    rcases lt_or_gt_of_ne habc_ne with hneg | hpos
    · refine ⟨a, c, b, ?_, by rw [orient2D_swap_bc]; linarith⟩
      rw [ht_eq]; ext p; simp; tauto
    · exact ⟨a, b, c, ht_eq, hpos⟩
  obtain ⟨u, v, w, ht_uvw, huvw_pos⟩ := hex_pos
  have hcoe_uvw : (t : Set _) = {u, v, w} := by rw [ht_uvw]; simp
  rw [hcoe_uvw] at hz_t
  have hz_bw := (mem_convexHull_triple_iff huvw_pos.ne').mp hz_t
  have hno_step_int : ∀ s ∈ T, ∀ p q r, s = {p, q, r} → 0 < orient2D p q r →
      z ∈ convexHull ℝ ({p, q, r} : Set _) →
      (0 < baryWeight p q r z ∨ 0 < baryWeight p q r y) →
      (0 < baryWeight q r p z ∨ 0 < baryWeight q r p y) →
      (0 < baryWeight r p q z ∨ 0 < baryWeight r p q y) → False := by
    intro s hs_T p q r hs_eq hpqr hz_s h1 h2 h3
    have hbw_z := (mem_convexHull_triple_iff hpqr.ne').mp hz_s
    let M := |baryWeight p q r y - baryWeight p q r z| +
      |baryWeight q r p y - baryWeight q r p z| +
      |baryWeight r p q y - baryWeight r p q z| + 1
    have hM_pos : 0 < M := by positivity
    have hex_η : ∃ η : ℝ, 0 < η ∧ η < 1 ∧
        0 < (1 - η) * baryWeight p q r z + η * baryWeight p q r y ∧
        0 < (1 - η) * baryWeight q r p z + η * baryWeight q r p y ∧
        0 < (1 - η) * baryWeight r p q z + η * baryWeight r p q y := by
      let d1 := if 0 < baryWeight p q r z then baryWeight p q r z / (2 * M) else 1
      let d2 := if 0 < baryWeight q r p z then baryWeight q r p z / (2 * M) else 1
      let d3 := if 0 < baryWeight r p q z then baryWeight r p q z / (2 * M) else 1
      have hd1 : 0 < d1 := by
        dsimp only [d1]; split_ifs with h
        · exact div_pos h (by positivity)
        · norm_num
      have hd2 : 0 < d2 := by
        dsimp only [d2]; split_ifs with h
        · exact div_pos h (by positivity)
        · norm_num
      have hd3 : 0 < d3 := by
        dsimp only [d3]; split_ifs with h
        · exact div_pos h (by positivity)
        · norm_num
      let η := min (1 / 2) (min d1 (min d2 d3))
      have hη0 : 0 < η := lt_min (by norm_num) (lt_min hd1 (lt_min hd2 hd3))
      have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨η, hη0, hη1, ?_, ?_, ?_⟩
      · by_cases hz0 : 0 < baryWeight p q r z
        · have hle : η ≤ baryWeight p q r z / (2 * M) := by
            have hd : d1 = baryWeight p q r z / (2 * M) := by
              dsimp only [d1]; exact ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hz0))
            exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq hd
          have hmul := (le_div_iff₀ (show 0 < 2 * M by positivity)).mp hle
          have habs := neg_abs_le (baryWeight p q r y - baryWeight p q r z)
          have hMge : |baryWeight p q r y - baryWeight p q r z| ≤ M := by
            dsimp only [M]; linarith [abs_nonneg (baryWeight q r p y - baryWeight q r p z),
              abs_nonneg (baryWeight r p q y - baryWeight r p q z)]
          nlinarith only [hη0, hz0, hmul, habs, hMge]
        · have hze : baryWeight p q r z = 0 := le_antisymm (not_lt.mp hz0) hbw_z.1
          have hypos := h1.resolve_left hz0
          rw [hze]; nlinarith only [hη0, hypos]
      · by_cases hz0 : 0 < baryWeight q r p z
        · have hle : η ≤ baryWeight q r p z / (2 * M) := by
            have hd : d2 = baryWeight q r p z / (2 * M) := by
              dsimp only [d2]; exact ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hz0))
            exact ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_left _ _))).trans_eq hd
          have hmul := (le_div_iff₀ (show 0 < 2 * M by positivity)).mp hle
          have habs := neg_abs_le (baryWeight q r p y - baryWeight q r p z)
          have hMge : |baryWeight q r p y - baryWeight q r p z| ≤ M := by
            dsimp only [M]; linarith [abs_nonneg (baryWeight p q r y - baryWeight p q r z),
              abs_nonneg (baryWeight r p q y - baryWeight r p q z)]
          nlinarith only [hη0, hz0, hmul, habs, hMge]
        · have hze : baryWeight q r p z = 0 := le_antisymm (not_lt.mp hz0) hbw_z.2.1
          have hypos := h2.resolve_left hz0
          rw [hze]; nlinarith only [hη0, hypos]
      · by_cases hz0 : 0 < baryWeight r p q z
        · have hle : η ≤ baryWeight r p q z / (2 * M) := by
            have hd : d3 = baryWeight r p q z / (2 * M) := by
              dsimp only [d3]; exact ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hz0))
            exact ((min_le_right _ _).trans
              ((min_le_right _ _).trans (min_le_right _ _))).trans_eq hd
          have hmul := (le_div_iff₀ (show 0 < 2 * M by positivity)).mp hle
          have habs := neg_abs_le (baryWeight r p q y - baryWeight r p q z)
          have hMge : |baryWeight r p q y - baryWeight r p q z| ≤ M := by
            dsimp only [M]; linarith [abs_nonneg (baryWeight p q r y - baryWeight p q r z),
              abs_nonneg (baryWeight q r p y - baryWeight q r p z)]
          nlinarith only [hη0, hz0, hmul, habs, hMge]
        · have hze : baryWeight r p q z = 0 := le_antisymm (not_lt.mp hz0) hbw_z.2.2
          have hypos := h3.resolve_left hz0
          rw [hze]; nlinarith only [hη0, hypos]
    obtain ⟨η, hη0, hη1, hb1, hb2, hb3⟩ := hex_η
    let τ' := τ + η * (1 - τ)
    have hτ'_gt : τ < τ' := by dsimp only [τ']; nlinarith only [hη0, hτ_lt1]
    have hτ'_Icc : τ' ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by dsimp only [τ']; nlinarith only [hτ_mem.1.1, hη0, hτ_lt1],
        by dsimp only [τ']; nlinarith only [hη1, hτ_lt1]⟩
    have hlin_eq : AffineMap.lineMap x₀ y τ' = AffineMap.lineMap z y η := by
      rw [hz_eq]
      apply eq_of_coord_eq <;>
      · simp only [τ', AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
    have hmem_s : AffineMap.lineMap x₀ y τ' ∈ convexHull ℝ (s : Set _) := by
      have hcoe : (s : Set _) = {p, q, r} := by rw [hs_eq]; simp
      rw [hcoe, hlin_eq, mem_convexHull_triple_iff hpqr.ne']
      exact ⟨(baryWeight_lineMap p q r z y η).symm ▸ hb1.le,
        (baryWeight_lineMap q r p z y η).symm ▸ hb2.le,
        (baryWeight_lineMap r p q z y η).symm ▸ hb3.le⟩
    have hτ'_K : τ' ∈ K := ⟨hτ'_Icc, Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs_T, hmem_s⟩⟩⟩
    have hle : τ' ≤ τ := hτ_max hτ'_K
    linarith
  have hz_notV : z ∉ V := fun hzV ↦ by
    apply hy_avoid z hzV
    rw [hz_eq, orient2D_eq]
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hex_edge : ∃ p q r, t = {p, q, r} ∧ 0 < orient2D p q r ∧ z ∈ openSegment ℝ p q ∧
      0 < baryWeight p q r z ∧ 0 < baryWeight q r p z ∧ baryWeight r p q z = 0 := by
    have hnot_all_pos : ¬ (0 < baryWeight u v w z ∧ 0 < baryWeight v w u z ∧
        0 < baryWeight w u v z) := fun hall ↦
      hno_step_int t ht_T u v w ht_uvw huvw_pos hz_t
        (Or.inl hall.1) (Or.inl hall.2.1) (Or.inl hall.2.2)
    have hrec := baryWeight_reconstruct huvw_pos.ne' z
    have hsum := baryWeight_sum huvw_pos.ne' z
    have huV : u ∈ V := ht_spec.2.1 (by rw [ht_uvw]; simp)
    have hvV : v ∈ V := ht_spec.2.1 (by rw [ht_uvw]; simp)
    have hwV : w ∈ V := ht_spec.2.1 (by rw [ht_uvw]; simp)
    have hzu : z ≠ u := fun h ↦ hz_notV (h ▸ huV)
    have hzv : z ≠ v := fun h ↦ hz_notV (h ▸ hvV)
    have hzw : z ≠ w := fun h ↦ hz_notV (h ▸ hwV)
    by_cases h1 : baryWeight w u v z = 0
    · have hbu : 0 < baryWeight u v w z := lt_of_le_of_ne hz_bw.1 fun h0 ↦ hzv (by
        rw [← h0, h1, zero_smul, zero_smul, zero_add, add_zero] at hrec
        rw [← h0, h1, zero_add, add_zero] at hsum; rw [← hrec, hsum, one_smul])
      have hbv : 0 < baryWeight v w u z := lt_of_le_of_ne hz_bw.2.1 fun h0 ↦ hzu (by
        rw [← h0, h1, zero_smul, zero_smul, add_zero, add_zero] at hrec
        rw [← h0, h1, add_zero, add_zero] at hsum; rw [← hrec, hsum, one_smul])
      rw [h1, zero_smul, add_zero] at hrec; rw [h1, add_zero] at hsum
      exact ⟨u, v, w, ht_uvw, huvw_pos, ⟨_, _, hbu, hbv, hsum, hrec⟩, hbu, hbv, h1⟩
    · by_cases h2 : baryWeight u v w z = 0
      · have hbv : 0 < baryWeight v w u z := lt_of_le_of_ne hz_bw.2.1 fun h0 ↦ hzw (by
          rw [h2, ← h0, zero_smul, zero_smul, zero_add, zero_add] at hrec
          rw [h2, ← h0, zero_add, zero_add] at hsum; rw [← hrec, hsum, one_smul])
        have hbw : 0 < baryWeight w u v z := lt_of_le_of_ne hz_bw.2.2 (Ne.symm h1)
        rw [h2, zero_smul, zero_add] at hrec; rw [h2, zero_add] at hsum
        refine ⟨v, w, u, by rw [ht_uvw]; ext p; simp; tauto,
          by rw [orient2D_eq] at huvw_pos ⊢; linarith, ⟨_, _, hbv, hbw, hsum, hrec⟩,
          hbv, hbw, h2⟩
      · have h3 : baryWeight v w u z = 0 := by
          by_contra h3
          exact hnot_all_pos ⟨lt_of_le_of_ne hz_bw.1 (Ne.symm h2),
            lt_of_le_of_ne hz_bw.2.1 (Ne.symm h3), lt_of_le_of_ne hz_bw.2.2 (Ne.symm h1)⟩
        have hbu : 0 < baryWeight u v w z := lt_of_le_of_ne hz_bw.1 (Ne.symm h2)
        have hbw : 0 < baryWeight w u v z := lt_of_le_of_ne hz_bw.2.2 (Ne.symm h1)
        rw [h3, zero_smul, add_zero] at hrec; rw [h3, add_zero] at hsum
        refine ⟨w, u, v, by rw [ht_uvw]; ext p; simp; tauto,
          by rw [orient2D_eq] at huvw_pos ⊢; linarith,
          ⟨_, _, hbw, hbu, by linarith, by rw [add_comm]; exact hrec⟩, hbw, hbu, h3⟩
  obtain ⟨p, q, r, ht_pqr, hpqr, hz_pq, hzp, hzq, _⟩ := hex_edge
  have hpV : p ∈ V := ht_spec.2.1 (by rw [ht_pqr]; simp)
  have hpq_ne : p ≠ q := fun h ↦ by rw [h, orient2D_self_left] at hpqr; exact lt_irrefl 0 hpqr
  have hy_right : 0 < orient2D q p y := by
    have hnot_pos : ¬ 0 < orient2D p q y := by
      intro hypos
      have hrpq : 0 < orient2D r p q := by rw [orient2D_eq] at hpqr ⊢; linarith
      have hby : 0 < baryWeight r p q y := by
        rw [baryWeight_eq, ← orient2D_eq]; exact div_pos hypos hrpq
      exact hno_step_int t ht_T p q r ht_pqr hpqr
        (by rw [← hcoe_uvw, ht_pqr] at hz_t; simpa using hz_t)
        (Or.inl hzp) (Or.inl hzq) (Or.inr hby)
    have hne0 : orient2D p q y ≠ 0 := by
      intro h0
      rw [openSegment_eq_image_lineMap] at hz_pq
      rcases hz_pq with ⟨α, ⟨_, _⟩, hαeq⟩
      apply hy_avoid p hpV
      have h1 : orient2D p q z = 0 := by
        rw [← hαeq, orient2D_lineMap_right, orient2D_self_outer, orient2D_self_right]; ring
      have h2 : orient2D p q x₀ = 0 := by
        rw [hz_eq, orient2D_lineMap_right, h0, mul_zero, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left (by linarith)
      rw [orient2D_eq] at h0 h2 ⊢
      have hdx_or_dy : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
        by_contra h'; push Not at h'
        exact hpq_ne (eq_of_coord_eq (by linarith) (by linarith)).symm
      rcases hdx_or_dy with hdx | hdy
      · apply mul_left_cancel₀ hdx; rw [mul_zero]
        linear_combination (y 0 - p 0) * h2 - (x₀ 0 - p 0) * h0
      · apply mul_left_cancel₀ hdy; rw [mul_zero]
        linear_combination (y 1 - p 1) * h2 - (x₀ 1 - p 1) * h0
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · rw [orient2D_swap_ab]; linarith
    · exact False.elim (hnot_pos hgt)
  have hex_left_qp : ∃ v' ∈ V, 0 < orient2D q p v' := by
    by_contra hall; push Not at hall
    have hA : orient2D q p A ≤ 0 := hall A (mem_enclosedVerts_iff.mpr (Or.inl rfl))
    have hB : orient2D q p B ≤ 0 := hall B (mem_enclosedVerts_iff.mpr (Or.inr (Or.inl rfl)))
    have hC : orient2D q p C ≤ 0 :=
      hall C (mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))
    have hbw := (mem_interior_convexHull_triple_iff hABC.ne').mp hy_int
    have hlin := orient2D_right_affine_comb q p A B C (baryWeight_sum hABC.ne' y)
    rw [baryWeight_reconstruct hABC.ne' y] at hlin
    nlinarith only [hy_right, hbw.1, hbw.2.1, hbw.2.2, hA, hB, hC, hlin]
  have hqp_E : s(q, p) ∈ E :=
    ht_spec.2.2.2.1 q (by rw [ht_pqr]; simp) p (by rw [ht_pqr]; simp) hpq_ne.symm
  obtain ⟨r', ⟨_, hqpr', ht'_T⟩, _⟩ :=
    exists_unique_emptyTriangle_on_left_of_edge hmax hqp_E hex_left_qp
  have hz_qp : z ∈ openSegment ℝ q p := openSegment_symm ℝ p q ▸ hz_pq
  rw [openSegment_eq_image_lineMap] at hz_qp
  rcases hz_qp with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
  have hr'qp : 0 < orient2D r' q p := by rw [orient2D_eq] at hqpr' ⊢; linarith
  have hpr'q : 0 < orient2D p r' q := by rw [orient2D_eq] at hqpr' ⊢; linarith
  have hzq' : 0 < baryWeight q p r' z := by
    rw [← hβeq, baryWeight_lineMap, baryWeight_self hqpr'.ne', baryWeight_second]; linarith
  have hzp' : 0 < baryWeight p r' q z := by
    rw [← hβeq, baryWeight_lineMap, baryWeight_third, baryWeight_self hpr'q.ne']; linarith
  have hzr' : baryWeight r' q p z = 0 := by
    rw [← hβeq, baryWeight_lineMap, baryWeight_second, baryWeight_third]; ring
  have hyr' : 0 < baryWeight r' q p y := by
    rw [baryWeight_eq, ← orient2D_eq]; exact div_pos hy_right hr'qp
  have hz_t' : z ∈ convexHull ℝ ({q, p, r'} : Set _) :=
    (mem_convexHull_triple_iff hqpr'.ne').mpr ⟨hzq'.le, hzp'.le, hzr'.ge⟩
  exact hno_step_int {q, p, r'} ht'_T q p r' rfl hqpr' hz_t'
    (Or.inl hzq') (Or.inl hzp') (Or.inr hyr')

/-- **Tiling Theorem**: The closed convex hulls of the empty triangles of a maximal crossing-free
graph `E` on `V = P ∪ {A, B, C}` cover `convexHull ℝ {A, B, C}`. -/
theorem union_emptyTriangles_eq_convexHull {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hABC : 0 < orient2D A B C)
    (hP : ∀ p ∈ P, p ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))))
    (hmax : IsMaxCF A B C P E) :
    (⋃ t ∈ emptyTriangles A B C P E,
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))) =
    convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let V := enclosedVerts A B C P
  let T := emptyTriangles A B C P E
  let U_T : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ t ∈ T, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))
  have hmax' := isMaxCF_iff.mp hmax
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    rcases mem_enclosedVerts_iff.mp (Finset.mem_coe.mp hx) with rfl | rfl | rfl | hp
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    · exact interior_subset (hP x hp)
  have hU_sub : U_T ⊆ convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro x hx; simp only [U_T, Set.mem_iUnion] at hx
    rcases hx with ⟨t, ht, hxt⟩
    have ht_sub : (t : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (V : Set (EuclideanSpace ℝ (Fin 2))) :=
      Finset.coe_subset.mpr (isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht)).2.1
    exact convexHull_min (ht_sub.trans hV_sub) (convex_convexHull ℝ _) hxt
  have hU_cl : IsClosed U_T :=
    T.finite_toSet.isClosed_biUnion fun t _ ↦ (isCompact_convexHull_finset t).isClosed
  obtain ⟨w₀, ⟨_, hw₀_pos, ht₀_mem⟩, _⟩ := exists_unique_emptyTriangle_on_left_of_edge hmax
    hmax'.2.1 ⟨C, mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), hABC⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • w₀
  have hx₀_int_t₀ : x₀ ∈ interior (convexHull ℝ ({A, B, w₀} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [mem_interior_convexHull_triple_iff hw₀_pos.ne']
    have h1 : baryWeight A B w₀ x₀ = 1 / 3 := by
      dsimp only [x₀]; rw [baryWeight_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hne : orient2D A B w₀ ≠ 0 := hw₀_pos.ne'
      rw [orient2D_eq] at hne ⊢; field_simp [hne]; ring
    have h2 : baryWeight B w₀ A x₀ = 1 / 3 := by
      dsimp only [x₀]; rw [baryWeight_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hne : orient2D B w₀ A ≠ 0 := by rw [orient2D_eq] at hw₀_pos ⊢; linarith
      rw [orient2D_eq] at hne ⊢; field_simp [hne]; ring
    have h3 : baryWeight w₀ A B x₀ = 1 / 3 := by linarith [baryWeight_sum hw₀_pos.ne' x₀]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hx₀_notV : x₀ ∉ V := fun hx₀V ↦ by
    have ht₀' := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht₀_mem)
    have hcoe : (({A, B, w₀} : Finset _) : Set _) = {A, B, w₀} := by simp
    have hmem : x₀ ∈ ({A, B, w₀} : Finset _) :=
      ht₀'.2.2.2.2.1 x₀ hx₀V (hcoe ▸ interior_subset hx₀_int_t₀)
    have hbw := (mem_interior_convexHull_triple_iff hw₀_pos.ne').mp hx₀_int_t₀
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hA | hB | hw
    · rw [hA, baryWeight_third] at hbw; exact lt_irrefl 0 hbw.2.1
    · rw [hB, baryWeight_second] at hbw; exact lt_irrefl 0 hbw.1
    · rw [hw, baryWeight_third] at hbw; exact lt_irrefl 0 hbw.1
  have hx₀_U : x₀ ∈ U_T :=
    Set.mem_iUnion.mpr ⟨{A, B, w₀}, Set.mem_iUnion.mpr ⟨ht₀_mem, by
      simpa using interior_subset hx₀_int_t₀⟩⟩
  have hint_sub : interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) ⊆ U_T := by
    intro x hx_int
    by_contra hx_notU
    have hopen : IsOpen (interior (convexHull ℝ ({A, B, C} : Set _)) \ U_T) :=
      isOpen_interior.sdiff hU_cl
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨hx_int, hx_notU⟩
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ x + !₂[s, s ^ 2]
    let Bad : Set ℝ := ⋃ v ∈ V, {s : ℝ | orient2D x₀ v (γ s) = 0}
    have hBad_fin : Bad.Finite := by
      refine V.finite_toSet.biUnion fun v hv ↦ ?_
      have hv_ne : v ≠ x₀ := fun h ↦ hx₀_notV (h ▸ hv)
      have hab : (v 0 - x₀ 0) ≠ 0 ∨ -(v 1 - x₀ 1) ≠ 0 := by
        by_contra h0; push Not at h0
        exact hv_ne (eq_of_coord_eq (by linarith) (by linarith))
      have heq : {s : ℝ | orient2D x₀ v (γ s) = 0} =
          {s : ℝ | (v 0 - x₀ 0) * s ^ 2 + (-(v 1 - x₀ 1)) * s + orient2D x₀ v x = 0} := by
        ext s
        change orient2D x₀ v (γ s) = 0 ↔
          (v 0 - x₀ 0) * s ^ 2 + (-(v 1 - x₀ 1)) * s + orient2D x₀ v x = 0
        simp only [γ, orient2D_eq, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor <;> intro h <;> linarith
      rw [heq]; exact finite_quad_roots hab
    obtain ⟨s, hs_Ioo, hs_notBad⟩ := (Set.Ioo_infinite hδ_pos).exists_notMem_finite hBad_fin
    let y := γ s
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - x = !₂[s, s ^ 2] := add_sub_cancel_left x _
      rw [hsub, EuclideanSpace.norm_eq]
      have hs0 : 0 < s := hs_Ioo.1
      have hs_le_eps : s < ε / 2 := lt_of_lt_of_le hs_Ioo.2 (min_le_left _ _)
      have hs_le_half : s < 1 / 2 := lt_of_lt_of_le hs_Ioo.2 (min_le_right _ _)
      have hsum_sq : ∑ i : Fin 2, ‖(!₂[s, s ^ 2] : EuclideanSpace ℝ (Fin 2)) i‖ ^ 2 < ε ^ 2 := by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have hsq : s ^ 2 < s := by nlinarith only [hs0, hs_le_half]
        have hsq2 : (s ^ 2) ^ 2 < s ^ 2 := by nlinarith only [hs0, hsq]
        nlinarith only [hs0, hs_le_eps, hsq2, hε_pos]
      exact (Real.sqrt_lt' hε_pos).mpr hsum_sq
    have hy_avoid : ∀ v ∈ V, orient2D x₀ v y ≠ 0 := fun v hv h0 ↦
      hs_notBad (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hv, h0⟩⟩)
    exact not_avoid_ray_exit_of_maxCF hABC hmax hx₀_U (hball hy_ball).1 (hball hy_ball).2 hy_avoid
  have hcl_eq : closure (interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))) =
      convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have htri := isSimplePolygonList_triple hABC.ne'
    have hcl := htri.closure_polygonInterior
    rw [polygonFilledHull_triple_eq_convexHull hABC.ne'] at hcl
    have hint_eq : polygonInterior [A, B, C] =
        interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [← htri.interior_polygonFilledHull, polygonFilledHull_triple_eq_convexHull hABC.ne']
    rw [← hint_eq]; exact hcl
  exact Set.Subset.antisymm hU_sub (hcl_eq ▸ closure_minimal hint_sub hU_cl)

end Papers.arxiv_2303_00147
