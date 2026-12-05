module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Defs
public import Papers.arxiv_2309_13617.Cauchy3Operators

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Problem 3a (Taylor and `L²` Helpers for Quadratic Range-Invariance Bounds)

Provides the Sobolev slice Taylor remainder bounds, finite-sum `IntervalL2` norm estimates,
and interior graph-radius lemma used in `Cauchy3RangeEst.lean` to prove `eqn:rid` and `eqn:rid_cr`
for Kaltenbacher and Rundell (`arXiv:2309.13617v1`, Section 3).

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

theorem pt2_mem_closure_stripRect {L l_lo l_hi : ℝ} (hl : l_lo < l_hi)
    {x y : ℝ} (hx : x ∈ Ioo 0 L) (hy : y ∈ Icc l_lo l_hi) :
    pt2 x y ∈ closure (stripRect L l_lo l_hi) := by
  let y_mid : ℝ := (l_lo + l_hi) / 2
  have hy_mid : y_mid ∈ Ioo l_lo l_hi := by dsimp only [y_mid]; exact ⟨by linarith, by linarith⟩
  let seq : ℕ → Plane2 := fun n ↦ pt2 x (y + ((n : ℝ) + 2)⁻¹ * (y_mid - y))
  have hmem : ∀ n : ℕ, seq n ∈ stripRect L l_lo l_hi := fun n ↦ by
    rw [mem_stripRect_iff]
    refine ⟨by simpa only [seq, pt2_zero] using hx, ?_⟩
    have ht₀ : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    have ht₁ : ((n : ℝ) + 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simp only [seq, pt2_one, mem_Ioo]
    constructor <;> nlinarith [hy.1, hy.2, hy_mid.1, hy_mid.2]
  have htend : Tendsto seq atTop (nhds (pt2 x y)) := by
    have ht : Tendsto (fun n : ℕ ↦ y + ((n : ℝ) + 2)⁻¹ * (y_mid - y)) atTop (nhds y) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add (h0.mul_const (y_mid - y))
    exact (continuous_pt2_right x).continuousAt.tendsto.comp ht
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

theorem norm_pt2_sub_pt2_right (x y₁ y₂ : ℝ) : ‖pt2 x y₁ - pt2 x y₂‖ = |y₁ - y₂| := by
  have hdiff : pt2 x y₁ - pt2 x y₂ = (y₁ - y₂) • e2Plane := by
    rw [pt2_eq_add_smul, pt2_eq_add_smul, sub_smul]; abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, norm_e2Plane, mul_one]

theorem norm_gradient_le_intervalH1 {L : ℝ} (ℓ : IntervalH1 L) :
    ‖TauCeti.W1p.gradient ℓ‖ ≤ ‖ℓ‖ := by
  have hsq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq ℓ
  nlinarith [norm_nonneg ℓ, norm_nonneg (TauCeti.W1p.value ℓ),
    norm_nonneg (TauCeti.W1p.gradient ℓ)]

theorem norm_stripState3_components_le {L l_lo l_hi s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : StripState3 L l_lo l_hi s) :
    ‖stripState3U1 ξ‖ ≤ ‖ξ‖ ∧ ‖stripState3U2 ξ‖ ≤ ‖ξ‖ ∧
      ‖stripState3Ell ξ‖ ≤ ‖ξ‖ ∧ ‖stripState3Gam1 ξ‖ ≤ ‖ξ‖ ∧ ‖stripState3Gam2 ξ‖ ≤ ‖ξ‖ := by
  have hsq := norm_stripState3_sq ξ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      linarith [sq_nonneg ‖stripState3U1 ξ‖, sq_nonneg ‖stripState3U2 ξ‖,
        sq_nonneg ‖stripState3Ell ξ‖, sq_nonneg ‖stripState3Gam1 ξ‖,
        sq_nonneg ‖stripState3Gam2 ξ‖])

theorem abs_c2Ext_sub_right_le {L l_lo l_hi s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : StripSobolev L l_lo l_hi s) (x y₁ y₂ : ℝ) :
    |FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 x y₁) -
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u (pt2 x y₂)| ≤
      c2ExtSobolevConst hs * ‖u‖ * |y₁ - y₂| := by
  let U := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u
  have hU_c2 : ContDiff ℝ 2 U := FractionalSobolev.contDiff_c2Ext
    (plane2_finrank_div_two_lt_sub_two hs) (stripRect L l_lo l_hi) u
  have hderiv : ∀ y : ℝ, HasDerivAt (fun t ↦ U (pt2 x t)) (fderiv ℝ U (pt2 x y) e2Plane) y :=
    fun y ↦ (hU_c2.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt y
      ((((hasDerivAt_id y).smul_const e2Plane).const_add (x • e1Plane)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ pt2_eq_add_smul x t) |>.congr_deriv (one_smul ℝ e2Plane))
  have hbd : ∀ y : ℝ, ‖fderiv ℝ U (pt2 x y) e2Plane‖ ≤ c2ExtSobolevConst hs * ‖u‖ := fun y ↦ by
    rw [Real.norm_eq_abs]
    simpa only [norm_e2Plane, mul_one] using
      (c2Ext_bounds hs (stripRect L l_lo l_hi) u (pt2 x y) e2Plane e2Plane).2.1
  rcases eq_or_ne y₁ y₂ with rfl | hne
  · simp only [sub_self, abs_zero, mul_zero, le_refl]
  · wlog hlt : y₂ < y₁ generalizing y₁ y₂
    · have hlt' : y₁ < y₂ := lt_of_le_of_ne (not_lt.mp hlt) hne
      simpa only [abs_sub_comm] using this y₂ y₁ hne.symm hlt'
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t ↦ U (pt2 x t))
      (fun t ↦ fderiv ℝ U (pt2 x t) e2Plane) hlt
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hderiv t)
    have heq : U (pt2 x y₁) - U (pt2 x y₂) = fderiv ℝ U (pt2 x c) e2Plane * (y₁ - y₂) := by
      have hsub : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [eq_div_iff hsub] at hc; exact hc.symm
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hbd c) (abs_nonneg _)

theorem abs_c2Ext_fderiv_sub_right_le {L l_lo l_hi s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : StripSobolev L l_lo l_hi s) (v : Plane2) (hv : ‖v‖ = 1) (x y₁ y₂ : ℝ) :
    |fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 x y₁) v -
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u) (pt2 x y₂) v| ≤
      c2ExtSobolevConst hs * ‖u‖ * |y₁ - y₂| := by
  let U := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u
  have hU_c2 : ContDiff ℝ 2 U := FractionalSobolev.contDiff_c2Ext
    (plane2_finrank_div_two_lt_sub_two hs) (stripRect L l_lo l_hi) u
  have h1 : ContDiff ℝ 1 (fun q ↦ fderiv ℝ U q v) :=
    (hU_c2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hderiv : ∀ y : ℝ, HasDerivAt (fun t ↦ fderiv ℝ U (pt2 x t) v)
      (fderiv ℝ (fun q ↦ fderiv ℝ U q v) (pt2 x y) e2Plane) y := fun y ↦
    (h1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt y
      ((((hasDerivAt_id y).smul_const e2Plane).const_add (x • e1Plane)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ pt2_eq_add_smul x t) |>.congr_deriv (one_smul ℝ e2Plane))
  have hbd : ∀ y : ℝ, |fderiv ℝ (fun q ↦ fderiv ℝ U q v) (pt2 x y) e2Plane| ≤
      c2ExtSobolevConst hs * ‖u‖ := fun y ↦ by
    simpa only [hv, norm_e2Plane, mul_one] using
      (c2Ext_bounds hs (stripRect L l_lo l_hi) u (pt2 x y) v e2Plane).2.2
  rcases eq_or_ne y₁ y₂ with rfl | hne
  · simp only [sub_self, abs_zero, mul_zero, le_refl]
  · wlog hlt : y₂ < y₁ generalizing y₁ y₂
    · have hlt' : y₁ < y₂ := lt_of_le_of_ne (not_lt.mp hlt) hne
      simpa only [abs_sub_comm] using this y₂ y₁ hne.symm hlt'
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t ↦ fderiv ℝ U (pt2 x t) v)
      (fun t ↦ fderiv ℝ (fun q ↦ fderiv ℝ U q v) (pt2 x t) e2Plane) hlt
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hderiv t)
    have heq : fderiv ℝ U (pt2 x y₁) v - fderiv ℝ U (pt2 x y₂) v =
        fderiv ℝ (fun q ↦ fderiv ℝ U q v) (pt2 x c) e2Plane * (y₁ - y₂) := by
      have hsub : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [eq_div_iff hsub] at hc; exact hc.symm
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbd c) (abs_nonneg _)

theorem abs_c2Ext_quad_taylor_sub_le {L l_lo l_hi s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (x y₀ y₁ y₂ : ℝ) :
    |(FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀ (pt2 x y₁) -
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀ (pt2 x y₀) -
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) (pt2 x y₀) e2Plane *
          (y₁ - y₀)) -
      (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀ (pt2 x y₂) -
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀ (pt2 x y₀) -
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) (pt2 x y₀) e2Plane *
          (y₂ - y₀))| ≤
      c2ExtSobolevConst hs * ‖u₀‖ * (|y₁ - y₀| + |y₂ - y₀|) * |y₁ - y₂| := by
  let U := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
  have hU_c2 : ContDiff ℝ 2 U := FractionalSobolev.contDiff_c2Ext
    (plane2_finrank_div_two_lt_sub_two hs) (stripRect L l_lo l_hi) u₀
  let c0 : ℝ := fderiv ℝ U (pt2 x y₀) e2Plane
  let ψ : ℝ → ℝ := fun t ↦ U (pt2 x t) - c0 * (t - y₀)
  have hψ_der : ∀ t : ℝ, HasDerivAt ψ (fderiv ℝ U (pt2 x t) e2Plane - c0) t := fun t ↦ by
    have hU := (hU_c2.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((((hasDerivAt_id t).smul_const e2Plane).const_add (x • e1Plane)).congr_of_eventuallyEq
        (Eventually.of_forall fun s' ↦ pt2_eq_add_smul x s') |>.congr_deriv (one_smul ℝ e2Plane))
    have hc : HasDerivAt (fun s' ↦ c0 * (s' - y₀)) c0 t := by
      simpa using ((hasDerivAt_id t).sub_const y₀).const_mul c0
    exact hU.sub hc
  have hψ_eq : (U (pt2 x y₁) - U (pt2 x y₀) - c0 * (y₁ - y₀)) -
      (U (pt2 x y₂) - U (pt2 x y₀) - c0 * (y₂ - y₀)) = ψ y₁ - ψ y₂ := by
    dsimp only [ψ]; ring
  rw [hψ_eq]
  clear hψ_eq
  rcases eq_or_ne y₁ y₂ with rfl | hne
  · simp only [sub_self, abs_zero, mul_zero, le_refl]
  · wlog hlt : y₂ < y₁ generalizing y₁ y₂
    · have hlt' : y₁ < y₂ := lt_of_le_of_ne (not_lt.mp hlt) hne
      rw [abs_sub_comm (ψ y₁) (ψ y₂), abs_sub_comm y₁ y₂, add_comm (|y₁ - y₀|)]
      exact this y₂ y₁ hne.symm hlt'
    obtain ⟨η, hη, hc⟩ := exists_hasDerivAt_eq_slope ψ
      (fun t ↦ fderiv ℝ U (pt2 x t) e2Plane - c0) hlt
      (fun t _ ↦ (hψ_der t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hψ_der t)
    have hdiff : ψ y₁ - ψ y₂ = (fderiv ℝ U (pt2 x η) e2Plane - c0) * (y₁ - y₂) := by
      have hsub : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [eq_div_iff hsub] at hc; exact hc.symm
    have hη_dist : |η - y₀| ≤ |y₁ - y₀| + |y₂ - y₀| := by
      rw [abs_le]
      have hy2 : -(|y₁ - y₀| + |y₂ - y₀|) ≤ y₂ - y₀ := by
        linarith [neg_abs_le (y₂ - y₀), abs_nonneg (y₁ - y₀)]
      have hy1 : y₁ - y₀ ≤ |y₁ - y₀| + |y₂ - y₀| := by
        linarith [le_abs_self (y₁ - y₀), abs_nonneg (y₂ - y₀)]
      exact ⟨by linarith [hη.1], by linarith [hη.2]⟩
    rw [hdiff, abs_mul]
    have hlip := abs_c2Ext_fderiv_sub_right_le hs u₀ e2Plane norm_e2Plane x η y₀
    have hb : |fderiv ℝ U (pt2 x η) e2Plane - c0| ≤
        c2ExtSobolevConst hs * ‖u₀‖ * (|y₁ - y₀| + |y₂ - y₀|) :=
      hlip.trans (mul_le_mul_of_nonneg_left hη_dist
        (mul_nonneg (c2ExtSobolevConst_pos hs).le (norm_nonneg u₀)))
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_eq (by ring)

theorem abs_c2Ext_fderiv2_quad_taylor_sub_le {L l_lo l_hi s : ℝ}
    (hl : l_lo < l_hi) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) {M₃ : ℝ≥0}
    (hLip : LipschitzOnWith M₃
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) q e2Plane) p)
      (closure (stripRect L l_lo l_hi)))
    (v : Plane2) (hv : ‖v‖ = 1) {x y₀ y₁ y₂ : ℝ} (hx : x ∈ Ioo 0 L)
    (hy₀ : y₀ ∈ Icc l_lo l_hi) (hy₁ : y₁ ∈ Icc l_lo l_hi) (hy₂ : y₂ ∈ Icc l_lo l_hi) :
    |(fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) (pt2 x y₁) v -
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) (pt2 x y₀) v -
        fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) q
          e2Plane) (pt2 x y₀) v * (y₁ - y₀)) -
      (fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) (pt2 x y₂) v -
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) (pt2 x y₀) v -
        fderiv ℝ (fun q ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) q
          e2Plane) (pt2 x y₀) v * (y₂ - y₀))| ≤
      (M₃ : ℝ) * (|y₁ - y₀| + |y₂ - y₀|) * |y₁ - y₂| := by
  let U := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
  have hU_c2 : ContDiff ℝ 2 U := FractionalSobolev.contDiff_c2Ext
    (plane2_finrank_div_two_lt_sub_two hs) (stripRect L l_lo l_hi) u₀
  have h1 : ContDiff ℝ 1 (fun q ↦ fderiv ℝ U q v) :=
    (hU_c2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hsymm : ∀ p : Plane2,
      fderiv ℝ (fun q ↦ fderiv ℝ U q v) p e2Plane =
        fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) p v := fun p ↦ by
    have hswap : ∀ a b : Plane2,
        fderiv ℝ (fun q ↦ fderiv ℝ U q a) p b = fderiv ℝ (fderiv ℝ U) p b a := fun a b ↦ by
      have hhd := ((hU_c2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
        one_ne_zero p).hasFDerivAt.clm_apply (hasFDerivAt_const a p)
      rw [hhd.fderiv]; simp
    rw [hswap, hswap]
    exact ((hU_c2.contDiffAt (x := p)).isSymmSndFDerivAt
      (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq e2Plane v
  let c0 : ℝ := fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) (pt2 x y₀) v
  let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ U (pt2 x t) v - c0 * (t - y₀)
  have hψ_der : ∀ t : ℝ,
      HasDerivAt ψ (fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) (pt2 x t) v - c0) t := fun t ↦ by
    have hU := (h1.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((((hasDerivAt_id t).smul_const e2Plane).const_add (x • e1Plane)).congr_of_eventuallyEq
        (Eventually.of_forall fun s' ↦ pt2_eq_add_smul x s') |>.congr_deriv (one_smul ℝ e2Plane))
    rw [hsymm (pt2 x t)] at hU
    have hc : HasDerivAt (fun s' ↦ c0 * (s' - y₀)) c0 t := by
      simpa using ((hasDerivAt_id t).sub_const y₀).const_mul c0
    exact hU.sub hc
  have hψ_eq : (fderiv ℝ U (pt2 x y₁) v - fderiv ℝ U (pt2 x y₀) v - c0 * (y₁ - y₀)) -
      (fderiv ℝ U (pt2 x y₂) v - fderiv ℝ U (pt2 x y₀) v - c0 * (y₂ - y₀)) = ψ y₁ - ψ y₂ := by
    dsimp only [ψ]; ring
  rw [hψ_eq]
  clear hψ_eq
  rcases eq_or_ne y₁ y₂ with rfl | hne
  · simp only [sub_self, abs_zero, mul_zero, le_refl]
  · wlog hlt : y₂ < y₁ generalizing y₁ y₂
    · have hlt' : y₁ < y₂ := lt_of_le_of_ne (not_lt.mp hlt) hne
      rw [abs_sub_comm (ψ y₁) (ψ y₂), abs_sub_comm y₁ y₂, add_comm (|y₁ - y₀|)]
      exact this hy₂ hy₁ hne.symm hlt'
    obtain ⟨η, hη, hc⟩ := exists_hasDerivAt_eq_slope ψ
      (fun t ↦ fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) (pt2 x t) v - c0) hlt
      (fun t _ ↦ (hψ_der t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hψ_der t)
    have hdiff : ψ y₁ - ψ y₂ =
        (fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) (pt2 x η) v - c0) * (y₁ - y₂) := by
      have hsub : y₁ - y₂ ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [eq_div_iff hsub] at hc; exact hc.symm
    have hη_Icc : η ∈ Icc l_lo l_hi := ⟨hy₂.1.trans hη.1.le, hη.2.le.trans hy₁.2⟩
    have hlip_clm := hLip.dist_le_mul (pt2 x η) (pt2_mem_closure_stripRect hl hx hη_Icc)
      (pt2 x y₀) (pt2_mem_closure_stripRect hl hx hy₀)
    rw [dist_eq_norm, dist_eq_norm, norm_pt2_sub_pt2_right] at hlip_clm
    have hval_le : |fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) (pt2 x η) v - c0| ≤
        (M₃ : ℝ) * |η - y₀| := by
      have hle := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) (pt2 x η) -
          fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) (pt2 x y₀)) v
      rw [sub_apply, Real.norm_eq_abs, hv, mul_one] at hle
      exact hle.trans hlip_clm
    have hη_dist : |η - y₀| ≤ |y₁ - y₀| + |y₂ - y₀| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (y₂ - y₀), abs_nonneg (y₁ - y₀), hη.1],
        by linarith [le_abs_self (y₁ - y₀), abs_nonneg (y₂ - y₀), hη.2]⟩
    rw [hdiff, abs_mul]
    have hb : |fderiv ℝ (fun q ↦ fderiv ℝ U q e2Plane) (pt2 x η) v - c0| ≤
        (M₃ : ℝ) * (|y₁ - y₀| + |y₂ - y₀|) :=
      hval_le.trans (mul_le_mul_of_nonneg_left hη_dist M₃.coe_nonneg)
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_eq (by ring)

theorem norm_IntervalL2_le_const_add_sum {L : ℝ} (hL : 0 < L) {n : ℕ}
    (f : IntervalL2 L) (g : Fin n → IntervalL2 L) (c₀ : ℝ) (c : Fin n → ℝ)
    (hc₀ : 0 ≤ c₀) (hc : ∀ i, 0 ≤ c i)
    (hle : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      |(f : ℝ → ℝ) x| ≤ c₀ + ∑ i, c i * |(g i : ℝ → ℝ) x|) :
    ‖f‖ ≤ √L * c₀ + ∑ i, c i * ‖g i‖ := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let absG : Fin n → IntervalL2 L := fun i ↦ (Lp.memLp (g i)).abs.toLp |⇑(g i)|
  have h1_mem : MemLp (fun _ : ℝ ↦ c₀) 2 (volume.restrict (Ioo 0 L)) := memLp_const c₀
  have hfin_mem : ∀ s : Finset (Fin n),
      MemLp (fun x : ℝ ↦ ∑ i ∈ s, c i * |(g i : ℝ → ℝ) x|) 2 (volume.restrict (Ioo 0 L)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun x : ℝ ↦ ∑ i ∈ insert a s, c i * |(g i : ℝ → ℝ) x|) =
          fun x ↦ c a * |(g a : ℝ → ℝ) x| + ∑ i ∈ s, c i * |(g i : ℝ → ℝ) x| :=
        funext fun x ↦ Finset.sum_insert ha
      rw [heq]
      exact ((Lp.memLp (g a)).abs.const_mul (c a)).add ih
  have hsum_mem :
      MemLp (fun x : ℝ ↦ c₀ + ∑ i, c i * |(g i : ℝ → ℝ) x|) 2 (volume.restrict (Ioo 0 L)) :=
    h1_mem.add (hfin_mem Finset.univ)
  have hnorm_le : ‖f‖ ≤ ‖hsum_mem.toLp _‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hle, hsum_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hs _
    rw [hs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
      (add_nonneg hc₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (abs_nonneg _)))]
    exact hx
  have h_eq : hsum_mem.toLp _ = h1_mem.toLp _ + ∑ i, c i • absG i := by
    rw [Lp.ext_iff]
    have hfin_ae : ∀ s : Finset (Fin n),
        (⇑(∑ i ∈ s, c i • absG i) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
          fun x ↦ ∑ i ∈ s, c i * |(g i : ℝ → ℝ) x| := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact (Lp.coeFn_zero ℝ 2 _).trans (Eventually.of_forall fun _ ↦ rfl)
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hsm : (⇑(c a • absG a) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
            fun x ↦ c a * |(g a : ℝ → ℝ) x| := by
          filter_upwards [Lp.coeFn_smul (c a) (absG a), (Lp.memLp (g a)).abs.coeFn_toLp] with
            x h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, show (absG a : ℝ → ℝ) x = |(g a : ℝ → ℝ) x| from h2]
        filter_upwards [Lp.coeFn_add (c a • absG a) (∑ i ∈ s, c i • absG i), hsm, ih] with
          x hadd hhead htail
        rw [hadd, Pi.add_apply, hhead, htail, Finset.sum_insert ha]
    filter_upwards [hsum_mem.coeFn_toLp, Lp.coeFn_add (h1_mem.toLp _) (∑ i, c i • absG i),
      h1_mem.coeFn_toLp, hfin_ae Finset.univ] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
  have hconst_norm : ‖h1_mem.toLp _‖ = √L * c₀ := by
    have hne0 : volume.restrict (Ioo 0 L) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]; linarith
    rw [MeasureTheory.Lp.norm_toLp, MeasureTheory.eLpNorm_const _ (by norm_num) hne0,
      Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_mul,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc₀, ENNReal.toReal_ofReal hc₀, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hL.le, Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, one_div]
    ring
  have hterm_norm : ∀ i : Fin n, ‖c i • absG i‖ = c i * ‖g i‖ := fun i ↦ by
    have hna : ‖absG i‖ = ‖g i‖ := by
      refine le_antisymm ?_ ?_
      · refine Lp.norm_le_norm_of_ae_le ?_
        exact ((Lp.memLp (g i)).abs.coeFn_toLp).mono fun x hx ↦ by
          rw [show (absG i : ℝ → ℝ) x = |(g i : ℝ → ℝ) x| from hx]
          simp only [Real.norm_eq_abs, abs_abs]; exact le_rfl
      · refine Lp.norm_le_norm_of_ae_le ?_
        exact ((Lp.memLp (g i)).abs.coeFn_toLp).mono fun x hx ↦ by
          rw [show (absG i : ℝ → ℝ) x = |(g i : ℝ → ℝ) x| from hx]
          simp only [Real.norm_eq_abs, abs_abs]; exact le_rfl
    rw [norm_smul, Real.norm_of_nonneg (hc i), hna]
  calc ‖f‖ ≤ ‖hsum_mem.toLp _‖ := hnorm_le
    _ = ‖h1_mem.toLp _ + ∑ i, c i • absG i‖ := by rw [h_eq]
    _ ≤ ‖h1_mem.toLp _‖ + ∑ i, ‖c i • absG i‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ = √L * c₀ + ∑ i, c i * ‖g i‖ := by simp only [hconst_norm, hterm_norm]

theorem exists_radius_intervalH1_mem_Icc {L l_lo l_hi : ℝ} (hL : 0 < L)
    (ℓ₀ : IntervalH1 L)
    (hℓ₀_in : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL ℓ₀ ⟨x, hx⟩ ∈ Ioo l_lo l_hi) :
    ∃ R₀ > 0, ∀ ℓ : IntervalH1 L, ‖ℓ - ℓ₀‖ ≤ R₀ →
      ∀ x (hx : x ∈ Icc 0 L),
        TauCeti.W1p.intervalRepresentativeL hL ℓ ⟨x, hx⟩ ∈ Icc l_lo l_hi := by
  let ϕ : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)
  let gap : ℝ → ℝ := fun x ↦ min (ϕ x - l_lo) (l_hi - ϕ x)
  have hϕ_cont : Continuous ϕ :=
    (TauCeti.W1p.intervalRepresentativeL hL ℓ₀).continuous.comp continuous_projIcc
  have hgap_cont : Continuous gap :=
    (hϕ_cont.sub continuous_const).min (continuous_const.sub hϕ_cont)
  obtain ⟨x_min, hx_min, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le)
    hgap_cont.continuousOn
  have hmin_pos : 0 < gap x_min := by
    have hmem := hℓ₀_in x_min hx_min
    have hproj : projIcc 0 L hL.le x_min = ⟨x_min, hx_min⟩ := projIcc_of_mem hL.le hx_min
    simp only [gap, ϕ, hproj, lt_min_iff, sub_pos]
    exact hmem
  let Sℓ := TauCeti.sobolevIntervalConst L
  have hS_pos : 0 < Sℓ := TauCeti.sobolevIntervalConst_pos hL
  refine ⟨gap x_min / Sℓ, div_pos hmin_pos hS_pos, fun ℓ hℓ x hx ↦ ?_⟩
  have hbd := TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hL (ℓ - ℓ₀) ⟨x, hx⟩
  simp only [sub_zero, map_sub, ContinuousMap.coe_sub, Pi.sub_apply] at hbd
  have hdist : |TauCeti.W1p.intervalRepresentativeL hL ℓ ⟨x, hx⟩ -
      TauCeti.W1p.intervalRepresentativeL hL ℓ₀ ⟨x, hx⟩| ≤ gap x_min := by
    calc _ ≤ Sℓ * ‖ℓ - ℓ₀‖ := hbd
      _ ≤ Sℓ * (gap x_min / Sℓ) := mul_le_mul_of_nonneg_left hℓ hS_pos.le
      _ = gap x_min := mul_div_cancel₀ _ hS_pos.ne'
  have hgap_x : gap x_min ≤ gap x := hmin hx
  have hproj : projIcc 0 L hL.le x = ⟨x, hx⟩ := projIcc_of_mem hL.le hx
  dsimp only [gap, ϕ] at hgap_x
  rw [hproj] at hgap_x
  rw [abs_le] at hdist
  have hml := min_le_left
    (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ ⟨x, hx⟩ - l_lo)
    (l_hi - TauCeti.W1p.intervalRepresentativeL hL ℓ₀ ⟨x, hx⟩)
  have hmr := min_le_right
    (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ ⟨x, hx⟩ - l_lo)
    (l_hi - TauCeti.W1p.intervalRepresentativeL hL ℓ₀ ⟨x, hx⟩)
  exact ⟨by linarith, by linarith⟩

theorem resTopSingle_split_eq {L l_lo l_hi s : ℝ} (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ u : StripSobolev L l_lo l_hi s) (gam₀ gam : IntervalL2 L) (dℓ₀ : IntervalL2 L)
    (ℓ₀_y ℓ_y dℓ_x x : ℝ) :
    let U₀ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
    let U := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u
    let δU := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u - u₀)
    let qU₀ : ℝ → ℝ := fun y ↦ U₀ (pt2 x y) - U₀ (pt2 x ℓ₀_y) -
      fderiv ℝ U₀ (pt2 x ℓ₀_y) e2Plane * (y - ℓ₀_y)
    let qUy : ℝ → ℝ := fun y ↦ fderiv ℝ U₀ (pt2 x y) e2Plane -
      fderiv ℝ U₀ (pt2 x ℓ₀_y) e2Plane -
      fderiv ℝ (fun q ↦ fderiv ℝ U₀ q e2Plane) (pt2 x ℓ₀_y) e2Plane * (y - ℓ₀_y)
    let qUx : ℝ → ℝ := fun y ↦ fderiv ℝ U₀ (pt2 x y) e1Plane -
      fderiv ℝ U₀ (pt2 x ℓ₀_y) e1Plane -
      fderiv ℝ (fun q ↦ fderiv ℝ U₀ q e2Plane) (pt2 x ℓ₀_y) e1Plane * (y - ℓ₀_y)
    (partialY (toProdFun U) (x, ℓ_y) - dℓ_x * partialX (toProdFun U) (x, ℓ_y) +
        gam x * U (pt2 x ℓ_y)) -
      (partialY (toProdFun U) (x, ℓ₀_y) - dℓ₀ x * partialX (toProdFun U) (x, ℓ₀_y) +
        gam₀ x * U (pt2 x ℓ₀_y)) +
      (-(partialYY (toProdFun U₀) (x, ℓ₀_y) - dℓ₀ x * partialXY (toProdFun U₀) (x, ℓ₀_y) +
          gam₀ x * partialY (toProdFun U₀) (x, ℓ₀_y)) * (ℓ_y - ℓ₀_y) +
        (dℓ_x - dℓ₀ x) * partialX (toProdFun U₀) (x, ℓ₀_y) -
        (gam x - gam₀ x) * U₀ (pt2 x ℓ₀_y)) =
      qUy ℓ_y + (fderiv ℝ δU (pt2 x ℓ_y) e2Plane - fderiv ℝ δU (pt2 x ℓ₀_y) e2Plane) -
      dℓ₀ x * qUx ℓ_y -
      dℓ_x * (fderiv ℝ δU (pt2 x ℓ_y) e1Plane - fderiv ℝ δU (pt2 x ℓ₀_y) e1Plane) -
      (dℓ_x - dℓ₀ x) * (fderiv ℝ U₀ (pt2 x ℓ_y) e1Plane - fderiv ℝ U₀ (pt2 x ℓ₀_y) e1Plane) -
      (dℓ_x - dℓ₀ x) * fderiv ℝ δU (pt2 x ℓ₀_y) e1Plane +
      gam₀ x * qU₀ ℓ_y +
      gam x * (δU (pt2 x ℓ_y) - δU (pt2 x ℓ₀_y)) +
      (gam x - gam₀ x) * (U₀ (pt2 x ℓ_y) - U₀ (pt2 x ℓ₀_y)) +
      (gam x - gam₀ x) * δU (pt2 x ℓ₀_y) := by
  intro U₀ U δU qU₀ qUy qUx
  have hU_eq : ∀ y, δU (pt2 x y) = U (pt2 x y) - U₀ (pt2 x y) := fun y ↦ by
    dsimp only [δU, U, U₀]; rw [FractionalSobolev.c2Ext_sub, Pi.sub_apply]
  have hfd_eq : ∀ v y,
      fderiv ℝ δU (pt2 x y) v = fderiv ℝ U (pt2 x y) v - fderiv ℝ U₀ (pt2 x y) v := fun v y ↦ by
    have hsub : u = u₀ + (u - u₀) := by abel
    have := c2Ext_fderiv_add hs (stripRect L l_lo l_hi) u₀ (u - u₀) (pt2 x y) v
    rw [← hsub] at this
    dsimp only [δU, U, U₀]; linarith
  dsimp only [U, U₀]
  rw [partialY_toProd_c2Ext_eq_fderiv hs, partialY_toProd_c2Ext_eq_fderiv hs,
    partialX_toProd_c2Ext_eq_fderiv hs, partialX_toProd_c2Ext_eq_fderiv hs,
    partialYY_toProd_c2Ext_eq_fderiv2 hs, partialXY_toProd_c2Ext_eq_fderiv2 hs,
    partialY_toProd_c2Ext_eq_fderiv hs, partialX_toProd_c2Ext_eq_fderiv hs]
  have h1 : fderiv ℝ U (pt2 x ℓ_y) e2Plane =
      fderiv ℝ U₀ (pt2 x ℓ_y) e2Plane + fderiv ℝ δU (pt2 x ℓ_y) e2Plane := by
    linarith [hfd_eq e2Plane ℓ_y]
  have h2 : fderiv ℝ U (pt2 x ℓ₀_y) e2Plane =
      fderiv ℝ U₀ (pt2 x ℓ₀_y) e2Plane + fderiv ℝ δU (pt2 x ℓ₀_y) e2Plane := by
    linarith [hfd_eq e2Plane ℓ₀_y]
  have h3 : fderiv ℝ U (pt2 x ℓ_y) e1Plane =
      fderiv ℝ U₀ (pt2 x ℓ_y) e1Plane + fderiv ℝ δU (pt2 x ℓ_y) e1Plane := by
    linarith [hfd_eq e1Plane ℓ_y]
  have h4 : fderiv ℝ U (pt2 x ℓ₀_y) e1Plane =
      fderiv ℝ U₀ (pt2 x ℓ₀_y) e1Plane + fderiv ℝ δU (pt2 x ℓ₀_y) e1Plane := by
    linarith [hfd_eq e1Plane ℓ₀_y]
  have h5 : U (pt2 x ℓ_y) = U₀ (pt2 x ℓ_y) + δU (pt2 x ℓ_y) := by linarith [hU_eq ℓ_y]
  have h6 : U (pt2 x ℓ₀_y) = U₀ (pt2 x ℓ₀_y) + δU (pt2 x ℓ₀_y) := by linarith [hU_eq ℓ₀_y]
  dsimp only [U, U₀] at h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6]
  dsimp only [qU₀, qUy, qUx, U₀]
  ring

end Papers.arxiv_2309_13617
