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
public import Papers.arxiv_2309_13617.Cauchy3RangeInvariance

import Papers.arxiv_2309_13617.Cauchy3Forward
import Papers.arxiv_2309_13617.Cauchy3RangeTaylor

/-!
# Problem 3a (Top-Boundary Residual Estimate): `resTopSingle_sub_norm_le`

Establishes the local two-point `L²(0, L)` bound `resTopSingle_sub_norm_le` on the top-boundary
graph impedance residual `resTopSingle` (`fracCauchy.tex:1119–1123`) for Kaltenbacher and Rundell
(`arXiv:2309.13617v1`, Section 3).

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

private lemma abs_ten_signed_sum_le (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : ℝ) :
    |a₁ + a₂ - a₃ - a₄ - a₅ - a₆ + a₇ + a₈ + a₉ + a₁₀| ≤
      (|a₁| + |a₂|) + |a₃| + |a₄| + |a₅| + |a₆| + |a₇| + |a₈| + |a₉| + |a₁₀| := by
  have s1 := abs_add_le (a₁ + a₂ - a₃ - a₄ - a₅ - a₆ + a₇ + a₈ + a₉) a₁₀
  have s2 := abs_add_le (a₁ + a₂ - a₃ - a₄ - a₅ - a₆ + a₇ + a₈) a₉
  have s3 := abs_add_le (a₁ + a₂ - a₃ - a₄ - a₅ - a₆ + a₇) a₈
  have s4 := abs_add_le (a₁ + a₂ - a₃ - a₄ - a₅ - a₆) a₇
  have s5 := abs_sub (a₁ + a₂ - a₃ - a₄ - a₅) a₆
  have s6 := abs_sub (a₁ + a₂ - a₃ - a₄) a₅
  have s7 := abs_sub (a₁ + a₂ - a₃) a₄
  have s8 := abs_sub (a₁ + a₂) a₃
  have s9 := abs_add_le a₁ a₂
  linarith

private lemma resTopSingle_sub_pointwise_alg
    (qUy1 qUy2 qUx1 qUx2 qU₀1 qU₀2
      dΔe2_1 dΔe2_0 dδ₁e2_1 dδ₁e2_0 dδ₂e2_1 dδ₂e2_2 dδ₂e2_0
      dℓ₀x dℓ₁x dℓ₂x δdℓ₂x Δdℓx
      dΔe1_1 dΔe1_0 dδ₁e1_1 dδ₁e1_0 dδ₂e1_1 dδ₂e1_2 dδ₂e1_0
      dU₀e1_1 dU₀e1_2 dU₀e1_0
      gam₀x gam₁x gam₂x δgam₂x Δgamx
      ΔU1 ΔU0 δU₁1 δU₁0 δU₂1 δU₂2 δU₂0
      U₀1 U₀2 U₀0 : ℝ)
    (hd1 : dℓ₁x = dℓ₂x + Δdℓx) (hd20 : δdℓ₂x = dℓ₂x - dℓ₀x)
    (hg1 : gam₁x = gam₂x + Δgamx) (hg20 : δgam₂x = gam₂x - gam₀x)
    (he2_1 : dδ₁e2_1 = dΔe2_1 + dδ₂e2_1) (he2_0 : dδ₁e2_0 = dΔe2_0 + dδ₂e2_0)
    (he1_1 : dδ₁e1_1 = dΔe1_1 + dδ₂e1_1) (he1_0 : dδ₁e1_0 = dΔe1_0 + dδ₂e1_0)
    (hU1 : δU₁1 = ΔU1 + δU₂1) (hU0 : δU₁0 = ΔU0 + δU₂0) :
    (qUy1 + (dδ₁e2_1 - dδ₁e2_0) - dℓ₀x * qUx1 - dℓ₁x * (dδ₁e1_1 - dδ₁e1_0) -
        (dℓ₁x - dℓ₀x) * (dU₀e1_1 - dU₀e1_0) - (dℓ₁x - dℓ₀x) * dδ₁e1_0 +
        gam₀x * qU₀1 + gam₁x * (δU₁1 - δU₁0) +
        (gam₁x - gam₀x) * (U₀1 - U₀0) + (gam₁x - gam₀x) * δU₁0) -
      (qUy2 + (dδ₂e2_2 - dδ₂e2_0) - dℓ₀x * qUx2 - dℓ₂x * (dδ₂e1_2 - dδ₂e1_0) -
        (dℓ₂x - dℓ₀x) * (dU₀e1_2 - dU₀e1_0) - (dℓ₂x - dℓ₀x) * dδ₂e1_0 +
        gam₀x * qU₀2 + gam₂x * (δU₂2 - δU₂0) +
        (gam₂x - gam₀x) * (U₀2 - U₀0) + (gam₂x - gam₀x) * δU₂0) =
      (qUy1 - qUy2) + ((dΔe2_1 - dΔe2_0) + (dδ₂e2_1 - dδ₂e2_2)) -
        dℓ₀x * (qUx1 - qUx2) -
        (Δdℓx * (dδ₁e1_1 - dδ₁e1_0) +
          dℓ₂x * ((dΔe1_1 - dΔe1_0) + (dδ₂e1_1 - dδ₂e1_2))) -
        (Δdℓx * (dU₀e1_1 - dU₀e1_0) + δdℓ₂x * (dU₀e1_1 - dU₀e1_2)) -
        (Δdℓx * dδ₁e1_0 + δdℓ₂x * dΔe1_0) +
        gam₀x * (qU₀1 - qU₀2) +
        (Δgamx * (δU₁1 - δU₁0) + gam₂x * ((ΔU1 - ΔU0) + (δU₂1 - δU₂2))) +
        (Δgamx * (U₀1 - U₀0) + δgam₂x * (U₀1 - U₀2)) +
        (Δgamx * δU₁0 + δgam₂x * ΔU0) := by
  subst hd1 hd20 hg1 hg20 he2_1 he2_0 he1_1 he1_0 hU1 hU0
  ring

private lemma resTopSingle_eval_ae_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ u : StripSobolev L l_lo l_hi s) (ℓ₀ ℓ : IntervalH1 L) (gam₀ gam : IntervalL2 L) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      ((resTopSingle hL hs u₀ u ℓ₀ ℓ gam₀ gam : IntervalL2 L) : ℝ → ℝ) x =
        let U₀ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
        let δU := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u - u₀)
        let ℓ₀_y := TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)
        let ℓ_y := TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x)
        let dℓ₀ := TauCeti.W1p.gradient ℓ₀
        let dℓ := TauCeti.W1p.gradient ℓ
        let qU₀ := fun y : ℝ ↦ U₀ (pt2 x y) - U₀ (pt2 x ℓ₀_y) -
          fderiv ℝ U₀ (pt2 x ℓ₀_y) e2Plane * (y - ℓ₀_y)
        let qUy := fun y : ℝ ↦ fderiv ℝ U₀ (pt2 x y) e2Plane -
          fderiv ℝ U₀ (pt2 x ℓ₀_y) e2Plane -
          fderiv ℝ (fun q ↦ fderiv ℝ U₀ q e2Plane) (pt2 x ℓ₀_y) e2Plane * (y - ℓ₀_y)
        let qUx := fun y : ℝ ↦ fderiv ℝ U₀ (pt2 x y) e1Plane -
          fderiv ℝ U₀ (pt2 x ℓ₀_y) e1Plane -
          fderiv ℝ (fun q ↦ fderiv ℝ U₀ q e2Plane) (pt2 x ℓ₀_y) e1Plane * (y - ℓ₀_y);
        -(qUy ℓ_y + (fderiv ℝ δU (pt2 x ℓ_y) e2Plane - fderiv ℝ δU (pt2 x ℓ₀_y) e2Plane) -
          dℓ₀ x * qUx ℓ_y -
          dℓ x * (fderiv ℝ δU (pt2 x ℓ_y) e1Plane - fderiv ℝ δU (pt2 x ℓ₀_y) e1Plane) -
          (dℓ x - dℓ₀ x) * (fderiv ℝ U₀ (pt2 x ℓ_y) e1Plane - fderiv ℝ U₀ (pt2 x ℓ₀_y) e1Plane) -
          (dℓ x - dℓ₀ x) * fderiv ℝ δU (pt2 x ℓ₀_y) e1Plane +
          gam₀ x * qU₀ ℓ_y +
          gam x * (δU (pt2 x ℓ_y) - δU (pt2 x ℓ₀_y)) +
          (gam x - gam₀ x) * (U₀ (pt2 x ℓ_y) - U₀ (pt2 x ℓ₀_y)) +
          (gam x - gam₀ x) * δU (pt2 x ℓ₀_y)) := by
  filter_upwards
    [Lp.coeFn_neg (impedanceGraphL2 hL hs u ℓ gam - impedanceGraphL2 hL hs u ℓ₀ gam₀ +
        shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (ℓ - ℓ₀, gam - gam₀))),
      Lp.coeFn_add (impedanceGraphL2 hL hs u ℓ gam - impedanceGraphL2 hL hs u ℓ₀ gam₀)
        (shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (ℓ - ℓ₀, gam - gam₀))),
      Lp.coeFn_sub (impedanceGraphL2 hL hs u ℓ gam) (impedanceGraphL2 hL hs u ℓ₀ gam₀),
      impedanceGraphL2_ae_eq hL hs u ℓ gam, impedanceGraphL2_ae_eq hL hs u ℓ₀ gam₀,
      shapeImpedanceLinCLM_ae_eq_gradient hL hs u₀ ℓ₀ gam₀ (ℓ - ℓ₀) (gam - gam₀),
      Lp.coeFn_sub gam gam₀,
      Lp.coeFn_sub (TauCeti.W1p.gradient ℓ) (TauCeti.W1p.gradient ℓ₀)] with
    x hneg hadd hsub hg1 hg0 hs1 hgf hdlf
  have hrep_sub : TauCeti.W1p.intervalRepresentativeL hL (ℓ - ℓ₀) (projIcc 0 L hL.le x) =
      TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x) -
        TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x) := by
    rw [map_sub, ContinuousMap.coe_sub, Pi.sub_apply]
  have hgrad_sub : TauCeti.W1p.gradient (ℓ - ℓ₀) x =
      TauCeti.W1p.gradient ℓ x - TauCeti.W1p.gradient ℓ₀ x := by
    have h : TauCeti.W1p.gradient (ℓ - ℓ₀) =
        TauCeti.W1p.gradient ℓ - TauCeti.W1p.gradient ℓ₀ := by
      simp only [← TauCeti.W1p.gradientL_apply, map_sub]
    rw [h, hdlf, Pi.sub_apply]
  have hgam_sub : (gam - gam₀) x = gam x - gam₀ x := by rw [hgf, Pi.sub_apply]
  have h_lhs :
      ((resTopSingle hL hs u₀ u ℓ₀ ℓ gam₀ gam : IntervalL2 L) : ℝ → ℝ) x =
        -((partialY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u))
              (x, TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x)) -
            TauCeti.W1p.gradient ℓ x *
              partialX (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u))
                (x, TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x)) +
            gam x * FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u
              (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x)))) -
          (partialY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u))
              (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) -
            TauCeti.W1p.gradient ℓ₀ x *
              partialX (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u))
                (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) +
            gam₀ x * FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u
              (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)))) +
          (-(partialYY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀))
                (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) -
              TauCeti.W1p.gradient ℓ₀ x *
                partialXY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀))
                  (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) +
              gam₀ x *
                partialY (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀))
                  (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) *
            (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x) -
              TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) +
            (TauCeti.W1p.gradient ℓ x - TauCeti.W1p.gradient ℓ₀ x) *
              partialX (toProdFun (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀))
                (x, TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)) -
            (gam x - gam₀ x) *
              FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
                (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))))) := by
    rw [resTopSingle_def, hneg, Pi.neg_apply, hadd, Pi.add_apply, hsub, Pi.sub_apply,
      hg1, hg0, hs1, hrep_sub, hgrad_sub, hgam_sub]
  rw [h_lhs]
  dsimp only
  congr 1
  have hsplit := resTopSingle_split_eq hs u₀ u gam₀ gam (TauCeti.W1p.gradient ℓ₀)
    (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))
    (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))
    (TauCeti.W1p.gradient ℓ x) x
  dsimp only at hsplit
  exact hsplit

private lemma resTopSingle_sub_ae_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ u₁ u₂ : StripSobolev L l_lo l_hi s) (ℓ₀ ℓ₁ ℓ₂ : IntervalH1 L)
    (gam₀ gam₁ gam₂ : IntervalL2 L) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      ((resTopSingle hL hs u₀ u₁ ℓ₀ ℓ₁ gam₀ gam₁ -
          resTopSingle hL hs u₀ u₂ ℓ₀ ℓ₂ gam₀ gam₂ : IntervalL2 L) : ℝ → ℝ) x =
        let U₀ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
        let δU₁ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₁ - u₀)
        let δU₂ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₂ - u₀)
        let ΔU := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₁ - u₂)
        let ℓ₀_f : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)
        let ℓ₁_f : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL ℓ₁ (projIcc 0 L hL.le x)
        let ℓ₂_f : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL ℓ₂ (projIcc 0 L hL.le x)
        let dℓ₀ := TauCeti.W1p.gradient ℓ₀
        let dℓ₂ := TauCeti.W1p.gradient ℓ₂
        let δdℓ₂ := TauCeti.W1p.gradient (ℓ₂ - ℓ₀)
        let Δdℓ := TauCeti.W1p.gradient (ℓ₁ - ℓ₂)
        let qU₀ := fun (y : ℝ) ↦ U₀ (pt2 x y) - U₀ (pt2 x (ℓ₀_f x)) -
          fderiv ℝ U₀ (pt2 x (ℓ₀_f x)) e2Plane * (y - ℓ₀_f x)
        let qUy := fun (y : ℝ) ↦ fderiv ℝ U₀ (pt2 x y) e2Plane -
          fderiv ℝ U₀ (pt2 x (ℓ₀_f x)) e2Plane -
          fderiv ℝ (fun q ↦ fderiv ℝ U₀ q e2Plane) (pt2 x (ℓ₀_f x)) e2Plane * (y - ℓ₀_f x)
        let qUx := fun (y : ℝ) ↦ fderiv ℝ U₀ (pt2 x y) e1Plane -
          fderiv ℝ U₀ (pt2 x (ℓ₀_f x)) e1Plane -
          fderiv ℝ (fun q ↦ fderiv ℝ U₀ q e2Plane) (pt2 x (ℓ₀_f x)) e1Plane * (y - ℓ₀_f x);
        -((qUy (ℓ₁_f x) - qUy (ℓ₂_f x)) +
          ((fderiv ℝ ΔU (pt2 x (ℓ₁_f x)) e2Plane - fderiv ℝ ΔU (pt2 x (ℓ₀_f x)) e2Plane) +
            (fderiv ℝ δU₂ (pt2 x (ℓ₁_f x)) e2Plane - fderiv ℝ δU₂ (pt2 x (ℓ₂_f x)) e2Plane)) -
          dℓ₀ x * (qUx (ℓ₁_f x) - qUx (ℓ₂_f x)) -
          (Δdℓ x * (fderiv ℝ δU₁ (pt2 x (ℓ₁_f x)) e1Plane -
              fderiv ℝ δU₁ (pt2 x (ℓ₀_f x)) e1Plane) +
            dℓ₂ x * ((fderiv ℝ ΔU (pt2 x (ℓ₁_f x)) e1Plane -
                fderiv ℝ ΔU (pt2 x (ℓ₀_f x)) e1Plane) +
              (fderiv ℝ δU₂ (pt2 x (ℓ₁_f x)) e1Plane - fderiv ℝ δU₂ (pt2 x (ℓ₂_f x)) e1Plane))) -
          (Δdℓ x * (fderiv ℝ U₀ (pt2 x (ℓ₁_f x)) e1Plane - fderiv ℝ U₀ (pt2 x (ℓ₀_f x)) e1Plane) +
            δdℓ₂ x * (fderiv ℝ U₀ (pt2 x (ℓ₁_f x)) e1Plane -
              fderiv ℝ U₀ (pt2 x (ℓ₂_f x)) e1Plane)) -
          (Δdℓ x * fderiv ℝ δU₁ (pt2 x (ℓ₀_f x)) e1Plane +
            δdℓ₂ x * fderiv ℝ ΔU (pt2 x (ℓ₀_f x)) e1Plane) +
          gam₀ x * (qU₀ (ℓ₁_f x) - qU₀ (ℓ₂_f x)) +
          ((gam₁ - gam₂) x * (δU₁ (pt2 x (ℓ₁_f x)) - δU₁ (pt2 x (ℓ₀_f x))) +
            gam₂ x * ((ΔU (pt2 x (ℓ₁_f x)) - ΔU (pt2 x (ℓ₀_f x))) +
              (δU₂ (pt2 x (ℓ₁_f x)) - δU₂ (pt2 x (ℓ₂_f x))))) +
          ((gam₁ - gam₂) x * (U₀ (pt2 x (ℓ₁_f x)) - U₀ (pt2 x (ℓ₀_f x))) +
            (gam₂ - gam₀) x * (U₀ (pt2 x (ℓ₁_f x)) - U₀ (pt2 x (ℓ₂_f x)))) +
          ((gam₁ - gam₂) x * δU₁ (pt2 x (ℓ₀_f x)) + (gam₂ - gam₀) x * ΔU (pt2 x (ℓ₀_f x)))) := by
  filter_upwards
    [Lp.coeFn_sub (resTopSingle hL hs u₀ u₁ ℓ₀ ℓ₁ gam₀ gam₁)
        (resTopSingle hL hs u₀ u₂ ℓ₀ ℓ₂ gam₀ gam₂),
      resTopSingle_eval_ae_eq hL hs u₀ u₁ ℓ₀ ℓ₁ gam₀ gam₁,
      resTopSingle_eval_ae_eq hL hs u₀ u₂ ℓ₀ ℓ₂ gam₀ gam₂,
      Lp.coeFn_sub gam₂ gam₀, Lp.coeFn_sub gam₁ gam₂,
      Lp.coeFn_sub (TauCeti.W1p.gradient ℓ₂) (TauCeti.W1p.gradient ℓ₀),
      Lp.coeFn_sub (TauCeti.W1p.gradient ℓ₁) (TauCeti.W1p.gradient ℓ₂)] with
    x htop he1 he2 hgf2 hgfΔ hdlf2 hdlfΔ
  rw [htop, Pi.sub_apply, he1, he2,
    show ∀ a b : ℝ, -a - -b = -(a - b) from fun _ _ ↦ by ring]
  congr 1
  dsimp only
  have h_grad_sub : ∀ a b : IntervalH1 L,
      TauCeti.W1p.gradient (a - b) = TauCeti.W1p.gradient a - TauCeti.W1p.gradient b := fun a b ↦ by
    simp only [← TauCeti.W1p.gradientL_apply, map_sub]
  have hd1 : TauCeti.W1p.gradient ℓ₁ x =
      TauCeti.W1p.gradient ℓ₂ x + TauCeti.W1p.gradient (ℓ₁ - ℓ₂) x := by
    rw [h_grad_sub ℓ₁ ℓ₂, hdlfΔ, Pi.sub_apply, add_sub_cancel]
  have hd20 : TauCeti.W1p.gradient (ℓ₂ - ℓ₀) x =
      TauCeti.W1p.gradient ℓ₂ x - TauCeti.W1p.gradient ℓ₀ x := by
    rw [h_grad_sub ℓ₂ ℓ₀, hdlf2, Pi.sub_apply]
  have hg1 : gam₁ x = gam₂ x + (gam₁ - gam₂) x := by rw [hgfΔ, Pi.sub_apply, add_sub_cancel]
  have hg20 : (gam₂ - gam₀) x = gam₂ x - gam₀ x := by rw [hgf2, Pi.sub_apply]
  let y₀ := TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)
  let y₁ := TauCeti.W1p.intervalRepresentativeL hL ℓ₁ (projIcc 0 L hL.le x)
  let y₂ := TauCeti.W1p.intervalRepresentativeL hL ℓ₂ (projIcc 0 L hL.le x)
  have hU_Δ : ∀ y : ℝ, FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₁ - u₂) (pt2 x y) =
      FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₁ - u₀) (pt2 x y) -
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₂ - u₀) (pt2 x y) := fun y ↦ by
    have h : u₁ - u₂ = (u₁ - u₀) - (u₂ - u₀) := by abel
    rw [h, FractionalSobolev.c2Ext_sub, Pi.sub_apply]
  have hfd_Δ : ∀ (v : Plane2) (y : ℝ),
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₁ - u₂)) (pt2 x y) v =
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₁ - u₀)) (pt2 x y) v -
          fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₂ - u₀)) (pt2 x y) v :=
    fun v y ↦ by
      have he := c2Ext_fderiv_add hs (stripRect L l_lo l_hi) (u₁ - u₂) (u₂ - u₀) (pt2 x y) v
      rw [show (u₁ - u₂) + (u₂ - u₀) = u₁ - u₀ by abel] at he
      exact eq_sub_of_add_eq he.symm
  have hfd_e2_1 := eq_add_of_sub_eq (hfd_Δ e2Plane y₁).symm
  have hfd_e2_0 := eq_add_of_sub_eq (hfd_Δ e2Plane y₀).symm
  have hfd_e1_1 := eq_add_of_sub_eq (hfd_Δ e1Plane y₁).symm
  have hfd_e1_0 := eq_add_of_sub_eq (hfd_Δ e1Plane y₀).symm
  have hU_1 := eq_add_of_sub_eq (hU_Δ y₁).symm
  have hU_0 := eq_add_of_sub_eq (hU_Δ y₀).symm
  let U₀ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
  let δU₁ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₁ - u₀)
  let δU₂ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₂ - u₀)
  let ΔU := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₁ - u₂)
  exact resTopSingle_sub_pointwise_alg
    (fderiv ℝ U₀ (pt2 x y₁) e2Plane - fderiv ℝ U₀ (pt2 x y₀) e2Plane -
      fderiv ℝ (fun q ↦ fderiv ℝ U₀ q e2Plane) (pt2 x y₀) e2Plane * (y₁ - y₀))
    (fderiv ℝ U₀ (pt2 x y₂) e2Plane - fderiv ℝ U₀ (pt2 x y₀) e2Plane -
      fderiv ℝ (fun q ↦ fderiv ℝ U₀ q e2Plane) (pt2 x y₀) e2Plane * (y₂ - y₀))
    (fderiv ℝ U₀ (pt2 x y₁) e1Plane - fderiv ℝ U₀ (pt2 x y₀) e1Plane -
      fderiv ℝ (fun q ↦ fderiv ℝ U₀ q e2Plane) (pt2 x y₀) e1Plane * (y₁ - y₀))
    (fderiv ℝ U₀ (pt2 x y₂) e1Plane - fderiv ℝ U₀ (pt2 x y₀) e1Plane -
      fderiv ℝ (fun q ↦ fderiv ℝ U₀ q e2Plane) (pt2 x y₀) e1Plane * (y₂ - y₀))
    (U₀ (pt2 x y₁) - U₀ (pt2 x y₀) - fderiv ℝ U₀ (pt2 x y₀) e2Plane * (y₁ - y₀))
    (U₀ (pt2 x y₂) - U₀ (pt2 x y₀) - fderiv ℝ U₀ (pt2 x y₀) e2Plane * (y₂ - y₀))
    (fderiv ℝ ΔU (pt2 x y₁) e2Plane) (fderiv ℝ ΔU (pt2 x y₀) e2Plane)
    (fderiv ℝ δU₁ (pt2 x y₁) e2Plane) (fderiv ℝ δU₁ (pt2 x y₀) e2Plane)
    (fderiv ℝ δU₂ (pt2 x y₁) e2Plane) (fderiv ℝ δU₂ (pt2 x y₂) e2Plane)
    (fderiv ℝ δU₂ (pt2 x y₀) e2Plane)
    (TauCeti.W1p.gradient ℓ₀ x) (TauCeti.W1p.gradient ℓ₁ x) (TauCeti.W1p.gradient ℓ₂ x)
    (TauCeti.W1p.gradient (ℓ₂ - ℓ₀) x) (TauCeti.W1p.gradient (ℓ₁ - ℓ₂) x)
    (fderiv ℝ ΔU (pt2 x y₁) e1Plane) (fderiv ℝ ΔU (pt2 x y₀) e1Plane)
    (fderiv ℝ δU₁ (pt2 x y₁) e1Plane) (fderiv ℝ δU₁ (pt2 x y₀) e1Plane)
    (fderiv ℝ δU₂ (pt2 x y₁) e1Plane) (fderiv ℝ δU₂ (pt2 x y₂) e1Plane)
    (fderiv ℝ δU₂ (pt2 x y₀) e1Plane)
    (fderiv ℝ U₀ (pt2 x y₁) e1Plane) (fderiv ℝ U₀ (pt2 x y₂) e1Plane)
    (fderiv ℝ U₀ (pt2 x y₀) e1Plane)
    (gam₀ x) (gam₁ x) (gam₂ x) ((gam₂ - gam₀) x) ((gam₁ - gam₂) x)
    (ΔU (pt2 x y₁)) (ΔU (pt2 x y₀))
    (δU₁ (pt2 x y₁)) (δU₁ (pt2 x y₀))
    (δU₂ (pt2 x y₁)) (δU₂ (pt2 x y₂)) (δU₂ (pt2 x y₀))
    (U₀ (pt2 x y₁)) (U₀ (pt2 x y₂)) (U₀ (pt2 x y₀))
    hd1 hd20 hg1 hg20 hfd_e2_1 hfd_e2_0 hfd_e1_1 hfd_e1_0 hU_1 hU_0

private lemma resTopSingle_sub_norm_raw_le {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi)
    (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    {M₃ : ℝ≥0}
    (hLip : LipschitzOnWith M₃
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) q e2Plane) p)
      (closure (stripRect L l_lo l_hi)))
    (hℓ₀_in : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL ℓ₀ ⟨x, hx⟩ ∈ Icc l_lo l_hi)
    {R : ℝ} (hR : 0 ≤ R)
    (u₁ u₂ : StripSobolev L l_lo l_hi s) (ℓ₁ ℓ₂ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L)
    (hℓ₁_in : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL ℓ₁ ⟨x, hx⟩ ∈ Icc l_lo l_hi)
    (hℓ₂_in : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL ℓ₂ ⟨x, hx⟩ ∈ Icc l_lo l_hi)
    (hb₁ : ‖u₁ - u₀‖ ≤ R ∧ ‖ℓ₁ - ℓ₀‖ ≤ R ∧ ‖gam₁ - gam₀‖ ≤ R) :
    let Sℓ := TauCeti.sobolevIntervalConst L
    let C := c2ExtSobolevConst hs
    let K₁ := ‖u₁ - u₀‖ + ‖ℓ₁ - ℓ₀‖ + ‖gam₁ - gam₀‖
    let K₂ := ‖u₂ - u₀‖ + ‖ℓ₂ - ℓ₀‖ + ‖gam₂ - gam₀‖
    let KΔ := ‖u₁ - u₂‖ + ‖ℓ₁ - ℓ₂‖ + ‖gam₁ - gam₂‖
    let gVec : Fin 8 → IntervalL2 L :=
      ![gam₀, TauCeti.W1p.gradient ℓ₀, gam₂, gam₁ - gam₂, TauCeti.W1p.gradient ℓ₂,
        TauCeti.W1p.gradient (ℓ₁ - ℓ₂), gam₂ - gam₀, TauCeti.W1p.gradient (ℓ₂ - ℓ₀)]
    let c₀ := (M₃ : ℝ) * Sℓ ^ 2 * (K₁ + K₂) * KΔ + C * Sℓ * (K₁ + K₂) * KΔ
    let cVec : Fin 8 → ℝ :=
      ![C * ‖u₀‖ * Sℓ ^ 2 * (K₁ + K₂) * KΔ,
        (M₃ : ℝ) * Sℓ ^ 2 * (K₁ + K₂) * KΔ,
        C * Sℓ * (K₁ + K₂) * KΔ,
        (C * Sℓ * R + C * ‖u₀‖ * Sℓ + C) * (K₁ + K₂),
        C * Sℓ * (K₁ + K₂) * KΔ,
        (C * Sℓ * R + C * ‖u₀‖ * Sℓ + C) * (K₁ + K₂),
        (C * ‖u₀‖ * Sℓ + C) * KΔ,
        (C * ‖u₀‖ * Sℓ + C) * KΔ]
    ‖resTopSingle hL hs u₀ u₁ ℓ₀ ℓ₁ gam₀ gam₁ -
        resTopSingle hL hs u₀ u₂ ℓ₀ ℓ₂ gam₀ gam₂‖ ≤
      √L * c₀ + ∑ i : Fin 8, cVec i * ‖gVec i‖ := by
  intro Sℓ C K₁ K₂ KΔ gVec c₀ cVec
  have hS_pos : 0 < Sℓ := TauCeti.sobolevIntervalConst_pos hL
  have hC_pos : 0 < C := c2ExtSobolevConst_pos hs
  have hS_nn : 0 ≤ Sℓ := hS_pos.le
  have hC_nn : 0 ≤ C := hC_pos.le
  have hM₃_nn : 0 ≤ (M₃ : ℝ) := M₃.coe_nonneg
  let δu₁ := u₁ - u₀
  let δu₂ := u₂ - u₀
  let Δu := u₁ - u₂
  let δℓ₁ := ℓ₁ - ℓ₀
  let δℓ₂ := ℓ₂ - ℓ₀
  let Δℓ := ℓ₁ - ℓ₂
  let δgam₁ := gam₁ - gam₀
  let δgam₂ := gam₂ - gam₀
  let Δgam := gam₁ - gam₂
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hKΔ : 0 ≤ KΔ := by positivity
  have hδu₁_le : ‖δu₁‖ ≤ K₁ := le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg le_rfl (norm_nonneg _)) (norm_nonneg _)
  have hδu₁_sum : ‖δu₁‖ ≤ K₁ + K₂ := hδu₁_le.trans (le_add_of_nonneg_right hK₂)
  have hδℓ₁_le : ‖δℓ₁‖ ≤ K₁ := le_add_of_le_of_nonneg
    (le_add_of_nonneg_of_le (norm_nonneg _) le_rfl) (norm_nonneg _)
  have hδℓ₁_sum : ‖δℓ₁‖ ≤ K₁ + K₂ := hδℓ₁_le.trans (le_add_of_nonneg_right hK₂)
  have hδu₂_le : ‖δu₂‖ ≤ K₂ := le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg le_rfl (norm_nonneg _)) (norm_nonneg _)
  have hδℓ₂_le : ‖δℓ₂‖ ≤ K₂ := le_add_of_le_of_nonneg
    (le_add_of_nonneg_of_le (norm_nonneg _) le_rfl) (norm_nonneg _)
  have hΔu_le : ‖Δu‖ ≤ KΔ := le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg le_rfl (norm_nonneg _)) (norm_nonneg _)
  have hΔℓ_le : ‖Δℓ‖ ≤ KΔ := le_add_of_le_of_nonneg
    (le_add_of_nonneg_of_le (norm_nonneg _) le_rfl) (norm_nonneg _)
  let U₀ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
  let δU₁ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) δu₁
  let δU₂ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) δu₂
  let ΔU := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) Δu
  let ℓ₀_f : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)
  let ℓ₁_f : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL ℓ₁ (projIcc 0 L hL.le x)
  let ℓ₂_f : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL ℓ₂ (projIcc 0 L hL.le x)
  let dℓ₀ := TauCeti.W1p.gradient ℓ₀
  let dℓ₂ := TauCeti.W1p.gradient ℓ₂
  let δdℓ₂ := TauCeti.W1p.gradient δℓ₂
  let Δdℓ := TauCeti.W1p.gradient Δℓ
  have hc₀_nn : 0 ≤ c₀ := by
    dsimp only [c₀]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM₃_nn (sq_nonneg _))
      (add_nonneg hK₁ hK₂)) hKΔ)
      (mul_nonneg (mul_nonneg (mul_nonneg hC_nn hS_nn) (add_nonneg hK₁ hK₂)) hKΔ)
  have hcVec_nn : ∀ i : Fin 8, 0 ≤ cVec i := fun i ↦ by
    dsimp only [cVec]
    fin_cases i <;> dsimp <;> positivity
  have h_ae : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      |((resTopSingle hL hs u₀ u₁ ℓ₀ ℓ₁ gam₀ gam₁ -
          resTopSingle hL hs u₀ u₂ ℓ₀ ℓ₂ gam₀ gam₂ : IntervalL2 L) : ℝ → ℝ) x| ≤
        c₀ + ∑ i : Fin 8, cVec i * |(gVec i : ℝ → ℝ) x| := by
    filter_upwards [resTopSingle_sub_ae_eq hL hs u₀ u₁ u₂ ℓ₀ ℓ₁ ℓ₂ gam₀ gam₁ gam₂,
      ae_restrict_mem measurableSet_Ioo] with x hval_eval hx
    have hx_Icc := Ioo_subset_Icc_self hx
    have hproj : projIcc 0 L hL.le x = ⟨x, hx_Icc⟩ := projIcc_of_mem hL.le hx_Icc
    have hrep_sub : ∀ (a b : IntervalH1 L),
        TauCeti.W1p.intervalRepresentativeL hL (a - b) (projIcc 0 L hL.le x) =
          TauCeti.W1p.intervalRepresentativeL hL a (projIcc 0 L hL.le x) -
            TauCeti.W1p.intervalRepresentativeL hL b (projIcc 0 L hL.le x) := fun a b ↦ by
      rw [map_sub, ContinuousMap.coe_sub, Pi.sub_apply]
    have hℓ_bound : ∀ (a : IntervalH1 L),
        |TauCeti.W1p.intervalRepresentativeL hL a (projIcc 0 L hL.le x)| ≤ Sℓ * ‖a‖ := fun a ↦ by
      have hb := TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hL a
        ⟨x, hx_Icc⟩
      simpa only [sub_zero, hproj] using hb
    have hδℓ₁_x : |ℓ₁_f x - ℓ₀_f x| ≤ Sℓ * ‖δℓ₁‖ := by
      dsimp only [ℓ₁_f, ℓ₀_f, δℓ₁]; rw [← hrep_sub ℓ₁ ℓ₀]; exact hℓ_bound (ℓ₁ - ℓ₀)
    have hδℓ₂_x : |ℓ₂_f x - ℓ₀_f x| ≤ Sℓ * ‖δℓ₂‖ := by
      dsimp only [ℓ₂_f, ℓ₀_f, δℓ₂]; rw [← hrep_sub ℓ₂ ℓ₀]; exact hℓ_bound (ℓ₂ - ℓ₀)
    have hΔℓ_x : |ℓ₁_f x - ℓ₂_f x| ≤ Sℓ * ‖Δℓ‖ := by
      dsimp only [ℓ₁_f, ℓ₂_f, Δℓ]; rw [← hrep_sub ℓ₁ ℓ₂]; exact hℓ_bound (ℓ₁ - ℓ₂)
    have hy₀_in : ℓ₀_f x ∈ Icc l_lo l_hi := by simpa only [ℓ₀_f, hproj] using hℓ₀_in x hx_Icc
    have hy₁_in : ℓ₁_f x ∈ Icc l_lo l_hi := by simpa only [ℓ₁_f, hproj] using hℓ₁_in x hx_Icc
    have hy₂_in : ℓ₂_f x ∈ Icc l_lo l_hi := by simpa only [ℓ₂_f, hproj] using hℓ₂_in x hx_Icc
    let qU₀ := fun (y : ℝ) ↦ U₀ (pt2 x y) - U₀ (pt2 x (ℓ₀_f x)) -
      fderiv ℝ U₀ (pt2 x (ℓ₀_f x)) e2Plane * (y - ℓ₀_f x)
    let qUy := fun (y : ℝ) ↦ fderiv ℝ U₀ (pt2 x y) e2Plane -
      fderiv ℝ U₀ (pt2 x (ℓ₀_f x)) e2Plane -
      fderiv ℝ (fun q ↦ fderiv ℝ U₀ q e2Plane) (pt2 x (ℓ₀_f x)) e2Plane * (y - ℓ₀_f x)
    let qUx := fun (y : ℝ) ↦ fderiv ℝ U₀ (pt2 x y) e1Plane -
      fderiv ℝ U₀ (pt2 x (ℓ₀_f x)) e1Plane -
      fderiv ℝ (fun q ↦ fderiv ℝ U₀ q e2Plane) (pt2 x (ℓ₀_f x)) e1Plane * (y - ℓ₀_f x)
    have hsum_bd : |ℓ₁_f x - ℓ₀_f x| + |ℓ₂_f x - ℓ₀_f x| ≤ Sℓ * (K₁ + K₂) := by
      calc |ℓ₁_f x - ℓ₀_f x| + |ℓ₂_f x - ℓ₀_f x| ≤ Sℓ * ‖δℓ₁‖ + Sℓ * ‖δℓ₂‖ :=
          add_le_add hδℓ₁_x hδℓ₂_x
        _ ≤ Sℓ * K₁ + Sℓ * K₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hδℓ₁_le hS_nn)
            (mul_le_mul_of_nonneg_left hδℓ₂_le hS_nn)
        _ = Sℓ * (K₁ + K₂) := (mul_add Sℓ K₁ K₂).symm
    have hdiff_bd : |ℓ₁_f x - ℓ₂_f x| ≤ Sℓ * KΔ :=
      hΔℓ_x.trans (mul_le_mul_of_nonneg_left hΔℓ_le hS_nn)
    have hqUy : |qUy (ℓ₁_f x) - qUy (ℓ₂_f x)| ≤ (M₃ : ℝ) * Sℓ ^ 2 * (K₁ + K₂) * KΔ := by
      refine (abs_c2Ext_fderiv2_quad_taylor_sub_le hl hs u₀ hLip e2Plane norm_e2Plane hx
        hy₀_in hy₁_in hy₂_in).trans ?_
      have hmul : (M₃ : ℝ) * (|ℓ₁_f x - ℓ₀_f x| + |ℓ₂_f x - ℓ₀_f x|) * |ℓ₁_f x - ℓ₂_f x| ≤
          (M₃ : ℝ) * (Sℓ * (K₁ + K₂)) * (Sℓ * KΔ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum_bd hM₃_nn) hdiff_bd (abs_nonneg _)
          (mul_nonneg hM₃_nn (mul_nonneg hS_nn (add_nonneg hK₁ hK₂)))
      exact hmul.trans_eq (by ring)
    have hqUx : |qUx (ℓ₁_f x) - qUx (ℓ₂_f x)| ≤ (M₃ : ℝ) * Sℓ ^ 2 * (K₁ + K₂) * KΔ := by
      refine (abs_c2Ext_fderiv2_quad_taylor_sub_le hl hs u₀ hLip e1Plane norm_e1Plane hx
        hy₀_in hy₁_in hy₂_in).trans ?_
      have hmul : (M₃ : ℝ) * (|ℓ₁_f x - ℓ₀_f x| + |ℓ₂_f x - ℓ₀_f x|) * |ℓ₁_f x - ℓ₂_f x| ≤
          (M₃ : ℝ) * (Sℓ * (K₁ + K₂)) * (Sℓ * KΔ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum_bd hM₃_nn) hdiff_bd (abs_nonneg _)
          (mul_nonneg hM₃_nn (mul_nonneg hS_nn (add_nonneg hK₁ hK₂)))
      exact hmul.trans_eq (by ring)
    have hqU₀ : |qU₀ (ℓ₁_f x) - qU₀ (ℓ₂_f x)| ≤ C * ‖u₀‖ * Sℓ ^ 2 * (K₁ + K₂) * KΔ := by
      refine (abs_c2Ext_quad_taylor_sub_le hs u₀ x (ℓ₀_f x) (ℓ₁_f x) (ℓ₂_f x)).trans ?_
      have hmul : C * ‖u₀‖ * (|ℓ₁_f x - ℓ₀_f x| + |ℓ₂_f x - ℓ₀_f x|) * |ℓ₁_f x - ℓ₂_f x| ≤
          C * ‖u₀‖ * (Sℓ * (K₁ + K₂)) * (Sℓ * KΔ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum_bd (mul_nonneg hC_nn (norm_nonneg u₀)))
          hdiff_bd (abs_nonneg _) (mul_nonneg (mul_nonneg hC_nn (norm_nonneg u₀))
            (mul_nonneg hS_nn (add_nonneg hK₁ hK₂)))
      exact hmul.trans_eq (by ring)
    have hfderiv_pair : ∀ (v : Plane2), ‖v‖ = 1 →
        |(fderiv ℝ ΔU (pt2 x (ℓ₁_f x)) v - fderiv ℝ ΔU (pt2 x (ℓ₀_f x)) v) +
          (fderiv ℝ δU₂ (pt2 x (ℓ₁_f x)) v - fderiv ℝ δU₂ (pt2 x (ℓ₂_f x)) v)| ≤
          C * Sℓ * (K₁ + K₂) * KΔ := fun v hv ↦ by
      have ha := abs_c2Ext_fderiv_sub_right_le hs Δu v hv x (ℓ₁_f x) (ℓ₀_f x)
      have hb := abs_c2Ext_fderiv_sub_right_le hs δu₂ v hv x (ℓ₁_f x) (ℓ₂_f x)
      have h1 : C * ‖Δu‖ * |ℓ₁_f x - ℓ₀_f x| ≤ C * KΔ * (Sℓ * K₁) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hΔu_le hC_nn)
          (hδℓ₁_x.trans (mul_le_mul_of_nonneg_left hδℓ₁_le hS_nn)) (abs_nonneg _)
          (mul_nonneg hC_nn hKΔ)
      have h2 : C * ‖δu₂‖ * |ℓ₁_f x - ℓ₂_f x| ≤ C * K₂ * (Sℓ * KΔ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hδu₂_le hC_nn) hdiff_bd (abs_nonneg _)
          (mul_nonneg hC_nn hK₂)
      exact (abs_add_le _ _).trans ((add_le_add (ha.trans h1) (hb.trans h2)).trans_eq (by ring))
    have hU_pair :
        |(ΔU (pt2 x (ℓ₁_f x)) - ΔU (pt2 x (ℓ₀_f x))) +
          (δU₂ (pt2 x (ℓ₁_f x)) - δU₂ (pt2 x (ℓ₂_f x)))| ≤ C * Sℓ * (K₁ + K₂) * KΔ := by
      have ha := abs_c2Ext_sub_right_le hs Δu x (ℓ₁_f x) (ℓ₀_f x)
      have hb := abs_c2Ext_sub_right_le hs δu₂ x (ℓ₁_f x) (ℓ₂_f x)
      have h1 : C * ‖Δu‖ * |ℓ₁_f x - ℓ₀_f x| ≤ C * KΔ * (Sℓ * K₁) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hΔu_le hC_nn)
          (hδℓ₁_x.trans (mul_le_mul_of_nonneg_left hδℓ₁_le hS_nn)) (abs_nonneg _)
          (mul_nonneg hC_nn hKΔ)
      have h2 : C * ‖δu₂‖ * |ℓ₁_f x - ℓ₂_f x| ≤ C * K₂ * (Sℓ * KΔ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hδu₂_le hC_nn) hdiff_bd (abs_nonneg _)
          (mul_nonneg hC_nn hK₂)
      exact (abs_add_le _ _).trans ((add_le_add (ha.trans h1) (hb.trans h2)).trans_eq (by ring))
    have hδU₁_fd_e1 : |fderiv ℝ δU₁ (pt2 x (ℓ₁_f x)) e1Plane -
        fderiv ℝ δU₁ (pt2 x (ℓ₀_f x)) e1Plane| ≤ C * Sℓ * R * (K₁ + K₂) := by
      have ha := abs_c2Ext_fderiv_sub_right_le hs δu₁ e1Plane norm_e1Plane x (ℓ₁_f x) (ℓ₀_f x)
      have h1 : C * ‖δu₁‖ * |ℓ₁_f x - ℓ₀_f x| ≤ C * (K₁ + K₂) * (Sℓ * R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hδu₁_sum hC_nn)
          (hδℓ₁_x.trans (mul_le_mul_of_nonneg_left hb₁.2.1 hS_nn)) (abs_nonneg _)
          (mul_nonneg hC_nn (add_nonneg hK₁ hK₂))
      exact ha.trans (h1.trans_eq (by ring))
    have hδU₁_diff : |δU₁ (pt2 x (ℓ₁_f x)) - δU₁ (pt2 x (ℓ₀_f x))| ≤ C * Sℓ * R * (K₁ + K₂) := by
      have ha := abs_c2Ext_sub_right_le hs δu₁ x (ℓ₁_f x) (ℓ₀_f x)
      have h1 : C * ‖δu₁‖ * |ℓ₁_f x - ℓ₀_f x| ≤ C * (K₁ + K₂) * (Sℓ * R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hδu₁_sum hC_nn)
          (hδℓ₁_x.trans (mul_le_mul_of_nonneg_left hb₁.2.1 hS_nn)) (abs_nonneg _)
          (mul_nonneg hC_nn (add_nonneg hK₁ hK₂))
      exact ha.trans (h1.trans_eq (by ring))
    have hU₀_fd_10 : |fderiv ℝ U₀ (pt2 x (ℓ₁_f x)) e1Plane -
        fderiv ℝ U₀ (pt2 x (ℓ₀_f x)) e1Plane| ≤ C * ‖u₀‖ * Sℓ * (K₁ + K₂) := by
      have ha := abs_c2Ext_fderiv_sub_right_le hs u₀ e1Plane norm_e1Plane x (ℓ₁_f x) (ℓ₀_f x)
      exact ha.trans (mul_le_mul_of_nonneg_left
        (hδℓ₁_x.trans (mul_le_mul_of_nonneg_left hδℓ₁_sum hS_nn))
        (mul_nonneg hC_nn (norm_nonneg u₀)) |>.trans_eq (by ring))
    have hU₀_fd_12 : |fderiv ℝ U₀ (pt2 x (ℓ₁_f x)) e1Plane -
        fderiv ℝ U₀ (pt2 x (ℓ₂_f x)) e1Plane| ≤ C * ‖u₀‖ * Sℓ * KΔ := by
      have ha := abs_c2Ext_fderiv_sub_right_le hs u₀ e1Plane norm_e1Plane x (ℓ₁_f x) (ℓ₂_f x)
      exact ha.trans (mul_le_mul_of_nonneg_left hdiff_bd
        (mul_nonneg hC_nn (norm_nonneg u₀)) |>.trans_eq (by ring))
    have hU₀_10 : |U₀ (pt2 x (ℓ₁_f x)) - U₀ (pt2 x (ℓ₀_f x))| ≤ C * ‖u₀‖ * Sℓ * (K₁ + K₂) := by
      have ha := abs_c2Ext_sub_right_le hs u₀ x (ℓ₁_f x) (ℓ₀_f x)
      exact ha.trans (mul_le_mul_of_nonneg_left
        (hδℓ₁_x.trans (mul_le_mul_of_nonneg_left hδℓ₁_sum hS_nn))
        (mul_nonneg hC_nn (norm_nonneg u₀)) |>.trans_eq (by ring))
    have hU₀_12 : |U₀ (pt2 x (ℓ₁_f x)) - U₀ (pt2 x (ℓ₂_f x))| ≤ C * ‖u₀‖ * Sℓ * KΔ := by
      have ha := abs_c2Ext_sub_right_le hs u₀ x (ℓ₁_f x) (ℓ₂_f x)
      exact ha.trans (mul_le_mul_of_nonneg_left hdiff_bd
        (mul_nonneg hC_nn (norm_nonneg u₀)) |>.trans_eq (by ring))
    have hδU₁_x0 : |fderiv ℝ δU₁ (pt2 x (ℓ₀_f x)) e1Plane| ≤ C * (K₁ + K₂) := by
      have hb := (c2Ext_bounds hs (stripRect L l_lo l_hi) δu₁ (pt2 x (ℓ₀_f x)) e1Plane e1Plane).2.1
      rw [norm_e1Plane, mul_one] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hδu₁_sum hC_nn)
    have hΔU_x0 : |fderiv ℝ ΔU (pt2 x (ℓ₀_f x)) e1Plane| ≤ C * KΔ := by
      have hb := (c2Ext_bounds hs (stripRect L l_lo l_hi) Δu (pt2 x (ℓ₀_f x)) e1Plane e1Plane).2.1
      rw [norm_e1Plane, mul_one] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hΔu_le hC_nn)
    have hδU₁_0 : |δU₁ (pt2 x (ℓ₀_f x))| ≤ C * (K₁ + K₂) := by
      have hb := (c2Ext_bounds hs (stripRect L l_lo l_hi) δu₁ (pt2 x (ℓ₀_f x)) e1Plane e1Plane).1
      exact hb.trans (mul_le_mul_of_nonneg_left hδu₁_sum hC_nn)
    have hΔU_0 : |ΔU (pt2 x (ℓ₀_f x))| ≤ C * KΔ := by
      have hb := (c2Ext_bounds hs (stripRect L l_lo l_hi) Δu (pt2 x (ℓ₀_f x)) e1Plane e1Plane).1
      exact hb.trans (mul_le_mul_of_nonneg_left hΔu_le hC_nn)
    rw [hval_eval, abs_neg]
    have t12 : |qUy (ℓ₁_f x) - qUy (ℓ₂_f x)| +
        |(fderiv ℝ ΔU (pt2 x (ℓ₁_f x)) e2Plane - fderiv ℝ ΔU (pt2 x (ℓ₀_f x)) e2Plane) +
          (fderiv ℝ δU₂ (pt2 x (ℓ₁_f x)) e2Plane - fderiv ℝ δU₂ (pt2 x (ℓ₂_f x)) e2Plane)| ≤ c₀ :=
      add_le_add hqUy (hfderiv_pair e2Plane norm_e2Plane)
    have t3 : |dℓ₀ x * (qUx (ℓ₁_f x) - qUx (ℓ₂_f x))| ≤ cVec 1 * |dℓ₀ x| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hqUx (abs_nonneg _)
    have t4 : |Δdℓ x * (fderiv ℝ δU₁ (pt2 x (ℓ₁_f x)) e1Plane -
            fderiv ℝ δU₁ (pt2 x (ℓ₀_f x)) e1Plane) +
          dℓ₂ x * ((fderiv ℝ ΔU (pt2 x (ℓ₁_f x)) e1Plane -
              fderiv ℝ ΔU (pt2 x (ℓ₀_f x)) e1Plane) +
            (fderiv ℝ δU₂ (pt2 x (ℓ₁_f x)) e1Plane - fderiv ℝ δU₂ (pt2 x (ℓ₂_f x)) e1Plane))| ≤
        (C * Sℓ * R * (K₁ + K₂)) * |Δdℓ x| + cVec 4 * |dℓ₂ x| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hδU₁_fd_e1 (abs_nonneg _)
      · rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hfderiv_pair e1Plane norm_e1Plane) (abs_nonneg _)
    have t5 : |Δdℓ x * (fderiv ℝ U₀ (pt2 x (ℓ₁_f x)) e1Plane -
            fderiv ℝ U₀ (pt2 x (ℓ₀_f x)) e1Plane) +
          δdℓ₂ x * (fderiv ℝ U₀ (pt2 x (ℓ₁_f x)) e1Plane -
            fderiv ℝ U₀ (pt2 x (ℓ₂_f x)) e1Plane)| ≤
        (C * ‖u₀‖ * Sℓ * (K₁ + K₂)) * |Δdℓ x| + (C * ‖u₀‖ * Sℓ * KΔ) * |δdℓ₂ x| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hU₀_fd_10 (abs_nonneg _)
      · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hU₀_fd_12 (abs_nonneg _)
    have t6 : |Δdℓ x * fderiv ℝ δU₁ (pt2 x (ℓ₀_f x)) e1Plane +
          δdℓ₂ x * fderiv ℝ ΔU (pt2 x (ℓ₀_f x)) e1Plane| ≤
        (C * (K₁ + K₂)) * |Δdℓ x| + (C * KΔ) * |δdℓ₂ x| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hδU₁_x0 (abs_nonneg _)
      · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hΔU_x0 (abs_nonneg _)
    have t7 : |gam₀ x * (qU₀ (ℓ₁_f x) - qU₀ (ℓ₂_f x))| ≤ cVec 0 * |gam₀ x| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hqU₀ (abs_nonneg _)
    have t8 : |Δgam x * (δU₁ (pt2 x (ℓ₁_f x)) - δU₁ (pt2 x (ℓ₀_f x))) +
          gam₂ x * ((ΔU (pt2 x (ℓ₁_f x)) - ΔU (pt2 x (ℓ₀_f x))) +
            (δU₂ (pt2 x (ℓ₁_f x)) - δU₂ (pt2 x (ℓ₂_f x))))| ≤
        (C * Sℓ * R * (K₁ + K₂)) * |Δgam x| + cVec 2 * |gam₂ x| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hδU₁_diff (abs_nonneg _)
      · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hU_pair (abs_nonneg _)
    have t9 : |Δgam x * (U₀ (pt2 x (ℓ₁_f x)) - U₀ (pt2 x (ℓ₀_f x))) +
          δgam₂ x * (U₀ (pt2 x (ℓ₁_f x)) - U₀ (pt2 x (ℓ₂_f x)))| ≤
        (C * ‖u₀‖ * Sℓ * (K₁ + K₂)) * |Δgam x| + (C * ‖u₀‖ * Sℓ * KΔ) * |δgam₂ x| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hU₀_10 (abs_nonneg _)
      · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hU₀_12 (abs_nonneg _)
    have t10 : |Δgam x * δU₁ (pt2 x (ℓ₀_f x)) + δgam₂ x * ΔU (pt2 x (ℓ₀_f x))| ≤
        (C * (K₁ + K₂)) * |Δgam x| + (C * KΔ) * |δgam₂ x| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hδU₁_0 (abs_nonneg _)
      · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hΔU_0 (abs_nonneg _)
    have hsum_all := add_le_add (add_le_add (add_le_add t12 t3) (add_le_add t4 t5))
      (add_le_add (add_le_add t6 t7) (add_le_add (add_le_add t8 t9) t10))
    refine (abs_ten_signed_sum_le _ _ _ _ _ _ _ _ _ _).trans ?_
    refine le_trans (le_of_eq (by ring)) (hsum_all.trans ?_)
    rw [Fin.sum_univ_eight]
    dsimp only [cVec, gVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact le_of_eq (by ring)
  have hnorm_l2 := norm_IntervalL2_le_const_add_sum hL
    (resTopSingle hL hs u₀ u₁ ℓ₀ ℓ₁ gam₀ gam₁ - resTopSingle hL hs u₀ u₂ ℓ₀ ℓ₂ gam₀ gam₂)
    gVec c₀ cVec hc₀_nn hcVec_nn h_ae
  exact hnorm_l2

/-- Local two-point `L²(0, L)` Lipschitz-type bound on the top-boundary impedance residual
`resTopSingle` over `R`-balls around `(u₀, ℓ₀, γ̃₀)` (`fracCauchy.tex:1119–1123`). -/
theorem resTopSingle_sub_norm_le {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi)
    (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    {M₃ : ℝ≥0}
    (hLip : LipschitzOnWith M₃
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀) q e2Plane) p)
      (closure (stripRect L l_lo l_hi)))
    (hℓ₀_in : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL ℓ₀ ⟨x, hx⟩ ∈ Icc l_lo l_hi)
    {R : ℝ} (hR : 0 ≤ R)
    (u₁ u₂ : StripSobolev L l_lo l_hi s) (ℓ₁ ℓ₂ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L)
    (hℓ₁_in : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL ℓ₁ ⟨x, hx⟩ ∈ Icc l_lo l_hi)
    (hℓ₂_in : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL ℓ₂ ⟨x, hx⟩ ∈ Icc l_lo l_hi)
    (hb₁ : ‖u₁ - u₀‖ ≤ R ∧ ‖ℓ₁ - ℓ₀‖ ≤ R ∧ ‖gam₁ - gam₀‖ ≤ R)
    (hb₂ : ‖u₂ - u₀‖ ≤ R ∧ ‖ℓ₂ - ℓ₀‖ ≤ R ∧ ‖gam₂ - gam₀‖ ≤ R) :
    ‖resTopSingle hL hs u₀ u₁ ℓ₀ ℓ₁ gam₀ gam₁ -
        resTopSingle hL hs u₀ u₂ ℓ₀ ℓ₂ gam₀ gam₂‖ ≤
      ((√L * (M₃ : ℝ) * TauCeti.sobolevIntervalConst L ^ 2 +
          (M₃ : ℝ) * TauCeti.sobolevIntervalConst L ^ 2 * ‖TauCeti.W1p.gradient ℓ₀‖ +
          c2ExtSobolevConst hs * ‖u₀‖ * TauCeti.sobolevIntervalConst L ^ 2 * ‖gam₀‖ +
          √L * c2ExtSobolevConst hs * TauCeti.sobolevIntervalConst L +
          c2ExtSobolevConst hs * TauCeti.sobolevIntervalConst L *
            (‖gam₀‖ + ‖TauCeti.W1p.gradient ℓ₀‖ + 4 * R + 4 * ‖u₀‖) +
          4 * c2ExtSobolevConst hs) *
        (‖u₁ - u₀‖ + ‖ℓ₁ - ℓ₀‖ + ‖gam₁ - gam₀‖ +
          (‖u₂ - u₀‖ + ‖ℓ₂ - ℓ₀‖ + ‖gam₂ - gam₀‖))) *
        (‖u₁ - u₂‖ + ‖ℓ₁ - ℓ₂‖ + ‖gam₁ - gam₂‖) := by
  have hS_pos : 0 < TauCeti.sobolevIntervalConst L := TauCeti.sobolevIntervalConst_pos hL
  have hC_pos : 0 < c2ExtSobolevConst hs := c2ExtSobolevConst_pos hs
  let Sℓ := TauCeti.sobolevIntervalConst L
  let C := c2ExtSobolevConst hs
  have hS_nn : 0 ≤ Sℓ := hS_pos.le
  have hC_nn : 0 ≤ C := hC_pos.le
  let δu₁ := u₁ - u₀
  let δu₂ := u₂ - u₀
  let Δu := u₁ - u₂
  let δℓ₁ := ℓ₁ - ℓ₀
  let δℓ₂ := ℓ₂ - ℓ₀
  let Δℓ := ℓ₁ - ℓ₂
  let δgam₁ := gam₁ - gam₀
  let δgam₂ := gam₂ - gam₀
  let Δgam := gam₁ - gam₂
  let K₁ : ℝ := ‖δu₁‖ + ‖δℓ₁‖ + ‖δgam₁‖
  let K₂ : ℝ := ‖δu₂‖ + ‖δℓ₂‖ + ‖δgam₂‖
  let KΔ : ℝ := ‖Δu‖ + ‖Δℓ‖ + ‖Δgam‖
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hKΔ : 0 ≤ KΔ := by positivity
  have hδℓ₂_le : ‖δℓ₂‖ ≤ K₂ := le_add_of_le_of_nonneg
    (le_add_of_nonneg_of_le (norm_nonneg _) le_rfl) (norm_nonneg _)
  have hδg₂_le : ‖δgam₂‖ ≤ K₂ := le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hΔℓ_le : ‖Δℓ‖ ≤ KΔ := le_add_of_le_of_nonneg
    (le_add_of_nonneg_of_le (norm_nonneg _) le_rfl) (norm_nonneg _)
  have hΔg_le : ‖Δgam‖ ≤ KΔ := le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))
  let dℓ₀ := TauCeti.W1p.gradient ℓ₀
  let dℓ₂ := TauCeti.W1p.gradient ℓ₂
  let δdℓ₂ := TauCeti.W1p.gradient δℓ₂
  let Δdℓ := TauCeti.W1p.gradient Δℓ
  have hnorm_l2 := resTopSingle_sub_norm_raw_le hL hl hs u₀ ℓ₀ gam₀ hLip hℓ₀_in hR u₁ u₂ ℓ₁ ℓ₂
    gam₁ gam₂ hℓ₁_in hℓ₂_in hb₁
  have hng2 : ‖gam₂‖ ≤ ‖gam₀‖ + R := by
    calc ‖gam₂‖ = ‖gam₀ + δgam₂‖ := by dsimp only [δgam₂]; rw [add_sub_cancel]
      _ ≤ ‖gam₀‖ + ‖δgam₂‖ := norm_add_le _ _
      _ ≤ ‖gam₀‖ + R := add_le_add le_rfl hb₂.2.2
  have hndl2 : ‖dℓ₂‖ ≤ ‖dℓ₀‖ + R := by
    have hgrad_eq : dℓ₂ = dℓ₀ + δdℓ₂ := by
      dsimp only [dℓ₂, dℓ₀, δdℓ₂, δℓ₂]
      simp only [← TauCeti.W1p.gradientL_apply, ← map_add, add_sub_cancel]
    calc ‖dℓ₂‖ = ‖dℓ₀ + δdℓ₂‖ := by rw [hgrad_eq]
      _ ≤ ‖dℓ₀‖ + ‖δdℓ₂‖ := norm_add_le _ _
      _ ≤ ‖dℓ₀‖ + ‖δℓ₂‖ := add_le_add le_rfl (norm_gradient_le_intervalH1 δℓ₂)
      _ ≤ ‖dℓ₀‖ + R := add_le_add le_rfl hb₂.2.1
  have hnδg2 : ‖δgam₂‖ ≤ K₁ + K₂ := hδg₂_le.trans (le_add_of_nonneg_left hK₁)
  have hnδdl2 : ‖δdℓ₂‖ ≤ K₁ + K₂ :=
    (norm_gradient_le_intervalH1 δℓ₂).trans (hδℓ₂_le.trans (le_add_of_nonneg_left hK₁))
  refine hnorm_l2.trans ?_
  rw [Fin.sum_univ_eight]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have b2 := mul_le_mul_of_nonneg_left hng2 (show 0 ≤ C * Sℓ * (K₁ + K₂) * KΔ by
    exact mul_nonneg (mul_nonneg (mul_nonneg hC_nn hS_nn) (add_nonneg hK₁ hK₂)) hKΔ)
  have b3 := mul_le_mul_of_nonneg_left hΔg_le
    (show 0 ≤ (C * Sℓ * R + C * ‖u₀‖ * Sℓ + C) * (K₁ + K₂) by positivity)
  have b4 := mul_le_mul_of_nonneg_left hndl2 (show 0 ≤ C * Sℓ * (K₁ + K₂) * KΔ by
    exact mul_nonneg (mul_nonneg (mul_nonneg hC_nn hS_nn) (add_nonneg hK₁ hK₂)) hKΔ)
  have b5 := mul_le_mul_of_nonneg_left ((norm_gradient_le_intervalH1 Δℓ).trans hΔℓ_le)
    (show 0 ≤ (C * Sℓ * R + C * ‖u₀‖ * Sℓ + C) * (K₁ + K₂) by positivity)
  have b6 := mul_le_mul_of_nonneg_left hnδg2 (show 0 ≤ (C * ‖u₀‖ * Sℓ + C) * KΔ by
    exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC_nn (norm_nonneg u₀)) hS_nn) hC_nn) hKΔ)
  have b7 := mul_le_mul_of_nonneg_left hnδdl2 (show 0 ≤ (C * ‖u₀‖ * Sℓ + C) * KΔ by
    exact mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC_nn (norm_nonneg u₀)) hS_nn) hC_nn) hKΔ)
  have b00 : √L * ((M₃ : ℝ) * Sℓ ^ 2 * (K₁ + K₂) * KΔ + C * Sℓ * (K₁ + K₂) * KΔ) ≤
      √L * ((M₃ : ℝ) * Sℓ ^ 2 * (K₁ + K₂) * KΔ + C * Sℓ * (K₁ + K₂) * KΔ) := le_rfl
  have b0 : C * ‖u₀‖ * Sℓ ^ 2 * (K₁ + K₂) * KΔ * ‖gam₀‖ ≤
      C * ‖u₀‖ * Sℓ ^ 2 * (K₁ + K₂) * KΔ * ‖gam₀‖ := le_rfl
  have b1 : (M₃ : ℝ) * Sℓ ^ 2 * (K₁ + K₂) * KΔ * ‖dℓ₀‖ ≤
      (M₃ : ℝ) * Sℓ ^ 2 * (K₁ + K₂) * KΔ * ‖dℓ₀‖ := le_rfl
  refine (add_le_add b00 (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add b0 b1) b2) b3) b4) b5) b6) b7)).trans_eq ?_
  dsimp only [K₁, K₂, KΔ, Sℓ, C, dℓ₀, δu₁, δu₂, Δu, δℓ₁, δℓ₂, Δℓ, δgam₁, δgam₂, Δgam]
  ring

end Papers.arxiv_2309_13617
