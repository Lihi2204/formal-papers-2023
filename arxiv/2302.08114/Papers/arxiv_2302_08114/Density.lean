/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, Xiaoyan Li, "Energy decay for
   wave equations with a potential and a localized damping", arXiv:2302.08114,
   https://arxiv.org/abs/2302.08114, DOI: https://doi.org/10.1007/s00030-023-00906-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08114.WeightedApprox

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Simultaneous `C_c^∞` Density in `(H¹(ℝ) ∩ L²(ℝ, w)) × L²(ℝ, w)`

Proves via smooth cut-off truncation and bump mollification that every initial data pair
`(u₀, u₁) ∈ (H¹(ℝ) ∩ L²(ℝ, w)) × L²(ℝ, w)` is approximated simultaneously in `H¹(ℝ)`, `L²(ℝ)`,
`L²(ℝ, w)`, `totalEnergy`, `energyNorm`, and `initialDataNorm μ` (`μ = 1, 2`) by test functions.

## Main declarations

* `exists_testFunction_approx_weightedL2`: simultaneous approximation in `H¹`, `L²`, and `L²(w)`.
* `exists_testFunction_approx_initialData`: simultaneous convergence of `u₀`, `u₁`,
  `weightedL2Norm`, `totalEnergy`, `energyNorm`, and `initialDataNorm μ` (`μ = 1, 2`).

## Source correspondence

From `main.tex` (`arXiv:2302.08114`, compiled lines 481–496):

* Section 2 (Proof of Theorem 1.1, density step): `exists_testFunction_approx_weightedL2`,
  `exists_testFunction_approx_initialData`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal Topology

namespace Papers.arxiv_2302_08114

/-! ### Truncation and mollification in `(H¹(ℝ) ∩ L²(ℝ, w)) × L²(ℝ, w)` -/

private def truncBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

private lemma truncBump_rIn : truncBump.rIn = 1 := rfl
private lemma truncBump_rOut : truncBump.rOut = 2 := rfl

private def truncFun (n : ℕ) (x : ℝ) : ℝ := truncBump (((n : ℝ) + 1)⁻¹ • x)

private lemma contDiff_truncFun (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (truncFun n) :=
  truncBump.contDiff.comp (contDiff_const_smul _)

private lemma truncFun_nonneg (n : ℕ) (x : ℝ) : 0 ≤ truncFun n x := truncBump.nonneg
private lemma truncFun_le_one (n : ℕ) (x : ℝ) : truncFun n x ≤ 1 := truncBump.le_one

private lemma exists_grad_bound_truncBump :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ x : ℝ, ‖∇ (truncFun n) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((truncBump.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      (truncBump.hasCompactSupport.fderiv ℝ).norm
  refine ⟨C, (norm_nonneg _).trans (hC ⟨0, rfl⟩), fun n x ↦ ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [gradient, (InnerProductSpace.toDual ℝ ℝ).symm.norm_map]
  unfold truncFun
  rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]
  calc ((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ truncBump (((n : ℝ) + 1)⁻¹ • x)‖
      ≤ 1 * C := mul_le_mul (inv_le_one_of_one_le₀ (by linarith)) (hC ⟨_, rfl⟩)
        (norm_nonneg _) zero_le_one
    _ = C := one_mul C

private lemma truncFun_eventuallyEq_one {n : ℕ} {x : ℝ} (hx : |x| < (n : ℝ) + 1) :
    truncFun n =ᶠ[𝓝 x] fun _ ↦ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
  apply truncBump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn),
    truncBump_rIn, inv_mul_le_iff₀ hn, mul_one]
  exact (mem_ball_zero_iff.1 hy).le

private lemma truncFun_eventuallyEq_zero {n : ℕ} {x : ℝ} (hx : 2 * ((n : ℝ) + 1) < |x|) :
    truncFun n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  apply truncBump.zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn), truncBump_rOut,
    le_inv_mul_iff₀ hn]
  linarith

private lemma truncFun_eq_zero_of_notMem {n : ℕ} {x : ℝ}
    (hx : x ∉ closedBall (0 : ℝ) (2 * ((n : ℝ) + 1))) : truncFun n x = 0 :=
  (truncFun_eventuallyEq_zero
    (by simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] using hx)).eq_of_nhds

private def truncH1 {C : ℝ} (hC : 0 ≤ C) (hgrad : ∀ n x, ‖∇ (truncFun n) x‖ ≤ C) (n : ℕ)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
  TauCeti.W1p.contDiffSMul (truncFun n) (contDiff_truncFun n) (M := 1 + C) (by linarith)
    (fun x _ ↦ by rw [abs_of_nonneg (truncFun_nonneg n x)]; linarith [truncFun_le_one n x])
    (fun x _ ↦ by linarith [hgrad n x]) u

private lemma value_truncH1_ae {C : ℝ} (hC : 0 ≤ C) (hgrad : ∀ n x, ‖∇ (truncFun n) x‖ ≤ C)
    (n : ℕ) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)),
      TauCeti.W1p.value (truncH1 hC hgrad n u) x = truncFun n x • TauCeti.W1p.value u x := by
  rw [truncH1]
  exact TauCeti.W1p.value_contDiffSMul_ae _ _ _ _ u

private lemma gradient_truncH1_ae {C : ℝ} (hC : 0 ≤ C) (hgrad : ∀ n x, ‖∇ (truncFun n) x‖ ≤ C)
    (n : ℕ) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)),
      TauCeti.W1p.gradient (truncH1 hC hgrad n u) x =
        truncFun n x • TauCeti.W1p.gradient u x +
          TauCeti.W1p.value u x • ∇ (truncFun n) x := by
  rw [truncH1]
  exact TauCeti.W1p.gradient_contDiffSMul_ae _ _ _ _ u

private lemma truncH1_ae_eq_zero {C : ℝ} (hC : 0 ≤ C) (hgrad : ∀ n x, ‖∇ (truncFun n) x‖ ≤ C)
    (n : ℕ) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)),
      x ∉ closedBall (0 : ℝ) (2 * ((n : ℝ) + 1)) →
        (truncH1 hC hgrad n u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x = 0 := by
  filter_upwards [TauCeti.W1p.value_apply_ae (truncH1 hC hgrad n u),
    TauCeti.W1p.gradient_apply_ae (truncH1 hC hgrad n u),
    value_truncH1_ae hC hgrad n u,
    gradient_truncH1_ae hC hgrad n u] with x hv hg hvT hgT hx
  have hx' : 2 * ((n : ℝ) + 1) < |x| := by
    simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] using hx
  have hpsi := truncFun_eventuallyEq_zero hx'
  have hfst : ((truncH1 hC hgrad n u :
      TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x).fst = 0 := by
    rw [← hv, hvT, hpsi.eq_of_nhds, zero_smul]
  have hsnd : ((truncH1 hC hgrad n u :
      TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x).snd = 0 := by
    rw [← hg, hgT, hpsi.eq_of_nhds, hpsi.gradient_eq.trans (gradient_fun_const _ _),
      zero_smul, smul_zero, add_zero]
  exact (WithLp.ext_iff _).2 (Prod.ext hfst hsnd)

private lemma h1ValueL_truncH1_sub_ae {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ n x, ‖∇ (truncFun n) x‖ ≤ C) (n : ℕ)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ((TauCeti.h1ValueL (truncH1 hC hgrad n u) - TauCeti.h1ValueL u : Lp ℝ 2 (volume : Measure ℝ)) :
      ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ ↦ (truncFun n x - 1) * TauCeti.h1ValueL u x := by
  have htop : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hv := (value_truncH1_ae hC hgrad n u).filter_mono (ae_mono htop.ge)
  filter_upwards [hv, Lp.coeFn_sub (TauCeti.h1ValueL (truncH1 hC hgrad n u))
    (TauCeti.h1ValueL u)] with x hx hsub
  rw [hsub, Pi.sub_apply, TauCeti.coeFn_h1ValueL, TauCeti.coeFn_h1ValueL,
    show TauCeti.W1p.value (truncH1 hC hgrad n u) x =
      truncFun n x • TauCeti.W1p.value u x from hx, smul_eq_mul]
  ring

private lemma memWeightedL2_of_sub_ae_trunc {V : ℝ → ℝ} (hVc : Continuous V)
    (hVp : ∀ x : ℝ, 0 < V x) {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : MemWeightedL2 V f)
    {n : ℕ} {g : Lp ℝ 2 (volume : Measure ℝ)}
    (hae : ((g - f : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (truncFun n x - 1) * f x) :
    MemWeightedL2 V (g - f) := by
  have hw_cont : Continuous (weightedWeight V) := continuous_weightedWeight hVc hVp
  have hf_meas := ((Lp.memLp (g - f)).integrable_sq).aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ weightedWeight V x * ((g - f) x) ^ 2) volume :=
    hw_cont.measurable.aestronglyMeasurable.mul hf_meas
  rw [memWeightedL2_iff]
  refine (memWeightedL2_iff V f |>.mp hf).mono' hm ?_
  filter_upwards [hae] with x hx
  have hwnn : 0 ≤ weightedWeight V x := weightedWeight_nonneg (fun y ↦ (hVp y).le) x
  have h1 : (truncFun n x - 1) ^ 2 ≤ 1 := by
    nlinarith [truncFun_nonneg n x, truncFun_le_one n x]
  rw [Real.norm_of_nonneg (mul_nonneg hwnn (sq_nonneg _)), hx, mul_pow]
  calc weightedWeight V x * ((truncFun n x - 1) ^ 2 * f x ^ 2)
      ≤ weightedWeight V x * (1 * f x ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hwnn
    _ = weightedWeight V x * f x ^ 2 := by rw [one_mul]

private lemma tendsto_truncH1 {C : ℝ} (hC : 0 ≤ C) (hgrad : ∀ n x, ‖∇ (truncFun n) x‖ ≤ C)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    Tendsto (fun n : ℕ ↦ truncH1 hC hgrad n u) atTop (𝓝 u) := by
  have h2C : (0 : ℝ) ≤ 2 + C := by linarith
  have hfst (n : ℕ) : ∀ᵐ x ∂((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)),
      ((truncH1 hC hgrad n u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x -
        (u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x).fst =
        (truncFun n x - 1) • TauCeti.W1p.value u x := by
    filter_upwards [TauCeti.W1p.value_apply_ae (truncH1 hC hgrad n u), TauCeti.W1p.value_apply_ae u,
      value_truncH1_ae hC hgrad n u] with x h1 h2 h3
    rw [WithLp.sub_fst, ← h1, ← h2, h3, sub_smul, one_smul]
  have hsnd (n : ℕ) : ∀ᵐ x ∂((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)),
      ((truncH1 hC hgrad n u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x -
        (u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x).snd =
        (truncFun n x - 1) • TauCeti.W1p.gradient u x +
          TauCeti.W1p.value u x • ∇ (truncFun n) x := by
    filter_upwards [TauCeti.W1p.gradient_apply_ae (truncH1 hC hgrad n u),
      TauCeti.W1p.gradient_apply_ae u, gradient_truncH1_ae hC hgrad n u] with x h1 h2 h3
    rw [WithLp.sub_snd, ← h1, ← h2, h3, sub_smul, one_smul]; abel
  rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := (2 + C).toNNReal) ENNReal.ofNat_ne_top
    (Eventually.of_forall fun _ ↦ Lp.aestronglyMeasurable _)
    (Lp.memLp (u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2))
    (Eventually.of_forall fun n ↦ ?_) ?_
  · filter_upwards [hfst n, hsnd n, TauCeti.W1p.value_apply_ae u,
      TauCeti.W1p.gradient_apply_ae u] with x hf hs hvu hgu
    set a := TauCeti.W1p.value u x
    set G := TauCeti.W1p.gradient u x
    set s := truncFun n x
    have hss : |s - 1| ≤ 1 := abs_le.2 ⟨by linarith [truncFun_nonneg n x],
      by linarith [truncFun_le_one n x]⟩
    have ha : ‖a‖ ≤ ‖(u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x‖ :=
      hvu ▸ WithLp.norm_fst_le (x := (u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x)
    have hG : ‖G‖ ≤ ‖(u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x‖ :=
      hgu ▸ WithLp.norm_snd_le (x := (u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x)
    have hnorm : ‖(truncH1 hC hgrad n u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x -
        (u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x‖ ≤
        (2 + C) * ‖(u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x‖ := by
      set z := (truncH1 hC hgrad n u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x -
        (u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x
      have hz_le : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
        rw [← Real.sqrt_sq (norm_nonneg z), WithLp.prod_norm_sq_eq_of_L2]
        exact Real.sqrt_le_iff.mpr
          ⟨by positivity, by nlinarith [norm_nonneg z.fst, norm_nonneg z.snd]⟩
      refine hz_le.trans ?_
      change ‖((truncH1 hC hgrad n u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x -
          (u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x).fst‖ +
        ‖((truncH1 hC hgrad n u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x -
          (u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x).snd‖ ≤ _
      rw [hf, hs]
      have h1 : ‖(s - 1) • a‖ ≤ ‖a‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hss
      have h2 : ‖(s - 1) • G + a • ∇ (truncFun n) x‖ ≤ ‖G‖ + ‖a‖ * C := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hss
        · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hgrad n x) (norm_nonneg _)
      nlinarith [norm_nonneg a, norm_nonneg G]
    simpa only [ofReal_norm, ENNReal.ofNNReal_toNNReal, ENNReal.ofReal_mul h2C] using
      ENNReal.ofReal_le_ofReal hnorm
  · filter_upwards [ae_all_iff.2 hfst, ae_all_iff.2 hsnd] with x hf hs
    refine tendsto_congr' ?_ |>.mpr tendsto_const_nhds
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |x|] with n hn
    have hpsi := truncFun_eventuallyEq_one (n := n) (x := x) (by linarith)
    have hf0 : ((truncH1 hC hgrad n u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x -
        (u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x).fst = 0 := by
      rw [hf n, hpsi.eq_of_nhds, sub_self, zero_smul]
    have hs0 : ((truncH1 hC hgrad n u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x -
        (u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x).snd = 0 := by
      rw [hs n, hpsi.eq_of_nhds, hpsi.gradient_eq.trans (gradient_fun_const _ _), sub_self,
        zero_smul, smul_zero, add_zero]
    exact sub_eq_zero.1 ((WithLp.ext_iff _).2 (Prod.ext hf0 hs0))

private lemma tendsto_weightedL2Norm_trunc_of_ae {V : ℝ → ℝ} (hVc : Continuous V)
    (hVp : ∀ x : ℝ, 0 < V x) {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : MemWeightedL2 V f)
    {g : ℕ → Lp ℝ 2 (volume : Measure ℝ)}
    (hae : ∀ n : ℕ, ((g n - f : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (truncFun n x - 1) * f x) :
    Tendsto (fun n : ℕ ↦ weightedL2Norm V (g n - f)) atTop (𝓝 0) := by
  have hw_cont : Continuous (weightedWeight V) := continuous_weightedWeight hVc hVp
  let F : ℕ → ℝ → ℝ := fun n x ↦ weightedWeight V x * ((truncFun n x - 1) * f x) ^ 2
  let bound : ℝ → ℝ := fun x ↦ weightedWeight V x * (f x) ^ 2
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦
    hw_cont.aestronglyMeasurable.mul
      ((((contDiff_truncFun n).continuous.sub continuous_const).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f)).pow 2)
  have hF_bound : ∀ n : ℕ, ∀ᵐ x : ℝ, ‖F n x‖ ≤ bound x := fun n ↦ by
    refine Eventually.of_forall fun x ↦ ?_
    have hnn : 0 ≤ F n x :=
      mul_nonneg (weightedWeight_nonneg (fun y ↦ (hVp y).le) x) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have hsq : ((truncFun n x - 1) * f x) ^ 2 ≤ (f x) ^ 2 := by
      have h1 : (truncFun n x - 1) ^ 2 ≤ 1 := by
        nlinarith [truncFun_nonneg n x, truncFun_le_one n x]
      rw [mul_pow]
      nlinarith [sq_nonneg (f x)]
    exact mul_le_mul_of_nonneg_left hsq (weightedWeight_nonneg (fun y ↦ (hVp y).le) x)
  have hF_lim : ∀ᵐ x : ℝ, Tendsto (fun n : ℕ ↦ F n x) atTop (𝓝 0) := by
    refine Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |x|] with n hn
    have h1 : truncFun n x = 1 :=
      (truncFun_eventuallyEq_one (n := n) (x := x) (by linarith)).eq_of_nhds
    simp [F, h1]
  have hint := tendsto_integral_of_dominated_convergence bound hF_meas
    (memWeightedL2_iff V f |>.mp hf) hF_bound hF_lim
  rw [integral_zero] at hint
  have hsq_tend : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, weightedWeight V x * (g n - f) x ^ 2) atTop
      (𝓝 0) :=
    hint.congr fun n ↦ integral_congr_ae ((hae n).symm.mono fun x hx ↦ by
      dsimp only at hx; dsimp only [F]; rw [hx])
  simpa only [weightedL2Norm_def, Real.sqrt_zero] using hsq_tend.sqrt

private lemma memLp_truncL2 (n : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    MemLp (fun x : ℝ ↦ truncFun n x * f x) 2 (volume : Measure ℝ) := by
  refine (Lp.memLp f).of_le ((contDiff_truncFun n).continuous.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (truncFun_nonneg n x)]
  exact mul_le_of_le_one_left (abs_nonneg _) (truncFun_le_one n x)

private def truncL2 (n : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_truncL2 n f).toLp (fun x : ℝ ↦ truncFun n x * f x)

private lemma truncL2_ae_eq_zero (n : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ x : ℝ, x ∉ closedBall (0 : ℝ) (2 * ((n : ℝ) + 1)) → truncL2 n f x = 0 := by
  filter_upwards [(memLp_truncL2 n f).coeFn_toLp] with x hx hxnot
  rw [truncL2, hx, truncFun_eq_zero_of_notMem hxnot, zero_mul]

private lemma truncL2_sub_ae (n : ℕ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ((truncL2 n f - f : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ (truncFun n x - 1) * f x := by
  filter_upwards [Lp.coeFn_sub (truncL2 n f) f, (memLp_truncL2 n f).coeFn_toLp] with x hs ht
  rw [hs, Pi.sub_apply, truncL2, ht]; ring

private lemma mollify_ae_eq_zero_outside {R : ℝ} (ρ : ContDiffBump (0 : ℝ))
    (hρ : ρ.rOut ≤ 1) {v : Lp ℝ 2 (volume : Measure ℝ)}
    (hv : ∀ᵐ x : ℝ, x ∉ closedBall (0 : ℝ) R → v x = 0) :
    ∃ (conv : ℝ → ℝ) (hc : ContDiff ℝ ∞ conv) (hs : HasCompactSupport conv),
      (∀ x ∉ closedBall (0 : ℝ) (R + 1), conv x = 0) ∧
      (TauCeti.normedBumpLp (by norm_num) ρ (volume : Measure ℝ) v : ℝ → ℝ) =ᵐ[volume] conv := by
  set K : Set ℝ := closedBall (0 : ℝ) R
  have hK : IsCompact K := isCompact_closedBall 0 R
  let vt : ℝ → ℝ := K.indicator v
  have hvt_mem : MemLp vt 2 (volume : Measure ℝ) :=
    (Lp.memLp v).indicator hK.measurableSet.nullMeasurableSet
  have hvt_cpt : HasCompactSupport vt :=
    HasCompactSupport.intro hK fun x hx ↦ indicator_of_notMem hx _
  have hvt_eq : hvt_mem.toLp vt = v := by
    apply Lp.ext
    filter_upwards [hvt_mem.coeFn_toLp, hv] with x hx hvx
    rw [hx]
    by_cases hxK : x ∈ K
    · exact indicator_of_mem hxK _
    · simp only [vt, indicator_of_notMem hxK, hvx hxK]
  let conv : ℝ → ℝ := ρ.normed (volume : Measure ℝ) ⋆[lsmul ℝ ℝ, (volume : Measure ℝ)] vt
  have hc : ContDiff ℝ ∞ conv :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      ρ.contDiff_normed (hvt_mem.locallyIntegrable one_le_two)
  have hs : HasCompactSupport conv :=
    ρ.hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hvt_cpt
  have hsupp : ∀ x ∉ closedBall (0 : ℝ) (R + 1), conv x = 0 := fun x hx ↦ by
    have hxlt : R + 1 < |x| := by
      simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] using hx
    have hzero : ∀ t : ℝ, ρ.normed (volume : Measure ℝ) t • vt (x - t) = 0 := fun t ↦ by
      by_cases ht : |t| < ρ.rOut
      · have hxt : x - t ∉ K := by
          rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le]
          have htri : |x| ≤ |x - t| + |t| := by simpa using abs_add_le (x - t) t
          linarith [ht.trans_le hρ]
        rw [show vt (x - t) = 0 from indicator_of_notMem hxt _, smul_zero]
      · rw [not_lt] at ht
        rw [ρ.normed_def, ρ.zero_of_le_dist (by simpa [dist_zero_right] using ht),
          zero_div, zero_smul]
    change ∫ t : ℝ, ρ.normed (volume : Measure ℝ) t • vt (x - t) = 0
    simp only [hzero, integral_zero]
  have hae : (TauCeti.normedBumpLp (by norm_num) ρ (volume : Measure ℝ) v : ℝ → ℝ) =ᵐ[volume]
      conv := by
    rw [← hvt_eq]
    exact TauCeti.normedBumpLp_ae_eq_convolution (by norm_num) ρ hvt_mem
  exact ⟨conv, hc, hs, hsupp, hae⟩

private lemma exists_testFunction_mollify_h1 {V : ℝ → ℝ} (hVc : Continuous V)
    (hVp : ∀ x : ℝ, 0 < V x) {R : ℝ} (hR : 0 ≤ R)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (hu : ∀ᵐ x ∂((volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)),
      x ∉ closedBall (0 : ℝ) R →
        (u : TauCeti.Sobolev1JetLp (volume : Measure ℝ) ⊤ 2) x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      ‖TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ - u‖ < ε ∧
      MemWeightedL2 V
        (TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ) -
          TauCeti.h1ValueL u) ∧
      weightedL2Norm V
        (TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ) -
          TauCeti.h1ValueL u) < ε := by
  have htop : (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ) = (volume : Measure ℝ) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have hu_val : ∀ᵐ x : ℝ, x ∉ closedBall (0 : ℝ) R → TauCeti.h1ValueL u x = 0 := by
    filter_upwards [hu.filter_mono (ae_mono htop.ge),
      (TauCeti.W1p.value_apply_ae u).filter_mono (ae_mono htop.ge)] with x hx hv hnot
    rw [TauCeti.coeFn_h1ValueL, hv, hx hnot]; rfl
  let ρ : ℕ → ContDiffBump (0 : ℝ) := fun k ↦
    ⟨1 / ((k : ℝ) + 2) / 2, 1 / ((k : ℝ) + 2), by positivity, half_lt_self (by positivity)⟩
  have hρ_tend : Tendsto (fun k : ℕ ↦ (ρ k).rOut) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] using
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hρ_le (k : ℕ) : (ρ k).rOut ≤ 1 := by
    dsimp [ρ]; rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  obtain ⟨M, hM_nn, hM_bd⟩ :=
    exists_weightedWeight_bound_on_closedBall hVc hVp (by linarith : 0 ≤ R + 1)
  have hmoll := TauCeti.W1p.tendsto_normedBumpL (mu := (volume : Measure ℝ)) (p := 2)
    (by norm_num) hρ_tend u
  set δ : ℝ := min ε (ε / (Real.sqrt M + 1))
  have hδ : 0 < δ := lt_min hε (div_pos hε (by positivity))
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hmoll δ hδ
  obtain ⟨φ, hφ⟩ := TauCeti.W1p.normedBumpL_mem_range_of_ae_eq_zero (mu := (volume : Measure ℝ))
    (p := 2) (by norm_num) (ρ k) (isCompact_closedBall (0 : ℝ) R) hu
  have hdiff_δ : ‖TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ - u‖ < δ := by
    rw [hφ]; simpa only [dist_eq_norm] using hk k le_rfl
  have hdiff_h1 : ‖TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ - u‖ < ε :=
    lt_of_lt_of_le hdiff_δ (min_le_left _ _)
  obtain ⟨conv, _, _, hsupp, hconv_ae⟩ := mollify_ae_eq_zero_outside (ρ k) (hρ_le k) hu_val
  have hmoll_ae :
      (TauCeti.h1ValueL (TauCeti.W1p.normedBumpL (by norm_num) (ρ k) u) : ℝ → ℝ) =ᵐ[volume]
        (TauCeti.normedBumpLp (by norm_num) (ρ k) (volume : Measure ℝ) (TauCeti.h1ValueL u) :
          ℝ → ℝ) := by
    have hval := TauCeti.W1p.value_normedBumpL (mu := (volume : Measure ℝ)) (p := 2)
      (by norm_num) (ρ k) u
    set nu : Measure ℝ := (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)
    let e := (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2)
      htop).toLinearIsometry.toContinuousLinearMap
    have hcomp_val : TauCeti.h1ValueL (TauCeti.W1p.normedBumpL (by norm_num) (ρ k) u) =
        e (TauCeti.W1p.value (TauCeti.W1p.normedBumpL (by norm_num) (ρ k) u)) := by
      rw [TauCeti.h1ValueL_def, comp_apply, TauCeti.W1p.valueL_apply]
    have h_eq : e (TauCeti.normedBumpLp (by norm_num) (ρ k) nu (TauCeti.W1p.value u)) =
        TauCeti.normedBumpLp (by norm_num) (ρ k) (volume : Measure ℝ) (TauCeti.h1ValueL u) := by
      let g : ℝ → ℝ := closedBall (0 : ℝ) R |>.indicator (TauCeti.h1ValueL u)
      have hg_v : MemLp g 2 (volume : Measure ℝ) :=
        (Lp.memLp _).indicator (isCompact_closedBall (0 : ℝ) R).measurableSet.nullMeasurableSet
      have hg_nu : MemLp g 2 nu := by rwa [htop]
      have hgv : hg_v.toLp g = TauCeti.h1ValueL u := by
        apply Lp.ext
        filter_upwards [hg_v.coeFn_toLp, hu_val] with x hx h0
        rw [hx]; by_cases hxK : x ∈ closedBall (0 : ℝ) R <;>
          simp [g, hxK, h0]
      have hu_nu : ∀ᵐ x ∂nu, x ∉ closedBall (0 : ℝ) R → TauCeti.h1ValueL u x = 0 := by
        rwa [htop]
      have hgnu : hg_nu.toLp g = TauCeti.W1p.value u := by
        apply Lp.ext
        filter_upwards [hg_nu.coeFn_toLp, hu_nu,
          Eventually.of_forall fun x ↦ TauCeti.coeFn_h1ValueL u x] with x hx h0 hcoe
        have hx' : hg_nu.toLp g x = g x := hx
        rw [hx']; by_cases hxK : x ∈ closedBall (0 : ℝ) R
        · simp [g, hxK, ← hcoe]
        · simp [g, hxK, h0 hxK, ← hcoe]
      apply Lp.ext
      have hc2 := TauCeti.normedBumpLp_ae_eq_convolution (by norm_num) (ρ k) hg_nu
      rw [hgnu] at hc2
      have hc3 := TauCeti.normedBumpLp_ae_eq_convolution (by norm_num) (ρ k) hg_v
      rw [hgv] at hc3
      have hc2' :
          (TauCeti.normedBumpLp (by norm_num) (ρ k) nu (TauCeti.W1p.value u) : ℝ → ℝ) =ᵐ[volume]
            (ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] g := by
        have hconv_eq : (ρ k).normed nu ⋆[lsmul ℝ ℝ, nu] g =
            (ρ k).normed volume ⋆[lsmul ℝ ℝ, volume] g := by
          ext x
          simp only [convolution_def, ContDiffBump.normed_def, htop]
        rw [← hconv_eq]
        exact hc2.filter_mono (ae_mono htop.ge)
      filter_upwards [hc2', hc3] with x hx2 hx3
      rw [show (e (TauCeti.normedBumpLp (by norm_num) (ρ k) nu (TauCeti.W1p.value u))) x =
        TauCeti.normedBumpLp (by norm_num) (ρ k) nu (TauCeti.W1p.value u) x from
        TauCeti.coeFn_castLpₗᵢ htop _ x]
      exact hx2.trans hx3.symm
    rw [hcomp_val, hval, h_eq]
  have hzero_diff : ∀ᵐ x : ℝ, x ∉ closedBall (0 : ℝ) (R + 1) →
      (TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ) -
        TauCeti.h1ValueL u) x = 0 := by
    filter_upwards [Lp.coeFn_sub
        (TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ))
        (TauCeti.h1ValueL u),
      hmoll_ae, hconv_ae, hu_val] with x hsub hm hc hu0 hxnot
    have hxR : x ∉ closedBall (0 : ℝ) R := fun hxmem ↦ hxnot (closedBall_subset_closedBall
      (by linarith) hxmem)
    rw [hsub, Pi.sub_apply, hφ, hm, hc, hsupp x hxnot, hu0 hxR, sub_zero]
  obtain ⟨hmem, hsq⟩ :=
    memWeightedL2_and_norm_sq_le_of_bound hVc hVp hM_bd hzero_diff
  have hw_lt : weightedL2Norm V
      (TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ) -
        TauCeti.h1ValueL u) < ε := by
    let diff := TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ) -
      TauCeti.h1ValueL u
    have hnorm_l2 : ‖diff‖ < δ := by
      rw [show diff = TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φ - u)
        from (map_sub _ _ _).symm]
      exact lt_of_le_of_lt (TauCeti.norm_h1ValueL_le _) hdiff_δ
    have hw_le : weightedL2Norm V diff ≤ Real.sqrt M * ‖diff‖ := by
      have hsq' : weightedL2Norm V diff ^ 2 ≤ (Real.sqrt M * ‖diff‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hM_nn]; exact hsq
      exact (sq_le_sq₀ (weightedL2Norm_nonneg _ _) (by positivity)).mp hsq'
    have hm1_pos : 0 < Real.sqrt M + 1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg M) one_pos
    calc weightedL2Norm V diff
        ≤ Real.sqrt M * ‖diff‖ := hw_le
      _ ≤ Real.sqrt M * δ := mul_le_mul_of_nonneg_left hnorm_l2.le (Real.sqrt_nonneg M)
      _ ≤ Real.sqrt M * (ε / (Real.sqrt M + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg M)
      _ < (Real.sqrt M + 1) * (ε / (Real.sqrt M + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hm1_pos)
      _ = ε := mul_div_cancel₀ ε hm1_pos.ne'
  exact ⟨φ, hdiff_h1, hmem, hw_lt⟩

private lemma exists_testFunction_mollify_l2 {V : ℝ → ℝ} (hVc : Continuous V)
    (hVp : ∀ x : ℝ, 0 < V x) {R : ℝ} (hR : 0 ≤ R) (v : Lp ℝ 2 (volume : Measure ℝ))
    (hv : ∀ᵐ x : ℝ, x ∉ closedBall (0 : ℝ) R → v x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓((⊤ : Opens ℝ), ℝ),
      ‖TestFunction.ambientToLp 2 (volume : Measure ℝ) ψ - v‖ < ε ∧
      MemWeightedL2 V (TestFunction.ambientToLp 2 (volume : Measure ℝ) ψ - v) ∧
      weightedL2Norm V (TestFunction.ambientToLp 2 (volume : Measure ℝ) ψ - v) < ε := by
  let ρ : ℕ → ContDiffBump (0 : ℝ) := fun k ↦
    ⟨1 / ((k : ℝ) + 2) / 2, 1 / ((k : ℝ) + 2), by positivity, half_lt_self (by positivity)⟩
  have hρ_tend : Tendsto (fun k : ℕ ↦ (ρ k).rOut) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] using
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hρ_le (k : ℕ) : (ρ k).rOut ≤ 1 := by
    dsimp [ρ]; rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  obtain ⟨M, hM_nn, hM_bd⟩ :=
    exists_weightedWeight_bound_on_closedBall hVc hVp (by linarith : 0 ≤ R + 1)
  have hmoll := TauCeti.tendsto_normedBumpLp (F := ℝ) (mu := (volume : Measure ℝ)) (p := 2)
    (by norm_num) hρ_tend v
  set δ : ℝ := min ε (ε / (Real.sqrt M + 1))
  have hδ : 0 < δ := lt_min hε (div_pos hε (by positivity))
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hmoll δ hδ
  obtain ⟨conv, hc, hs, hsupp, hconv_ae⟩ := mollify_ae_eq_zero_outside (ρ k) (hρ_le k) hv
  let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨conv, hc, hs, subset_univ _⟩
  have hψ_eq : TestFunction.ambientToLp 2 (volume : Measure ℝ) ψ =
      TauCeti.normedBumpLp (by norm_num) (ρ k) (volume : Measure ℝ) v := by
    apply Lp.ext
    filter_upwards [TestFunction.coeFn_ambientToLp (ν := (volume : Measure ℝ)) (p := 2) ψ,
      hconv_ae] with x hx1 hx2
    exact hx1.trans hx2.symm
  have hdiff_δ : ‖TestFunction.ambientToLp 2 (volume : Measure ℝ) ψ - v‖ < δ := by
    rw [hψ_eq]; simpa only [dist_eq_norm] using hk k le_rfl
  have hdiff_l2 : ‖TestFunction.ambientToLp 2 (volume : Measure ℝ) ψ - v‖ < ε :=
    lt_of_lt_of_le hdiff_δ (min_le_left _ _)
  have hzero_diff : ∀ᵐ x : ℝ, x ∉ closedBall (0 : ℝ) (R + 1) →
      (TestFunction.ambientToLp 2 (volume : Measure ℝ) ψ - v) x = 0 := by
    filter_upwards [Lp.coeFn_sub (TestFunction.ambientToLp 2 (volume : Measure ℝ) ψ) v,
      TestFunction.coeFn_ambientToLp (ν := (volume : Measure ℝ)) (p := 2) ψ, hv]
      with x hsub hx1 hv0 hxnot
    have hxR : x ∉ closedBall (0 : ℝ) R := fun hxmem ↦ hxnot (closedBall_subset_closedBall
      (by linarith) hxmem)
    rw [hsub, Pi.sub_apply, hx1, hv0 hxR, sub_zero]
    exact hsupp x hxnot
  obtain ⟨hmem, hsq⟩ :=
    memWeightedL2_and_norm_sq_le_of_bound hVc hVp hM_bd hzero_diff
  have hw_lt : weightedL2Norm V (TestFunction.ambientToLp 2 (volume : Measure ℝ) ψ - v) < ε := by
    let diff := TestFunction.ambientToLp 2 (volume : Measure ℝ) ψ - v
    have hw_le : weightedL2Norm V diff ≤ Real.sqrt M * ‖diff‖ := by
      have hsq' : weightedL2Norm V diff ^ 2 ≤ (Real.sqrt M * ‖diff‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hM_nn]; exact hsq
      exact (sq_le_sq₀ (weightedL2Norm_nonneg _ _) (by positivity)).mp hsq'
    have hm1_pos : 0 < Real.sqrt M + 1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg M) one_pos
    calc weightedL2Norm V diff
        ≤ Real.sqrt M * ‖diff‖ := hw_le
      _ ≤ Real.sqrt M * δ := mul_le_mul_of_nonneg_left hdiff_δ.le (Real.sqrt_nonneg M)
      _ ≤ Real.sqrt M * (ε / (Real.sqrt M + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg M)
      _ < (Real.sqrt M + 1) * (ε / (Real.sqrt M + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hm1_pos)
      _ = ε := mul_div_cancel₀ ε hm1_pos.ne'
  exact ⟨ψ, hdiff_l2, hmem, hw_lt⟩

/-- **Simultaneous `C_c^∞` density in `(H¹(ℝ) ∩ L²(ℝ, w)) × L²(ℝ, w)`**: for every continuous
strictly positive potential `V`, `u₀ ∈ H¹(ℝ) ∩ L²(ℝ, w)`, and `u₁ ∈ L²(ℝ, w)`, there exists a
sequence of test-function pairs `(φ_n, ψ_n) ∈ 𝓓(⊤, ℝ) × 𝓓(⊤, ℝ)` converging simultaneously to
`(u₀, u₁)` in `H¹(ℝ)`, `L²(ℝ)`, and `L²(ℝ, w)`. -/
theorem exists_testFunction_approx_weightedL2 {V : ℝ → ℝ} (hVc : Continuous V)
    (hVp : ∀ x : ℝ, 0 < V x) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL u₀))
    (hu₁ : MemWeightedL2 V u₁) :
    ∃ (φ ψ : ℕ → 𝓓((⊤ : Opens ℝ), ℝ)),
      Tendsto (fun n : ℕ ↦ TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 (φ n)) atTop
        (𝓝 u₀) ∧
      (∀ n : ℕ, MemWeightedL2 V
        (TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 (φ n)) -
          TauCeti.h1ValueL u₀)) ∧
      Tendsto (fun n : ℕ ↦ weightedL2Norm V
        (TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 (φ n)) -
          TauCeti.h1ValueL u₀)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ TestFunction.ambientToLp 2 (volume : Measure ℝ) (ψ n)) atTop
        (𝓝 u₁) ∧
      (∀ n : ℕ, MemWeightedL2 V
        (TestFunction.ambientToLp 2 (volume : Measure ℝ) (ψ n) - u₁)) ∧
      Tendsto (fun n : ℕ ↦ weightedL2Norm V
        (TestFunction.ambientToLp 2 (volume : Measure ℝ) (ψ n) - u₁)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hgrad⟩ := exists_grad_bound_truncBump
  have ht_h1 := tendsto_truncH1 hC hgrad u₀
  have ht_w0 := tendsto_weightedL2Norm_trunc_of_ae hVc hVp hu₀
    (fun m ↦ h1ValueL_truncH1_sub_ae hC hgrad m u₀)
  have ht_w1 := tendsto_weightedL2Norm_trunc_of_ae hVc hVp hu₁ (fun m ↦ truncL2_sub_ae m u₁)
  have ht_l2 : Tendsto (fun m : ℕ ↦ truncL2 m u₁) atTop (𝓝 u₁) :=
    tendsto_of_tendsto_weightedL2Norm (fun x ↦ (hVp x).le)
      (fun m ↦ memWeightedL2_of_sub_ae_trunc hVc hVp hu₁ (truncL2_sub_ae m u₁)) ht_w1
  have hstep (n : ℕ) :
      ∃ (φn ψn : 𝓓((⊤ : Opens ℝ), ℝ)),
        ‖TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φn - u₀‖ < ((n : ℝ) + 1)⁻¹ ∧
        MemWeightedL2 V
          (TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φn) -
            TauCeti.h1ValueL u₀) ∧
        weightedL2Norm V
          (TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φn) -
            TauCeti.h1ValueL u₀) < ((n : ℝ) + 1)⁻¹ ∧
        ‖TestFunction.ambientToLp 2 (volume : Measure ℝ) ψn - u₁‖ < ((n : ℝ) + 1)⁻¹ ∧
        MemWeightedL2 V (TestFunction.ambientToLp 2 (volume : Measure ℝ) ψn - u₁) ∧
        weightedL2Norm V
          (TestFunction.ambientToLp 2 (volume : Measure ℝ) ψn - u₁) < ((n : ℝ) + 1)⁻¹ := by
    set ε : ℝ := ((n : ℝ) + 1)⁻¹ / 2
    have hε : 0 < ε := by positivity
    obtain ⟨m0, hm0⟩ := Metric.tendsto_atTop.mp ht_h1 ε hε
    obtain ⟨mw0, hmw0⟩ := Metric.tendsto_atTop.mp ht_w0 ε hε
    obtain ⟨m1, hm1⟩ := Metric.tendsto_atTop.mp ht_l2 ε hε
    obtain ⟨mw1, hmw1⟩ := Metric.tendsto_atTop.mp ht_w1 ε hε
    set m : ℕ := max (max m0 mw0) (max m1 mw1)
    have hR : 0 ≤ 2 * ((m : ℝ) + 1) := by positivity
    obtain ⟨φn, hφ1, hφ_mem, hφ2⟩ := exists_testFunction_mollify_h1 hVc hVp hR
      (truncH1 hC hgrad m u₀) (truncH1_ae_eq_zero hC hgrad m u₀) hε
    obtain ⟨ψn, hψ1, hψ_mem, hψ2⟩ := exists_testFunction_mollify_l2 hVc hVp hR
      (truncL2 m u₁) (truncL2_ae_eq_zero m u₁) hε
    have hm_m0 : m0 ≤ m := (le_max_left m0 mw0).trans (le_max_left _ _)
    have hm_mw0 : mw0 ≤ m := (le_max_right m0 mw0).trans (le_max_left _ _)
    have hm_m1 : m1 ≤ m := (le_max_left m1 mw1).trans (le_max_right _ _)
    have hm_mw1 : mw1 ≤ m := (le_max_right m1 mw1).trans (le_max_right _ _)
    have h_t0_h1 : ‖truncH1 hC hgrad m u₀ - u₀‖ < ε := by simpa [dist_eq_norm] using hm0 m hm_m0
    have h_t0_w :
        weightedL2Norm V (TauCeti.h1ValueL (truncH1 hC hgrad m u₀) - TauCeti.h1ValueL u₀) <
          ε := by
      simpa [Real.dist_eq, abs_of_nonneg (weightedL2Norm_nonneg _ _)] using hmw0 m hm_mw0
    have h_t1_l2 : ‖truncL2 m u₁ - u₁‖ < ε := by simpa [dist_eq_norm] using hm1 m hm_m1
    have h_t1_w : weightedL2Norm V (truncL2 m u₁ - u₁) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (weightedL2Norm_nonneg _ _)] using hmw1 m hm_mw1
    have hmem_t0 : MemWeightedL2 V
        (TauCeti.h1ValueL (truncH1 hC hgrad m u₀) - TauCeti.h1ValueL u₀) :=
      memWeightedL2_of_sub_ae_trunc hVc hVp hu₀ (h1ValueL_truncH1_sub_ae hC hgrad m u₀)
    have hmem_t1 : MemWeightedL2 V (truncL2 m u₁ - u₁) :=
      memWeightedL2_of_sub_ae_trunc hVc hVp hu₁ (truncL2_sub_ae m u₁)
    refine ⟨φn, ψn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc ‖TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φn - u₀‖
          = ‖(TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φn -
                truncH1 hC hgrad m u₀) + (truncH1 hC hgrad m u₀ - u₀)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φn -
                truncH1 hC hgrad m u₀‖ + ‖truncH1 hC hgrad m u₀ - u₀‖ := norm_add_le _ _
        _ < ε + ε := add_lt_add hφ1 h_t0_h1
        _ = ((n : ℝ) + 1)⁻¹ := by dsimp [ε]; ring
    · simpa only [sub_add_sub_cancel] using hφ_mem.add hmem_t0
    · calc weightedL2Norm V
            (TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φn) -
              TauCeti.h1ValueL u₀)
          = weightedL2Norm V
              ((TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φn) -
                TauCeti.h1ValueL (truncH1 hC hgrad m u₀)) +
               (TauCeti.h1ValueL (truncH1 hC hgrad m u₀) - TauCeti.h1ValueL u₀)) := by
            rw [sub_add_sub_cancel]
        _ ≤ weightedL2Norm V
              (TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 φn) -
                TauCeti.h1ValueL (truncH1 hC hgrad m u₀)) +
            weightedL2Norm V (TauCeti.h1ValueL (truncH1 hC hgrad m u₀) - TauCeti.h1ValueL u₀) :=
            weightedL2Norm_add_le hVp hφ_mem hmem_t0
        _ < ε + ε := add_lt_add hφ2 h_t0_w
        _ = ((n : ℝ) + 1)⁻¹ := by dsimp [ε]; ring
    · calc ‖TestFunction.ambientToLp 2 (volume : Measure ℝ) ψn - u₁‖
          = ‖(TestFunction.ambientToLp 2 (volume : Measure ℝ) ψn - truncL2 m u₁) +
                (truncL2 m u₁ - u₁)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖TestFunction.ambientToLp 2 (volume : Measure ℝ) ψn - truncL2 m u₁‖ +
                ‖truncL2 m u₁ - u₁‖ := norm_add_le _ _
        _ < ε + ε := add_lt_add hψ1 h_t1_l2
        _ = ((n : ℝ) + 1)⁻¹ := by dsimp [ε]; ring
    · simpa only [sub_add_sub_cancel] using hψ_mem.add hmem_t1
    · calc weightedL2Norm V (TestFunction.ambientToLp 2 (volume : Measure ℝ) ψn - u₁)
          = weightedL2Norm V
              ((TestFunction.ambientToLp 2 (volume : Measure ℝ) ψn - truncL2 m u₁) +
               (truncL2 m u₁ - u₁)) := by rw [sub_add_sub_cancel]
        _ ≤ weightedL2Norm V
              (TestFunction.ambientToLp 2 (volume : Measure ℝ) ψn - truncL2 m u₁) +
            weightedL2Norm V (truncL2 m u₁ - u₁) := weightedL2Norm_add_le hVp hψ_mem hmem_t1
        _ < ε + ε := add_lt_add hψ2 h_t1_w
        _ = ((n : ℝ) + 1)⁻¹ := by dsimp [ε]; ring
  choose φ ψ hφ1 hφ_mem hφ2 hψ1 hψ_mem hψ2 using hstep
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨φ, ψ, ?_, hφ_mem, ?_, ?_, hψ_mem, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ norm_nonneg _) fun n ↦ (hφ1 n).le
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ weightedL2Norm_nonneg _ _) fun n ↦ (hφ2 n).le
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ norm_nonneg _) fun n ↦ (hψ1 n).le
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ weightedL2Norm_nonneg _ _) fun n ↦ (hψ2 n).le

/-- **Simultaneous `C_c^∞` approximation for initial data**: for any `(u₀, u₁)` in
`(H¹(ℝ) ∩ L²(ℝ, w)) × L²(ℝ, w)` with `IsDampingA1 a` and `IsPotentialV1 V`, there exist test
functions `(φ_n, ψ_n)` converging simultaneously to `(u₀, u₁)` in `H¹(ℝ)`, `L²(ℝ)`, `L²(ℝ, w)`,
`invSqrtPotNorm`, `totalEnergy`, `energyNorm`, and `initialDataNorm μ` for `μ = 1, 2`. -/
theorem exists_testFunction_approx_initialData {a V : ℝ → ℝ} (ha : IsDampingA1 a)
    (hV : IsPotentialV1 V) (u₀ : TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (u₁ : Lp ℝ 2 (volume : Measure ℝ)) (hu₀ : MemWeightedL2 V (TauCeti.h1ValueL u₀))
    (hu₁ : MemWeightedL2 V u₁) :
    ∃ (φ ψ : ℕ → 𝓓((⊤ : Opens ℝ), ℝ)),
      Tendsto (fun n : ℕ ↦ TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 (φ n)) atTop
        (𝓝 u₀) ∧
      Tendsto (fun n : ℕ ↦ TestFunction.ambientToLp 2 (volume : Measure ℝ) (ψ n)) atTop
        (𝓝 u₁) ∧
      Tendsto (fun n : ℕ ↦ weightedL2Norm V
        (TauCeti.h1ValueL (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 (φ n)) -
          TauCeti.h1ValueL u₀)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ weightedL2Norm V
        (TestFunction.ambientToLp 2 (volume : Measure ℝ) (ψ n) - u₁)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ totalEnergy V hV.isBC
        (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 (φ n))
        (TestFunction.ambientToLp 2 (volume : Measure ℝ) (ψ n))) atTop
        (𝓝 (totalEnergy V hV.isBC u₀ u₁)) ∧
      Tendsto (fun n : ℕ ↦ energyNorm V hV.isBC
        (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 (φ n))
        (TestFunction.ambientToLp 2 (volume : Measure ℝ) (ψ n))) atTop
        (𝓝 (energyNorm V hV.isBC u₀ u₁)) ∧
      Tendsto (fun n : ℕ ↦ initialDataNorm 1 a V
        (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 (φ n))
        (TestFunction.ambientToLp 2 (volume : Measure ℝ) (ψ n))) atTop
        (𝓝 (initialDataNorm 1 a V u₀ u₁)) ∧
      Tendsto (fun n : ℕ ↦ initialDataNorm 2 a V
        (TauCeti.W1p.ofTestFunctionₗ (volume : Measure ℝ) ⊤ 2 (φ n))
        (TestFunction.ambientToLp 2 (volume : Measure ℝ) (ψ n))) atTop
        (𝓝 (initialDataNorm 2 a V u₀ u₁)) := by
  obtain ⟨φ, ψ, ht_h1, hm0, ht_w0, ht_l2, hm1, ht_w1⟩ :=
    exists_testFunction_approx_weightedL2 hV.isBC.continuous hV.pos u₀ u₁ hu₀ hu₁
  have ht_e := tendsto_totalEnergy_of_weightedL2 hV ht_h1 ht_l2
  have ht_i1 := tendsto_initialDataNorm_of_weightedL2 (μ := 1) le_rfl ha hV hu₀ hu₁ ht_h1 hm0 hm1
    ht_w0 ht_w1
  have ht_i2 := tendsto_initialDataNorm_of_weightedL2 (μ := 2) (by norm_num) ha hV hu₀ hu₁ ht_h1
    hm0 hm1 ht_w0 ht_w1
  exact ⟨φ, ψ, ht_h1, ht_l2, ht_w0, ht_w1, ht_e.1, ht_e.2, ht_i1, ht_i2⟩

end Papers.arxiv_2302_08114
