module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v3),
   https://arxiv.org/abs/2305.15659v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_15659.WarmupSAMModel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicCutoffs
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global Hessian Bound, PL Bounds, and Forward-Cone Gradient Formulas for `samF`

This module proves the global `samHessBound`-Lipschitz gradient bounds for `samFi i` and `samF`
(`3000 ≤ samHessBound`), small-ball PL / inner-product bounds near `0`, and explicit forward-cone
and radial-tail gradient identities used in `WarmupSAMExitCounterexample.lean`.
-/

open Filter Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section WarmupSAMBounds

private lemma norm_sq_E2 (x : SAME2) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

private abbrev samProj (j : Fin 2) : SAME2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j

private lemma hasFDerivAt_coord (i : Fin 2) (x : SAME2) :
    HasFDerivAt (fun y : SAME2 ↦ y.ofLp i) (samProj i) x :=
  (samProj i).hasFDerivAt

private lemma one_add_r2_pos (x : SAME2) : 0 < 1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by positivity

private lemma hasDerivAt_smoothTransition (t : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt

private lemma hasFDerivAt_samPsiOut (x : SAME2) :
    HasFDerivAt samPsiOut
      ((deriv Real.smoothTransition ((‖x‖ ^ 2 - 1 : ℝ) / (80 / 100)) / (80 / 100)) •
        ((2 * x.ofLp 0) • samProj 0 + (2 * x.ofLp 1) • samProj 1)) x := by
  have hlin : HasFDerivAt
      (fun y : SAME2 ↦ (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 - 1 : ℝ) / (80 / 100))
      ((1 / (80 / 100) : ℝ) • ((2 * x.ofLp 0) • samProj 0 + (2 * x.ofLp 1) • samProj 1)) x :=
    (((hasFDerivAt_samR2 x).sub_const (1 : ℝ)).const_mul (1 / (80 / 100 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by ring)
  refine (((hasDerivAt_smoothTransition _).comp_hasFDerivAt x hlin).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by rw [samPsiOut_def]; rfl)).congr_fderiv ?_
  ext w; simp only [smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul, norm_sq_E2]; ring

private lemma fderiv_samAngRaw_of_ne {x : SAME2} (hx : x ≠ 0) :
    HasFDerivAt samAngRaw
      ((deriv Real.smoothTransition ((samCos x - 35 / 100 : ℝ) / (15 / 100)) / (15 / 100)) •
        fderiv ℝ samCos x) x := by
  have hc_fd : HasFDerivAt samCos (fderiv ℝ samCos x) x :=
    (hasFDerivAt_samCos hx).congr_fderiv (hasFDerivAt_samCos hx).fderiv.symm
  have hlin : HasFDerivAt (fun y : SAME2 ↦ (samCos y - 35 / 100 : ℝ) / (15 / 100))
      ((1 / (15 / 100) : ℝ) • fderiv ℝ samCos x) x :=
    ((hc_fd.sub_const (35 / 100 : ℝ)).const_mul (1 / (15 / 100 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by ring)
  refine (((hasDerivAt_smoothTransition _).comp_hasFDerivAt x hlin).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by rw [samAngRaw_def]; rfl)).congr_fderiv ?_
  ext w; simp only [smul_apply, smul_eq_mul]; ring

private lemma opNorm_proj_le_one (j : Fin 2) :
    ‖samProj j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [PiLp.proj_apply, Real.norm_eq_abs, one_mul, ← Real.sqrt_sq (abs_nonneg _),
    ← Real.sqrt_sq (norm_nonneg w), sq_abs, norm_sq_E2]
  apply Real.sqrt_le_sqrt
  fin_cases j <;> simp <;> nlinarith [sq_nonneg (w.ofLp 0), sq_nonneg (w.ofLp 1)]

private lemma norm_lin_comb_proj_le (a b : ℝ) :
    ‖a • samProj 0 + b • samProj 1‖ ≤ |a| + |b| := by
  have h1 : ‖a • samProj 0‖ ≤ |a| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (opNorm_proj_le_one 0)
  have h2 : ‖b • samProj 1‖ ≤ |b| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (opNorm_proj_le_one 1)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma hasFDerivAt_smul_proj_add {g0 g1 : SAME2 → ℝ} {L0 L1 : SAME2 →L[ℝ] ℝ} {x : SAME2}
    (h0 : HasFDerivAt g0 L0 x) (h1 : HasFDerivAt g1 L1 x) :
    HasFDerivAt (fun y : SAME2 ↦ g0 y • samProj 0 + g1 y • samProj 1)
      (L0.smulRight (samProj 0) + L1.smulRight (samProj 1)) x :=
  (h0.smul_const (samProj 0)).add (h1.smul_const (samProj 1))

private lemma norm_smulRight_proj_add_le (L0 L1 : SAME2 →L[ℝ] ℝ) :
    ‖L0.smulRight (samProj 0) + L1.smulRight (samProj 1)‖ ≤ ‖L0‖ + ‖L1‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [add_apply, ContinuousLinearMap.smulRight_apply]
  have h0 : ‖L0 w • samProj 0‖ ≤ ‖L0‖ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul (L0.le_opNorm w) (opNorm_proj_le_one 0) (by positivity) (by positivity)
    exact hmul.trans_eq (mul_one _)
  have h1 : ‖L1 w • samProj 1‖ ≤ ‖L1‖ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul (L1.le_opNorm w) (opNorm_proj_le_one 1) (by positivity) (by positivity)
    exact hmul.trans_eq (mul_one _)
  calc ‖L0 w • samProj 0 + L1 w • samProj 1‖
      ≤ ‖L0 w • samProj 0‖ + ‖L1 w • samProj 1‖ := norm_add_le _ _
    _ ≤ ‖L0‖ * ‖w‖ + ‖L1‖ * ‖w‖ := add_le_add h0 h1
    _ = (‖L0‖ + ‖L1‖) * ‖w‖ := by ring

private lemma norm_fderiv_smul_clm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : SAME2 → ℝ} {g : SAME2 → F} {x : SAME2}
    (hc : DifferentiableAt ℝ c x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y ↦ c y • g y) x‖ ≤
      |c x| * ‖fderiv ℝ g x‖ + ‖fderiv ℝ c x‖ * ‖g x‖ := by
  have hfd : HasFDerivAt (fun y ↦ c y • g y)
      (c x • fderiv ℝ g x + (fderiv ℝ c x).smulRight (g x)) x :=
    (hc.hasFDerivAt.smul hg.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hfd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  have h1 : ‖c x • fderiv ℝ g x w‖ ≤ |c x| * ‖fderiv ℝ g x‖ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ g x).le_opNorm w) (abs_nonneg _)
  have h2 : ‖fderiv ℝ c x w • g x‖ ≤ ‖fderiv ℝ c x‖ * ‖w‖ * ‖g x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((fderiv ℝ c x).le_opNorm w) (norm_nonneg _)
  calc ‖c x • fderiv ℝ g x w + fderiv ℝ c x w • g x‖
      ≤ ‖c x • fderiv ℝ g x w‖ + ‖fderiv ℝ c x w • g x‖ := norm_add_le _ _
    _ ≤ |c x| * ‖fderiv ℝ g x‖ * ‖w‖ + ‖fderiv ℝ c x‖ * ‖w‖ * ‖g x‖ := add_le_add h1 h2
    _ = (|c x| * ‖fderiv ℝ g x‖ + ‖fderiv ℝ c x‖ * ‖g x‖) * ‖w‖ := by ring

private lemma norm_fderiv_mul_le {u v : SAME2 → ℝ} {x : SAME2}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ‖fderiv ℝ (fun y ↦ u y * v y) x‖ ≤
      |u x| * ‖fderiv ℝ v x‖ + |v x| * ‖fderiv ℝ u x‖ := by
  have hfd : HasFDerivAt (fun y ↦ u y * v y) (u x • fderiv ℝ v x + v x • fderiv ℝ u x) x :=
    (hu.hasFDerivAt.mul hv.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hfd.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

private lemma norm_fderiv2_mul_le {u v : SAME2 → ℝ} {x : SAME2}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y * v y)) x‖ ≤
      |u x| * ‖fderiv ℝ (fderiv ℝ v) x‖ +
        2 * ‖fderiv ℝ u x‖ * ‖fderiv ℝ v x‖ +
        |v x| * ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  obtain ⟨U, hU, hcdU⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hV, hcdV⟩ := hv.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨U₀, hU₀U, hU₀o, hxU₀⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨V₀, hV₀V, hV₀o, hxV₀⟩ := _root_.mem_nhds_iff.mp hV
  have hev : fderiv ℝ (fun y ↦ u y * v y) =ᶠ[𝓝 x]
      fun y ↦ u y • fderiv ℝ v y + v y • fderiv ℝ u y := by
    filter_upwards [hU₀o.mem_nhds hxU₀, hV₀o.mem_nhds hxV₀] with y hyU hyV
    have hdu := (hcdU.differentiableOn (by decide)).differentiableAt
      (Filter.mem_of_superset (hU₀o.mem_nhds hyU) hU₀U)
    have hdv := (hcdV.differentiableOn (by decide)).differentiableAt
      (Filter.mem_of_superset (hV₀o.mem_nhds hyV) hV₀V)
    have hfd : HasFDerivAt (fun z ↦ u z * v z) (u y • fderiv ℝ v y + v y • fderiv ℝ u y) y :=
      (hdu.hasFDerivAt.mul hdv.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hfd.fderiv
  rw [hev.fderiv_eq]
  have hud1 : DifferentiableAt ℝ u x := hu.differentiableAt (by simp)
  have hvd1 : DifferentiableAt ℝ v x := hv.differentiableAt (by simp)
  have hud2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have hvd2 : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  rw [show (fun y ↦ u y • fderiv ℝ v y + v y • fderiv ℝ u y) =
      (u • fderiv ℝ v) + (v • fderiv ℝ u) from rfl,
    fderiv_add (hud1.smul hvd2) (hvd1.smul hud2)]
  have hb1' : ‖fderiv ℝ (u • fderiv ℝ v) x‖ ≤
      |u x| * ‖fderiv ℝ (fderiv ℝ v) x‖ + ‖fderiv ℝ u x‖ * ‖fderiv ℝ v x‖ :=
    norm_fderiv_smul_clm_le hud1 hvd2
  have hb2' : ‖fderiv ℝ (v • fderiv ℝ u) x‖ ≤
      |v x| * ‖fderiv ℝ (fderiv ℝ u) x‖ + ‖fderiv ℝ v x‖ * ‖fderiv ℝ u x‖ :=
    norm_fderiv_smul_clm_le hvd1 hud2
  exact (norm_add_le _ _).trans (by linarith only [hb1', hb2'])

private lemma norm_fderiv_gradient_le_norm_fderiv2 {f : SAME2 → ℝ} {x : SAME2}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    ‖fderiv ℝ (gradient f) x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  let L := (InnerProductSpace.toDual ℝ SAME2).symm.toContinuousLinearMap
  have heq : gradient f = fun y ↦ L (fderiv ℝ f y) := by
    ext y; simp [L, ← toDual_gradient]
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp [L]
  have hfd : HasFDerivAt (fun y ↦ L (fderiv ℝ f y)) (L.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (L.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [heq, hfd.fderiv]
  calc ‖L.comp (fderiv ℝ (fderiv ℝ f) x)‖
      ≤ ‖L‖ * ‖fderiv ℝ (fderiv ℝ f) x‖ := L.opNorm_comp_le _
    _ ≤ 1 * ‖fderiv ℝ (fderiv ℝ f) x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = ‖fderiv ℝ (fderiv ℝ f) x‖ := one_mul _

private lemma norm_fderiv2_half_sq_le {p : SAME2 → ℝ} {x : SAME2} (hp : ContDiffAt ℝ 2 p x) :
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * p y ^ 2)) x‖ ≤
      |p x| * ‖fderiv ℝ (fderiv ℝ p) x‖ + ‖fderiv ℝ p x‖ ^ 2 := by
  obtain ⟨U, hU, hcdU⟩ := hp.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨U₀, hU₀U, hU₀o, hxU₀⟩ := _root_.mem_nhds_iff.mp hU
  have hev : fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * p y ^ 2) =ᶠ[𝓝 x] fun y ↦ p y • fderiv ℝ p y := by
    filter_upwards [hU₀o.mem_nhds hxU₀] with y hyU
    have hdp := (hcdU.differentiableOn (by decide)).differentiableAt
      (Filter.mem_of_superset (hU₀o.mem_nhds hyU) hU₀U)
    rw [(((hdp.hasFDerivAt).pow 2).const_mul (1 / 2 : ℝ)).fderiv]
    ext w; simp [smul_eq_mul]; ring
  rw [hev.fderiv_eq]
  have hp1 := hp.differentiableAt (by simp)
  have hp2 := (hp.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have hb := norm_fderiv_smul_clm_le hp1 hp2
  nlinarith

private lemma coord_le_norm (i : Fin 2) (x : SAME2) : |x.ofLp i| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (norm_nonneg x), sq_abs, norm_sq_E2]
  apply Real.sqrt_le_sqrt
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]

private lemma norm_le_sqrt_one_add_r2 (x : SAME2) :
    ‖x‖ ≤ Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_E2]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma samQ_out_bounds (i : Fin 2) (x : SAME2) :
    |samQ i x| ≤ 1 ∧ ‖fderiv ℝ (samQ i) x‖ ≤ 1 ∧ ‖fderiv ℝ (fderiv ℝ (samQ i)) x‖ ≤ 1 := by
  set x1 := x.ofLp 0
  set x2 := x.ofLp 1
  set c : ℝ := if i = 0 then (3 / 10 : ℝ) else -(3 / 10)
  set r2 := x1 ^ 2 + x2 ^ 2
  set s := Real.sqrt (1 + r2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_add_r2_pos x)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by dsimp [r2]; linarith [sq_nonneg x1, sq_nonneg x2])
  have hs2 : s ^ 2 = 1 + r2 := Real.sq_sqrt (one_add_r2_pos x).le
  have hx1_s : |x1| ≤ s := (coord_le_norm 0 x).trans (norm_le_sqrt_one_add_r2 x)
  have hx2_s : |x2| ≤ s := (coord_le_norm 1 x).trans (norm_le_sqrt_one_add_r2 x)
  have hc_le : |c| ≤ 3 / 10 := by dsimp [c]; split_ifs <;> norm_num
  have hL_le : |x1 + c * x2| ≤ (13 / 10 : ℝ) * s := by
    have hcx : |c * x2| ≤ (3 / 10 : ℝ) * s := by
      rw [abs_mul]; exact mul_le_mul hc_le hx2_s (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)
  have hq_le : |samQ i x| ≤ 1 := by
    rw [samQ_def, abs_div, abs_mul, abs_of_pos hs_pos, abs_of_nonneg (by norm_num),
      div_le_one hs_pos]
    change (1 / 100 : ℝ) * |x1 + c * x2| ≤ s
    linarith
  have hg_bnd : ‖fderiv ℝ (samQ i) x‖ ≤ 1 := by
    rw [(hasFDerivAt_samQ i x).fderiv]
    refine (norm_lin_comb_proj_le _ _).trans ?_
    have hs3 : 0 < s ^ 3 := pow_pos hs_pos 3
    have hb0 : |(1 / 100 : ℝ) * ((1 + r2) - (x1 + c * x2) * x1) / s ^ 3| ≤ 1 / 10 := by
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num), abs_of_pos hs3, div_le_iff₀ hs3]
      have hnum : |(1 + r2) - (x1 + c * x2) * x1| ≤ (23 / 10 : ℝ) * s ^ 2 := by
        have hm : |(x1 + c * x2) * x1| ≤ (13 / 10 : ℝ) * s ^ 2 := by
          rw [abs_mul]; nlinarith [abs_nonneg (x1 + c * x2), abs_nonneg x1]
        have := abs_sub (1 + r2) ((x1 + c * x2) * x1)
        rw [abs_of_pos (one_add_r2_pos x)] at this
        linarith
      have h32 : s ^ 2 ≤ s ^ 3 := by nlinarith
      nlinarith
    have hb1 : |(1 / 100 : ℝ) * (c * (1 + r2) - (x1 + c * x2) * x2) / s ^ 3| ≤ 1 / 10 := by
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num), abs_of_pos hs3, div_le_iff₀ hs3]
      have hnum : |c * (1 + r2) - (x1 + c * x2) * x2| ≤ (16 / 10 : ℝ) * s ^ 2 := by
        have hc1 : |c * (1 + r2)| ≤ (3 / 10 : ℝ) * s ^ 2 := by
          rw [abs_mul, abs_of_pos (one_add_r2_pos x), ← hs2]
          exact mul_le_mul_of_nonneg_right hc_le (by positivity)
        have hm : |(x1 + c * x2) * x2| ≤ (13 / 10 : ℝ) * s ^ 2 := by
          rw [abs_mul]; nlinarith [abs_nonneg (x1 + c * x2), abs_nonneg x2]
        exact (abs_sub _ _).trans (by linarith)
      have h32 : s ^ 2 ≤ s ^ 3 := by nlinarith
      nlinarith
    change |(1 / 100 : ℝ) * ((1 + r2) - (x1 + c * x2) * x1) / s ^ 3| +
        |(1 / 100 : ℝ) * (c * (1 + r2) - (x1 + c * x2) * x2) / s ^ 3| ≤ 1
    linarith
  have hh_bnd : ‖fderiv ℝ (fderiv ℝ (samQ i)) x‖ ≤ 1 := by
    let invS3 : SAME2 → ℝ := fun y ↦ (Real.sqrt (1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)))⁻¹ ^ 3
    let num0 : SAME2 → ℝ := fun y ↦
      (1 / 100 : ℝ) * ((1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)) -
        (y.ofLp 0 + c * y.ofLp 1) * y.ofLp 0)
    let num1 : SAME2 → ℝ := fun y ↦
      (1 / 100 : ℝ) * (c * (1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)) -
        (y.ofLp 0 + c * y.ofLp 1) * y.ofLp 1)
    have hfd_s : HasFDerivAt (fun y : SAME2 ↦ Real.sqrt (1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)))
        ((x1 / s) • samProj 0 + (x2 / s) • samProj 1) x := by
      have h1r2 := ((hasFDerivAt_const (1 : ℝ) x).add (hasFDerivAt_samR2 x)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      refine (h1r2.sqrt (one_add_r2_pos x).ne').congr_fderiv ?_
      ext w; simp only [Pi.add_apply, add_apply, zero_add, smul_apply, PiLp.proj_apply,
        smul_eq_mul]
      rw [show Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) = s from rfl]
      field_simp [hs_pos.ne']
      dsimp [x1, x2]; ring
    have hfd_invs3 : HasFDerivAt invS3
        ((-3 * x1 / s ^ 5) • samProj 0 + (-3 * x2 / s ^ 5) • samProj 1) x := by
      have h1 := ((hasDerivAt_inv hs_pos.ne').comp_hasFDerivAt x hfd_s).pow 3
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_fderiv ?_
      ext w
      simp only [smul_apply, add_apply, PiLp.proj_apply, Function.comp_apply, smul_eq_mul]
      ring
    have hL_invs3 : ‖(-3 * x1 / s ^ 5) • samProj 0 + (-3 * x2 / s ^ 5) • samProj 1‖ ≤
        6 / s ^ 4 := by
      refine (norm_lin_comb_proj_le _ _).trans ?_
      have hb : ∀ u : ℝ, |u| ≤ s → |-3 * u / s ^ 5| ≤ 3 / s ^ 4 := fun u hu ↦ by
        rw [abs_div, abs_mul, abs_neg, abs_of_pos (pow_pos hs_pos 5), abs_of_nonneg (by norm_num),
          div_le_div_iff₀ (pow_pos hs_pos 5) (pow_pos hs_pos 4)]
        nlinarith [show s ^ 5 = s * s ^ 4 by ring, pow_pos hs_pos 4]
      exact (add_le_add (hb x1 hx1_s) (hb x2 hx2_s)).trans_eq (by ring)
    have hx0' := hasFDerivAt_coord 0 x
    have hx1' := hasFDerivAt_coord 1 x
    have hnum0 : HasFDerivAt num0
        ((-(1 / 100 : ℝ) * c * x2) • samProj 0 +
          ((1 / 100 : ℝ) * (2 * x2 - c * x1)) • samProj 1) x := by
      have ha : num0 =
          fun y : SAME2 ↦ (1 / 100 : ℝ) * (1 + y.ofLp 1 ^ 2 - c * y.ofLp 0 * y.ofLp 1) := by
        ext y; dsimp [num0]; ring
      rw [ha]
      have hsub :=
        ((hasFDerivAt_const (1 : ℝ) x).add (hx1'.pow 2)).sub ((hx0'.const_mul c).mul hx1')
      refine (hsub.const_mul (1 / 100 : ℝ)).congr_fderiv ?_
      ext w
      simp only [zero_apply, add_apply, sub_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
      ring
    have hnum1 : HasFDerivAt num1
        (((1 / 100 : ℝ) * (2 * c * x1 - x2)) • samProj 0 + (-(1 / 100 : ℝ) * x1) • samProj 1)
        x := by
      have ha : num1 = fun y : SAME2 ↦
          (1 / 100 : ℝ) * (c + c * y.ofLp 0 ^ 2 - y.ofLp 0 * y.ofLp 1) := by
        ext y; dsimp [num1]; ring
      rw [ha]
      have hsub := ((hasFDerivAt_const c x).add ((hx0'.pow 2).const_mul c)).sub (hx0'.mul hx1')
      refine (hsub.const_mul (1 / 100 : ℝ)).congr_fderiv ?_
      ext w
      simp only [zero_apply, add_apply, sub_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
      ring
    have hg_eq : fderiv ℝ (samQ i) = fun y ↦
        (num0 y * invS3 y) • samProj 0 + (num1 y * invS3 y) • samProj 1 := by
      ext y w; rw [(hasFDerivAt_samQ i y).fderiv]
      simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, num0, num1, invS3, c,
        div_eq_mul_inv]; ring
    simp only [hg_eq, ← Pi.mul_apply]
    rw [(hasFDerivAt_smul_proj_add (hnum0.mul hfd_invs3) (hnum1.mul hfd_invs3)).fderiv]
    refine (norm_smulRight_proj_add_le _ _).trans ?_
    have hn0_val : |num0 x| ≤ (23 / 1000 : ℝ) * s ^ 2 := by
      have hm : |(x1 + c * x2) * x1| ≤ (13 / 10 : ℝ) * s ^ 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg (x1 + c * x2), abs_nonneg x1]
      dsimp [num0]; rw [abs_mul, abs_of_nonneg (by norm_num)]
      have := abs_sub (1 + r2) ((x1 + c * x2) * x1)
      rw [abs_of_pos (one_add_r2_pos x)] at this
      change (1 / 100 : ℝ) * |(1 + (x1 ^ 2 + x2 ^ 2)) - (x1 + c * x2) * x1| ≤
        (23 / 1000 : ℝ) * s ^ 2
      linarith
    have hn1_val : |num1 x| ≤ (16 / 1000 : ℝ) * s ^ 2 := by
      have hc1 : |c * (1 + r2)| ≤ (3 / 10 : ℝ) * s ^ 2 := by
        rw [abs_mul, abs_of_pos (one_add_r2_pos x), ← hs2]
        exact mul_le_mul_of_nonneg_right hc_le (by positivity)
      have hm : |(x1 + c * x2) * x2| ≤ (13 / 10 : ℝ) * s ^ 2 := by
        rw [abs_mul]; nlinarith [abs_nonneg (x1 + c * x2), abs_nonneg x2]
      dsimp [num1]; rw [abs_mul, abs_of_nonneg (by norm_num)]
      have := abs_sub (c * (1 + r2)) ((x1 + c * x2) * x2)
      change (1 / 100 : ℝ) * |c * (1 + (x1 ^ 2 + x2 ^ 2)) - (x1 + c * x2) * x2| ≤
        (16 / 1000 : ℝ) * s ^ 2
      linarith
    have hdn0 : ‖(-(1 / 100 : ℝ) * c * x2) • samProj 0 +
        ((1 / 100 : ℝ) * (2 * x2 - c * x1)) • samProj 1‖ ≤ (3 / 100 : ℝ) * s := by
      refine (norm_lin_comb_proj_le _ _).trans ?_
      have h1 : |-(1 / 100 : ℝ) * c * x2| ≤ (3 / 1000 : ℝ) * s := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by norm_num)) hx2_s (abs_nonneg _)
          (by norm_num)).trans_eq (by ring)
      have h2 : |(1 / 100 : ℝ) * (2 * x2 - c * x1)| ≤ (23 / 1000 : ℝ) * s := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
        have ha : |2 * x2| ≤ 2 * s := by rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
        have hb : |c * x1| ≤ (3 / 10 : ℝ) * s := by
          rw [abs_mul]; exact mul_le_mul hc_le hx1_s (abs_nonneg _) (by norm_num)
        linarith [abs_sub (2 * x2) (c * x1)]
      linarith
    have hdn1 : ‖((1 / 100 : ℝ) * (2 * c * x1 - x2)) • samProj 0 +
        (-(1 / 100 : ℝ) * x1) • samProj 1‖ ≤ (3 / 100 : ℝ) * s := by
      refine (norm_lin_comb_proj_le _ _).trans ?_
      have h1 : |(1 / 100 : ℝ) * (2 * c * x1 - x2)| ≤ (16 / 1000 : ℝ) * s := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
        have ha : |2 * c * x1| ≤ (6 / 10 : ℝ) * s := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith [hc_le, hx1_s, abs_nonneg c, abs_nonneg x1]
        linarith [abs_sub (2 * c * x1) x2]
      have h2 : |-(1 / 100 : ℝ) * x1| ≤ (1 / 100 : ℝ) * s := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]; linarith
      linarith
    have hinv_s3 : |invS3 x| = 1 / s ^ 3 := by
      dsimp [invS3]; rw [abs_of_pos (by positivity), inv_pow, one_div]
    have hb_p : ∀ (nv : ℝ) (L_n : SAME2 →L[ℝ] ℝ),
        |nv| ≤ (23 / 1000 : ℝ) * s ^ 2 → ‖L_n‖ ≤ (3 / 100 : ℝ) * s →
        ‖nv • ((-3 * x1 / s ^ 5) • samProj 0 +
            (-3 * x2 / s ^ 5) • samProj 1) + invS3 x • L_n‖ ≤ 1 / 2 := by
      intro nv L_n hnv hLn
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hinv_s3]
      have ht1 : |nv| * ‖(-3 * x1 / s ^ 5) • samProj 0 +
          (-3 * x2 / s ^ 5) • samProj 1‖ ≤
          (23 / 1000 : ℝ) * s ^ 2 * (6 / s ^ 4) :=
        mul_le_mul hnv hL_invs3 (norm_nonneg _) (by positivity)
      have ht1' : (23 / 1000 : ℝ) * s ^ 2 * (6 / s ^ 4) ≤ 2 / 10 := by
        have : (23 / 1000 : ℝ) * s ^ 2 * (6 / s ^ 4) = (138 / 1000 : ℝ) / s ^ 2 := by
          field_simp [hs_pos.ne']; norm_num
        rw [this, div_le_iff₀ (pow_pos hs_pos 2)]
        have : 1 ≤ s ^ 2 := by nlinarith
        nlinarith
      have ht2 : (1 / s ^ 3) * ‖L_n‖ ≤ (1 / s ^ 3) * ((3 / 100 : ℝ) * s) :=
        mul_le_mul_of_nonneg_left hLn (by positivity)
      have ht2' : (1 / s ^ 3) * ((3 / 100 : ℝ) * s) ≤ 1 / 10 := by
        have : (1 / s ^ 3) * ((3 / 100 : ℝ) * s) = (3 / 100 : ℝ) / s ^ 2 := by
          field_simp [hs_pos.ne']
        rw [this, div_le_iff₀ (pow_pos hs_pos 2)]
        have : 1 ≤ s ^ 2 := by nlinarith
        nlinarith
      linarith
    exact add_le_add (hb_p (num0 x) _ hn0_val hdn0)
      (hb_p (num1 x) _ (hn1_val.trans (by nlinarith [sq_nonneg s])) hdn1) |>.trans (by norm_num)
  exact ⟨hq_le, hg_bnd, hh_bnd⟩

private lemma samTl_out_bounds (x : SAME2) :
    |samTl x| ≤ 1 ∧ ‖fderiv ℝ samTl x‖ ≤ 1 ∧ ‖fderiv ℝ (fderiv ℝ samTl) x‖ ≤ 1 := by
  set x1 := x.ofLp 0
  set x2 := x.ofLp 1
  set r2 := x1 ^ 2 + x2 ^ 2
  set s := Real.sqrt (1 + r2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_add_r2_pos x)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by dsimp [r2]; linarith [sq_nonneg x1, sq_nonneg x2])
  have hx1_s : |x1| ≤ s := (coord_le_norm 0 x).trans (norm_le_sqrt_one_add_r2 x)
  have hx2_s : |x2| ≤ s := (coord_le_norm 1 x).trans (norm_le_sqrt_one_add_r2 x)
  have htl_le : |samTl x| ≤ 1 := by
    rw [samTl_def, abs_of_pos (by positivity)]
    have hd : 1 / Real.sqrt (1 + r2) ≤ 1 := div_le_one_of_le₀ hs1 (by positivity)
    linarith
  have hg_bnd : ‖fderiv ℝ samTl x‖ ≤ 1 := by
    rw [(hasFDerivAt_samTl x).fderiv]
    refine (norm_lin_comb_proj_le _ _).trans ?_
    have hs3 : 0 < s ^ 3 := pow_pos hs_pos 3
    have hb : ∀ u : ℝ, |u| ≤ s → |-(1 / 20 : ℝ) / s ^ 3 * u| ≤ 1 / 20 := fun u hu ↦ by
      rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (by norm_num), abs_of_pos hs3]
      have h1 : (1 / 20 : ℝ) / s ^ 3 * |u| ≤ (1 / 20 : ℝ) / s ^ 3 * s :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      have h2 : (1 / 20 : ℝ) / s ^ 3 * s = (1 / 20 : ℝ) / s ^ 2 := by field_simp [hs_pos.ne']
      calc (1 / 20 : ℝ) / s ^ 3 * |u| ≤ (1 / 20 : ℝ) / s ^ 3 * s := h1
        _ = (1 / 20 : ℝ) / s ^ 2 := h2
        _ ≤ 1 / 20 := div_le_self (by norm_num) (by nlinarith)
    exact add_le_add (hb x1 hx1_s) (hb x2 hx2_s) |>.trans (by norm_num)
  have hh_bnd : ‖fderiv ℝ (fderiv ℝ samTl) x‖ ≤ 1 := by
    let invS3 : SAME2 → ℝ := fun y ↦ (Real.sqrt (1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)))⁻¹ ^ 3
    have hfd_s : HasFDerivAt (fun y : SAME2 ↦ Real.sqrt (1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)))
        ((x1 / s) • samProj 0 + (x2 / s) • samProj 1) x := by
      have h1r2 := ((hasFDerivAt_const (1 : ℝ) x).add (hasFDerivAt_samR2 x)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      refine (h1r2.sqrt (one_add_r2_pos x).ne').congr_fderiv ?_
      ext w; simp only [Pi.add_apply, add_apply, zero_add, smul_apply, PiLp.proj_apply,
        smul_eq_mul]
      rw [show Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) = s from rfl]
      field_simp [hs_pos.ne']
      dsimp [x1, x2]; ring
    have hfd_invs3 : HasFDerivAt invS3
        ((-3 * x1 / s ^ 5) • samProj 0 + (-3 * x2 / s ^ 5) • samProj 1) x := by
      have h1 := ((hasDerivAt_inv hs_pos.ne').comp_hasFDerivAt x hfd_s).pow 3
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_fderiv ?_
      ext w
      simp only [smul_apply, add_apply, PiLp.proj_apply, Function.comp_apply, smul_eq_mul]
      ring
    have hL_bnd : ‖(-3 * x1 / s ^ 5) • samProj 0 + (-3 * x2 / s ^ 5) • samProj 1‖ ≤ 6 / s ^ 4 := by
      refine (norm_lin_comb_proj_le _ _).trans ?_
      have hb : ∀ u : ℝ, |u| ≤ s → |-3 * u / s ^ 5| ≤ 3 / s ^ 4 := fun u hu ↦ by
        rw [abs_div, abs_mul, abs_neg, abs_of_pos (pow_pos hs_pos 5), abs_of_nonneg (by norm_num),
          div_le_div_iff₀ (pow_pos hs_pos 5) (pow_pos hs_pos 4)]
        nlinarith [show s ^ 5 = s * s ^ 4 by ring, pow_pos hs_pos 4]
      exact (add_le_add (hb x1 hx1_s) (hb x2 hx2_s)).trans_eq (by ring)
    have hp0 := ((hasFDerivAt_coord 0 x).const_mul (-(1 / 20 : ℝ))).mul hfd_invs3
    have hp1 := ((hasFDerivAt_coord 1 x).const_mul (-(1 / 20 : ℝ))).mul hfd_invs3
    have hg_eq : fderiv ℝ samTl = fun y ↦
        (-(1 / 20 : ℝ) * y.ofLp 0 * invS3 y) • samProj 0 +
          (-(1 / 20 : ℝ) * y.ofLp 1 * invS3 y) • samProj 1 := by
      ext y w; rw [(hasFDerivAt_samTl y).fderiv]
      simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, invS3, div_eq_mul_inv]; ring
    simp only [hg_eq]
    have hp0' : HasFDerivAt (fun y : SAME2 ↦ -(1 / 20 : ℝ) * y.ofLp 0 * invS3 y) _ x :=
      hp0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hp1' : HasFDerivAt (fun y : SAME2 ↦ -(1 / 20 : ℝ) * y.ofLp 1 * invS3 y) _ x :=
      hp1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rw [(hasFDerivAt_smul_proj_add hp0' hp1').fderiv]
    refine (norm_smulRight_proj_add_le _ _).trans ?_
    have hinv_s3 : |invS3 x| = 1 / s ^ 3 := by
      dsimp [invS3]; rw [abs_of_pos (by positivity), inv_pow, one_div]
    have hb_coord : ∀ (j : Fin 2) (u : ℝ), |u| ≤ s →
        ‖(-(1 / 20 : ℝ) * u) • ((-3 * x1 / s ^ 5) • samProj 0 + (-3 * x2 / s ^ 5) • samProj 1) +
          invS3 x • (-(1 / 20 : ℝ) • samProj j)‖ ≤ 1 / 2 := by
      intro j u hu
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hinv_s3]
      have h1 : |-(1 / 20 : ℝ) * u| *
          ‖(-3 * x1 / s ^ 5) • samProj 0 + (-3 * x2 / s ^ 5) • samProj 1‖ ≤
          ((1 / 20 : ℝ) * s) * (6 / s ^ 4) := by
        have ha : |-(1 / 20 : ℝ) * u| ≤ (1 / 20 : ℝ) * s := by
          rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]; linarith
        exact mul_le_mul ha hL_bnd (norm_nonneg _) (by positivity)
      have h1' : ((1 / 20 : ℝ) * s) * (6 / s ^ 4) ≤ 3 / 10 := by
        have : ((1 / 20 : ℝ) * s) * (6 / s ^ 4) = (3 / 10 : ℝ) / s ^ 3 := by
          field_simp [hs_pos.ne']; norm_num
        rw [this, div_le_iff₀ (pow_pos hs_pos 3)]
        have : 1 ≤ s ^ 3 := one_le_pow₀ hs1
        nlinarith
      have h2 : (1 / s ^ 3) * ‖-(1 / 20 : ℝ) • samProj j‖ ≤ (1 / s ^ 3) * (1 / 20 : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
        exact mul_le_of_le_one_right (by norm_num) (opNorm_proj_le_one j)
      have h2' : (1 / s ^ 3) * (1 / 20 : ℝ) ≤ 1 / 20 := by
        have : 1 ≤ s ^ 3 := one_le_pow₀ hs1
        have : 1 / s ^ 3 ≤ 1 := div_le_one_of_le₀ this (by positivity)
        linarith
      linarith
    exact (add_le_add (hb_coord 0 x1 hx1_s) (hb_coord 1 x2 hx2_s)).trans (by norm_num)
  exact ⟨htl_le, hg_bnd, hh_bnd⟩

private lemma samCos_out_bounds {x : SAME2} (hx : 2 ≤ ‖x‖) :
    ‖fderiv ℝ samCos x‖ ≤ 1 ∧ ‖fderiv ℝ (fderiv ℝ samCos) x‖ ≤ 4 := by
  have hr_pos : 0 < ‖x‖ := by linarith
  have hx0_ne : x ≠ 0 := norm_pos_iff.mp hr_pos
  have hx0_le : |x.ofLp 0| ≤ ‖x‖ := coord_le_norm 0 x
  have hx1_le : |x.ofLp 1| ≤ ‖x‖ := coord_le_norm 1 x
  have hg_bnd : ‖fderiv ℝ samCos x‖ ≤ 1 := by
    rw [(hasFDerivAt_samCos hx0_ne).fderiv]
    refine (norm_lin_comb_proj_le _ _).trans ?_
    have hr3 : 0 < ‖x‖ ^ 3 := pow_pos hr_pos 3
    have hb0 : |x.ofLp 1 ^ 2 / ‖x‖ ^ 3| ≤ 1 / 2 := by
      rw [abs_div, abs_sq, abs_of_pos hr3, div_le_iff₀ hr3]
      have h1 : x.ofLp 1 ^ 2 ≤ ‖x‖ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x.ofLp 1)]
      nlinarith
    have hb1 : |-x.ofLp 0 * x.ofLp 1 / ‖x‖ ^ 3| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos hr3, div_le_iff₀ hr3]
      have h1 : |x.ofLp 0| * |x.ofLp 1| ≤ ‖x‖ ^ 2 := by
        nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)]
      nlinarith
    linarith
  have hh_bnd : ‖fderiv ℝ (fderiv ℝ samCos) x‖ ≤ 4 := by
    have ho : IsOpen {y : SAME2 | (1 : ℝ) < ‖y‖} := isOpen_lt continuous_const continuous_norm
    let invR3 : SAME2 → ℝ := fun y ↦ (Real.sqrt (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2))⁻¹ ^ 3
    have hr2_pos : 0 < x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by rw [← norm_sq_E2]; positivity
    have hfd_r : HasFDerivAt (fun y : SAME2 ↦ Real.sqrt (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2))
        ((x.ofLp 0 / ‖x‖) • samProj 0 + (x.ofLp 1 / ‖x‖) • samProj 1) x := by
      refine ((hasFDerivAt_samR2 x).sqrt hr2_pos.ne').congr_fderiv ?_
      ext w; simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, ← norm_sq_E2,
        Real.sqrt_sq hr_pos.le]
      field_simp [hr_pos.ne']
    have hr_ne : Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≠ 0 := by
      rw [← norm_sq_E2, Real.sqrt_sq hr_pos.le]; exact hr_pos.ne'
    have hfd_invr3 : HasFDerivAt invR3
        ((-3 * x.ofLp 0 / ‖x‖ ^ 5) • samProj 0 + (-3 * x.ofLp 1 / ‖x‖ ^ 5) • samProj 1) x := by
      have h1 := ((hasDerivAt_inv hr_ne).comp_hasFDerivAt x hfd_r).pow 3
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_fderiv ?_
      ext w
      simp only [smul_apply, add_apply, PiLp.proj_apply, Function.comp_apply,
        smul_eq_mul, ← norm_sq_E2, Real.sqrt_sq hr_pos.le]
      ring
    have hL_bnd : ‖(-3 * x.ofLp 0 / ‖x‖ ^ 5) • samProj 0 +
        (-3 * x.ofLp 1 / ‖x‖ ^ 5) • samProj 1‖ ≤ 6 / ‖x‖ ^ 4 := by
      refine (norm_lin_comb_proj_le _ _).trans ?_
      have hb : ∀ u : ℝ, |u| ≤ ‖x‖ → |-3 * u / ‖x‖ ^ 5| ≤ 3 / ‖x‖ ^ 4 := fun u hu ↦ by
        rw [abs_div, abs_mul, abs_neg, abs_of_pos (pow_pos hr_pos 5), abs_of_nonneg (by norm_num),
          div_le_div_iff₀ (pow_pos hr_pos 5) (pow_pos hr_pos 4)]
        nlinarith [show ‖x‖ ^ 5 = ‖x‖ * ‖x‖ ^ 4 by ring, pow_pos hr_pos 4]
      exact (add_le_add (hb _ hx0_le) (hb _ hx1_le)).trans_eq (by ring)
    have hp0 := ((hasFDerivAt_coord 1 x).pow 2).mul hfd_invr3
    have hp1 := (((hasFDerivAt_coord 0 x).neg).mul (hasFDerivAt_coord 1 x)).mul hfd_invr3
    have hev : fderiv ℝ samCos =ᶠ[𝓝 x] fun y ↦
        (y.ofLp 1 ^ 2 * invR3 y) • samProj 0 + (-y.ofLp 0 * y.ofLp 1 * invR3 y) • samProj 1 := by
      filter_upwards [ho.mem_nhds (by linarith : (1 : ℝ) < ‖x‖)] with y hy
      have hy0 : y ≠ 0 := norm_pos_iff.mp (by linarith)
      rw [(hasFDerivAt_samCos hy0).fderiv]
      simp only [invR3, ← norm_sq_E2, Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv]; ring_nf
    rw [hev.fderiv_eq]
    have hp0' : HasFDerivAt (fun y : SAME2 ↦ y.ofLp 1 ^ 2 * invR3 y)
        (x.ofLp 1 ^ 2 • ((-3 * x.ofLp 0 / ‖x‖ ^ 5) • samProj 0 +
          (-3 * x.ofLp 1 / ‖x‖ ^ 5) • samProj 1) +
          invR3 x • (((2 * x.ofLp 1 ^ (2 - 1)) • (1 : ℝ →L[ℝ] ℝ)).comp (samProj 1))) x :=
      (hp0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv (by
        ext w; simp [smul_eq_mul])
    have hp1' : HasFDerivAt (fun y : SAME2 ↦ -y.ofLp 0 * y.ofLp 1 * invR3 y)
        ((-x.ofLp 0 * x.ofLp 1) • ((-3 * x.ofLp 0 / ‖x‖ ^ 5) • samProj 0 +
          (-3 * x.ofLp 1 / ‖x‖ ^ 5) • samProj 1) +
          invR3 x • ((-x.ofLp 0) • samProj 1 + x.ofLp 1 • (-samProj 0))) x :=
      (hp1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp only [Pi.mul_apply, Pi.neg_apply])).congr_fderiv (by
        ext w; simp [Pi.neg_apply, smul_eq_mul])
    rw [(hasFDerivAt_smul_proj_add hp0' hp1').fderiv]
    refine (norm_smulRight_proj_add_le _ _).trans ?_
    have hinv_r3 : |invR3 x| = 1 / ‖x‖ ^ 3 := by
      dsimp [invR3]; rw [← norm_sq_E2, Real.sqrt_sq hr_pos.le, abs_of_pos (by positivity), inv_pow,
        one_div]
    have hb0 : ‖x.ofLp 1 ^ 2 • ((-3 * x.ofLp 0 / ‖x‖ ^ 5) • samProj 0 +
          (-3 * x.ofLp 1 / ‖x‖ ^ 5) • samProj 1) +
        invR3 x • (((2 * x.ofLp 1 ^ (2 - 1)) • (1 : ℝ →L[ℝ] ℝ)).comp (samProj 1))‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hinv_r3]
      have ht1 : |x.ofLp 1 ^ 2| * ‖(-3 * x.ofLp 0 / ‖x‖ ^ 5) • samProj 0 +
          (-3 * x.ofLp 1 / ‖x‖ ^ 5) • samProj 1‖ ≤ ‖x‖ ^ 2 * (6 / ‖x‖ ^ 4) := by
        have hsq : |x.ofLp 1 ^ 2| ≤ ‖x‖ ^ 2 := by
          rw [abs_sq, ← sq_abs]; nlinarith [abs_nonneg (x.ofLp 1)]
        exact mul_le_mul hsq hL_bnd (norm_nonneg _) (by positivity)
      have ht1' : ‖x‖ ^ 2 * (6 / ‖x‖ ^ 4) ≤ 3 / 2 := by
        have : ‖x‖ ^ 2 * (6 / ‖x‖ ^ 4) = 6 / ‖x‖ ^ 2 := by field_simp [hr_pos.ne']
        rw [this, div_le_iff₀ (pow_pos hr_pos 2)]; nlinarith
      have hcomp : (((2 * x.ofLp 1 ^ (2 - 1)) • (1 : ℝ →L[ℝ] ℝ)).comp (samProj 1)) =
          (2 * x.ofLp 1) • samProj 1 := by ext w; simp [smul_eq_mul]
      rw [hcomp, norm_smul, Real.norm_eq_abs]
      have ht2 : (1 / ‖x‖ ^ 3) * (|2 * x.ofLp 1| * ‖samProj 1‖) ≤ (1 / ‖x‖ ^ 3) * (2 * ‖x‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha : |2 * x.ofLp 1| ≤ 2 * ‖x‖ := by rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith
        exact (mul_le_mul ha (opNorm_proj_le_one 1) (norm_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      have ht2' : (1 / ‖x‖ ^ 3) * (2 * ‖x‖) ≤ 1 / 2 := by
        have : (1 / ‖x‖ ^ 3) * (2 * ‖x‖) = 2 / ‖x‖ ^ 2 := by field_simp [hr_pos.ne']
        rw [this, div_le_iff₀ (pow_pos hr_pos 2)]; nlinarith
      linarith
    have hb1 : ‖(-x.ofLp 0 * x.ofLp 1) • ((-3 * x.ofLp 0 / ‖x‖ ^ 5) • samProj 0 +
          (-3 * x.ofLp 1 / ‖x‖ ^ 5) • samProj 1) +
        invR3 x • ((-x.ofLp 0) • samProj 1 + x.ofLp 1 • (-samProj 0))‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hinv_r3]
      have ht1 : |-x.ofLp 0 * x.ofLp 1| *
          ‖(-3 * x.ofLp 0 / ‖x‖ ^ 5) • samProj 0 + (-3 * x.ofLp 1 / ‖x‖ ^ 5) • samProj 1‖ ≤
          ‖x‖ ^ 2 * (6 / ‖x‖ ^ 4) := by
        have hsq : |-x.ofLp 0 * x.ofLp 1| ≤ ‖x‖ ^ 2 := by
          rw [abs_mul, abs_neg]; nlinarith [abs_nonneg (x.ofLp 0), abs_nonneg (x.ofLp 1)]
        exact mul_le_mul hsq hL_bnd (norm_nonneg _) (by positivity)
      have ht1' : ‖x‖ ^ 2 * (6 / ‖x‖ ^ 4) ≤ 3 / 2 := by
        have : ‖x‖ ^ 2 * (6 / ‖x‖ ^ 4) = 6 / ‖x‖ ^ 2 := by field_simp [hr_pos.ne']
        rw [this, div_le_iff₀ (pow_pos hr_pos 2)]; nlinarith
      have hlin_n : ‖(-x.ofLp 0) • samProj 1 + x.ofLp 1 • (-samProj 0)‖ ≤ 2 * ‖x‖ := by
        have heq : (-x.ofLp 0) • samProj 1 + x.ofLp 1 • (-samProj 0) =
            (-x.ofLp 1) • samProj 0 + (-x.ofLp 0) • samProj 1 := by
          ext w; simp [smul_eq_mul]; ring
        rw [heq]; refine (norm_lin_comb_proj_le _ _).trans ?_; rw [abs_neg, abs_neg]; linarith
      have ht2 : (1 / ‖x‖ ^ 3) * ‖(-x.ofLp 0) • samProj 1 + x.ofLp 1 • (-samProj 0)‖ ≤
          (1 / ‖x‖ ^ 3) * (2 * ‖x‖) :=
        mul_le_mul_of_nonneg_left hlin_n (by positivity)
      have ht2' : (1 / ‖x‖ ^ 3) * (2 * ‖x‖) ≤ 1 / 2 := by
        have : (1 / ‖x‖ ^ 3) * (2 * ‖x‖) = 2 / ‖x‖ ^ 2 := by field_simp [hr_pos.ne']
        rw [this, div_le_iff₀ (pow_pos hr_pos 2)]; nlinarith
      linarith
    linarith
  exact ⟨hg_bnd, hh_bnd⟩

private lemma samAngRaw_out_bounds {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb1 : ∀ t, |deriv Real.smoothTransition t| ≤ M₁)
    (hb2 : ∀ t, |deriv (deriv Real.smoothTransition) t| ≤ M₂)
    {x : SAME2} (hx : 2 ≤ ‖x‖) :
    ‖fderiv ℝ samAngRaw x‖ ≤ (20 / 3 : ℝ) * M₁ ∧
      ‖fderiv ℝ (fderiv ℝ samAngRaw) x‖ ≤ (400 / 9 : ℝ) * M₂ + (80 / 3 : ℝ) * M₁ := by
  have hx0_ne : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have h4 : (1 / 8 : ℝ) < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hcos_cd : ContDiffAt ℝ 2 samCos x :=
    ((contDiffOn_samCos.contDiffWithinAt h4).contDiffAt
      ((isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds h4)).of_le (by simp)
  have ⟨hcos1, hcos2⟩ := samCos_out_bounds hx
  let h : SAME2 → ℝ := fun y ↦ (samCos y - 35 / 100 : ℝ) / (15 / 100)
  have hh_cd : ContDiffAt ℝ 2 h x := (hcos_cd.sub contDiffAt_const).div_const _
  have hh1 : fderiv ℝ h x = (20 / 3 : ℝ) • fderiv ℝ samCos x := by
    have ha : h = fun y ↦ (20 / 3 : ℝ) * (samCos y - 35 / 100) := by ext y; dsimp [h]; ring
    rw [ha, (((hcos_cd.differentiableAt (by simp)).hasFDerivAt.sub_const _).const_mul _).fderiv]
  have hh2 : fderiv ℝ (fderiv ℝ h) x = (20 / 3 : ℝ) • fderiv ℝ (fderiv ℝ samCos) x := by
    have hfd : fderiv ℝ h =ᶠ[𝓝 x] fun y ↦ (20 / 3 : ℝ) • fderiv ℝ samCos y := by
      obtain ⟨U, hU, hcdU⟩ := hcos_cd.contDiffOn (m := 2) le_rfl (by simp)
      obtain ⟨U₀, hU₀U, hU₀o, hxU₀⟩ := _root_.mem_nhds_iff.mp hU
      filter_upwards [hU₀o.mem_nhds hxU₀] with y hyU
      have hdy := (hcdU.differentiableOn (by decide)).differentiableAt
        (Filter.mem_of_superset (hU₀o.mem_nhds hyU) hU₀U)
      have ha : h = fun z ↦ (20 / 3 : ℝ) * (samCos z - 35 / 100) := by ext z; dsimp [h]; ring
      rw [ha, ((hdy.hasFDerivAt.sub_const _).const_mul (20 / 3 : ℝ)).fderiv]
    rw [hfd.fderiv_eq,
      show (fun y ↦ (20 / 3 : ℝ) • fderiv ℝ samCos y) = (20 / 3 : ℝ) • fderiv ℝ samCos from rfl,
      fderiv_const_smul ((hcos_cd.fderiv_right (m := 1) (by decide)).differentiableAt (by simp))]
  have h1 : ‖fderiv ℝ samAngRaw x‖ ≤ (20 / 3 : ℝ) * M₁ := by
    rw [(fderiv_samAngRaw_of_ne hx0_ne).fderiv, norm_smul, Real.norm_eq_abs]
    have ha : |deriv Real.smoothTransition ((samCos x - 35 / 100 : ℝ) / (15 / 100)) / (15 / 100)| ≤
        (20 / 3 : ℝ) * M₁ := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 100)]
      have h15 : |deriv Real.smoothTransition ((samCos x - 35 / 100 : ℝ) / (15 / 100))| ≤ M₁ :=
        hb1 _
      linarith
    exact (mul_le_mul ha hcos1 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have h2 : ‖fderiv ℝ (fderiv ℝ samAngRaw) x‖ ≤ (400 / 9 : ℝ) * M₂ + (80 / 3 : ℝ) * M₁ := by
    obtain ⟨U, hU, hcdU⟩ := hh_cd.contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨U₀, hU₀U, hU₀o, hxU₀⟩ := _root_.mem_nhds_iff.mp hU
    have hev : fderiv ℝ samAngRaw =ᶠ[𝓝 x]
        fun y ↦ deriv Real.smoothTransition (h y) • fderiv ℝ h y := by
      filter_upwards [hU₀o.mem_nhds hxU₀] with y hyU
      have hdy := (hcdU.differentiableOn (by decide)).differentiableAt
        (Filter.mem_of_superset (hU₀o.mem_nhds hyU) hU₀U)
      have hst := (hasDerivAt_smoothTransition (h y)).comp_hasFDerivAt y hdy.hasFDerivAt
      have heq_f : Real.smoothTransition ∘ h = samAngRaw := by
        ext z; rw [Function.comp_apply, samAngRaw_def]
      rw [← heq_f]; exact hst.fderiv
    rw [hev.fderiv_eq]
    have hdc : HasFDerivAt (fun y ↦ deriv Real.smoothTransition (h y))
        (deriv (deriv Real.smoothTransition) (h x) • fderiv ℝ h x) x := by
      have hcd2 : ContDiff ℝ ((1 : ℕ∞) + 1) Real.smoothTransition := Real.smoothTransition.contDiff
      have hdd : HasDerivAt (deriv Real.smoothTransition)
          (deriv (deriv Real.smoothTransition) (h x)) (h x) :=
        ((contDiff_succ_iff_deriv.mp hcd2).2.2.differentiable one_ne_zero (h x)).hasDerivAt
      exact hdd.comp_hasFDerivAt x (hh_cd.differentiableAt (by simp)).hasFDerivAt
    have hb_smul := norm_fderiv_smul_clm_le hdc.differentiableAt
      ((hh_cd.fderiv_right (m := 1) (by decide)).differentiableAt (by simp))
    have hn_hh1 : ‖fderiv ℝ h x‖ ≤ 20 / 3 := by
      rw [hh1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]; nlinarith
    have hn_hh2 : ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ 80 / 3 := by
      rw [hh2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]; nlinarith
    have hdn_c : ‖fderiv ℝ (fun y ↦ deriv Real.smoothTransition (h y)) x‖ ≤ M₂ * (20 / 3 : ℝ) := by
      rw [hdc.fderiv, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hb2 (h x)) hn_hh1 (norm_nonneg _) hM₂
    have ht1 : |deriv Real.smoothTransition (h x)| * ‖fderiv ℝ (fderiv ℝ h) x‖ ≤
        M₁ * (80 / 3 : ℝ) := mul_le_mul (hb1 (h x)) hn_hh2 (norm_nonneg _) hM₁
    have ht2 : ‖fderiv ℝ (fun y ↦ deriv Real.smoothTransition (h y)) x‖ * ‖fderiv ℝ h x‖ ≤
        (M₂ * (20 / 3 : ℝ)) * (20 / 3 : ℝ) :=
      mul_le_mul hdn_c hn_hh1 (norm_nonneg _) (by positivity)
    linarith
  exact ⟨h1, h2⟩

private noncomputable def samHessOutBound : ℝ :=
  let M₁ := (TauCeti.PDE.smoothTransition_deriv_bounds).choose
  let M₂ := (TauCeti.PDE.smoothTransition_deriv_bounds).choose_spec.choose
  let B₁ := 2 * ((20 / 3 : ℝ) * M₁) + 2
  let B₂ := 2 * ((400 / 9 : ℝ) * M₂ + (80 / 3 : ℝ) * M₁) + 4 * ((20 / 3 : ℝ) * M₁) + 2
  B₁ ^ 2 + 2 * B₂

private lemma samHessOutBound_ge (i : Fin 2) {x : SAME2} (hx : 2 ≤ ‖x‖) :
    ‖fderiv ℝ (gradient (samFi i)) x‖ ≤ samHessOutBound := by
  let hspec1 := (TauCeti.PDE.smoothTransition_deriv_bounds).choose_spec
  let hspec2 := hspec1.choose_spec
  let M₁ := (TauCeti.PDE.smoothTransition_deriv_bounds).choose
  let M₂ := hspec1.choose
  have hM₁ : 0 ≤ M₁ := hspec2.choose_spec.1
  have hM₂ : 0 ≤ M₂ := hspec2.choose_spec.2.1
  have hb1 : ∀ t, |deriv Real.smoothTransition t| ≤ M₁ := hspec2.choose_spec.2.2.2.1
  have hb2 : ∀ t, |deriv (deriv Real.smoothTransition) t| ≤ M₂ := hspec2.choose_spec.2.2.2.2.1
  have ho : IsOpen {y : SAME2 | 19 / 10 < ‖y‖ ^ 2} :=
    isOpen_lt continuous_const (continuous_norm.pow 2)
  have hmem : 19 / 10 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  let pOut : SAME2 → ℝ := fun y ↦ (1 - samAngRaw y) * samQ i y + samAngRaw y * samTl y
  have hev_df : fderiv ℝ (samFi i) =ᶠ[𝓝 x] fderiv ℝ (fun y ↦ (1 / 2 : ℝ) * pOut y ^ 2) := by
    filter_upwards [ho.mem_nhds hmem] with y hy
    have hev_y : samFi i =ᶠ[𝓝 y] fun z ↦ (1 / 2 : ℝ) * pOut z ^ 2 := by
      filter_upwards [ho.mem_nhds hy] with z hz
      have hr1 : samPsiR z = 1 := samPsiR_one_of_ge (by linarith)
      have hpo1 : samPsiOut z = 1 := samPsiOut_one_of_ge (by linarith)
      simp only [samFi_def, samP_def, samPsiIn_def, samV_def, hr1, hpo1, one_mul, sub_self,
        zero_mul, zero_add, pOut]
    exact hev_y.fderiv_eq
  have hang_cd : ContDiffAt ℝ 2 samAngRaw x := by
    have h4 : (1 / 8 : ℝ) < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hcos_cd : ContDiffAt ℝ 2 samCos x :=
      ((contDiffOn_samCos.contDiffWithinAt h4).contDiffAt
        ((isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds h4)).of_le (by simp)
    have hlin_cd : ContDiffAt ℝ 2 (fun y ↦ (samCos y - 35 / 100 : ℝ) / (15 / 100)) x :=
      (hcos_cd.sub contDiffAt_const).div_const _
    exact (((Real.smoothTransition.contDiff (n := 2)).contDiffAt).comp x
      hlin_cd).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by rw [samAngRaw_def]; rfl)
  have hq_cd : ContDiffAt ℝ 2 (samQ i) x := ((contDiff_samQ i).contDiffAt).of_le (by simp)
  have htl_cd : ContDiffAt ℝ 2 samTl x := (contDiff_samTl.contDiffAt).of_le (by simp)
  have h1m_cd : ContDiffAt ℝ 2 (fun y ↦ 1 - samAngRaw y) x := contDiffAt_const.sub hang_cd
  have hp_cd : ContDiffAt ℝ 2 pOut x := (h1m_cd.mul hq_cd).add (hang_cd.mul htl_cd)
  have hle_2 := norm_fderiv_gradient_le_norm_fderiv2
    (((contDiff_samFi i).fderiv_right (m := 1) (by decide)).differentiable one_ne_zero x)
  rw [hev_df.fderiv_eq] at hle_2
  have h_half := norm_fderiv2_half_sq_le hp_cd
  have ⟨hq0, hq1, hq2⟩ := samQ_out_bounds i x
  have ⟨htl0, htl1, htl2⟩ := samTl_out_bounds x
  have ⟨ha1, ha2⟩ := samAngRaw_out_bounds hM₁ hM₂ hb1 hb2 hx
  have ha_bnd := samAngRaw_bounds x
  have h1m_val : |1 - samAngRaw x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ha_val : |samAngRaw x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1m_d1 : ‖fderiv ℝ (fun y ↦ 1 - samAngRaw y) x‖ ≤ (20 / 3 : ℝ) * M₁ := by
    have : fderiv ℝ (fun y ↦ 1 - samAngRaw y) x = -fderiv ℝ samAngRaw x :=
      ((hasFDerivAt_const (1 : ℝ) x).sub
        (hang_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.fderiv.trans (by ext w; simp)
    rw [this, norm_neg]; exact ha1
  have h1m_d2 : ‖fderiv ℝ (fderiv ℝ (fun y ↦ 1 - samAngRaw y)) x‖ ≤
      (400 / 9 : ℝ) * M₂ + (80 / 3 : ℝ) * M₁ := by
    have hev1 : fderiv ℝ (fun y ↦ 1 - samAngRaw y) =ᶠ[𝓝 x] -fderiv ℝ samAngRaw := by
      obtain ⟨U, hU, hcdU⟩ := hang_cd.contDiffOn (m := 2) le_rfl (by simp)
      obtain ⟨U₀, hU₀U, hU₀o, hxU₀⟩ := _root_.mem_nhds_iff.mp hU
      filter_upwards [hU₀o.mem_nhds hxU₀] with y hyU
      have hdy := (hcdU.differentiableOn (by decide)).differentiableAt
        (Filter.mem_of_superset (hU₀o.mem_nhds hyU) hU₀U)
      exact (((hasFDerivAt_const (1 : ℝ) y).sub hdy.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).fderiv.trans (by ext w; simp)
    rw [hev1.fderiv_eq, fderiv_neg, norm_neg]; exact ha2
  have hp0 : |pOut x| ≤ 2 := by
    dsimp [pOut]
    calc |(1 - samAngRaw x) * samQ i x + samAngRaw x * samTl x|
        ≤ |(1 - samAngRaw x) * samQ i x| + |samAngRaw x * samTl x| := abs_add_le _ _
      _ = |1 - samAngRaw x| * |samQ i x| + |samAngRaw x| * |samTl x| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 + 1 * 1 := by gcongr
      _ = 2 := by norm_num
  have hp1 : ‖fderiv ℝ pOut x‖ ≤ 2 * ((20 / 3 : ℝ) * M₁) + 2 := by
    have hd1 := (h1m_cd.mul hq_cd).differentiableAt (by simp)
    have hd2 := (hang_cd.mul htl_cd).differentiableAt (by simp)
    rw [show pOut = (fun x ↦ (1 - samAngRaw x) * samQ i x) + (fun x ↦ samAngRaw x * samTl x)
      from rfl, fderiv_add hd1 hd2]
    refine (norm_add_le _ _).trans ?_
    have m1 : ‖fderiv ℝ (fun y ↦ (1 - samAngRaw y) * samQ i y) x‖ ≤ 1 + (20 / 3 : ℝ) * M₁ := by
      have hm := norm_fderiv_mul_le (h1m_cd.differentiableAt (by simp))
        (hq_cd.differentiableAt (by simp))
      have h1 : |1 - samAngRaw x| * ‖fderiv ℝ (samQ i) x‖ ≤ 1 * 1 :=
        mul_le_mul h1m_val hq1 (norm_nonneg _) zero_le_one
      have h2 : |samQ i x| * ‖fderiv ℝ (fun y ↦ 1 - samAngRaw y) x‖ ≤ 1 * ((20 / 3 : ℝ) * M₁) :=
        mul_le_mul hq0 h1m_d1 (norm_nonneg _) zero_le_one
      linarith only [hm, h1, h2]
    have m2 : ‖fderiv ℝ (fun y ↦ samAngRaw y * samTl y) x‖ ≤ 1 + (20 / 3 : ℝ) * M₁ := by
      have hm := norm_fderiv_mul_le (hang_cd.differentiableAt (by simp))
        (htl_cd.differentiableAt (by simp))
      have h1 : |samAngRaw x| * ‖fderiv ℝ samTl x‖ ≤ 1 * 1 :=
        mul_le_mul ha_val htl1 (norm_nonneg _) zero_le_one
      have h2 : |samTl x| * ‖fderiv ℝ samAngRaw x‖ ≤ 1 * ((20 / 3 : ℝ) * M₁) :=
        mul_le_mul htl0 ha1 (norm_nonneg _) zero_le_one
      linarith only [hm, h1, h2]
    linarith only [m1, m2]
  have hp2 : ‖fderiv ℝ (fderiv ℝ pOut) x‖ ≤
      2 * ((400 / 9 : ℝ) * M₂ + (80 / 3 : ℝ) * M₁) + 4 * ((20 / 3 : ℝ) * M₁) + 2 := by
    obtain ⟨U1, hU1, hcd1⟩ := (h1m_cd.mul hq_cd).contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨U2, hU2, hcd2⟩ := (hang_cd.mul htl_cd).contDiffOn (m := 2) le_rfl (by simp)
    obtain ⟨U1₀, hU1₀U, hU1₀o, hxU1₀⟩ := _root_.mem_nhds_iff.mp hU1
    obtain ⟨U2₀, hU2₀U, hU2₀o, hxU2₀⟩ := _root_.mem_nhds_iff.mp hU2
    have hev : fderiv ℝ pOut =ᶠ[𝓝 x]
        (fderiv ℝ fun z ↦ (1 - samAngRaw z) * samQ i z) +
          (fderiv ℝ fun z ↦ samAngRaw z * samTl z) := by
      filter_upwards [hU1₀o.mem_nhds hxU1₀, hU2₀o.mem_nhds hxU2₀] with y hy1 hy2
      have d1 := (hcd1.differentiableOn (by decide)).differentiableAt
        (Filter.mem_of_superset (hU1₀o.mem_nhds hy1) hU1₀U)
      have d2 := (hcd2.differentiableOn (by decide)).differentiableAt
        (Filter.mem_of_superset (hU2₀o.mem_nhds hy2) hU2₀U)
      exact fderiv_add d1 d2
    rw [hev.fderiv_eq]
    have dd1 := ((h1m_cd.mul hq_cd).fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
    have dd2 := ((hang_cd.mul htl_cd).fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
    rw [fderiv_add dd1 dd2]
    refine (norm_add_le _ _).trans ?_
    have m1 : ‖fderiv ℝ (fderiv ℝ fun y ↦ (1 - samAngRaw y) * samQ i y) x‖ ≤
        1 + 2 * ((20 / 3 : ℝ) * M₁) + ((400 / 9 : ℝ) * M₂ + (80 / 3 : ℝ) * M₁) := by
      have hm := norm_fderiv2_mul_le h1m_cd hq_cd
      have h1 : |1 - samAngRaw x| * ‖fderiv ℝ (fderiv ℝ (samQ i)) x‖ ≤ 1 * 1 :=
        mul_le_mul h1m_val hq2 (norm_nonneg _) zero_le_one
      have h2 : 2 * ‖fderiv ℝ (fun y ↦ 1 - samAngRaw y) x‖ * ‖fderiv ℝ (samQ i) x‖ ≤
          2 * ((20 / 3 : ℝ) * M₁) * 1 :=
        mul_le_mul (by linarith only [h1m_d1]) hq1 (norm_nonneg _) (by positivity)
      have h3 : |samQ i x| * ‖fderiv ℝ (fderiv ℝ fun y ↦ 1 - samAngRaw y) x‖ ≤
          1 * ((400 / 9 : ℝ) * M₂ + (80 / 3 : ℝ) * M₁) :=
        mul_le_mul hq0 h1m_d2 (norm_nonneg _) zero_le_one
      linarith only [hm, h1, h2, h3]
    have m2 : ‖fderiv ℝ (fderiv ℝ fun y ↦ samAngRaw y * samTl y) x‖ ≤
        1 + 2 * ((20 / 3 : ℝ) * M₁) + ((400 / 9 : ℝ) * M₂ + (80 / 3 : ℝ) * M₁) := by
      have hm := norm_fderiv2_mul_le hang_cd htl_cd
      have h1 : |samAngRaw x| * ‖fderiv ℝ (fderiv ℝ samTl) x‖ ≤ 1 * 1 :=
        mul_le_mul ha_val htl2 (norm_nonneg _) zero_le_one
      have h2 : 2 * ‖fderiv ℝ samAngRaw x‖ * ‖fderiv ℝ samTl x‖ ≤
          2 * ((20 / 3 : ℝ) * M₁) * 1 :=
        mul_le_mul (by linarith only [ha1]) htl1 (norm_nonneg _) (by positivity)
      have h3 : |samTl x| * ‖fderiv ℝ (fderiv ℝ samAngRaw) x‖ ≤
          1 * ((400 / 9 : ℝ) * M₂ + (80 / 3 : ℝ) * M₁) :=
        mul_le_mul htl0 ha2 (norm_nonneg _) zero_le_one
      linarith only [hm, h1, h2, h3]
    linarith only [m1, m2]
  have hfin : ‖fderiv ℝ (gradient (samFi i)) x‖ ≤
      2 * (2 * ((400 / 9 : ℝ) * M₂ + (80 / 3 : ℝ) * M₁) + 4 * ((20 / 3 : ℝ) * M₁) + 2) +
        (2 * ((20 / 3 : ℝ) * M₁) + 2) ^ 2 := by
    have hnn1 : 0 ≤ ‖fderiv ℝ (fderiv ℝ pOut) x‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖fderiv ℝ pOut x‖ := norm_nonneg _
    nlinarith
  dsimp [samHessOutBound, M₁, M₂]; linarith

/-- Explicit global Hessian bound `B ≥ 3000` for `samFi i` and `samF` on all of `ℝ²`. -/
noncomputable def samHessBound : ℝ :=
  let M₁ := (TauCeti.PDE.smoothTransition_deriv_bounds).choose
  let b0 := sSup ((fun x : SAME2 ↦ ‖fderiv ℝ (gradient (samFi 0)) x‖) '' Metric.closedBall 0 2)
  let b1 := sSup ((fun x : SAME2 ↦ ‖fderiv ℝ (gradient (samFi 1)) x‖) '' Metric.closedBall 0 2)
  max 3000 (max (max b0 b1) (max samHessOutBound (48 * (43 + 60 * M₁))))

lemma samHessBound_ge_3000 : 3000 ≤ samHessBound :=
  le_max_left _ _

private lemma samHessBound_ge_mid_coef :
    let M₁ := (TauCeti.PDE.smoothTransition_deriv_bounds).choose
    24 * (43 + 60 * M₁) ≤ samHessBound / 2 := by
  dsimp [samHessBound]
  have h1 : 48 * (43 + 60 * (TauCeti.PDE.smoothTransition_deriv_bounds).choose) ≤ samHessBound :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  dsimp [samHessBound] at h1; linarith

lemma norm_fderiv_gradient_samFi_le (i : Fin 2) (x : SAME2) :
    ‖fderiv ℝ (gradient (samFi i)) x‖ ≤ samHessBound := by
  by_cases hx : ‖x‖ ≤ 2
  · have hbdd : BddAbove
        ((fun y : SAME2 ↦ ‖fderiv ℝ (gradient (samFi i)) y‖) '' Metric.closedBall 0 2) :=
      (isCompact_closedBall (0 : SAME2) 2).bddAbove_image
        (((contDiff_gradient_samFi i).fderiv_right (m := ∞) (by simp)).continuous.norm.continuousOn)
    have hmem : x ∈ Metric.closedBall (0 : SAME2) 2 := by simpa [dist_zero_right] using hx
    have hle := le_csSup hbdd ⟨x, hmem, rfl⟩
    fin_cases i
    · exact hle.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact hle.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · have hout := samHessOutBound_ge i (not_le.mp hx).le
    exact hout.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

lemma lipschitz_gradient_samFi_global (i : Fin 2) (x y : SAME2) :
    ‖gradient (samFi i) x - gradient (samFi i) y‖ ≤ samHessBound * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ ((contDiff_gradient_samFi i).differentiable (by decide)).differentiableAt)
    (fun z _ ↦ norm_fderiv_gradient_samFi_le i z)
    (Set.mem_univ y) (Set.mem_univ x)

lemma gradient_samF_eq_avg (x : SAME2) :
    gradient samF x = (1 / 2 : ℝ) • (gradient (samFi 0) x + gradient (samFi 1) x) := by
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left, real_inner_smul_left, inner_add_left, inner_gradient_left,
    inner_gradient_left]
  have hf_eq : samF = fun y : SAME2 ↦ (1 / 2 : ℝ) * (samFi 0 y + samFi 1 y) := by
    ext y; simp only [samF_eq_avg_fi, Fin.sum_univ_two]
  have h0 := ((contDiff_samFi 0).differentiable (by decide) x).hasFDerivAt
  have h1 := ((contDiff_samFi 1).differentiable (by decide) x).hasFDerivAt
  have hfd : HasFDerivAt samF ((1 / 2 : ℝ) • (fderiv ℝ (samFi 0) x + fderiv ℝ (samFi 1) x)) x :=
    ((h0.add h1).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      rw [hf_eq]; rfl)
  rw [hfd.fderiv]; simp only [smul_apply, add_apply, smul_eq_mul]

lemma lipschitz_gradient_samF_global (x y : SAME2) :
    ‖gradient samF x - gradient samF y‖ ≤ samHessBound * ‖x - y‖ := by
  rw [gradient_samF_eq_avg x, gradient_samF_eq_avg y, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num)]
  have heq : gradient (samFi 0) x + gradient (samFi 1) x -
      (gradient (samFi 0) y + gradient (samFi 1) y) =
      (gradient (samFi 0) x - gradient (samFi 0) y) +
        (gradient (samFi 1) x - gradient (samFi 1) y) := by abel
  rw [heq]
  have htri := norm_add_le (gradient (samFi 0) x - gradient (samFi 0) y)
    (gradient (samFi 1) x - gradient (samFi 1) y)
  have h0 := lipschitz_gradient_samFi_global 0 x y
  have h1 := lipschitz_gradient_samFi_global 1 x y
  linarith

/-! ### Small-Ball PL and Forward-Cone Gradient Formulas -/

lemma samF_small_ball_bounds {x : SAME2} (hx : ‖x‖ ≤ 1 / 2) :
    (1 / 4000000 : ℝ) * ‖x‖ ^ 2 ≤ ⟪x, gradient samF x⟫ ∧ samF x ≤ (1 / 1000 : ℝ) * ‖x‖ ^ 2 := by
  have hr2 : ‖x‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg x]
  have hpsi : samPsiIn x = 0 := by simp [samPsiIn_def, samPsiR_zero_of_le hr2]
  have hs1 : 1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  have hq9 : (9 / 100 : ℝ) * ‖x‖ ^ 2 ≤ x.ofLp 0 ^ 2 + (9 / 100 : ℝ) * x.ofLp 1 ^ 2 := by
    rw [norm_sq_E2]; nlinarith [sq_nonneg (x.ofLp 0)]
  have hq_le : x.ofLp 0 ^ 2 + (9 / 100 : ℝ) * x.ofLp 1 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_E2]; nlinarith [sq_nonneg (x.ofLp 1)]
  have hval : samF x ≤ (1 / 1000 : ℝ) * ‖x‖ ^ 2 := by
    by_cases hx0 : x = 0
    · simp [hx0, samF_zero]
    · rw [samF_def, samP_def, samP_def, hpsi]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      rw [(samQ_sq_sum_pos hx0).2]
      have h1 : (2 / 10000 : ℝ) * (x.ofLp 0 ^ 2 + (9 / 100 : ℝ) * x.ofLp 1 ^ 2) / (1 + ‖x‖ ^ 2) ≤
          (2 / 10000 : ℝ) * ‖x‖ ^ 2 :=
        div_le_self (by positivity) hs1 |>.trans (by nlinarith)
      nlinarith
  refine ⟨?_, hval⟩
  by_cases hx0 : x = 0
  · simp [hx0, gradient_samF_zero]
  · rw [real_inner_comm, inner_gradient_left, (fderiv_samF_apply_x_of_psiIn_zero hx0 hpsi).1,
      (samQ_sq_sum_pos hx0).2]
    have hden_le : (1 + ‖x‖ ^ 2) ^ 2 ≤ 2 := by nlinarith
    have hnum_ge : (9 / 1000000 : ℝ) * ‖x‖ ^ 2 ≤
        (1 / 2 : ℝ) * ((2 / 10000 : ℝ) * (x.ofLp 0 ^ 2 + (9 / 100 : ℝ) * x.ofLp 1 ^ 2)) := by
      nlinarith
    have hquot : (9 / 2000000 : ℝ) * ‖x‖ ^ 2 ≤
        (1 / 2 : ℝ) * ((2 / 10000 : ℝ) * (x.ofLp 0 ^ 2 + (9 / 100 : ℝ) * x.ofLp 1 ^ 2) /
          (1 + ‖x‖ ^ 2)) / (1 + ‖x‖ ^ 2) := by
      have hid : (1 / 2 : ℝ) * ((2 / 10000 : ℝ) * (x.ofLp 0 ^ 2 + (9 / 100 : ℝ) * x.ofLp 1 ^ 2) /
            (1 + ‖x‖ ^ 2)) / (1 + ‖x‖ ^ 2) =
          (1 / 2 : ℝ) * ((2 / 10000 : ℝ) * (x.ofLp 0 ^ 2 + (9 / 100 : ℝ) * x.ofLp 1 ^ 2)) /
            (1 + ‖x‖ ^ 2) ^ 2 := by
        field_simp [(by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne']
      rw [hid, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith [sq_nonneg ‖x‖]

lemma samF_inner_pos_of_ball {x : SAME2} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) :
    0 < ⟪x, gradient samF x⟫ := by
  rw [real_inner_comm, inner_gradient_left]
  exact fderiv_samF_apply_x_pos_in hx0 (by nlinarith [norm_nonneg x])

/-- Forward-cone amplitude `(x₀² + 11 x₁²) exp(-(x₀² + x₁²))` where `samBump = 1`. -/
def samUExact (x : SAME2) : ℝ :=
  (x.ofLp 0 ^ 2 + 11 * x.ofLp 1 ^ 2) * Real.exp (-(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))

lemma samUExact_def (x : SAME2) :
    samUExact x =
      (x.ofLp 0 ^ 2 + 11 * x.ofLp 1 ^ 2) * Real.exp (-(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) := by
  unfold samUExact; rfl

private lemma hasFDerivAt_samUExact (x : SAME2) :
    let Q := x.ofLp 0 ^ 2 + 11 * x.ofLp 1 ^ 2
    let e := Real.exp (-‖x‖ ^ 2)
    HasFDerivAt samUExact
      ((2 * x.ofLp 0 * (1 - Q) * e) • samProj 0 +
        (2 * x.ofLp 1 * (11 - Q) * e) • samProj 1) x := by
  have hQ : HasFDerivAt (fun y : SAME2 ↦ y.ofLp 0 ^ 2 + 11 * y.ofLp 1 ^ 2)
      ((2 * x.ofLp 0) • samProj 0 + (22 * x.ofLp 1) • samProj 1) x := by
    refine (((hasFDerivAt_coord 0 x).pow 2).add
      (((hasFDerivAt_coord 1 x).pow 2).const_mul 11)).congr_fderiv ?_
    ext w; simp [smul_eq_mul]; ring
  have hexp : HasFDerivAt (fun y : SAME2 ↦ Real.exp (-(y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)))
      ((-Real.exp (-‖x‖ ^ 2)) •
        ((2 * x.ofLp 0) • samProj 0 + (2 * x.ofLp 1) • samProj 1)) x := by
    refine ((hasFDerivAt_samR2 x).neg.exp.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
    ext w; simp only [Pi.neg_apply, neg_apply, smul_apply, add_apply, PiLp.proj_apply,
      smul_eq_mul, norm_sq_E2]; ring
  refine (hQ.mul hexp).congr_fderiv ?_
  ext w; simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, norm_sq_E2]; ring

private lemma isOpen_rad_cos {r0 c0 : ℝ} (hr : 1 / 8 ≤ r0) :
    IsOpen {y : SAME2 | r0 < ‖y‖ ^ 2 ∧ c0 < samCos y} := by
  have ho1 : IsOpen {y : SAME2 | (1 / 8 : ℝ) < ‖y‖ ^ 2} :=
    isOpen_lt continuous_const (continuous_norm.pow 2)
  refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
  change r0 < ‖y‖ ^ 2 ∧ c0 < samCos y at hy
  have hy18 : (1 / 8 : ℝ) < ‖y‖ ^ 2 := by linarith [hr, hy.1]
  have h2 : {z : SAME2 | (1 / 8 : ℝ) < ‖z‖ ^ 2} ∈ 𝓝 y := ho1.mem_nhds hy18
  have hc_at : ContinuousAt samCos y :=
    (contDiffOn_samCos.continuousOn.continuousWithinAt hy18).continuousAt h2
  have ha : {z : SAME2 | r0 < ‖z‖ ^ 2} ∈ 𝓝 y :=
    (isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds hy.1
  exact Filter.inter_mem ha (hc_at.eventually (lt_mem_nhds hy.2))

lemma samF_cone_in_grad {x : SAME2} (hlo : (60 / 100 : ℝ) < ‖x‖ ^ 2) (hhi : ‖x‖ ^ 2 < 1)
    (hc : (68 / 100 : ℝ) * ‖x‖ < x.ofLp 0) :
    let Q := x.ofLp 0 ^ 2 + 11 * x.ofLp 1 ^ 2
    let e := Real.exp (-‖x‖ ^ 2)
    (∀ i : Fin 2, gradient (samFi i) x = gradient samF x) ∧
      gradient samF x = !₂[2 * samUExact x * x.ofLp 0 * (1 - Q) * e,
        2 * samUExact x * x.ofLp 1 * (11 - Q) * e] := by
  have hx0_ne : x ≠ 0 := fun h ↦ by rw [h, norm_zero, zero_pow two_ne_zero] at hlo; linarith
  have hcos_gt : 68 / 100 < samCos x := by
    rw [samCos_def]; exact (lt_div_iff₀ (norm_pos_iff.mpr hx0_ne)).mpr hc
  have ho : IsOpen {y : SAME2 | (60 / 100 < ‖y‖ ^ 2 ∧ 68 / 100 < samCos y) ∧ ‖y‖ ^ 2 < 1} :=
    (isOpen_rad_cos (by norm_num)).inter (isOpen_lt (continuous_norm.pow 2) continuous_const)
  have hmem :
      {y : SAME2 | (60 / 100 < ‖y‖ ^ 2 ∧ 68 / 100 < samCos y) ∧ ‖y‖ ^ 2 < 1} ∈ 𝓝 x :=
    ho.mem_nhds ⟨⟨hlo, hcos_gt⟩, hhi⟩
  have hpsi_ev : ∀ᶠ y in 𝓝 x, samPsiIn y = 1 := by
    filter_upwards [hmem] with y hy
    exact samPsiIn_one_of_ge hy.1.1.le (by linarith [hy.1.2])
  have ⟨hgV, hfi⟩ := gradient_samF_eq_of_psiIn_one_nhds hpsi_ev
  refine ⟨hfi, ?_⟩
  have hv_ev : samV =ᶠ[𝓝 x] samUExact := by
    filter_upwards [hmem] with y hy
    have hb1 : samBump y = 1 := samBump_one_of_ge hy.1.1.le hy.1.2.le
    have hpo0 : samPsiOut y = 0 := samPsiOut_zero_of_le hy.2.le
    rw [samV_def, hpo0, samUIn_def, hb1]; simp only [sub_zero, one_mul, zero_mul, add_zero]
    dsimp [samUExact]; ring
  have hgV_eq : gradient samV x =
      !₂[2 * x.ofLp 0 * (1 - (x.ofLp 0 ^ 2 + 11 * x.ofLp 1 ^ 2)) * Real.exp (-‖x‖ ^ 2),
        2 * x.ofLp 1 * (11 - (x.ofLp 0 ^ 2 + 11 * x.ofLp 1 ^ 2)) * Real.exp (-‖x‖ ^ 2)] := by
    apply ext_inner_right ℝ; intro w
    rw [inner_gradient_left, hv_ev.fderiv_eq, (hasFDerivAt_samUExact x).fderiv,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, add_apply, smul_apply, PiLp.proj_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hgV, hv_ev.eq_of_nhds, hgV_eq]
  ext i; fin_cases i <;> simp <;> ring

lemma samF_cone_mid_grad {x : SAME2} (hlo : 1 ≤ ‖x‖ ^ 2) (hhi : ‖x‖ ^ 2 ≤ 190 / 100)
    (hc : (68 / 100 : ℝ) * ‖x‖ < x.ofLp 0) :
    (∀ i : Fin 2, gradient (samFi i) x = gradient samF x) ∧
      (∃ c0 c1 : ℝ, |c0| ≤ samHessBound / 2 ∧ |c1| ≤ samHessBound / 2 ∧ c0 ≤ c1 ∧
        gradient samF x = !₂[c0 * x.ofLp 0, c1 * x.ofLp 1]) ∧
      ((1 + 10 / samHessBound ^ 2 ≤ ‖x‖ ^ 2) →
        1 / (10 * samHessBound ^ 2) ≤ -⟪x, gradient samF x⟫) := by
  have hx0_ne : x ≠ 0 := fun h ↦ by rw [h, norm_zero, zero_pow two_ne_zero] at hlo; linarith
  have hcos_gt : 68 / 100 < samCos x := by
    rw [samCos_def]; exact (lt_div_iff₀ (norm_pos_iff.mpr hx0_ne)).mpr hc
  have ho : IsOpen {y : SAME2 | 60 / 100 < ‖y‖ ^ 2 ∧ 68 / 100 < samCos y} :=
    isOpen_rad_cos (by norm_num)
  have hmem : {y : SAME2 | 60 / 100 < ‖y‖ ^ 2 ∧ 68 / 100 < samCos y} ∈ 𝓝 x :=
    ho.mem_nhds ⟨by linarith, hcos_gt⟩
  have hpsi_ev : ∀ᶠ y in 𝓝 x, samPsiIn y = 1 := by
    filter_upwards [hmem] with y hy; exact samPsiIn_one_of_ge hy.1.le (by linarith [hy.2])
  have ⟨hgV, hfi⟩ := gradient_samF_eq_of_psiIn_one_nhds hpsi_ev
  refine ⟨hfi, ?_, ?_⟩
  · have hu_ev : samUIn =ᶠ[𝓝 x] samUExact := by
      filter_upwards [hmem] with y hy
      rw [samUIn_def, samBump_one_of_ge hy.1.le hy.2.le]; dsimp [samUExact]; ring
    have hpo := samPsiOut_bounds x
    have hsl := (hasFDerivAt_samTl x).congr_fderiv (hasFDerivAt_samTl x).fderiv.symm
    have hpo_fd := (hasFDerivAt_samPsiOut x).congr_fderiv (hasFDerivAt_samPsiOut x).fderiv.symm
    have hu_fd := ((hasFDerivAt_samUExact x).congr_of_eventuallyEq hu_ev).congr_fderiv
      ((hasFDerivAt_samUExact x).congr_of_eventuallyEq hu_ev).fderiv.symm
    have hv_fd : HasFDerivAt samV
        (((1 - samPsiOut x) • fderiv ℝ samUExact x + samPsiOut x • fderiv ℝ samTl x) +
          (samTl x - samUExact x) • fderiv ℝ samPsiOut x) x := by
      have h1 := ((hasFDerivAt_const (1 : ℝ) x).sub hpo_fd).mul hu_fd
      have h2 := hpo_fd.mul hsl
      refine ((h1.add h2).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by rw [samV_def]; rfl)).congr_fderiv ?_
      ext w
      simp only [Pi.sub_apply, add_apply, neg_apply, zero_sub,
        smul_apply, smul_eq_mul, ← hu_ev.eq_of_nhds, ← hu_ev.fderiv_eq]
      ring
    let Q := x.ofLp 0 ^ 2 + 11 * x.ofLp 1 ^ 2
    let e := Real.exp (-‖x‖ ^ 2)
    let s := Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))
    let dt := deriv Real.smoothTransition ((‖x‖ ^ 2 - 1 : ℝ) / (80 / 100))
    let base : ℝ :=
      samPsiOut x * (-(1 / 20 : ℝ) / s ^ 3) + (samTl x - samUExact x) * (2 * dt / (80 / 100))
    let c0 : ℝ := samV x * ((1 - samPsiOut x) * (2 * (1 - Q) * e) + base)
    let c1 : ℝ := samV x * ((1 - samPsiOut x) * (2 * (11 - Q) * e) + base)
    have hM₁ :=
      (TauCeti.PDE.smoothTransition_deriv_bounds).choose_spec.choose_spec.choose_spec.2.2.2.1
    have hMnn :=
      (TauCeti.PDE.smoothTransition_deriv_bounds).choose_spec.choose_spec.choose_spec.1
    have h_mid := samHessBound_ge_mid_coef
    have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr
      (by linarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)])
    have htl_b : 0 ≤ samTl x ∧ samTl x ≤ 1 / 10 := by
      have h1s : 1 / Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ≤ 1 :=
        div_le_one_of_le₀ hs1 (by positivity)
      rw [samTl_def]
      exact ⟨by positivity, by linarith⟩
    have hQ_bnd : 0 ≤ Q ∧ Q ≤ 22 :=
      ⟨by dsimp [Q]; positivity, by dsimp [Q]; have := norm_sq_E2 x; nlinarith⟩
    have he_bnd : 0 ≤ e ∧ e ≤ 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖x‖])⟩
    have hu_b : 0 ≤ samUExact x ∧ samUExact x ≤ 24 := by
      dsimp [samUExact]; rw [← norm_sq_E2 x]
      exact ⟨mul_nonneg hQ_bnd.1 he_bnd.1, by nlinarith⟩
    have hv_bnd : 0 ≤ samV x ∧ samV x ≤ 24 := by
      have hv_eq : samV x = (1 - samPsiOut x) * samUExact x + samPsiOut x * samTl x := by
        rw [samV_def, hu_ev.eq_of_nhds]
      rw [hv_eq]; constructor <;> nlinarith [hpo.1, hpo.2]
    have htl_u : |samTl x - samUExact x| ≤ 24 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hbase : |base| ≤ 1 + 60 * (TauCeti.PDE.smoothTransition_deriv_bounds).choose := by
      dsimp [base]
      have ht1 : |samPsiOut x * (-(1 / 20 : ℝ) / s ^ 3)| ≤ 1 := by
        have hpo_abs : |samPsiOut x| ≤ 1 := abs_le.mpr ⟨by linarith [hpo.1], by linarith [hpo.2]⟩
        have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs1
        have hd : |-(1 / 20 : ℝ) / s ^ 3| ≤ 1 := by
          rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < s ^ 3),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20), div_le_one (by positivity)]
          linarith
        rw [abs_mul]
        exact (mul_le_mul hpo_abs hd (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have ht2 : |(samTl x - samUExact x) * (2 * dt / (80 / 100))| ≤
          60 * (TauCeti.PDE.smoothTransition_deriv_bounds).choose := by
        rw [abs_mul]
        have hdt : |2 * dt / (80 / 100)| ≤
            (5 / 2 : ℝ) * (TauCeti.PDE.smoothTransition_deriv_bounds).choose := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 80 / 100)]
          dsimp [dt]; linarith [hM₁ ((‖x‖ ^ 2 - 1 : ℝ) / (80 / 100))]
        exact (mul_le_mul htl_u hdt (abs_nonneg _) (by positivity)).trans (by nlinarith)
      exact (abs_add_le _ _).trans (by linarith)
    have h1m : |1 - samPsiOut x| ≤ 1 := abs_le.mpr ⟨by linarith [hpo.1], by linarith [hpo.2]⟩
    have he' : |e| ≤ 1 := by rw [abs_of_nonneg he_bnd.1]; exact he_bnd.2
    refine ⟨c0, c1, ?_, ?_, ?_, ?_⟩
    · have ha1 : |(1 - samPsiOut x) * (2 * (1 - Q) * e)| ≤ 42 := by
        have hq' : |1 - Q| ≤ 21 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hinner : 2 * |1 - Q| * |e| ≤ 42 := by nlinarith [abs_nonneg (1 - Q), abs_nonneg e]
        exact (mul_le_mul h1m hinner (by positivity) zero_le_one).trans_eq (one_mul _)
      have hc0_b : |c0| ≤ 24 * (43 + 60 * (TauCeti.PDE.smoothTransition_deriv_bounds).choose) := by
        dsimp [c0]; rw [abs_mul, abs_of_nonneg hv_bnd.1]
        have hsum : |(1 - samPsiOut x) * (2 * (1 - Q) * e) + base| ≤
            43 + 60 * (TauCeti.PDE.smoothTransition_deriv_bounds).choose :=
          (abs_add_le _ _).trans (by linarith)
        exact mul_le_mul hv_bnd.2 hsum (abs_nonneg _) (by positivity)
      linarith
    · have ha1 : |(1 - samPsiOut x) * (2 * (11 - Q) * e)| ≤ 42 := by
        have hq' : |11 - Q| ≤ 11 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hinner : 2 * |11 - Q| * |e| ≤ 42 := by nlinarith [abs_nonneg (11 - Q), abs_nonneg e]
        exact (mul_le_mul h1m hinner (by positivity) zero_le_one).trans_eq (one_mul _)
      have hc1_b : |c1| ≤ 24 * (43 + 60 * (TauCeti.PDE.smoothTransition_deriv_bounds).choose) := by
        dsimp [c1]; rw [abs_mul, abs_of_nonneg hv_bnd.1]
        have hsum : |(1 - samPsiOut x) * (2 * (11 - Q) * e) + base| ≤
            43 + 60 * (TauCeti.PDE.smoothTransition_deriv_bounds).choose :=
          (abs_add_le _ _).trans (by linarith)
        exact mul_le_mul hv_bnd.2 hsum (abs_nonneg _) (by positivity)
      linarith
    · have hdiff : c1 - c0 = samV x * (1 - samPsiOut x) * 20 * e := by dsimp [c0, c1]; ring
      have hnn : 0 ≤ samV x * (1 - samPsiOut x) * 20 * e :=
        mul_nonneg (mul_nonneg (mul_nonneg hv_bnd.1 (by linarith [hpo.2]))
          (by norm_num : (0 : ℝ) ≤ 20)) he_bnd.1
      linarith
    · apply ext_inner_right ℝ; intro w
      rw [hgV, real_inner_smul_left, inner_gradient_left, hv_fd.fderiv,
        (hasFDerivAt_samUExact x).fderiv, (hasFDerivAt_samTl x).fderiv,
        (hasFDerivAt_samPsiOut x).fderiv, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, add_apply, smul_apply, PiLp.proj_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, c0, c1, base, Q, e, s, dt]
      ring
  · intro hr_lb
    have hb : 3000 ≤ samHessBound := samHessBound_ge_3000
    have hr_gt : 1 < ‖x‖ ^ 2 := by
      have : (0 : ℝ) < 10 / samHessBound ^ 2 := by positivity
      linarith
    have hVneg := fderiv_samV_apply_x_neg_out hr_gt
    have hv_ge : 1 / 20 ≤ samV x := by
      have hpo := samPsiOut_bounds x
      have htl_ge : 1 / 20 ≤ samTl x := by
        rw [samTl_def]
        have : 0 ≤ 1 / Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) := by positivity
        nlinarith
      by_cases h18 : ‖x‖ ^ 2 ≤ 180 / 100
      · have := samUIn_ge_of_one_le hlo h18; rw [samV_def]; nlinarith
      · rw [samV_def, samPsiOut_one_of_ge (by linarith)]; linarith
    have hs_le : Real.sqrt (1 + ‖x‖ ^ 2) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hs3_le : (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3 ≤ 8 :=
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs_le 3).trans_eq (by norm_num)
    have hs3_pos : 0 < (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3 :=
      pow_pos (Real.sqrt_pos.mpr (by positivity)) 3
    have hneg_v : 2 / samHessBound ^ 2 ≤ -fderiv ℝ samV x x := by
      have hB : 2 / samHessBound ^ 2 ≤ (1 / 160 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hb]
      have htl_d : (1 / 160 : ℝ) ≤ (1 / 20 : ℝ) * ‖x‖ ^ 2 / (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3 := by
        rw [le_div_iff₀ hs3_pos]
        nlinarith only [hs3_le, hlo]
      by_cases h18 : ‖x‖ ^ 2 ≤ 180 / 100
      · have h22 := hVneg.2.2 h18
        have hpo := samPsiOut_bounds x
        have htl_ge : 1 / 20 ≤ samTl x := by
          rw [samTl_def]
          have : 0 ≤ 1 / Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) := by positivity
          linarith only [this]
        have hu_ge : 1 / 9 ≤ samUIn x := by
          have := samUIn_ge_of_one_le hlo h18
          linarith only [this, htl_ge]
        have hsub1 : 10 / samHessBound ^ 2 ≤ ‖x‖ ^ 2 - 1 := by linarith only [hr_lb]
        have hu_d : 2 / samHessBound ^ 2 ≤ 2 * (‖x‖ ^ 2 - 1) * samUIn x := by
          have h209 : 20 / (9 * samHessBound ^ 2) ≤ 2 * (‖x‖ ^ 2 - 1) * samUIn x :=
            calc 20 / (9 * samHessBound ^ 2) = 2 * (10 / samHessBound ^ 2) * (1 / 9) := by ring
              _ ≤ 2 * (‖x‖ ^ 2 - 1) * samUIn x := by gcongr
          have hcomp : 2 / samHessBound ^ 2 ≤ 20 / (9 * samHessBound ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith only [hb]
          linarith only [h209, hcomp]
        have htl_le_v : 2 / samHessBound ^ 2 ≤
            (1 / 20 : ℝ) * ‖x‖ ^ 2 / (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3 := by
          linarith only [hB, htl_d]
        have hsub : 2 / samHessBound ^ 2 ≤
            (1 - samPsiOut x) * (2 * (‖x‖ ^ 2 - 1) * samUIn x) +
              samPsiOut x * ((1 / 20 : ℝ) * ‖x‖ ^ 2 / (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3) := by
          nlinarith only [hpo.1, hpo.2, hu_d, htl_le_v]
        linarith only [h22, hsub]
      · have h_eq := hVneg.2.1 (by linarith only [h18])
        have hneg_eq : -fderiv ℝ samV x x =
            (1 / 20 : ℝ) * ‖x‖ ^ 2 / (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3 := by rw [h_eq]; ring
        linarith only [hB, htl_d, hneg_eq]
    rw [real_inner_comm, hgV, real_inner_smul_left, inner_gradient_left]
    calc 1 / (10 * samHessBound ^ 2) = (1 / 20 : ℝ) * (2 / samHessBound ^ 2) := by ring
      _ ≤ samV x * (-fderiv ℝ samV x x) := mul_le_mul hv_ge hneg_v (by positivity) (by positivity)
      _ = -(samV x * fderiv ℝ samV x x) := by ring

lemma samF_rad_out_grad {x : SAME2} (hr : 180 / 100 < ‖x‖ ^ 2)
    (hc : (50 / 100 : ℝ) * ‖x‖ < x.ofLp 0) :
    (∀ i : Fin 2, gradient (samFi i) x = gradient samF x) ∧
      gradient samF x = (-(1 / 20 : ℝ) * samTl x / (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3) • x := by
  have hx0_ne : x ≠ 0 := fun h ↦ by rw [h, norm_zero, zero_pow two_ne_zero] at hr; linarith
  have hcos_gt : 50 / 100 < samCos x := by
    rw [samCos_def]; exact (lt_div_iff₀ (norm_pos_iff.mpr hx0_ne)).mpr hc
  have ho : IsOpen {y : SAME2 | 180 / 100 < ‖y‖ ^ 2 ∧ 50 / 100 < samCos y} :=
    isOpen_rad_cos (by norm_num)
  have hmem : {y : SAME2 | 180 / 100 < ‖y‖ ^ 2 ∧ 50 / 100 < samCos y} ∈ 𝓝 x :=
    ho.mem_nhds ⟨hr, hcos_gt⟩
  have hpsi_ev : ∀ᶠ y in 𝓝 x, samPsiIn y = 1 := by
    filter_upwards [hmem] with y hy; exact samPsiIn_one_of_ge (by linarith [hy.1]) hy.2.le
  have ⟨hgV, hfi⟩ := gradient_samF_eq_of_psiIn_one_nhds hpsi_ev
  refine ⟨hfi, ?_⟩
  have hv_ev : samV =ᶠ[𝓝 x] samTl := by
    filter_upwards [hmem] with y hy
    simp only [samV_def, samPsiOut_one_of_ge hy.1.le]; ring
  rw [hgV, hv_ev.eq_of_nhds]
  apply ext_inner_right ℝ; intro w
  rw [real_inner_smul_left, inner_gradient_left, hv_ev.fderiv_eq, (hasFDerivAt_samTl x).fderiv,
    real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, add_apply, smul_apply, PiLp.proj_apply,
    smul_eq_mul, ← norm_sq_E2 x]
  ring

lemma samTl_bounds_out (x : SAME2) : 1 / 20 ≤ samTl x ∧ samTl x ≤ 1 / 10 := by
  have hs1 : 1 ≤ Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)])
  have hs_pos : 0 < Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) := by linarith
  have h1 : 0 ≤ 1 / Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) := by positivity
  have h2 : 1 / Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ≤ 1 :=
    div_le_one_of_le₀ hs1 hs_pos.le
  rw [samTl_def]; constructor <;> nlinarith

lemma samF_cone_inner_neg {x : SAME2} (hr : 1 < ‖x‖ ^ 2)
    (hc : (50 / 100 : ℝ) * ‖x‖ < x.ofLp 0) :
    0 < -⟪x, gradient samF x⟫ := by
  have hx0_ne : x ≠ 0 := fun h ↦ by rw [h, norm_zero, zero_pow two_ne_zero] at hr; linarith
  have hcos_gt : 50 / 100 < samCos x := by
    rw [samCos_def]; exact (lt_div_iff₀ (norm_pos_iff.mpr hx0_ne)).mpr hc
  have ho : IsOpen {y : SAME2 | 60 / 100 < ‖y‖ ^ 2 ∧ 50 / 100 < samCos y} :=
    isOpen_rad_cos (by norm_num)
  have hpsi_ev : ∀ᶠ y in 𝓝 x, samPsiIn y = 1 := by
    filter_upwards [ho.mem_nhds ⟨by linarith, hcos_gt⟩] with y hy
    exact samPsiIn_one_of_ge hy.1.le hy.2.le
  have ⟨hgV, _⟩ := gradient_samF_eq_of_psiIn_one_nhds hpsi_ev
  have hv_pos : 0 < samV x := by
    have hpo := samPsiOut_bounds x
    have htl_pos : 0 < samTl x := by rw [samTl_def]; positivity
    have hu_pos : 0 < samUIn x := by
      rw [samUIn_def, ← norm_sq_E2 x]
      exact mul_pos (by nlinarith [(samBump_bounds x).1, sq_nonneg (x.ofLp 1)]) (Real.exp_pos _)
    rw [samV_def]
    by_cases h0 : samPsiOut x = 0
    · rw [h0, sub_zero, one_mul, zero_mul, add_zero]; exact hu_pos
    · have ha : 0 ≤ (1 - samPsiOut x) * samUIn x := mul_nonneg (by linarith [hpo.2]) hu_pos.le
      have hb : 0 < samPsiOut x * samTl x := mul_pos (lt_of_le_of_ne hpo.1 (Ne.symm h0)) htl_pos
      linarith
  rw [real_inner_comm, hgV, real_inner_smul_left, inner_gradient_left]
  nlinarith [(fderiv_samV_apply_x_neg_out hr).1]

end WarmupSAMBounds

end Papers.arxiv_2305_15659

end
