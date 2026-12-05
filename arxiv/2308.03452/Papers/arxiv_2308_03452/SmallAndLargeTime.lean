module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fasondini, J. R. King, J. A. C.
   Weideman, "Complex-plane singularity dynamics for blow up in a nonlinear heat equation:
   analysis and computation", arXiv:2308.03452, https://arxiv.org/abs/2308.03452, DOI:
   https://doi.org/10.1088/1361-6544/ad700b. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03452.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Small-Time and Large-Amplitude Asymptotic Regimes for the Quadratic NLH

Matched asymptotic expansions, rescaled PDE equivalences, outer/inner reductions, approach-to-
blow-up double limit (`largeAmp_blowup_double_limit`) and classical similarity reduction
(`largeAmp_classical_similarity_iff`), and Erratum 2 for `u_t = u_{xx} + u ^ 2` with
`u(x, 0) = α * cos x`, following `arXiv:2308.03452` (Sections 4–5 and Appendices A & C).
Erratum 2 (`eq:uzlargeamp` line 969; App. C line 2190): `u ~ φ(ζ) / (t (1 - α^2 t^2))` and
`U ~ φ(ζ) / (ε T (1 - T^2))` miss `^2` on `t` / `T`; matching needs `t^2` / `T^2`.
-/

@[expose] public section
noncomputable section
open Real Complex Set Filter Asymptotics
open scoped Topology
namespace Papers.arxiv_2308_03452

private lemma hasDerivAt_id' (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
private lemma abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by simpa using abs_sub_le a 0 b
private lemma tendsto_nhdsGT_of_cont {f : ℝ → ℝ} (a : ℝ) (hc : ContinuousAt f 0)
    (hf : f 0 = a) : Tendsto f (𝓝[>] 0) (𝓝 a) := hf ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
private lemma tendsto_mul_log_zero_of_bound {h : ℝ → ℝ} {B : ℝ}
    (hb : ∀ᶠ u in 𝓝[>] 0, |h u| ≤ B * u) :
    Tendsto (fun u ↦ h u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by
    simpa [Function.comp_def] using ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.const_mul
      B).comp (tendsto_nhdsGT_of_cont 0 Real.continuous_mul_log.continuousAt (by simp)))
  filter_upwards [self_mem_nhdsWithin, hb] with u hu hbu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.le]
  exact (mul_le_mul_of_nonneg_right hbu (abs_nonneg _)).trans_eq (by ring)
private lemma isLittleO_inv_sq_of_tendsto {f : ℝ → ℝ}
    (h : Tendsto (fun ζ ↦ f ζ / (1 / ζ ^ 2)) atTop (𝓝 0)) : f =o[atTop] fun ζ ↦ 1 / ζ ^ 2 :=
  (isLittleO_iff_tendsto' ((eventually_gt_atTop 1).mono fun _ _ h0 ↦ absurd h0 (by positivity))).mpr
    h
private lemma mvt_mul_le {f f' : ℝ → ℝ} {u M : ℝ} (hu : 0 < u) (hc : ContinuousOn f (Icc 0 u))
    (hd : ∀ s ∈ Ioo 0 u, HasDerivAt f (f' s) s) (hf0 : f 0 = 0) (hb : ∀ s ∈ Ioo 0 u, |f' s| ≤ M) :
    |f u| ≤ M * u := by
  obtain ⟨c, hcI, hsl⟩ := exists_hasDerivAt_eq_slope f f' hu hc hd
  rw [show f u = f' c * u from ((eq_div_iff hu.ne').mp (by simpa [hf0] using hsl)).symm, abs_mul,
    abs_of_nonneg hu.le]; exact mul_le_mul_of_nonneg_right (hb c hcI) hu.le
private lemma q_mvt_lip {f f' f'' : ℝ → ℝ} {r M u : ℝ} (hu : 0 < u) (hfc : Continuous f)
    (hf'c : Continuous f') (hd1 : ∀ z, HasDerivAt f (f' z) z) (hd2 : ∀ z, HasDerivAt f' (f'' z) z)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = r) (hb : ∀ s ∈ Ioo 0 u, |f'' s| ≤ M) :
    |f u / u - r| ≤ M * u := by
  obtain ⟨c, hcI, hsl⟩ := exists_hasDerivAt_eq_slope f f' hu hfc.continuousOn fun z _ ↦ hd1 z
  rw [show f u / u - r = f' c - r by rw [hsl, hf0, sub_zero, sub_zero]]
  exact (mvt_mul_le hcI.1 (hf'c.sub continuous_const).continuousOn (fun z _ ↦ (hd2 z).sub_const r)
    (by simp [hf'0]) fun z hz ↦ hb z ⟨hz.1, hz.2.trans hcI.2⟩).trans
    (mul_le_mul_of_nonneg_left hcI.2.le (le_trans (abs_nonneg _) (hb c hcI)))
private lemma tendsto_neg_nhdsLT_zero : Tendsto (fun Y : ℝ ↦ -Y) (𝓝[<] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun _ hY ↦ neg_pos.mpr hY⟩
  simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
private lemma tendsto_one_add_mul_inv (c : ℝ) : Tendsto (fun ζ : ℝ ↦ 1 + c * ζ⁻¹) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul c)
private lemma isLittleO_inv_shift_inv_sq (c : ℝ) :
    (fun ζ : ℝ ↦ (ζ + c)⁻¹ + c / (ζ + c) ^ 2 - 1 / ζ) =o[atTop] fun ζ ↦ 1 / ζ ^ 2 := by
  have h : Tendsto (fun ζ : ℝ ↦ -(c ^ 2 * ζ⁻¹) / (1 + c * ζ⁻¹) ^ 2) atTop (𝓝 0) := by
    convert (tendsto_inv_atTop_zero.const_mul (c ^ 2)).neg.div
      ((tendsto_one_add_mul_inv c).pow 2) (by norm_num) using 2; norm_num
  refine isLittleO_inv_sq_of_tendsto (h.congr' ((eventually_gt_atTop (max (|c| + 1) 1)).mono
    fun ζ hζ ↦ ?_))
  have hz : ζ ≠ 0 := by linarith [le_max_right (|c| + 1) 1]
  have hzc : ζ + c ≠ 0 := by linarith [lt_of_le_of_lt (le_max_left _ _) hζ, neg_le_abs c]
  rw [show 1 + c * ζ⁻¹ = (ζ + c) / ζ by field_simp [hz]]; field_simp [hz, hzc]; ring
private lemma isLittleO_log_shift_inv_sq (c : ℝ) :
    (fun ζ : ℝ ↦ Real.log (ζ + c) / (ζ + c) ^ 2 - Real.log ζ / ζ ^ 2) =o[atTop]
      fun ζ ↦ 1 / ζ ^ 2 := by
  have h1c := tendsto_one_add_mul_inv c
  have hlim : Tendsto (fun ζ : ℝ ↦ (1 + c * ζ⁻¹)⁻¹ ^ 2 * Real.log (1 + c * ζ⁻¹) +
      (-c * (2 + c * ζ⁻¹) / (1 + c * ζ⁻¹) ^ 2) * (Real.log ζ / ζ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (((h1c.inv₀ (by norm_num)).pow 2).mul
      ((Real.continuousAt_log one_ne_zero).tendsto.comp h1c)).add (((((tendsto_const_nhds
      (x := (2 : ℝ))).add (tendsto_inv_atTop_zero.const_mul c)).const_mul (-c)).div
      (h1c.pow 2) (by norm_num)).mul Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero)
  refine isLittleO_inv_sq_of_tendsto (hlim.congr' ((eventually_gt_atTop
    (max (2 * |c| + 2) 2)).mono fun ζ hζ ↦ ?_))
  have hz : 0 < ζ := by linarith [le_max_right (2 * |c| + 2) 2]
  have hzc : 0 < ζ + c := by linarith [lt_of_le_of_lt (le_max_left _ _) hζ, neg_le_abs c]
  rw [show 1 + c * ζ⁻¹ = (ζ + c) / ζ by field_simp [hz.ne'], Real.log_div hzc.ne' hz.ne']
  field_simp [hz.ne', hzc.ne']; ring
private lemma deriv2_affine_div {F : ℝ → ℝ} {a b c y y' : ℝ} (hy' : a * y + b = y')
    (hF1 : ∀ᶠ ξ in 𝓝 y', DifferentiableAt ℝ F ξ) (hF2 : DifferentiableAt ℝ (deriv F) y') :
    deriv (fun z ↦ F (a * z + b) / c) y = a * deriv F y' / c ∧
      deriv (deriv (fun z ↦ F (a * z + b) / c)) y = a ^ 2 * deriv (deriv F) y' / c := by
  subst hy'
  have hev : (fun z ↦ deriv (fun w ↦ F (a * w + b) / c) z) =ᶠ[𝓝 y]
      fun z ↦ a * deriv F (a * z + b) / c :=
    ((by fun_prop : Continuous fun z ↦ a * z + b).continuousAt.tendsto.eventually hF1).mono
      fun z hz ↦ ((hz.hasDerivAt.comp z
        (((hasDerivAt_id' z).const_mul a).add_const b)).div_const c).deriv.trans (by ring)
  have h2 := ((hF2.hasDerivAt.comp y (by simpa using ((hasDerivAt_id' y).const_mul a).add_const b :
    HasDerivAt (fun z ↦ a * z + b) a y)).const_mul a).div_const c
  exact ⟨hev.self_of_nhds, (h2.congr_of_eventuallyEq hev).deriv.trans (by ring)⟩
private lemma hasDerivAt_uncurry_comp {U : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {t g' : ℝ}
    (hU : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2) (g t, t)) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ U (g s) s) (g' * deriv (fun Z ↦ U Z t) (g t) + deriv (U (g t)) t) t := by
  have hf := hU.hasFDerivAt
  have hZ := hf.comp_hasDerivAt (g t) ((hasDerivAt_id' (g t)).prodMk (hasDerivAt_const (g t) t))
  have hS := hf.comp_hasDerivAt t ((hasDerivAt_const t (g t)).prodMk (hasDerivAt_id' t))
  have hC := hf.comp_hasDerivAt (f := fun s : ℝ ↦ (g s, s)) t (hg.prodMk (hasDerivAt_id' t))
  dsimp only [Function.comp_def] at hZ hS hC; rw [hZ.deriv, hS.deriv]
  have hlin : (g', (1 : ℝ)) = g' • ((1 : ℝ), 0) + (0, (1 : ℝ)) := by ext <;> simp
  exact hC.congr_deriv (by rw [hlin, map_add, map_smul, smul_eq_mul])
private lemma deriv2_div_one_sub_mul {f f' : ℝ → ℝ} {f'' T x : ℝ} (hfc : Continuous f)
    (hd1 : ∀ y, HasDerivAt f (f' y) y) (hd2 : HasDerivAt f' f'' x) (hD : 1 - T * f x ≠ 0) :
    deriv (deriv (fun y ↦ f y / (1 - T * f y))) x =
      (f'' * (1 - T * f x) + 2 * T * f' x ^ 2) / (1 - T * f x) ^ 3 := by
  have hev : (fun y ↦ deriv (fun z ↦ f z / (1 - T * f z)) y) =ᶠ[𝓝 x]
      fun y ↦ f' y / (1 - T * f y) ^ 2 :=
    ((continuous_const.sub (continuous_const.mul hfc)).continuousAt.eventually_ne hD).mono
      fun y hy ↦ (((hd1 y).fun_div ((hasDerivAt_const y 1).fun_sub ((hd1 y).const_mul T))
        hy).deriv).trans (by field_simp [hy]; ring)
  rw [EventuallyEq.deriv_eq hev, (hd2.fun_div
    (((hasDerivAt_const x 1).fun_sub ((hd1 x).const_mul T)).fun_pow 2) (pow_ne_zero 2 hD)).deriv]
  simp only [Nat.reduceSub, pow_one]; field_simp [hD]; ring

/-! ### 1. Small-Time Outer Taylor Expansion and First Rescaling -/

/-- Two-term small-time outer approximation for `u_t = u_{xx} + u^2` with `u(x,0) = α cos x`. -/
def smallTimeOuterApprox (α x t : ℝ) : ℝ :=
  α * Real.cos x + t * (-α * Real.cos x + α ^ 2 / 2 * (1 + Real.cos (2 * x)))
/-- Definitional unfolding of `smallTimeOuterApprox`. -/
theorem smallTimeOuterApprox_def (α x t : ℝ) : smallTimeOuterApprox α x t =
    α * Real.cos x + t * (-α * Real.cos x + α ^ 2 / 2 * (1 + Real.cos (2 * x))) := rfl
/-- At `t = 0`, `smallTimeOuterApprox` equals `α * cos x`. -/
@[simp] theorem smallTimeOuterApprox_zero (α x : ℝ) :
    smallTimeOuterApprox α x 0 = α * Real.cos x := by simp [smallTimeOuterApprox]
private lemma smallTimeOuterApprox_deriv_t (α x t : ℝ) :
    deriv (smallTimeOuterApprox α x) t = -α * Real.cos x + α ^ 2 / 2 * (1 + Real.cos (2 * x)) :=
  ((hasDerivAt_const t (α * Real.cos x)).fun_add ((hasDerivAt_id' t).mul_const _)).deriv.trans
    (by ring)
/-- At `t = 0`, `∂_t smallTimeOuterApprox |_{t=0} = ∂_{xx}(α cos x) + (α cos x)^2`. -/
theorem smallTimeOuterApprox_deriv_t_zero (α x : ℝ) :
    deriv (smallTimeOuterApprox α x) 0 =
      deriv (deriv (fun y ↦ α * Real.cos y)) x + (α * Real.cos x) ^ 2 := by
  rw [smallTimeOuterApprox_deriv_t, show deriv (fun y ↦ α * Real.cos y) = fun y ↦ -(α * Real.sin y)
      from funext fun y ↦ ((Real.hasDerivAt_cos y).const_mul α).deriv.trans (by ring),
    ((Real.hasDerivAt_sin x).const_mul α).fun_neg.deriv, Real.cos_two_mul]; ring
/-- Exact polynomial formula in `t` for the NLH residual `u_t - u_{xx} - u^2` of
`smallTimeOuterApprox`. -/
theorem smallTimeOuterApprox_pde_residual (α x t : ℝ) :
    deriv (smallTimeOuterApprox α x) t -
        deriv (deriv (fun y ↦ smallTimeOuterApprox α y t)) x -
        (smallTimeOuterApprox α x t) ^ 2 =
      t * (2 * α ^ 2 * Real.cos (2 * x) - α * Real.cos x -
        2 * α * Real.cos x * (-α * Real.cos x + α ^ 2 / 2 * (1 + Real.cos (2 * x)))) -
      t ^ 2 * (-α * Real.cos x + α ^ 2 / 2 * (1 + Real.cos (2 * x))) ^ 2 := by
  have hx1 : deriv (fun z ↦ smallTimeOuterApprox α z t) = fun y ↦
      -(α * Real.sin y) + t * (α * Real.sin y - α ^ 2 * Real.sin (2 * y)) := funext fun y ↦
    (((Real.hasDerivAt_cos y).const_mul α).fun_add ((((Real.hasDerivAt_cos y).const_mul
      (-α)).fun_add (((hasDerivAt_const y 1).fun_add ((Real.hasDerivAt_cos (2 * y)).comp y
      ((hasDerivAt_id' y).const_mul 2))).const_mul (α ^ 2 / 2))).const_mul t)).deriv.trans (by ring)
  have hx2 : deriv (deriv (fun z ↦ smallTimeOuterApprox α z t)) x =
      -(α * Real.cos x) + t * (α * Real.cos x - 2 * α ^ 2 * Real.cos (2 * x)) := by
    rw [hx1]; exact (((Real.hasDerivAt_sin x).const_mul α).fun_neg.fun_add ((((Real.hasDerivAt_sin
      x).const_mul α).fun_sub (((Real.hasDerivAt_sin (2 * x)).comp x
      ((hasDerivAt_id' x).const_mul 2)).const_mul (α ^ 2))).const_mul t)).deriv.trans (by ring)
  rw [smallTimeOuterApprox_deriv_t, hx2]; dsimp [smallTimeOuterApprox]; rw [Real.cos_two_mul]; ring
/-- Uniform-in-`x` `O(t)` bound for the NLH residual of `smallTimeOuterApprox` when `|t| ≤ 1`. -/
theorem smallTimeOuterApprox_pde_residual_bound (α x t : ℝ) (ht : |t| ≤ 1) :
    |deriv (smallTimeOuterApprox α x) t -
        deriv (deriv (fun y ↦ smallTimeOuterApprox α y t)) x -
        (smallTimeOuterApprox α x t) ^ 2| ≤
      |t| * (2 * α ^ 2 + |α| + 2 * |α| * (|α| + α ^ 2) + (|α| + α ^ 2) ^ 2) := by
  rw [smallTimeOuterApprox_pde_residual]
  set c := -α * Real.cos x + α ^ 2 / 2 * (1 + Real.cos (2 * x))
  have hc1 := Real.abs_cos_le_one x; have hc2 := Real.abs_cos_le_one (2 * x)
  have hc_bd : |c| ≤ |α| + α ^ 2 := (abs_add_le _ _).trans (by
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ α ^ 2 / 2)]
    nlinarith [abs_nonneg α, sq_nonneg α, hc1,
      (show |1 + Real.cos (2 * x)| ≤ 2 from (abs_add_le 1 _).trans (by norm_num; linarith))])
  have hterm1 : |2 * α ^ 2 * Real.cos (2 * x) - α * Real.cos x - 2 * α * Real.cos x * c| ≤
      2 * α ^ 2 + |α| + 2 * |α| * (|α| + α ^ 2) := by
    refine ((abs_sub_le_add _ _).trans (add_le_add (abs_sub_le_add _ _) le_rfl)).trans ?_
    simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * α ^ 2),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [show 2 * α ^ 2 * |Real.cos (2 * x)| + |α| * |Real.cos x| + 2 * |α| * |Real.cos x| *
      |c| ≤ 2 * α ^ 2 * 1 + |α| * 1 + 2 * |α| * 1 * (|α| + α ^ 2) by gcongr]
  refine (abs_sub_le_add _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_nonneg (sq_nonneg c)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hterm1 (abs_nonneg t)) (mul_le_mul
    (by nlinarith [sq_abs t, abs_nonneg t])
    (by rw [← sq_abs c]; gcongr : c ^ 2 ≤ (|α| + α ^ 2) ^ 2) (sq_nonneg c)
    (abs_nonneg t))).trans_eq (by ring)
/-- Along `z = I * y`, holomorphic `u_t = u_{zz} + u^2` holds iff
`∂_t(u(Iy, t)) = -∂_{yy}(u(Iy, t)) + u(Iy, t)^2`. -/
theorem complex_imag_axis_pde_iff {u : ℂ → ℝ → ℂ} {y t : ℝ}
    (hd1 : ∀ᶠ r : ℝ in 𝓝 y, DifferentiableAt ℂ (fun w ↦ u w t) (I * (r : ℂ)))
    (hd2 : DifferentiableAt ℂ (fun w ↦ deriv (fun ζ ↦ u ζ t) w) (I * (y : ℂ))) :
    deriv (u (I * (y : ℂ))) t =
        deriv (deriv (fun ζ ↦ u ζ t)) (I * (y : ℂ)) + (u (I * (y : ℂ)) t) ^ 2 ↔
      deriv (fun s ↦ u (I * (y : ℂ)) s) t =
        -deriv (deriv (fun r : ℝ ↦ u (I * (r : ℂ)) t)) y + (u (I * (y : ℂ)) t) ^ 2 := by
  have hmap (r : ℝ) : HasDerivAt (fun s : ℝ ↦ I * (s : ℂ)) I r :=
    ((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul I).congr_deriv (by simp)
  have hev : (fun r : ℝ ↦ deriv (fun s : ℝ ↦ u (I * (s : ℂ)) t) r) =ᶠ[𝓝 y]
      fun r : ℝ ↦ I * deriv (fun ζ ↦ u ζ t) (I * (r : ℂ)) := hd1.mono fun r hdr ↦ by
    have h1 := (hdr.hasDerivAt.scomp r (hmap r)).congr_deriv (smul_eq_mul _ _)
    dsimp only [Function.comp_def] at h1; exact h1.deriv
  have hd2_r : HasDerivAt (fun r : ℝ ↦ I * deriv (fun ζ ↦ u ζ t) (I * (r : ℂ)))
      (I * (I * deriv (deriv (fun ζ ↦ u ζ t)) (I * (y : ℂ)))) y := by
    have h0 := (hd2.hasDerivAt.scomp y (hmap y)).const_mul I
    dsimp only [Function.comp_def] at h0; exact h0.congr_deriv (by rw [smul_eq_mul])
  rw [(hd2_r.congr_of_eventuallyEq hev).deriv.trans (by rw [← mul_assoc, I_mul_I, neg_one_mul]),
    neg_neg]
/-- Any `IsComplexNLHSolOn u Ω S` on open `Ω` satisfies `∂_t v = -∂_{yy} v + v^2` along
`v(y, t) = u(I * y, t)` for `I * y ∈ Ω` and `t ∈ S`. -/
theorem isComplexNLHSolOn_imag_axis {u : ℂ → ℝ → ℂ} {Ω : Set ℂ} {S : Set ℝ}
    (hΩ : IsOpen Ω) (hu : IsComplexNLHSolOn u Ω S) {y t : ℝ} (hy : I * (y : ℂ) ∈ Ω) (ht : t ∈ S) :
    deriv (fun s ↦ u (I * (y : ℂ)) s) t =
      -deriv (deriv (fun r : ℝ ↦ u (I * (r : ℂ)) t)) y + (u (I * (y : ℂ)) t) ^ 2 :=
  (complex_imag_axis_pde_iff
    (Filter.Eventually.mono ((hΩ.preimage (by fun_prop : Continuous fun r : ℝ ↦ I *
      (r : ℂ))).mem_nhds hy) fun r hr ↦ (hu (I * (r : ℂ)) hr t ht).1)
    (hu (I * (y : ℂ)) hy t ht).2.1).mp (hu (I * (y : ℂ)) hy t ht).2.2.2
/-- First small-time rescaling equivalence (`y = -log(α t / 2) + Y`, `u_im = U / t`,
`0 < α, t`): `∂_t u_im = -∂_{yy} u_im + u_im^2 ↔ ∂_Y U - U - U^2 + t(∂_t U + ∂_{YY} U) = 0`. -/
theorem smallTimeRescaled1_pde_iff {U : ℝ → ℝ → ℝ} {α y t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hU_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ U p.1 p.2) (y + Real.log (α * t / 2), t))
    (hU_Y : ∀ᶠ Y in 𝓝 (y + Real.log (α * t / 2)), DifferentiableAt ℝ (fun Z ↦ U Z t) Y)
    (hU_YY : DifferentiableAt ℝ (fun Y ↦ deriv (fun Z ↦ U Z t) Y)
      (y + Real.log (α * t / 2))) :
    let u_im : ℝ → ℝ → ℝ := fun y' s ↦ U (y' + Real.log (α * s / 2)) s / s
    deriv (u_im y) t = -deriv (deriv (fun z ↦ u_im z t)) y + (u_im y t) ^ 2 ↔
      deriv (fun Z ↦ U Z t) (y + Real.log (α * t / 2)) - U (y + Real.log (α * t / 2)) t -
          (U (y + Real.log (α * t / 2)) t) ^ 2 +
        t * (deriv (U (y + Real.log (α * t / 2))) t +
          deriv (deriv (fun Z ↦ U Z t)) (y + Real.log (α * t / 2))) = 0 := by
  set c : ℝ := Real.log (α * t / 2); set Y : ℝ := y + c
  have hlog : HasDerivAt (fun s ↦ y + Real.log (α * s / 2)) t⁻¹ t := by
    have h0 := (hasDerivAt_const t y).fun_add ((Real.hasDerivAt_log
      (by positivity : α * t / 2 ≠ 0)).comp t (((hasDerivAt_id' t).const_mul α).div_const 2))
    simpa [Function.comp_def] using h0.congr_deriv (by field_simp [hα.ne', ht.ne']; ring)
  have hdt : deriv (fun s ↦ U (y + Real.log (α * s / 2)) s / s) t =
      ((t⁻¹ * deriv (fun Z ↦ U Z t) Y + deriv (U Y) t) * t - U Y t) / t ^ 2 := by
    simpa [Y, c] using ((hasDerivAt_uncurry_comp hU_diff hlog).fun_div (hasDerivAt_id' t)
      ht.ne').deriv
  obtain ⟨_, hyy⟩ := deriv2_affine_div (a := 1) (b := c) (c := t) (y := y) (by simp [Y]) hU_Y hU_YY
  simp only [one_mul, one_pow] at hyy
  dsimp only; rw [hdt, hyy, show y + Real.log (α * t / 2) = Y from rfl]
  constructor <;> intro h <;> { field_simp [ht.ne'] at h ⊢; ring_nf at h ⊢; linarith }
/-- Leading-order outer profile `U₀(Y) = e^Y / (1 - e^Y)`. -/
def smallTimeU0 (Y : ℝ) : ℝ := Real.exp Y / (1 - Real.exp Y)
/-- First-order outer profile `U₁(Y) = (e^Y + 2 log(1 - e^Y)) / (1 - e^Y)^2`. -/
def smallTimeU1 (Y : ℝ) : ℝ :=
  (Real.exp Y + 2 * Real.log (1 - Real.exp Y)) / (1 - Real.exp Y) ^ 2
/-- Definitional unfolding of `smallTimeU0`. -/
theorem smallTimeU0_def (Y : ℝ) : smallTimeU0 Y = Real.exp Y / (1 - Real.exp Y) := rfl
/-- Definitional unfolding of `smallTimeU1`. -/
theorem smallTimeU1_def (Y : ℝ) : smallTimeU1 Y =
    (Real.exp Y + 2 * Real.log (1 - Real.exp Y)) / (1 - Real.exp Y) ^ 2 := rfl
private lemma one_sub_exp_pos {Y : ℝ} (hY : Y < 0) : 0 < 1 - Real.exp Y := by
  linarith [Real.exp_lt_one_iff.mpr hY]
private lemma deriv_smallTimeU0_eq {Y : ℝ} (hY : Y < 0) :
    deriv smallTimeU0 Y = Real.exp Y / (1 - Real.exp Y) ^ 2 := by
  have hden := (one_sub_exp_pos hY).ne'
  rw [funext smallTimeU0_def, ((Real.hasDerivAt_exp Y).fun_div
    ((hasDerivAt_const Y 1).fun_sub (Real.hasDerivAt_exp Y)) hden).deriv]; field_simp [hden]; ring
/-- `smallTimeU0` solves `U₀' = U₀ + U₀^2` for `Y < 0`. -/
theorem smallTimeU0_ode {Y : ℝ} (hY : Y < 0) :
    deriv smallTimeU0 Y = smallTimeU0 Y + (smallTimeU0 Y) ^ 2 := by
  rw [deriv_smallTimeU0_eq hY]; dsimp [smallTimeU0]; field_simp [(one_sub_exp_pos hY).ne']; ring
/-- `smallTimeU1` solves `U₁' - 2 U₀ U₁ = -U₀''` for `Y < 0`. -/
theorem smallTimeU1_ode {Y : ℝ} (hY : Y < 0) :
    deriv smallTimeU1 Y - 2 * smallTimeU0 Y * smallTimeU1 Y = -deriv (deriv smallTimeU0) Y := by
  have hden := (one_sub_exp_pos hY).ne'
  have hden2 := ((hasDerivAt_const Y 1).fun_sub (Real.hasDerivAt_exp Y)).fun_pow 2
  have hlog0 := ((Real.hasDerivAt_log hden).comp Y
    ((hasDerivAt_const Y 1).fun_sub (Real.hasDerivAt_exp Y))).const_mul 2
  dsimp only [Function.comp_def] at hlog0
  rw [funext smallTimeU1_def,
    EventuallyEq.deriv_eq (Filter.Eventually.mono (Iio_mem_nhds hY) fun _ hZ ↦
      deriv_smallTimeU0_eq hZ),
    ((Real.hasDerivAt_exp Y).fun_div hden2 (pow_ne_zero 2 hden)).deriv,
    (((Real.hasDerivAt_exp Y).fun_add hlog0).fun_div hden2 (pow_ne_zero 2 hden)).deriv]
  dsimp [smallTimeU0, smallTimeU1]; simp only [pow_one]; field_simp [hden]; ring
/-- Far-field `Y → -∞` asymptotics matching `U ~ e^Y + e^{2Y} - t e^Y`. -/
theorem smallTimeU0_U1_asympt :
    ((fun Y ↦ smallTimeU0 Y - (Real.exp Y + Real.exp (2 * Y))) =O[atBot]
        fun Y ↦ Real.exp (3 * Y)) ∧
      ((fun Y ↦ smallTimeU1 Y - (-Real.exp Y)) =O[atBot] fun Y ↦ Real.exp (2 * Y)) := by
  have hev : ∀ᶠ Y in atBot, Real.exp Y ≤ 1 / 2 := (eventually_le_atBot (-1)).mono fun _ hY ↦
    (Real.exp_le_exp.mpr hY).trans (by rw [Real.exp_neg, ← one_div,
      one_div_le (Real.exp_pos 1) (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)])
  have h2Y (Y : ℝ) : Real.exp (2 * Y) = Real.exp Y ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h3Y (Y : ℝ) : Real.exp (3 * Y) = Real.exp Y ^ 3 := by
    rw [show (3 * Y : ℝ) = Y + 2 * Y by ring, Real.exp_add, h2Y]; ring
  refine ⟨isBigO_iff.mpr ⟨2, ?_⟩, isBigO_iff.mpr ⟨28, ?_⟩⟩
  · filter_upwards [hev] with Y hY
    have hD : 0 < 1 - Real.exp Y := by linarith
    rw [show smallTimeU0 Y - (Real.exp Y + Real.exp (2 * Y)) = Real.exp (3 * Y) / (1 - Real.exp Y)
        by dsimp [smallTimeU0]; rw [h2Y, h3Y]; field_simp [hD.ne']; ring, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hD.le),
      abs_of_nonneg (Real.exp_pos _).le, div_le_iff₀ hD]; nlinarith [Real.exp_pos (3 * Y)]
  · filter_upwards [hev] with Y hY
    have hD : 0 < 1 - Real.exp Y := by linarith
    have hlog : |Real.log (1 - Real.exp Y) + Real.exp Y| ≤ 2 * (Real.exp Y) ^ 2 :=
      (mvt_mul_le (f := fun s ↦ Real.log (1 - s) + s) (f' := fun s ↦ -(s / (1 - s)))
        (M := 2 * Real.exp Y) (Real.exp_pos Y) (ContinuousOn.add (Real.continuousOn_log.comp
          (by fun_prop) fun s hs ↦ ne_of_gt (by linarith [hs.2, hY])) continuousOn_id)
        (fun s hs ↦ have hs1 : 1 - s ≠ 0 := by linarith [hs.2, hY]
          (((Real.hasDerivAt_log hs1).comp s ((hasDerivAt_const s 1).fun_sub
            (hasDerivAt_id' s))).fun_add (hasDerivAt_id' s)).congr_deriv
            (by field_simp [hs1]; ring)) (by simp) fun s hs ↦ by
          rw [abs_neg, abs_of_nonneg (div_nonneg hs.1.le (by linarith [hs.2, hY])),
            div_le_iff₀ (by linarith [hs.2, hY])]; nlinarith [hs.1, hs.2, hY]).trans_eq (by ring)
    have htri : |2 * (Real.log (1 - Real.exp Y) + Real.exp Y) - 2 * Real.exp Y ^ 2 +
        Real.exp (3 * Y)| ≤ 7 * Real.exp Y ^ 2 := by
      have h1 := (abs_add_le (2 * (Real.log (1 - Real.exp Y) + Real.exp Y) - 2 * Real.exp Y ^ 2)
        (Real.exp (3 * Y))).trans (add_le_add (abs_sub_le_add _ _) le_rfl)
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (sq_nonneg (Real.exp Y)), abs_of_nonneg (Real.exp_pos (3 * Y)).le] at h1
      rw [h3Y] at h1 ⊢; nlinarith [sq_nonneg (Real.exp Y), Real.exp_pos Y]
    rw [show smallTimeU1 Y - (-Real.exp Y) = (2 * (Real.log (1 - Real.exp Y) + Real.exp Y) -
          2 * Real.exp Y ^ 2 + Real.exp (3 * Y)) / (1 - Real.exp Y) ^ 2 by
        dsimp [smallTimeU1]; rw [h3Y]; field_simp [hD.ne']; ring, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (1 - Real.exp Y)),
      abs_of_nonneg (Real.exp_pos _).le, div_le_iff₀ (by positivity), h2Y]
    nlinarith [sq_nonneg (Real.exp Y), show (1 / 4 : ℝ) ≤ (1 - Real.exp Y) ^ 2 by nlinarith]
/-- Near-singularity `Y → 0⁻` asymptotic of `smallTimeU1`:
`(U₁(Y) - (1 + 2 log(-Y)) / Y^2) * Y^2 → 0` as `Y → 0⁻`. -/
theorem smallTimeU1_sing_asympt :
    Tendsto (fun Y ↦ (smallTimeU1 Y - (1 + 2 * Real.log (-Y)) / Y ^ 2) * Y ^ 2)
      (𝓝[<] 0) (𝓝 0) := by
  let q : ℝ → ℝ := fun u ↦ (1 - Real.exp (-u)) / u
  have hq_bounds {u : ℝ} (hu : 0 < u) : (1 + u)⁻¹ ≤ q u ∧ q u ≤ 1 := by
    have hinv : Real.exp (-u) ≤ (1 + u)⁻¹ := (Real.exp_neg u).symm ▸
      (inv_le_inv₀ (Real.exp_pos u) (by linarith)).mpr (by linarith [Real.add_one_le_exp u])
    refine ⟨(le_div_iff₀ hu).mpr (by rw [show (1 + u)⁻¹ * u = 1 - (1 + u)⁻¹ by
      field_simp [show 1 + u ≠ 0 by linarith]; ring]; linarith),
      (div_le_one hu).mpr (by linarith [Real.add_one_le_exp (-u)])⟩
  have hq_tend : Tendsto q (𝓝[>] 0) (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_nhdsGT_of_cont 1 (((continuous_const.add continuous_id).continuousAt
      (x := (0 : ℝ))).inv₀ (by norm_num)) (by simp)) tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono fun _ hu ↦ (hq_bounds hu).1)
    (eventually_mem_nhdsWithin.mono fun _ hu ↦ (hq_bounds hu).2)
  have hmul_log_tend : Tendsto (fun u ↦ (1 / q u ^ 2 - 1) * Real.log u) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_mul_log_zero_of_bound (B := 8) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu
    obtain ⟨hlow, hup⟩ := hq_bounds hu.1
    have hp : 0 < 1 + u := by linarith [hu.1]
    have hinv : (1 + u) * (1 + u)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
    have hq_pos : 1 / 2 ≤ q u := by nlinarith [hinv, hlow, hu.1, hu.2, inv_pos.mpr hp]
    have h1q : 1 - q u ≤ u := by nlinarith [hinv, hlow, hu.1]
    rw [show 1 / q u ^ 2 - 1 = (1 - q u) * (1 + q u) / q u ^ 2 by
        field_simp [(by linarith : 0 < q u)]; ring, abs_div, abs_of_nonneg (sq_nonneg (q u)),
      abs_of_nonneg (mul_nonneg (by linarith) (by linarith)), div_le_iff₀ (by nlinarith)]
    nlinarith [hu.1, show 1 / 4 ≤ q u ^ 2 by nlinarith]
  have hu_tend : Tendsto (fun u ↦ (Real.exp (-u) / q u ^ 2 - 1) +
      2 * (Real.log (q u) / q u ^ 2) + 2 * ((1 / q u ^ 2 - 1) * Real.log u)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using ((((tendsto_nhdsGT_of_cont (f := fun u : ℝ ↦ Real.exp (-u))
      1 (Continuous.continuousAt (by fun_prop)) (by simp)).div (hq_tend.pow 2) (by norm_num)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))).add ((((Real.continuousAt_log one_ne_zero).tendsto.comp
      hq_tend).div (hq_tend.pow 2) (by norm_num)).const_mul 2)).add (hmul_log_tend.const_mul 2)
  refine (hu_tend.comp tendsto_neg_nhdsLT_zero).congr'
    (eventually_mem_nhdsWithin.mono fun Y hY ↦ ?_)
  rw [mem_Iio] at hY; have hu_pos : 0 < -Y := neg_pos.mpr hY
  have hq_pos : 0 < q (-Y) := by dsimp [q]; rw [neg_neg]; exact div_pos (one_sub_exp_pos hY) hu_pos
  dsimp [smallTimeU1, Function.comp_apply]
  rw [show 1 - Real.exp Y = (-Y) * q (-Y) by dsimp [q]; rw [neg_neg]; exact (mul_div_cancel₀ _
    hu_pos.ne').symm, Real.log_mul hu_pos.ne' hq_pos.ne']
  field_simp [hY.ne, hu_pos.ne', hq_pos.ne']; ring

/-! ### 2. Small-Time Inner Rescaling and Reduction to `φ'' - φ' = φ^2` -/

/-- Second small-time inner rescaling (`Y = 2 t log(1/t) + ζ t`, `U = V / t`, `0 < t`):
equivalence with `∂_{ζζ} V + ∂_ζ V - V^2 + t((2 log t + 2 - ζ) ∂_ζ V - 2 V) + t^2 ∂_t V = 0`. -/
theorem smallTimeInnerRescaled_pde_iff {V : ℝ → ℝ → ℝ} {ζ t : ℝ} (ht : 0 < t)
    (hV_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ V p.1 p.2) (ζ, t))
    (hV_ζ : ∀ᶠ ξ in 𝓝 ζ, DifferentiableAt ℝ (fun z ↦ V z t) ξ)
    (hV_ζζ : DifferentiableAt ℝ (fun ξ ↦ deriv (fun z ↦ V z t) ξ) ζ) :
    let U : ℝ → ℝ → ℝ := fun Y s ↦ V (Y / s + 2 * Real.log s) s / s
    let Y : ℝ := 2 * t * Real.log (1 / t) + ζ * t
    deriv (fun Z ↦ U Z t) Y - U Y t - (U Y t) ^ 2 +
        t * (deriv (U Y) t + deriv (deriv (fun Z ↦ U Z t)) Y) = 0 ↔
      deriv (deriv (fun ξ ↦ V ξ t)) ζ + deriv (fun ξ ↦ V ξ t) ζ - (V ζ t) ^ 2 +
        t * ((2 * Real.log t + 2 - ζ) * deriv (fun ξ ↦ V ξ t) ζ - 2 * V ζ t) +
        t ^ 2 * deriv (V ζ) t = 0 := by
  set Y : ℝ := 2 * t * Real.log (1 / t) + ζ * t
  have hζ_eq : Y / t + 2 * Real.log t = ζ := by
    dsimp [Y]; rw [one_div, Real.log_inv]; field_simp [ht.ne']; ring
  have hg_d : HasDerivAt (fun s ↦ Y / s + 2 * Real.log s) ((2 * Real.log t + 2 - ζ) / t) t :=
    (((hasDerivAt_const t Y).fun_div (hasDerivAt_id' t) ht.ne').fun_add
      ((Real.hasDerivAt_log ht.ne').const_mul 2)).congr_deriv
      (by dsimp [Y]; rw [one_div, Real.log_inv]; field_simp [ht.ne']; ring)
  have hUt : deriv (fun s ↦ V (Y / s + 2 * Real.log s) s / s) t =
      (((2 * Real.log t + 2 - ζ) / t * deriv (fun ξ ↦ V ξ t) ζ + deriv (V ζ) t) * t -
        V ζ t) / t ^ 2 := by
    have hcomp := hasDerivAt_uncurry_comp (hζ_eq.symm ▸ hV_diff) hg_d; rw [hζ_eq] at hcomp
    simpa [hζ_eq] using (hcomp.fun_div (hasDerivAt_id' t) ht.ne').deriv
  obtain ⟨hUY, hUYY⟩ := deriv2_affine_div (a := t⁻¹) (b := 2 * Real.log t) (c := t) (y := Y)
    (by rw [← div_eq_inv_mul, hζ_eq]) hV_ζ hV_ζζ
  have heq : (fun Z ↦ V (Z / t + 2 * Real.log t) t / t) = fun Z ↦
      V (t⁻¹ * Z + 2 * Real.log t) t / t := funext fun Z ↦ by simp [div_eq_mul_inv, mul_comm]
  dsimp only; rw [hUt, heq, hUY, hUYY, hζ_eq]
  constructor <;> intro h <;> { field_simp [ht.ne'] at h ⊢; ring_nf at h ⊢; linarith }
/-- Under `φ(ζ) = V₀(-ζ - 1)`, `V₀'' + V₀' = V₀^2 ↔ φ'' - φ' = φ^2`, and
`V₀(η) = -1/η + 2 log(-η)/η^2 + 1/η^2 + o(η⁻²) ↔ φ(ζ) = 1/ζ + 2 log(ζ)/ζ^2 + o(ζ⁻²)`. -/
theorem smallTimeV0_equiv_phi {V₀ : ℝ → ℝ} :
    (∀ ζ : ℝ, (∀ᶠ η in 𝓝 (-ζ - 1), DifferentiableAt ℝ V₀ η) →
        DifferentiableAt ℝ (deriv V₀) (-ζ - 1) →
        (deriv (deriv V₀) (-ζ - 1) + deriv V₀ (-ζ - 1) = (V₀ (-ζ - 1)) ^ 2 ↔
          deriv (deriv (fun z ↦ V₀ (-z - 1))) ζ - deriv (fun z ↦ V₀ (-z - 1)) ζ =
            (V₀ (-ζ - 1)) ^ 2)) ∧
      ((fun η ↦ V₀ η - (-1 / η + 2 * Real.log (-η) / η ^ 2 + 1 / η ^ 2)) =o[atBot]
          (fun η ↦ 1 / η ^ 2) ↔
        (fun ζ ↦ V₀ (-ζ - 1) - (1 / ζ + 2 * Real.log ζ / ζ ^ 2)) =o[atTop]
          (fun ζ ↦ 1 / ζ ^ 2)) := by
  constructor
  · intro ζ h1 h2; obtain ⟨hd1, hd2⟩ := deriv2_affine_div (a := (-1 : ℝ)) (b := -1) (c := 1)
      (y := ζ) (by ring) h1 h2
    simp only [div_one, neg_one_sq, one_mul, neg_one_mul, ← sub_eq_add_neg] at hd1 hd2
    rw [hd1, hd2, sub_neg_eq_add]
  · let G : ℝ → ℝ := fun ζ ↦ (-1 / (-ζ - 1) + 2 * Real.log (-(-ζ - 1)) / (-ζ - 1) ^ 2 +
      1 / (-ζ - 1) ^ 2) - (1 / ζ + 2 * Real.log ζ / ζ ^ 2)
    have hG_o : G =o[atTop] fun ζ ↦ 1 / ζ ^ 2 :=
      ((isLittleO_inv_shift_inv_sq 1).add ((isLittleO_log_shift_inv_sq 1).const_mul_left
        2)).congr' ((eventually_gt_atTop 1).mono fun ζ hζ ↦ by
        dsimp [G]; rw [show -(-ζ - 1) = ζ + 1 by ring, show (-ζ - 1) ^ 2 = (ζ + 1) ^ 2 by ring]
        field_simp [show ζ ≠ 0 by linarith, show ζ + 1 ≠ 0 by linarith,
          show -ζ - 1 ≠ 0 by linarith]; ring) EventuallyEq.rfl
    have hinv_t : Tendsto (fun ζ : ℝ ↦ (1 / (-ζ - 1) ^ 2) / (1 / ζ ^ 2)) atTop (𝓝 1) :=
      (by simpa using ((tendsto_one_add_mul_inv 1).inv₀ (by norm_num)).pow 2 :
        Tendsto (fun ζ : ℝ ↦ (1 + 1 * ζ⁻¹)⁻¹ ^ 2) atTop (𝓝 1)).congr'
        ((eventually_gt_atTop 1).mono fun ζ hζ ↦ by
          field_simp [show ζ ≠ 0 by linarith, show -ζ - 1 ≠ 0 by linarith]; ring)
    have hO2 := isBigO_of_div_tendsto_nhds_of_ne_zero hinv_t one_ne_zero
    have hm2 : Tendsto (fun η : ℝ ↦ -η - 1) atBot atTop :=
      tendsto_atBot_atTop.mpr fun b ↦ ⟨-b - 1, fun _ h ↦ by linarith⟩
    refine ⟨fun h ↦ (((h.comp_tendsto (tendsto_atTop_atBot.mpr fun b ↦ ⟨-b - 1, fun _ h ↦ by
      linarith⟩)).trans_isBigO (isBigO_of_div_tendsto_nhds ((eventually_gt_atTop 1).mono
      fun _ _ h0 ↦ absurd h0 (by positivity)) 1 hinv_t)).add hG_o).congr'
      (Eventually.of_forall fun ζ ↦ by dsimp [G]; ring) EventuallyEq.rfl, fun h ↦ ?_⟩
    exact (((h.comp_tendsto hm2).trans_isBigO (hO2.comp_tendsto hm2)).sub
      ((hG_o.trans_isBigO hO2).comp_tendsto hm2)).congr'
      (Eventually.of_forall fun η ↦ by dsimp [G]; rw [show -(-η - 1) - 1 = η by ring]; ring)
      (Eventually.of_forall fun η ↦ by dsimp; rw [show -(-η - 1) - 1 = η by ring])
/-- Small-time inner coordinate composition relating `y` and `V` to `(ζ, t)` and `V / t^2`. -/
theorem smallTime_coord_composition {α t ζ V : ℝ} (hα : 0 < α) (ht : 0 < t) :
    -Real.log (α * t / 2) + (2 * t * Real.log (1 / t) + (-ζ - 1) * t) =
        Real.log (2 / (α * t)) + 2 * t * Real.log (1 / t) - (ζ + 1) * t ∧
      (V / t) / t = V / t ^ 2 :=
  ⟨by rw [← Real.log_inv, show (α * t / 2)⁻¹ = 2 / (α * t) by field_simp [hα.ne', ht.ne']]; ring,
    by field_simp [ht.ne']⟩

/-! ### 3. Large-Amplitude Outer/Inner Analysis and Erratum 2 -/

/-- Large-amplitude rescaling equivalence (`t = ε T`, `u(x, t) = ε⁻¹ U(x, T)`, `ε ≠ 0`):
`u_t = u_{xx} + u^2 ↔ ∂_T U = ε ∂_{xx} U + U^2`. -/
theorem largeAmpRescaled_pde_iff {U : ℝ → ℝ → ℝ} {x T ε : ℝ} (hε : ε ≠ 0)
    (hU_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ U z T) y)
    (hU_xx : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ U z T) y) x)
    (hU_T : DifferentiableAt ℝ (U x) T) :
    let u : ℝ → ℝ → ℝ := fun y s ↦ ε⁻¹ * U y (s / ε)
    deriv (u x) (ε * T) = deriv (deriv (fun y ↦ u y (ε * T))) x + (u x (ε * T)) ^ 2 ↔
      deriv (U x) T = ε * deriv (deriv (fun y ↦ U y T)) x + (U x T) ^ 2 := by
  have harg : ε * T / ε = T := by field_simp [hε]
  have hdt : deriv (fun s ↦ ε⁻¹ * U x (s / ε)) (ε * T) = ε⁻¹ ^ 2 * deriv (U x) T := by
    have h := ((harg ▸ hU_T).hasDerivAt.comp (ε * T)
      ((hasDerivAt_id' (ε * T)).div_const ε)).const_mul ε⁻¹
    dsimp only [Function.comp_def] at h; rw [h.deriv, harg]; ring
  have hxx : deriv (deriv (fun y ↦ ε⁻¹ * U y (ε * T / ε))) x =
      ε⁻¹ * deriv (deriv (fun y ↦ U y T)) x :=
    ((hU_xx.hasDerivAt.const_mul ε⁻¹).congr_of_eventuallyEq
      (hU_x.mono fun y _ ↦ by simp_rw [harg, deriv_const_mul_field])).deriv
  dsimp only; rw [hdt, hxx, harg]
  constructor <;> intro h <;> { field_simp [hε] at h ⊢; ring_nf at h ⊢; linarith }
/-- Leading-order large-amplitude outer profile `U₀(x, T) = cos x / (1 - T cos x)`. -/
def largeAmpU0 (x T : ℝ) : ℝ := Real.cos x / (1 - T * Real.cos x)
/-- First-order large-amplitude outer profile `U₁(x, T)`. -/
def largeAmpU1 (x T : ℝ) : ℝ :=
  -(Real.cos x * (1 + 2 * Real.tan x ^ 2) * T) / (1 - T * Real.cos x) ^ 2 -
    (2 * Real.tan x ^ 2 * Real.log (1 - T * Real.cos x)) / (1 - T * Real.cos x) ^ 2
/-- Definitional unfolding of `largeAmpU0`. -/
theorem largeAmpU0_def (x T : ℝ) : largeAmpU0 x T = Real.cos x / (1 - T * Real.cos x) := rfl
/-- Definitional unfolding of `largeAmpU1`. -/
theorem largeAmpU1_def (x T : ℝ) : largeAmpU1 x T =
    -(Real.cos x * (1 + 2 * Real.tan x ^ 2) * T) / (1 - T * Real.cos x) ^ 2 -
      (2 * Real.tan x ^ 2 * Real.log (1 - T * Real.cos x)) / (1 - T * Real.cos x) ^ 2 := rfl
private lemma deriv_div_one_sub_mul {c T : ℝ} (hD : 1 - T * c ≠ 0) :
    deriv (fun S ↦ c / (1 - S * c)) T = (c / (1 - T * c)) ^ 2 := by
  rw [((hasDerivAt_const T c).fun_div ((hasDerivAt_const T 1).fun_sub
    ((hasDerivAt_id' T).mul_const c)) hD).deriv]; field_simp [hD]; ring
/-- `largeAmpU0` satisfies `U₀(x, 0) = cos x` and `∂_T U₀ = U₀^2`. -/
theorem largeAmpU0_ode {x T : ℝ} (hD : 1 - T * Real.cos x ≠ 0) :
    largeAmpU0 x 0 = Real.cos x ∧ deriv (largeAmpU0 x) T = (largeAmpU0 x T) ^ 2 :=
  ⟨by simp [largeAmpU0], deriv_div_one_sub_mul hD⟩
private lemma deriv_largeAmpU1_form {c k T : ℝ} (hD : 1 - T * c ≠ 0) :
    deriv (fun S ↦ -(c * (1 + 2 * k) * S) / (1 - S * c) ^ 2 -
        (2 * k * Real.log (1 - S * c)) / (1 - S * c) ^ 2) T =
      (-(c * (1 + 2 * k) * (1 + T * c)) + 2 * k * c - 4 * k * c * Real.log (1 - T * c)) /
        (1 - T * c) ^ 3 := by
  have harg : HasDerivAt (fun S ↦ 1 - S * c) (-c) T := by
    simpa using (hasDerivAt_const T 1).fun_sub ((hasDerivAt_id' T).mul_const c)
  have hlog : HasDerivAt (fun S ↦ 2 * k * Real.log (1 - S * c))
      (2 * k * ((1 - T * c)⁻¹ * (-c))) T := ((Real.hasDerivAt_log hD).comp T harg).const_mul _
  rw [(((((hasDerivAt_id' T).const_mul (c * (1 + 2 * k))).fun_neg).fun_div (harg.fun_pow 2)
    (pow_ne_zero 2 hD)).fun_sub (hlog.fun_div (harg.fun_pow 2) (pow_ne_zero 2 hD))).deriv]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hD]; ring
/-- `largeAmpU1` satisfies `U₁(x, 0) = 0` and `∂_T U₁ = ∂_{xx} U₀ + 2 U₀ U₁` for
`cos x ≠ 0` and `0 < 1 - T cos x`. -/
theorem largeAmpU1_pde {x T : ℝ} (hc : Real.cos x ≠ 0) (hD : 0 < 1 - T * Real.cos x) :
    largeAmpU1 x 0 = 0 ∧
      deriv (largeAmpU1 x) T =
        deriv (deriv (fun y ↦ largeAmpU0 y T)) x + 2 * largeAmpU0 x T * largeAmpU1 x T := by
  refine ⟨by simp [largeAmpU1], ?_⟩
  rw [funext (largeAmpU1_def x), deriv_largeAmpU1_form hD.ne', funext (fun y ↦ largeAmpU0_def y T),
    deriv2_div_one_sub_mul Real.continuous_cos Real.hasDerivAt_cos (Real.hasDerivAt_sin x).fun_neg
      hD.ne']
  dsimp [largeAmpU0, largeAmpU1]; rw [Real.tan_eq_sin_div_cos]; field_simp [hc, hD.ne']; ring
/-- Imaginary-axis large-amplitude leading profile `U₀(I y, T)`. -/
def largeAmpU0Imag (T y : ℝ) : ℝ := Real.cosh y / (1 - T * Real.cosh y)
/-- Imaginary-axis large-amplitude first-order profile `U₁(I y, T)`. -/
def largeAmpU1Imag (T y : ℝ) : ℝ :=
  -(Real.cosh y * (1 - 2 * Real.tanh y ^ 2) * T) / (1 - T * Real.cosh y) ^ 2 +
    (2 * Real.tanh y ^ 2 * Real.log (1 - T * Real.cosh y)) / (1 - T * Real.cosh y) ^ 2
/-- Definitional unfolding of `largeAmpU0Imag`. -/
theorem largeAmpU0Imag_def (T y : ℝ) :
    largeAmpU0Imag T y = Real.cosh y / (1 - T * Real.cosh y) := rfl
/-- Definitional unfolding of `largeAmpU1Imag`. -/
theorem largeAmpU1Imag_def (T y : ℝ) : largeAmpU1Imag T y =
    -(Real.cosh y * (1 - 2 * Real.tanh y ^ 2) * T) / (1 - T * Real.cosh y) ^ 2 +
      (2 * Real.tanh y ^ 2 * Real.log (1 - T * Real.cosh y)) / (1 - T * Real.cosh y) ^ 2 := rfl
/-- `largeAmpU0Imag` matches `cos(I y) / (1 - T cos(I y))` in `ℂ`. -/
theorem largeAmpU0Imag_complex_eq (T y : ℝ) : (largeAmpU0Imag T y : ℂ) =
    Complex.cos (I * (y : ℂ)) / (1 - (T : ℂ) * Complex.cos (I * (y : ℂ))) := by
  rw [mul_comm I (y : ℂ), Complex.cos_mul_I, ← Complex.ofReal_cosh]
  dsimp [largeAmpU0Imag]; push_cast; rfl
/-- `largeAmpU1Imag` matches the imaginary-axis complex formula for `U₁(I y, T)` when
`0 < 1 - T cosh y`. -/
theorem largeAmpU1Imag_complex_eq {T y : ℝ} (hD : 0 < 1 - T * Real.cosh y) :
    (largeAmpU1Imag T y : ℂ) =
      -(Complex.cos (I * (y : ℂ)) * (1 + 2 * Complex.tan (I * (y : ℂ)) ^ 2) * (T : ℂ)) /
          (1 - (T : ℂ) * Complex.cos (I * (y : ℂ))) ^ 2 -
        (2 * Complex.tan (I * (y : ℂ)) ^ 2 *
          Complex.log (1 - (T : ℂ) * Complex.cos (I * (y : ℂ)))) /
          (1 - (T : ℂ) * Complex.cos (I * (y : ℂ))) ^ 2 := by
  rw [mul_comm I (y : ℂ), Complex.cos_mul_I, Complex.tan_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_tanh,
    show (1 - (T : ℂ) * (Real.cosh y : ℂ)) = ((1 - T * Real.cosh y : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log hD.le,
    show ((Real.tanh y : ℂ) * I) ^ 2 = -((Real.tanh y : ℂ) ^ 2) by rw [mul_pow, Complex.I_sq]; ring]
  dsimp [largeAmpU1Imag]; push_cast; ring
/-- `largeAmpU0Imag` solves `∂_T U₀ = U₀^2`. -/
theorem largeAmpU0Imag_ode {T y : ℝ} (hD : 1 - T * Real.cosh y ≠ 0) :
    deriv (fun S ↦ largeAmpU0Imag S y) T = (largeAmpU0Imag T y) ^ 2 := deriv_div_one_sub_mul hD
/-- `largeAmpU1Imag` solves `∂_T U₁ = -∂_{yy} U₀ + 2 U₀ U₁` for `0 < 1 - T cosh y`. -/
theorem largeAmpU1Imag_pde {T y : ℝ} (hD : 0 < 1 - T * Real.cosh y) :
    deriv (fun S ↦ largeAmpU1Imag S y) T =
      -deriv (deriv (largeAmpU0Imag T)) y + 2 * largeAmpU0Imag T y * largeAmpU1Imag T y := by
  rw [show (fun S ↦ largeAmpU1Imag S y) = fun S ↦
        -(Real.cosh y * (1 + 2 * -(Real.tanh y ^ 2)) * S) / (1 - S * Real.cosh y) ^ 2 -
          (2 * -(Real.tanh y ^ 2) * Real.log (1 - S * Real.cosh y)) / (1 - S * Real.cosh y) ^ 2
      from funext fun S ↦ by dsimp [largeAmpU1Imag]; ring, deriv_largeAmpU1_form hD.ne',
    funext (largeAmpU0Imag_def T), deriv2_div_one_sub_mul Real.continuous_cosh
      Real.hasDerivAt_cosh (Real.hasDerivAt_sinh y) hD.ne']
  dsimp [largeAmpU0Imag, largeAmpU1Imag]; rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos y).ne', hD.ne']; ring
/-- Leading-order large-amplitude singularity location (`0 < α t ≤ 1`):
`arcosh(1 / (α t)) = log(1 / (α t)) + log(1 + √(1 - (α t)^2))`. -/
theorem largeAmpSingLoc_eq {α t : ℝ} (hpos : 0 < α * t) (hle : α * t ≤ 1) :
    Real.arcosh (1 / (α * t)) =
      Real.log (1 / (α * t)) + Real.log (1 + Real.sqrt (1 - (α * t) ^ 2)) := by
  set s : ℝ := α * t
  have hsqrt : Real.sqrt ((1 / s) ^ 2 - 1) = Real.sqrt (1 - s ^ 2) / s := by
    rw [show (1 / s) ^ 2 - 1 = (1 - s ^ 2) / s ^ 2 by field_simp [hpos.ne'],
      Real.sqrt_div (by nlinarith), Real.sqrt_sq hpos.le]
  have hexp : Real.exp (Real.arcosh (1 / s)) = (1 / s) * (1 + Real.sqrt (1 - s ^ 2)) := by
    rw [Real.exp_arcosh (one_le_one_div hpos hle), hsqrt]; field_simp [hpos.ne']
  rw [← Real.log_exp (Real.arcosh (1 / s)), hexp, Real.log_mul (by positivity) (by positivity)]
private lemma abs_sq_sub_le {a r C u : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (hu : u ≤ 1)
    (ha : |a - r| ≤ C * u) : |a ^ 2 - r ^ 2| ≤ C * (2 * r + C) * u := by
  have h1 := (abs_add_le (a - r) (2 * r)).trans (add_le_add (ha.trans
    (mul_le_of_le_one_right hC hu)) (abs_of_nonneg (mul_nonneg zero_le_two hr)).le)
  rw [show a ^ 2 - r ^ 2 = (a - r) * (a + r) by ring, abs_mul, show a + r = (a - r) + 2 * r by ring]
  exact (mul_le_mul ha h1 (abs_nonneg _) ((abs_nonneg _).trans ha)).trans_eq (by ring)
/-- Near-singularity asymptotics of `U₀(I y, T)` and `U₁(I y, T)` along `y = arcosh(1/T) + Y`
as `Y → 0⁻` (`0 < T < 1`). -/
theorem largeAmpSingBehavior {T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) :
    Tendsto (fun Y ↦ (-Y) * largeAmpU0Imag T (Real.arcosh (1 / T) + Y))
        (𝓝[<] 0) (𝓝 (T * Real.sqrt (1 - T ^ 2))⁻¹) ∧
      Tendsto (fun Y ↦ (-Y) ^ 2 * largeAmpU1Imag T (Real.arcosh (1 / T) + Y) -
          (2 * Real.log (-Y) +
            (1 - 2 * T ^ 2 + (1 - T ^ 2) * Real.log (1 - T ^ 2)) / (1 - T ^ 2)))
        (𝓝[<] 0) (𝓝 0) := by
  set y₀ := Real.arcosh (1 / T); set r := Real.sqrt (1 - T ^ 2)
  have hT_gt := one_lt_one_div hT0 hT1; have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hch0 := Real.cosh_arcosh hT_gt.le
  have hr2 : r ^ 2 = 1 - T ^ 2 := Real.sq_sqrt (by nlinarith)
  have hsh0 : Real.sinh y₀ = r / T := by
    rw [Real.sinh_arcosh hT_gt.le, show (1 / T) ^ 2 - 1 = (1 - T ^ 2) / T ^ 2 by
      field_simp [hT0.ne'], Real.sqrt_div (by nlinarith), Real.sqrt_sq hT0.le]
  have hth0 : Real.tanh y₀ = r := by
    rw [Real.tanh_eq_sinh_div_cosh, hsh0, hch0]; field_simp [hT0.ne']
  let q : ℝ → ℝ := fun u ↦ (1 - T * Real.cosh (y₀ - u)) / u; let Cq := T * Real.cosh (y₀ + 1)
  have hsub z : HasDerivAt (fun s ↦ y₀ - s) (-1) z :=
    ((hasDerivAt_const z y₀).fun_sub (hasDerivAt_id' z)).congr_deriv (by ring)
  have hq_lip : ∀ u ∈ Ioo (0 : ℝ) 1, |q u - r| ≤ Cq * u := fun u hu ↦ q_mvt_lip
    (f := fun s ↦ 1 - T * Real.cosh (y₀ - s)) (f' := fun s ↦ T * Real.sinh (y₀ - s))
    (f'' := fun s ↦ -(T * Real.cosh (y₀ - s))) hu.1 (by fun_prop) (by fun_prop)
    (fun z ↦ ((hasDerivAt_const z 1).fun_sub
      (((Real.hasDerivAt_cosh _).comp z (hsub z)).const_mul T)).congr_deriv (by ring))
    (fun z ↦ (((Real.hasDerivAt_sinh _).comp z (hsub z)).const_mul T).congr_deriv (by ring))
    (by rw [sub_zero, hch0]; field_simp [hT0.ne']; ring)
    (by rw [sub_zero, hsh0]; field_simp [hT0.ne']) fun z hz ↦ by
      rw [abs_neg, abs_mul, abs_of_nonneg hT0.le, abs_of_nonneg (Real.cosh_pos _).le]
      exact mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr
        ((abs_le.mpr ⟨by linarith [hz.2, hu.2, Real.arcosh_pos hT_gt], by linarith [hz.1]⟩).trans
          (le_abs_self _))) hT0.le
  have hq_tend : Tendsto q (𝓝[>] 0) (𝓝 r) := tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero_norm' (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun u hu ↦ by
      simpa [Real.norm_eq_abs] using hq_lip u hu)
      (tendsto_nhdsGT_of_cont 0 (Continuous.continuousAt (by fun_prop)) (by simp)))
  have hch_t : Tendsto (fun u ↦ Real.cosh (y₀ - u)) (𝓝[>] 0) (𝓝 (1 / T)) :=
    tendsto_nhdsGT_of_cont (1 / T) (Continuous.continuousAt (by fun_prop)) (by rw [sub_zero, hch0])
  constructor
  · refine ((by convert hch_t.div hq_tend hr_pos.ne' using 2; field_simp [hT0.ne', hr_pos.ne'] :
        Tendsto (fun u ↦ Real.cosh (y₀ - u) / q u) (𝓝[>] 0) (𝓝 (T * r)⁻¹)).comp
      tendsto_neg_nhdsLT_zero).congr' (eventually_mem_nhdsWithin.mono fun Y hY ↦ ?_)
    rw [mem_Iio] at hY; dsimp [largeAmpU0Imag, q, Function.comp_apply]
    rw [show y₀ + Y = y₀ - (-Y) by ring]; field_simp [neg_ne_zero.mpr hY.ne]
  · have hth_t : Tendsto (fun u ↦ Real.tanh (y₀ - u) ^ 2) (𝓝[>] 0) (𝓝 (1 - T ^ 2)) :=
      tendsto_nhdsGT_of_cont (1 - T ^ 2) ((Real.continuous_tanh.comp
        (continuous_const.sub continuous_id)).pow 2).continuousAt (by rw [sub_zero, hth0, hr2])
    have hth_lip : ∀ u ∈ Ioo (0 : ℝ) 1, |Real.tanh (y₀ - u) ^ 2 - (1 - T ^ 2)| ≤ 2 * u :=
      fun u hu ↦ mvt_mul_le (f := fun s ↦ Real.tanh (y₀ - s) ^ 2 - (1 - T ^ 2))
        (f' := fun z ↦ -2 * Real.tanh (y₀ - z) * (1 / Real.cosh (y₀ - z) ^ 2)) hu.1
        (((Real.continuous_tanh.comp (continuous_const.sub continuous_id)).pow 2).sub
          continuous_const).continuousOn (fun z _ ↦ ((((Real.hasDerivAt_tanh _).comp z
            (hsub z)).fun_pow 2).sub_const _).congr_deriv (by simp))
        (by rw [sub_zero, hth0, hr2, sub_self]) fun z _ ↦ by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two, abs_div, abs_one,
            abs_of_nonneg (sq_nonneg (Real.cosh (y₀ - z))), mul_assoc]
          exact mul_le_of_le_one_right zero_le_two ((mul_le_mul (by simpa using
            (Real.tanh_sq_lt_one _).le : |Real.tanh (y₀ - z)| ≤ 1) (div_le_one_of_le₀
            (one_le_pow₀ (Real.one_le_cosh _)) (sq_nonneg _)) (by positivity) zero_le_one).trans_eq
            (one_mul 1))
    let g : ℝ → ℝ := fun u ↦ 2 * Real.tanh (y₀ - u) ^ 2 / q u ^ 2
    have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 2) := by
      convert (hth_t.const_mul 2).div (hq_tend.pow 2) (pow_ne_zero 2 hr_pos.ne') using 2
      rw [hr2]; field_simp [show (1 - T ^ 2 : ℝ) ≠ 0 by nlinarith]
    have hlog_mul : Tendsto (fun u ↦ (g u - 2) * Real.log u) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_mul_log_zero_of_bound (B := 2 / (r / 2) ^ 2 * (2 + Cq * (2 * r + Cq))) ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos, hq_tend.eventually (lt_mem_nhds (by linarith :
        r / 2 < r))] with u hu hqu
      rw [show g u - 2 = 2 / q u ^ 2 * ((Real.tanh (y₀ - u) ^ 2 - (1 - T ^ 2)) - (q u ^ 2 - r ^ 2))
          by dsimp [g]; rw [hr2]; field_simp [(by linarith : q u ≠ 0)]; ring,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / q u ^ 2)]
      exact (mul_le_mul (by gcongr : 2 / q u ^ 2 ≤ 2 / (r / 2) ^ 2) ((abs_sub_le_add _ _).trans
        ((add_le_add (hth_lip u hu) (abs_sq_sub_le hr_pos.le (by positivity) hu.2.le
          (hq_lip u hu))).trans_eq (by ring))) (abs_nonneg _) (by positivity)).trans_eq
        (mul_assoc _ _ _).symm
    let c₀ := (1 - 2 * T ^ 2 + (1 - T ^ 2) * Real.log (1 - T ^ 2)) / (1 - T ^ 2)
    have hsum := (((((hch_t.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub (hth_t.const_mul 2))).mul
      (tendsto_const_nhds (x := T))).neg.div (hq_tend.pow 2) (pow_ne_zero 2 hr_pos.ne')).add
      (hg_tend.mul ((Real.continuousAt_log hr_pos.ne').tendsto.comp hq_tend))).add
      hlog_mul).sub (tendsto_const_nhds (x := c₀))
    rw [show -(1 / T * (1 - 2 * (1 - T ^ 2)) * T) / r ^ 2 + 2 * Real.log r + 0 - c₀ = 0 by
      rw [show 2 * Real.log r = Real.log (1 - T ^ 2) by rw [← hr2, Real.log_pow]; norm_num, hr2]
      dsimp [c₀]; field_simp [hT0.ne', show (1 - T ^ 2 : ℝ) ≠ 0 by nlinarith]; ring] at hsum
    refine (hsum.comp tendsto_neg_nhdsLT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      tendsto_neg_nhdsLT_zero.eventually (hq_tend.eventually (lt_mem_nhds hr_pos))] with Y hY hqY
    have hu_pos : 0 < -Y := neg_pos.mpr hY; dsimp [largeAmpU1Imag, g, Function.comp_apply]
    rw [show y₀ + Y = y₀ - -Y by ring, show 1 - T * Real.cosh (y₀ - -Y) = (-Y) * q (-Y) from
      (mul_div_cancel₀ _ hu_pos.ne').symm, Real.log_mul hu_pos.ne' hqY.ne']
    field_simp [(mem_Iio.mp hY).ne, hu_pos.ne', hqY.ne']; ring
/-- Inner spatial shift constant `A(ε, T)` in the large-amplitude inner coordinate `Y`. -/
def largeAmpInnerShift (ε T : ℝ) : ℝ :=
  2 * Real.log (1 / ε) - (1 - 2 * T ^ 2) / (1 - T ^ 2) - 2 * Real.log T - 2 * Real.log (1 - T ^ 2)
/-- Definitional unfolding of `largeAmpInnerShift`. -/
theorem largeAmpInnerShift_def (ε T : ℝ) :
    largeAmpInnerShift ε T = 2 * Real.log (1 / ε) - (1 - 2 * T ^ 2) / (1 - T ^ 2) -
      2 * Real.log T - 2 * Real.log (1 - T ^ 2) := rfl
/-- **Erratum 2 (Corrected Large-Amplitude Inner Scaling and Outer-Inner Matching)**: under
`Y = ε T √(1 - T^2) (A(ε, T) - ζ)`, `U = φ(ζ) / (ε T^2 (1 - T^2))` (`u = φ(ζ) / (t^2`
`(1 - α^2 t^2))`, `t = ε T`, `α = ε⁻¹`), outer matches `(ε T^2 (1 - T^2))⁻¹ (1/ζ + 2 log(ζ)/ζ^2)`
to `o(ζ⁻²)` as `ζ → +∞`. -/
theorem erratum2_largeAmp_inner_scaling_corrected {ε T : ℝ}
    (hε : 0 < ε) (hT0 : 0 < T) (hT1 : T < 1) :
    let A := largeAmpInnerShift ε T
    let Y : ℝ → ℝ := fun ζ ↦ ε * T * Real.sqrt (1 - T ^ 2) * (A - ζ)
    let U0_pole : ℝ → ℝ := fun y ↦ (T * Real.sqrt (1 - T ^ 2) * (-y))⁻¹
    let U1_pole : ℝ → ℝ := fun y ↦ (2 * Real.log (-y) +
      (1 - 2 * T ^ 2 + (1 - T ^ 2) * Real.log (1 - T ^ 2)) / (1 - T ^ 2)) / (-y) ^ 2
    (∀ ζ > A, U0_pole (Y ζ) + ε * U1_pole (Y ζ) =
        (ε * T ^ 2 * (1 - T ^ 2))⁻¹ * ((ζ - A)⁻¹ + (2 * Real.log (ζ - A) - A) / (ζ - A) ^ 2)) ∧
      ((fun ζ ↦ ε * T ^ 2 * (1 - T ^ 2) * (U0_pole (Y ζ) + ε * U1_pole (Y ζ)) -
          (1 / ζ + 2 * Real.log ζ / ζ ^ 2)) =o[atTop] fun ζ ↦ 1 / ζ ^ 2) ∧
      (let t := ε * T; let α := ε⁻¹;
        (ε * T ^ 2 * (1 - T ^ 2))⁻¹ / ε = (t ^ 2 * (1 - α ^ 2 * t ^ 2))⁻¹) := by
  set A := largeAmpInnerShift ε T; set r := Real.sqrt (1 - T ^ 2)
  have h1T : 0 < 1 - T ^ 2 := by nlinarith
  have hr : 0 < r := Real.sqrt_pos.mpr h1T; have hr2 : r ^ 2 = 1 - T ^ 2 := Real.sq_sqrt h1T.le
  let P : ℝ → ℝ := fun ζ ↦ (T * r * -(ε * T * r * (A - ζ)))⁻¹ + ε * ((2 * Real.log
      (-(ε * T * r * (A - ζ))) + (1 - 2 * T ^ 2 + (1 - T ^ 2) * Real.log (1 - T ^ 2)) /
        (1 - T ^ 2)) / (-(ε * T * r * (A - ζ))) ^ 2)
  have hAlg : ∀ ζ > A, P ζ =
      (ε * T ^ 2 * (1 - T ^ 2))⁻¹ * ((ζ - A)⁻¹ + (2 * Real.log (ζ - A) - A) / (ζ - A) ^ 2) := by
    intro ζ hζ; have hz : 0 < ζ - A := sub_pos.mpr hζ; dsimp only [P]
    rw [show -(ε * T * r * (A - ζ)) = ε * T * r * (ζ - A) by ring,
      Real.log_mul (by positivity) hz.ne', Real.log_mul (by positivity) hr.ne',
      Real.log_mul hε.ne' hT0.ne']; dsimp only [A, largeAmpInnerShift]
    rw [one_div, Real.log_inv, ← hr2,
      show Real.log (r ^ 2) = 2 * Real.log r by rw [sq, Real.log_mul hr.ne' hr.ne']; ring]
    field_simp [hε.ne', hT0.ne', hr.ne', hz.ne']; ring
  refine ⟨hAlg, ((isLittleO_inv_shift_inv_sq (-A)).add ((isLittleO_log_shift_inv_sq
      (-A)).const_mul_left 2)).congr' ((eventually_gt_atTop (max A 1)).mono fun ζ hζ ↦ ?_)
      EventuallyEq.rfl, by dsimp only; field_simp [hε.ne', hT0.ne']⟩
  have hP := hAlg ζ (lt_of_le_of_lt (le_max_left _ _) hζ)
  dsimp only [P, r] at hP; dsimp only; rw [hP, ← sub_eq_add_neg]
  field_simp [hε.ne', hT0.ne', h1T.ne', show ζ ≠ 0 by linarith [le_max_right A 1],
    show ζ - A ≠ 0 by linarith [le_max_left A 1]]; ring
/-- **Erratum 2 Counterexample**: `1 / (ε T (1 - T^2))` (missing `^2` on `T`) mismatches the outer
pole by `1 / T` for `0 < T < 1` (ratio `2` at `ε = 1/2, T = 1/2`, and `4` in `(t, α)`). -/
theorem erratum2_tex_mismatch_counterexample :
    (∃ ε T : ℝ, 0 < ε ∧ 0 < T ∧ T < 1 ∧
      let Y_scale := ε * T * Real.sqrt (1 - T ^ 2)
      let U0_scale := (T * Real.sqrt (1 - T ^ 2) * Y_scale)⁻¹
      let tex_U_scale := (ε * T * (1 - T ^ 2))⁻¹
      let corrected_U_scale := (ε * T ^ 2 * (1 - T ^ 2))⁻¹
      U0_scale = corrected_U_scale ∧ U0_scale / tex_U_scale = 2 ∧ U0_scale ≠ tex_U_scale ∧
        (let t := ε * T; let α := ε⁻¹;
          (t ^ 2 * (1 - α ^ 2 * t ^ 2))⁻¹ / (t * (1 - α ^ 2 * t ^ 2))⁻¹ = 4 ∧
          (t ^ 2 * (1 - α ^ 2 * t ^ 2))⁻¹ ≠ (t * (1 - α ^ 2 * t ^ 2))⁻¹)) ∧
      ∀ {ε T : ℝ}, 0 < ε → 0 < T → T < 1 →
        (T * Real.sqrt (1 - T ^ 2) * (ε * T * Real.sqrt (1 - T ^ 2)))⁻¹ / (ε * T * (1 - T ^ 2))⁻¹ =
          T⁻¹ ∧ (T * Real.sqrt (1 - T ^ 2) * (ε * T * Real.sqrt (1 - T ^ 2)))⁻¹ ≠
          (ε * T * (1 - T ^ 2))⁻¹ := by
  have hden {ε T : ℝ} (hT0 : 0 < T) (hT1 : T < 1) : (T * Real.sqrt (1 - T ^ 2) *
      (ε * T * Real.sqrt (1 - T ^ 2)))⁻¹ = (ε * T ^ 2 * (1 - T ^ 2))⁻¹ := by
    rw [show T * Real.sqrt (1 - T ^ 2) * (ε * T * Real.sqrt (1 - T ^ 2)) =
      ε * T ^ 2 * Real.sqrt (1 - T ^ 2) ^ 2 by ring, Real.sq_sqrt (by nlinarith)]
  refine ⟨⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩, fun {ε T} hε hT0 hT1 ↦ ?_⟩
  · have h := hden (ε := 1 / 2) (T := 1 / 2) (by norm_num) (by norm_num)
    refine ⟨h, ?_, ?_, by norm_num, by norm_num⟩ <;> rw [h] <;> norm_num
  · have hr : (T * Real.sqrt (1 - T ^ 2) * (ε * T * Real.sqrt (1 - T ^ 2)))⁻¹ /
        (ε * T * (1 - T ^ 2))⁻¹ = T⁻¹ := by
      rw [hden hT0 hT1]; field_simp [hε.ne', hT0.ne', show (1 - T ^ 2 : ℝ) ≠ 0 by nlinarith]
    exact ⟨hr, fun heq ↦ absurd (inv_eq_one.mp (hr.symm.trans (heq.symm ▸ div_self (inv_ne_zero
      (mul_pos (mul_pos hε hT0) (show 0 < 1 - T ^ 2 by nlinarith)).ne')))) hT1.ne⟩

/-! ### 4. Approach to Blow-Up and Classical Similarity Reduction -/

/-- Double limit `(x, t) → (0, 1 / α)` with `t < 1 / α` (`α > 0`): the real-line leading-order
large-amplitude profile `α cos x / (1 - α t cos x)` (`= α * largeAmpU0 x (α * t)`) satisfies
`(α cos x / (1 - α t cos x)) / (α / (1 - α t + x^2 / 2)) → 1`. -/
theorem largeAmp_blowup_double_limit {α : ℝ} (hα : 0 < α) :
    Tendsto (fun p : ℝ × ℝ ↦
        (α * Real.cos p.1 / (1 - α * p.2 * Real.cos p.1)) / (α / (1 - α * p.2 + p.1 ^ 2 / 2)))
      (𝓝[univ ×ˢ Iio (1 / α)] (0, 1 / α)) (𝓝 1) := by
  let F : Filter (ℝ × ℝ) := 𝓝[univ ×ˢ Iio (1 / α)] (0, 1 / α)
  let N : ℝ × ℝ → ℝ := fun p ↦ (1 - α * p.2) + p.1 ^ 2 / 2
  let D : ℝ × ℝ → ℝ := fun p ↦ 1 - α * p.2 * Real.cos p.1
  have hcos_tend : Tendsto (fun p : ℝ × ℝ ↦ Real.cos p.1) F (𝓝 1) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.1) := Real.continuous_cos.comp continuous_fst
    have ht := hc.continuousAt (x := ((0 : ℝ), 1 / α)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := univ ×ˢ Iio (1 / α)))
    simpa only [Real.cos_zero] using ht
  have hrem_tend : Tendsto (fun p : ℝ × ℝ ↦ (N p - D p) / D p) F (𝓝 0) := by
    have hub : Tendsto (fun p : ℝ × ℝ ↦ (1 - Real.cos p.1) + (2 / 3 : ℝ) * π ^ 2 * |p.1|) F
        (𝓝 0) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ (1 - Real.cos p.1) + (2 / 3 : ℝ) * π ^ 2 * |p.1|) :=
        by fun_prop
      have ht := hc.continuousAt (x := ((0 : ℝ), 1 / α)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := univ ×ˢ Iio (1 / α)))
      simpa only [Real.cos_zero, sub_self, abs_zero, mul_zero, add_zero] using ht
    refine squeeze_zero_norm' ?_ hub
    have hU : {p : ℝ × ℝ | |p.1| < 1 ∧ 1 / (2 * α) < p.2} ∈ F :=
      nhdsWithin_le_nhds (((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨by simp, by
          have hhalf : (1 / (2 * α) : ℝ) = (1 / α) / 2 := by field_simp [hα.ne']
          rw [hhalf]; exact half_lt_self (one_div_pos.mpr hα)⟩)
    filter_upwards [self_mem_nhdsWithin, hU] with p hp hUp
    have ht_lt : p.2 < 1 / α := hp.2
    have h1αt : 0 < 1 - α * p.2 := by
      have hmul : α * p.2 < 1 := by
        simpa [mul_one_div, mul_inv_cancel₀ hα.ne'] using mul_lt_mul_of_pos_left ht_lt hα
      linarith
    have hαt_half : 1 / 2 < α * p.2 := by
      have hmul := mul_lt_mul_of_pos_left hUp.2 hα
      rw [show α * (1 / (2 * α)) = 1 / 2 by field_simp [hα.ne']] at hmul
      exact hmul
    have h1cos_nn : 0 ≤ 1 - Real.cos p.1 := sub_nonneg.mpr (Real.cos_le_one p.1)
    have hD_eq : D p = (1 - α * p.2) + α * p.2 * (1 - Real.cos p.1) := by dsimp [D]; ring
    have hD_ge1 : 1 - α * p.2 ≤ D p := by
      rw [hD_eq]; linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ α * p.2) h1cos_nn]
    have hD_pos : 0 < D p := h1αt.trans_le hD_ge1
    have hdiff : N p - D p =
        (1 - α * p.2) * (1 - Real.cos p.1) + (p.1 ^ 2 / 2 - (1 - Real.cos p.1)) := by
      dsimp [N, D]; ring
    have ht1 : |(1 - α * p.2) * (1 - Real.cos p.1)| / D p ≤ 1 - Real.cos p.1 := by
      rw [abs_of_nonneg (mul_nonneg h1αt.le h1cos_nn), div_le_iff₀ hD_pos, mul_comm]
      exact mul_le_mul_of_nonneg_left hD_ge1 h1cos_nn
    have ht2 : |p.1 ^ 2 / 2 - (1 - Real.cos p.1)| / D p ≤ (2 / 3 : ℝ) * π ^ 2 * |p.1| := by
      by_cases hx0 : p.1 = 0
      · simp [hx0]
      · have h1cos_ge : 2 / π ^ 2 * p.1 ^ 2 ≤ 1 - Real.cos p.1 := by
          linarith [Real.cos_le_one_sub_mul_cos_sq (x := p.1) (by linarith [hUp.1, Real.two_le_pi])]
        have hD_ge2 : p.1 ^ 2 / π ^ 2 ≤ D p := by
          rw [hD_eq]
          have hm : (1 / 2 : ℝ) * (2 / π ^ 2 * p.1 ^ 2) ≤ α * p.2 * (1 - Real.cos p.1) :=
            mul_le_mul hαt_half.le h1cos_ge (by positivity) (by linarith)
          have hm' : p.1 ^ 2 / π ^ 2 ≤ α * p.2 * (1 - Real.cos p.1) := by
            linarith [show (1 / 2 : ℝ) * (2 / π ^ 2 * p.1 ^ 2) = p.1 ^ 2 / π ^ 2 by ring]
          linarith
        have hquart : |p.1 ^ 2 / 2 - (1 - Real.cos p.1)| ≤ p.1 ^ 4 / 24 := by
          have hsin_sq : 1 - Real.cos p.1 = 2 * Real.sin (p.1 / 2) ^ 2 := by
            have hc2 := Real.cos_two_mul (p.1 / 2)
            rw [show 2 * (p.1 / 2) = p.1 by ring, Real.cos_sq'] at hc2
            linarith
          have hs1 := Real.abs_sin_le_abs (x := p.1 / 2)
          have hs2 := Real.abs_sub_sin_le (p.1 / 2)
          have habs_div : |p.1 / 2| = |p.1| / 2 := by
            rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
          have hsum : |p.1 / 2 + Real.sin (p.1 / 2)| ≤ |p.1| :=
            (abs_add_le _ _).trans (by rw [habs_div] at hs1 ⊢; linarith)
          rw [hsin_sq, show p.1 ^ 2 / 2 - 2 * Real.sin (p.1 / 2) ^ 2 =
              2 * (p.1 / 2 - Real.sin (p.1 / 2)) * (p.1 / 2 + Real.sin (p.1 / 2)) by ring,
            abs_mul, abs_mul, abs_of_nonneg zero_le_two, mul_assoc]
          have hprod : |p.1 / 2 - Real.sin (p.1 / 2)| * |p.1 / 2 + Real.sin (p.1 / 2)| ≤
              (|p.1 / 2| ^ 3 / 6) * |p.1| :=
            mul_le_mul hs2 hsum (abs_nonneg _) (by positivity)
          have hsimp : 2 * ((|p.1 / 2| ^ 3 / 6) * |p.1|) = p.1 ^ 4 / 24 := by
            have h4 : |p.1| ^ 4 = p.1 ^ 4 := by
              rw [show |p.1| ^ 4 = (|p.1| ^ 2) ^ 2 by ring, sq_abs]; ring
            rw [habs_div, div_pow]
            linear_combination (1 / 24 : ℝ) * h4
          linarith
        have hpos_sq : 0 < p.1 ^ 2 / π ^ 2 := div_pos (sq_pos_of_ne_zero hx0)
          (sq_pos_of_pos Real.pi_pos)
        calc |p.1 ^ 2 / 2 - (1 - Real.cos p.1)| / D p
            ≤ (p.1 ^ 4 / 24) / (p.1 ^ 2 / π ^ 2) :=
              div_le_div₀ (by positivity) hquart hpos_sq hD_ge2
          _ = (1 / 24 : ℝ) * π ^ 2 * p.1 ^ 2 := by
              field_simp [hx0, Real.pi_ne_zero]
          _ ≤ (2 / 3 : ℝ) * π ^ 2 * |p.1| := by
              have hsq_le : p.1 ^ 2 ≤ |p.1| := by
                rw [← sq_abs]; nlinarith [abs_nonneg p.1, hUp.1]
              nlinarith [sq_pos_of_pos Real.pi_pos, abs_nonneg p.1]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hD_pos, hdiff]
    exact ((div_le_div_of_nonneg_right (abs_add_le _ _) hD_pos.le).trans_eq
      (add_div _ _ _)).trans (add_le_add ht1 ht2)
  have hpos_ev : ∀ᶠ p : ℝ × ℝ in F, 0 < N p ∧ 0 < D p := by
    have h0 : {p : ℝ × ℝ | 0 < p.2} ∈ F :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_snd).mem_nhds
        (one_div_pos.mpr hα))
    filter_upwards [self_mem_nhdsWithin, h0] with p hp ht_pos
    have h1αt : 0 < 1 - α * p.2 := by
      have hmul : α * p.2 < 1 := by
        simpa [mul_one_div, mul_inv_cancel₀ hα.ne'] using mul_lt_mul_of_pos_left hp.2 hα
      linarith
    have hD_eq : D p = (1 - α * p.2) + α * p.2 * (1 - Real.cos p.1) := by dsimp [D]; ring
    exact ⟨by dsimp [N]; linarith [sq_nonneg p.1], by
      rw [hD_eq]
      linarith [mul_nonneg (mul_pos hα ht_pos).le (sub_nonneg.mpr (Real.cos_le_one p.1))]⟩
  have hND : Tendsto (fun p : ℝ × ℝ ↦ N p / D p) F (𝓝 1) :=
    (by simpa using hrem_tend.add (tendsto_const_nhds (x := (1 : ℝ))) :
      Tendsto (fun p : ℝ × ℝ ↦ (N p - D p) / D p + 1) F (𝓝 1)).congr'
      (hpos_ev.mono fun p hp ↦ by dsimp only; field_simp [hp.2.ne']; ring)
  exact (by simpa using hcos_tend.mul hND :
    Tendsto (fun p : ℝ × ℝ ↦ Real.cos p.1 * (N p / D p)) F (𝓝 1)).congr'
    (hpos_ev.mono fun p hp ↦ by
      dsimp only [N, D]
      have hN0 : 1 - α * p.2 + p.1 ^ 2 / 2 ≠ 0 := hp.1.ne'
      have hD0 : 1 - α * p.2 * Real.cos p.1 ≠ 0 := hp.2.ne'
      field_simp [hα.ne', hN0, hD0])

/-- Classical similarity reduction `u(x, t) = f(x / √(t_c - t)) / (t_c - t)` (`eq:largeampblowup`,
Section 5.1) for `t < t_c`: `u_t = u_{xx} + u^2` holds iff
`f(η) + (1 / 2) η f'(η) = f''(η) + f(η)^2` with `η = x / √(t_c - t)`. -/
theorem largeAmp_classical_similarity_iff {f : ℝ → ℝ} {x t t_c : ℝ} (ht : t < t_c)
    (hf1 : ∀ᶠ ξ in 𝓝 (x / Real.sqrt (t_c - t)), DifferentiableAt ℝ f ξ)
    (hf2 : DifferentiableAt ℝ (deriv f) (x / Real.sqrt (t_c - t))) :
    let u : ℝ → ℝ → ℝ := fun y s ↦ f (y / Real.sqrt (t_c - s)) / (t_c - s)
    let η : ℝ := x / Real.sqrt (t_c - t)
    deriv (u x) t = deriv (deriv (fun y ↦ u y t)) x + (u x t) ^ 2 ↔
      f η + (1 / 2 : ℝ) * η * deriv f η = deriv (deriv f) η + (f η) ^ 2 := by
  set τ : ℝ := t_c - t; have hτ : 0 < τ := sub_pos.mpr ht
  set η : ℝ := x / Real.sqrt τ; have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hsub : HasDerivAt (fun s : ℝ ↦ t_c - s) (-1) t :=
    ((hasDerivAt_const t t_c).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (t_c - s)) (-1 / (2 * Real.sqrt τ)) t :=
    ((Real.hasDerivAt_sqrt hτ.ne').comp t hsub).congr_deriv (by ring)
  have hg : HasDerivAt (fun s : ℝ ↦ x / Real.sqrt (t_c - s)) (η / (2 * τ)) t :=
    (((hasDerivAt_const t x).fun_div hsqrt (Real.sqrt_pos.mpr hτ).ne')).congr_deriv (by
      dsimp only [η]; field_simp [(Real.sqrt_pos.mpr hτ).ne', hτ.ne']; rw [hsq]; ring)
  have hf_comp : HasDerivAt (fun s ↦ f (x / Real.sqrt (t_c - s))) (deriv f η * (η / (2 * τ))) t :=
    hf1.self_of_nhds.hasDerivAt.comp t hg
  have hdt : deriv (fun s : ℝ ↦ f (x / Real.sqrt (t_c - s)) / (t_c - s)) t =
      (f η + (1 / 2 : ℝ) * η * deriv f η) / τ ^ 2 :=
    ((hf_comp.fun_div hsub hτ.ne').deriv).trans (by field_simp [hτ.ne']; ring)
  obtain ⟨_, hd2⟩ := deriv2_affine_div (F := f) (a := (Real.sqrt τ)⁻¹) (b := 0) (c := τ)
    (y := x) (y' := η) (by dsimp [η]; rw [div_eq_mul_inv, mul_comm, add_zero]) hf1 hf2
  have hxx : deriv (deriv (fun y : ℝ ↦ f (y / Real.sqrt τ) / τ)) x =
      deriv (deriv f) η / τ ^ 2 := by
    have hfun : (fun y : ℝ ↦ f (y / Real.sqrt τ) / τ) =
        fun y : ℝ ↦ f ((Real.sqrt τ)⁻¹ * y + 0) / τ :=
      funext fun y ↦ congrArg (fun w ↦ f w / τ) (by ring)
    rw [hfun, hd2, inv_pow, hsq]; field_simp [hτ.ne']
  dsimp only
  rw [hdt, hxx, show deriv (deriv f) η / τ ^ 2 + (f η / τ) ^ 2 =
      (deriv (deriv f) η + (f η) ^ 2) / τ ^ 2 by field_simp [hτ.ne'],
    div_left_inj₀ (pow_ne_zero 2 hτ.ne')]

end Papers.arxiv_2308_03452
