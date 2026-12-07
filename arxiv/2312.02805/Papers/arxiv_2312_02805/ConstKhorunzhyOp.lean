module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02805.WeightedResolventBounds

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Auxiliary Constant Khorunzhy Operator and All-`ℂ⁺` Lipschitz Estimates

Defines the constant-in-`x` Khorunzhy integral operator `constKhorunzhyOp` in `WeightedContSpace`
and establishes all-`ℂ⁺` Lipschitz continuity of both `khorunzhyOp` and `constKhorunzhyOp` on
pointwise-bounded elements, together with Bessel stability `norm_besselTransform_exp_sub_le`
and `μ_w`-integrability `integrable_constKhorunzhy_integrand`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.02805».constKhorunzhyOp`, `constKhorunzhyOp_apply`,
  `integrable_constKhorunzhy_integrand`.
* `Papers.«arxiv-2312.02805».norm_besselTransform_exp_sub_le`,
  `norm_khorunzhyOp_sub_le_of_pointwise_le`, `norm_constKhorunzhyOp_sub_le_of_pointwise_le`.

## Source correspondence

`main.tex` (`arXiv:2312.02805v1`), Section 4.1:
* Operator `F_z` (Eq. (4.32)) and its `x`-independent slice for `G_N` (Theorem 2.9 / Eq. (4.45)).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Real

namespace Papers.arxiv_2312_02805

private def IsConstKhorunzhyValid (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam : ℝ)
    (z : ℂ) : Prop :=
  0 < lam ∧ 0 < z.im ∧ (μ_w : Measure ℝ) (Set.Iio 0) = 0 ∧
    ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0) ∧
    ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f

private lemma constKhorunzhy_props {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam : ℝ} {z : ℂ} (hv : IsConstKhorunzhyValid f μ_w lam z) (φ : WeightedContSpace) :
    let K := Real.exp ((lam * ‖φ‖ ^ 2) / (2 * z.im) + lam * ‖φ‖) *
      ∫ v in Set.Ioi (0 : ℝ), (Real.sqrt v)⁻¹ * Real.exp (-(z.im / 2) * v)
    (∀ y : ℝ, ∀ u : ℝ≥0, ‖besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
      φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)‖ ≤ Real.sqrt (u : ℝ) * K) ∧
    Continuous (fun u : ℝ≥0 ↦ ∫ y, (Real.exp (-lam * degreeFn f μ_w y) : ℂ) *
      besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
        φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ) ∂(μ_w : Measure ℝ)) ∧
    (∀ u : ℝ≥0, Integrable (fun y ↦ (Real.exp (-lam * degreeFn f μ_w y) : ℂ) *
      besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
        φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)) (μ_w : Measure ℝ)) := by
  obtain ⟨hlam, hz, hμ, hf_cont, C_f, hCf, hf_bdd⟩ := hv
  let C_φ : ℝ := (lam * ‖φ‖ ^ 2) / (2 * z.im) + lam * ‖φ‖
  let K : ℝ := Real.exp C_φ * ∫ v in Set.Ioi (0 : ℝ),
    (Real.sqrt v)⁻¹ * Real.exp (-(z.im / 2) * v)
  let D : ℝ → ℝ := fun v ↦
    Real.exp C_φ * ((Real.sqrt v)⁻¹ * Real.exp (-(z.im / 2) * v))
  have hD_int : IntegrableOn D (Set.Ioi 0) :=
    (integral_inv_sqrt_exp_neg_le (half_pos hz)).1.const_mul (Real.exp C_φ)
  have hpt_dom (y u : ℝ) {v : ℝ} (hvpos : 0 < v) :
      ‖((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * z) * Complex.exp ((lam : ℂ) *
          φ (Real.toNNReal y, Real.toNNReal (v / lam)))‖ ≤ D v := by
    have hphi : ‖(lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))‖ ≤
        Real.sqrt lam * ‖φ‖ * Real.sqrt v + lam * ‖φ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
      have h1 := φ.norm_apply_le (Real.toNNReal y) (Real.toNNReal (v / lam))
      rw [Real.coe_toNNReal (v / lam) (div_nonneg hvpos.le hlam.le)] at h1
      have hrt : Real.sqrt (1 + v / lam) ≤ 1 + Real.sqrt (v / lam) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [add_sq, Real.sq_sqrt (by positivity)]
        nlinarith [Real.sqrt_nonneg (v / lam)]
      have hlam_rt : lam * Real.sqrt (v / lam) = Real.sqrt lam * Real.sqrt v := by
        rw [Real.sqrt_div hvpos.le]; have hne := (Real.sqrt_pos.mpr hlam).ne'
        field_simp [hne]; rw [Real.sq_sqrt hlam.le]
      calc _ ≤ lam * (‖φ‖ * (1 + Real.sqrt (v / lam))) :=
            mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) hlam.le
        _ = Real.sqrt lam * ‖φ‖ * Real.sqrt v + lam * ‖φ‖ := by
            rw [show lam * (‖φ‖ * (1 + Real.sqrt (v / lam))) =
              ‖φ‖ * (lam * Real.sqrt (v / lam)) + lam * ‖φ‖ by ring, hlam_rt]; ring
    have hsq_comp : -(z.im / 2) * v + Real.sqrt lam * ‖φ‖ * Real.sqrt v ≤
        (lam * ‖φ‖ ^ 2) / (2 * z.im) := by
      set s := Real.sqrt (z.im / 2)
      have hs_sq : s ^ 2 = z.im / 2 := Real.sq_sqrt (half_pos hz).le
      have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (half_pos hz)).ne'
      have h2 : 0 ≤ (s * Real.sqrt v - (Real.sqrt lam * ‖φ‖) / (2 * s)) ^ 2 := sq_nonneg _
      have hmul : 2 * (s * Real.sqrt v) * ((Real.sqrt lam * ‖φ‖) / (2 * s)) =
          Real.sqrt lam * ‖φ‖ * Real.sqrt v := by field_simp [hs_ne]
      have hsq2 : ((Real.sqrt lam * ‖φ‖) / (2 * s)) ^ 2 = (lam * ‖φ‖ ^ 2) / (2 * z.im) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hlam.le, hs_sq]; ring
      nlinarith [show (s * Real.sqrt v) ^ 2 = (z.im / 2) * v by
        rw [mul_pow, hs_sq, Real.sq_sqrt hvpos.le]]
    have hexp_le : -z.im * v + ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))).re ≤
        C_φ + -(z.im / 2) * v := by
      linarith [((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hphi]
    refine (norm_besselKernel_mul_le hz u v hvpos _).trans ?_
    rw [Complex.norm_exp, mul_assoc, ← Real.exp_add]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)).trans_eq
      (by dsimp [D]; rw [Real.exp_add]; ring)
  have hbj : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_int 1
  have hmeas (y u : ℝ) : AEStronglyMeasurable (fun v : ℝ ↦
      ((Real.besselJ 1 (2 * Real.sqrt (u * v)) / Real.sqrt v : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * z) * Complex.exp ((lam : ℂ) *
          φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (volume.restrict (Set.Ioi 0)) :=
    ((ContinuousOn.mul (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.div ((hbj.comp (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.mul continuous_id)))).continuousOn) (by fun_prop)
        fun v hv ↦ (Real.sqrt_pos.mpr hv).ne')) (by fun_prop))
      (Complex.continuous_exp.comp (continuous_const.mul (φ.continuous_toFun.comp
        (continuous_const.prodMk (continuous_real_toNNReal.comp
          (continuous_id.div_const lam)))))).continuousOn)).aestronglyMeasurable measurableSet_Ioi
  have hB_le (y : ℝ) (u : ℝ≥0) :
      ‖besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
        φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)‖ ≤ Real.sqrt (u : ℝ) * K := by
    dsimp [K]
    rw [besselTransform_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← integral_const_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hD_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ hpt_dom y (u : ℝ) hv))
      (Real.sqrt_nonneg _)
  have hB_joint : Continuous (fun q : ℝ × ℝ≥0 ↦ besselTransform z (fun v ↦ Complex.exp
      ((lam : ℂ) * φ (Real.toNNReal q.1, Real.toNNReal (v / lam)))) (q.2 : ℝ)) := by
    simp_rw [besselTransform_def]
    refine (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp continuous_snd))).mul
      (MeasureTheory.continuous_of_dominated (fun q ↦ hmeas q.1 (q.2 : ℝ))
        (fun q ↦ (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ hpt_dom q.1 (q.2 : ℝ) hv)
        hD_int ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
    exact ((Complex.continuous_ofReal.comp ((hbj.comp (continuous_const.mul
      (Real.continuous_sqrt.comp ((NNReal.continuous_coe.comp continuous_snd).mul
        continuous_const)))).div_const _)).mul continuous_const).mul
      (Complex.continuous_exp.comp (continuous_const.mul (φ.continuous_toFun.comp
        ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_const))))
  have hae : ∀ᵐ y ∂(μ_w : Measure ℝ), 0 ≤ y := ae_iff.mpr (by convert hμ using 2; ext y; simp)
  have hK_nn : 0 ≤ K :=
    mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ by positivity)
  have hout_int (u : ℝ≥0) : Integrable (fun y ↦ (Real.exp (-lam * degreeFn f μ_w y) : ℂ) *
      besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
        φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)) (μ_w : Measure ℝ) := by
    have hcont : Continuous (fun y : ℝ ↦ (Real.exp (-lam * degreeFn f μ_w (max 0 y)) : ℂ) *
        besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
          φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
        ((continuousOn_degreeFn hμ hf_cont hf_bdd).comp_continuous
          (continuous_const.max continuous_id) fun y ↦ le_max_left 0 y)))).mul
        (hB_joint.comp (continuous_id.prodMk continuous_const))
    refine Integrable.mono' (integrable_const (Real.sqrt (u : ℝ) * K))
      (hcont.aestronglyMeasurable.congr (hae.mono fun y hy ↦ by simp [max_eq_right hy])) ?_
    filter_upwards [hae] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp1 : Real.exp (-lam * degreeFn f μ_w y) ≤ 1 := Real.exp_le_one_iff.mpr (by
      nlinarith [degreeFn_nonneg hμ (fun _ _ hx hy' ↦ (hf_bdd hx hy').1) hy])
    exact (mul_le_mul hexp1 (hB_le y u) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hcont_u : Continuous (fun u : ℝ≥0 ↦ ∫ y, (Real.exp (-lam * degreeFn f μ_w y) : ℂ) *
      besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
        φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ) ∂(μ_w : Measure ℝ)) := by
    rw [continuous_iff_continuousAt]; intro u₀
    have hU : {u : ℝ≥0 | (u : ℝ) < (u₀ : ℝ) + 1} ∈ 𝓝 u₀ :=
      (isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds (by dsimp; linarith)
    refine MeasureTheory.continuousAt_of_dominated
      (Eventually.of_forall fun u ↦ (hout_int u).aestronglyMeasurable) ?_
      (integrable_const (Real.sqrt ((u₀ : ℝ) + 1) * K)) ?_
    · filter_upwards [hU] with u hu; filter_upwards [hae] with y hy
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp1 : Real.exp (-lam * degreeFn f μ_w y) ≤ 1 := Real.exp_le_one_iff.mpr (by
        nlinarith [degreeFn_nonneg hμ (fun _ _ hx hy' ↦ (hf_bdd hx hy').1) hy])
      exact (mul_le_mul hexp1 ((hB_le y u).trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt hu.le) hK_nn)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · filter_upwards [hae] with y _
      exact (continuous_const.mul (hB_joint.comp (continuous_const.prodMk continuous_id)))
        |>.continuousAt
  exact ⟨hB_le, hcont_u, hout_int⟩

/-- Constant-in-`x` Khorunzhy operator mapping
`φ ↦ ((x, u) ↦ 1 - ∫ e^{-λ d_f(y)} B_z(e^{λ φ})(u) dμ_w(y))` in `WeightedContSpace`. -/
def constKhorunzhyOp (f : ℝ → ℝ → ℝ) (μ_w : ProbabilityMeasure ℝ) (lam : ℝ) (z : ℂ)
    (φ : WeightedContSpace) : WeightedContSpace := by
  classical
  exact if hv : IsConstKhorunzhyValid f μ_w lam z then
    ⟨fun p ↦ 1 - ∫ y, (Real.exp (-lam * degreeFn f μ_w y) : ℂ) * besselTransform z
        (fun v ↦ Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))))
        (p.2 : ℝ) ∂(μ_w : Measure ℝ),
      continuous_const.sub ((constKhorunzhy_props hv φ).2.1.comp continuous_snd),
      by
        have hB_le := (constKhorunzhy_props hv φ).1
        obtain ⟨hlam, _, hμ, _, C_f, _, hf_bdd⟩ := hv
        set K := Real.exp ((lam * ‖φ‖ ^ 2) / (2 * z.im) + lam * ‖φ‖) *
          ∫ v in Set.Ioi (0 : ℝ), (Real.sqrt v)⁻¹ * Real.exp (-(z.im / 2) * v)
        have hK : 0 ≤ K := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ by positivity)
        refine ⟨1 + K, fun p ↦ ?_⟩
        have hae : ∀ᵐ y ∂(μ_w : Measure ℝ), 0 ≤ y :=
          ae_iff.mpr (by convert hμ using 2; ext y; simp)
        have hint_le : ‖∫ y, (Real.exp (-lam * degreeFn f μ_w y) : ℂ) * besselTransform z
            (fun v ↦ Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))))
            (p.2 : ℝ) ∂(μ_w : Measure ℝ)‖ ≤ Real.sqrt (p.2 : ℝ) * K := by
          refine (norm_integral_le_of_norm_le (integrable_const (Real.sqrt (p.2 : ℝ) * K))
            (hae.mono fun y hy ↦ ?_)).trans_eq (by simp)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hexp1 : Real.exp (-lam * degreeFn f μ_w y) ≤ 1 := Real.exp_le_one_iff.mpr (by
            nlinarith [degreeFn_nonneg hμ (fun _ _ hx hy' ↦ (hf_bdd hx hy').1) hy])
          exact (mul_le_mul hexp1 (hB_le y p.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hrt1 : (1 : ℝ) ≤ Real.sqrt (1 + (p.2 : ℝ)) :=
          Real.one_le_sqrt.mpr (by linarith [p.2.coe_nonneg])
        have hrtu : Real.sqrt (p.2 : ℝ) ≤ Real.sqrt (1 + (p.2 : ℝ)) :=
          Real.sqrt_le_sqrt (by linarith)
        have htri := norm_sub_le (1 : ℂ) (∫ y, (Real.exp (-lam * degreeFn f μ_w y) : ℂ) *
          besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
            φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (p.2 : ℝ) ∂(μ_w : Measure ℝ))
        have h1 : ‖(1 : ℂ)‖ ≤ 1 * Real.sqrt (1 + (p.2 : ℝ)) := by
          rw [norm_one, one_mul]; exact hrt1
        have h2 : ‖∫ y, (Real.exp (-lam * degreeFn f μ_w y) : ℂ) * besselTransform z
            (fun v ↦ Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))))
            (p.2 : ℝ) ∂(μ_w : Measure ℝ)‖ ≤ K * Real.sqrt (1 + (p.2 : ℝ)) :=
          hint_le.trans ((mul_le_mul_of_nonneg_right hrtu hK).trans_eq (mul_comm _ K))
        exact (htri.trans (add_le_add h1 h2)).trans_eq (by ring)⟩
  else 0

/-- Pointwise integral formula for `constKhorunzhyOp` on `ℝ≥0 × ℝ≥0`. -/
theorem constKhorunzhyOp_apply {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ} {lam C_f : ℝ}
    {z : ℂ} (hlam : 0 < lam) (hz : 0 < z.im) (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0)) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (φ : WeightedContSpace) (x u : ℝ≥0) :
    constKhorunzhyOp f μ_w lam z φ (x, u) =
      1 - ∫ y, (Real.exp (-lam * degreeFn f μ_w y) : ℂ) * besselTransform z
        (fun v ↦ Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))))
        (u : ℝ) ∂(μ_w : Measure ℝ) := by
  have hv : IsConstKhorunzhyValid f μ_w lam z := ⟨hlam, hz, hμ, hf_cont, C_f, hCf, hf_bdd⟩
  rw [constKhorunzhyOp]; split_ifs; rfl

/-- `μ_w`-integrability of the `constKhorunzhyOp` integrand for any `φ : WeightedContSpace`. -/
theorem integrable_constKhorunzhy_integrand {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam C_f : ℝ} {z : ℂ} (hlam : 0 < lam) (hz : 0 < z.im)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0)) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (φ : WeightedContSpace) (u : ℝ≥0) :
    Integrable (fun y ↦ (Real.exp (-lam * degreeFn f μ_w y) : ℂ) * besselTransform z
      (fun v ↦ Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))))
      (u : ℝ)) (μ_w : Measure ℝ) :=
  (constKhorunzhy_props ⟨hlam, hz, hμ, hf_cont, C_f, hCf, hf_bdd⟩ φ).2.2 u

private lemma integral_exp_neg_Ioi {α : ℝ} (hα : 0 < α) :
    ∫ v in Set.Ioi (0 : ℝ), Real.exp (-α * v) = α⁻¹ := by
  simpa [neg_mul] using Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hα

private lemma sqrt_one_add_div_le_sqrt_sum {lam v : ℝ} (hlam : 0 < lam) (hv : 0 ≤ v) :
    Real.sqrt (1 + v / lam) ≤ 1 + Real.sqrt v / Real.sqrt lam := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, div_pow, Real.sq_sqrt hv, Real.sq_sqrt hlam.le]
  nlinarith [div_nonneg (Real.sqrt_nonneg v) (Real.sqrt_nonneg lam)]

/-- Global all-`ℂ⁺` stability of `besselTransform` under weighted `WeightedContSpace`-type
perturbations bounded by `exp(λ R)`. -/
theorem norm_besselTransform_exp_sub_le {lam R : ℝ} {z : ℂ} (hlam : 0 < lam) (hz : 0 < z.im)
    {H₁ H₂ : ℝ → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hH₁_meas : AEStronglyMeasurable H₁ (volume.restrict (Set.Ioi 0)))
    (hH₂_meas : AEStronglyMeasurable H₂ (volume.restrict (Set.Ioi 0)))
    (hH₁_bnd : ∀ᵐ v ∂(volume.restrict (Set.Ioi 0)), ‖H₁ v‖ ≤ Real.exp (lam * R))
    (hH₂_bnd : ∀ᵐ v ∂(volume.restrict (Set.Ioi 0)), ‖H₂ v‖ ≤ Real.exp (lam * R))
    (hH_diff : ∀ᵐ v ∂(volume.restrict (Set.Ioi 0)),
      ‖H₁ v - H₂ v‖ ≤ lam * Real.exp (2 * lam * R) * (1 + Real.sqrt v / Real.sqrt lam) * δ)
    (u : ℝ≥0) :
    ‖besselTransform z H₁ (u : ℝ) - besselTransform z H₂ (u : ℝ)‖ ≤
      lam * Real.exp (2 * lam * R) * (3 / Real.sqrt z.im + (Real.sqrt lam)⁻¹ * z.im⁻¹) *
        δ * Real.sqrt (1 + (u : ℝ)) := by
  rw [besselTransform_sub_of_bdd hz hH₁_meas hH₂_meas hH₁_bnd hH₂_bnd (u : ℝ),
    besselTransform_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  set c : ℝ := lam * Real.exp (2 * lam * R) * δ
  have hc : 0 ≤ c := by positivity
  obtain ⟨hI1_int, hI1_le⟩ := integral_inv_sqrt_exp_neg_le hz
  have hI2_int : IntegrableOn (fun v : ℝ ↦ (Real.sqrt lam)⁻¹ * Real.exp (-z.im * v)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hz).const_mul (Real.sqrt lam)⁻¹
  have hI2_eq : ∫ v in Set.Ioi (0 : ℝ), (Real.sqrt lam)⁻¹ * Real.exp (-z.im * v) =
      (Real.sqrt lam)⁻¹ * z.im⁻¹ := by rw [integral_const_mul, integral_exp_neg_Ioi hz]
  have hpt : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖((Real.besselJ 1 (2 * Real.sqrt ((u : ℝ) * v)) / Real.sqrt v : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * z) * (H₁ v - H₂ v)‖ ≤
        c * ((Real.sqrt v)⁻¹ * Real.exp (-z.im * v) +
          (Real.sqrt lam)⁻¹ * Real.exp (-z.im * v)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hH_diff] with v hv hdiff
    have hvpos : 0 < v := hv
    have hmul : ((Real.sqrt v)⁻¹ * Real.exp (-z.im * v)) * (1 + Real.sqrt v / Real.sqrt lam) =
        (Real.sqrt v)⁻¹ * Real.exp (-z.im * v) + (Real.sqrt lam)⁻¹ * Real.exp (-z.im * v) := by
      have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'; field_simp [hsv]
    refine (norm_besselKernel_mul_le hz (u : ℝ) v hvpos (H₁ v - H₂ v)).trans
      ((mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq ?_)
    calc _ = c * (((Real.sqrt v)⁻¹ * Real.exp (-z.im * v)) * (1 + Real.sqrt v / Real.sqrt lam)) :=
          by dsimp [c]; ring
      _ = _ := by rw [hmul]
  have hint_norm := norm_integral_le_of_norm_le ((hI1_int.add hI2_int).const_mul c) hpt
  rw [integral_const_mul] at hint_norm
  have hadd_eq : ∫ v in Set.Ioi (0 : ℝ), ((fun v ↦ (Real.sqrt v)⁻¹ * Real.exp (-z.im * v)) +
      fun v ↦ (Real.sqrt lam)⁻¹ * Real.exp (-z.im * v)) v =
      (∫ v in Set.Ioi (0 : ℝ), (Real.sqrt v)⁻¹ * Real.exp (-z.im * v)) +
        (Real.sqrt lam)⁻¹ * z.im⁻¹ := by
    simpa only [Pi.add_apply] using (integral_add hI1_int hI2_int).trans (by rw [hI2_eq])
  rw [hadd_eq] at hint_norm
  have hsum_le : (∫ v in Set.Ioi (0 : ℝ), (Real.sqrt v)⁻¹ * Real.exp (-z.im * v)) +
      (Real.sqrt lam)⁻¹ * z.im⁻¹ ≤ 3 / Real.sqrt z.im + (Real.sqrt lam)⁻¹ * z.im⁻¹ := by linarith
  have hu_le : Real.sqrt (u : ℝ) ≤ Real.sqrt (1 + (u : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith [u.coe_nonneg])
  exact (mul_le_mul hu_le (hint_norm.trans (mul_le_mul_of_nonneg_left hsum_le hc))
    (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by dsimp [c]; ring)

private lemma norm_exp_phi_sub_exp_phi_le {lam R : ℝ} (hlam : 0 < lam)
    {φ₁ φ₂ : WeightedContSpace} (hφ₁ : ∀ p, ‖φ₁ p‖ ≤ R) (hφ₂ : ∀ p, ‖φ₂ p‖ ≤ R)
    (y : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    ‖Complex.exp ((lam : ℂ) * φ₁ (Real.toNNReal y, Real.toNNReal (v / lam))) -
      Complex.exp ((lam : ℂ) * φ₂ (Real.toNNReal y, Real.toNNReal (v / lam)))‖ ≤
      lam * Real.exp (2 * lam * R) * (1 + Real.sqrt v / Real.sqrt lam) * ‖φ₁ - φ₂‖ := by
  have hb (φ : WeightedContSpace) (hφ : ∀ p, ‖φ p‖ ≤ R) :
      ‖(lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))‖ ≤ lam * R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
    exact mul_le_mul_of_nonneg_left (hφ _) hlam.le
  refine (norm_exp_sub_exp_le _ _).trans ?_
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  have hpt := (φ₁ - φ₂).norm_apply_le (Real.toNNReal y) (Real.toNNReal (v / lam))
  rw [Real.coe_toNNReal _ (div_nonneg hv hlam.le)] at hpt
  have hrt := sqrt_one_add_div_le_sqrt_sum hlam hv
  calc _ ≤ (lam * (‖φ₁ - φ₂‖ * (1 + Real.sqrt v / Real.sqrt lam))) * Real.exp (2 * lam * R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hpt.trans (mul_le_mul_of_nonneg_left hrt
          (norm_nonneg _))) hlam.le)
          (Real.exp_le_exp.mpr (by linarith [hb φ₁ hφ₁, hb φ₂ hφ₂]))
          (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

private lemma norm_expDegree_bessel_phi_sub_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam R : ℝ} {z : ℂ} (hlam : 0 < lam) (hz : 0 < z.im)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_nn : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y)
    {φ₁ φ₂ : WeightedContSpace} (hφ₁ : ∀ p, ‖φ₁ p‖ ≤ R) (hφ₂ : ∀ p, ‖φ₂ p‖ ≤ R)
    {y : ℝ} (hy : 0 ≤ y) (u : ℝ≥0) :
    ‖(Real.exp (-lam * degreeFn f μ_w y) : ℂ) * (besselTransform z (fun v ↦ Complex.exp
        ((lam : ℂ) * φ₁ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ) -
      besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
        φ₂ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ))‖ ≤
      lam * Real.exp (2 * lam * R) * (3 / Real.sqrt z.im + (Real.sqrt lam)⁻¹ * z.im⁻¹) *
        ‖φ₁ - φ₂‖ * Real.sqrt (1 + (u : ℝ)) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (hφ₁ (0, 0))
  have hexp1 : ‖(Real.exp (-lam * degreeFn f μ_w y) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [degreeFn_nonneg hμ hf_nn hy]
  have hc (φ : WeightedContSpace) : Continuous fun v : ℝ ↦
      Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam))) :=
    Complex.continuous_exp.comp (continuous_const.mul (φ.continuous_toFun.comp
      (continuous_const.prodMk (continuous_real_toNNReal.comp (continuous_id.div_const lam)))))
  have hbd (φ : WeightedContSpace) (hφ : ∀ p, ‖φ p‖ ≤ R) :
      ∀ᵐ v ∂(volume.restrict (Set.Ioi 0)), ‖Complex.exp ((lam : ℂ) *
        φ (Real.toNNReal y, Real.toNNReal (v / lam)))‖ ≤ Real.exp (lam * R) :=
    Filter.Eventually.of_forall fun _ ↦ by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
        exact mul_le_mul_of_nonneg_left (hφ _) hlam.le))
  rw [norm_mul]
  exact (mul_le_mul hexp1 (norm_besselTransform_exp_sub_le hlam hz (norm_nonneg (φ₁ - φ₂))
    (hc φ₁).aestronglyMeasurable (hc φ₂).aestronglyMeasurable (hbd φ₁ hφ₁) (hbd φ₂ hφ₂)
    ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦
      norm_exp_phi_sub_exp_phi_le hlam hφ₁ hφ₂ y hv.le) u) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

private lemma integrable_kernel_mul_expDegree_bessel {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam C_f : ℝ} {z : ℂ} (hlam : 0 < lam) (hz : 0 < z.im)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0)) (hCf : 0 ≤ C_f)
    (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    (φ : WeightedContSpace) (x u : ℝ≥0) :
    Integrable (fun y : ℝ ↦ ((f (x : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
      besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
        φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)) (μ_w : Measure ℝ) := by
  have hae : ∀ᵐ y ∂(μ_w : Measure ℝ), 0 ≤ y := ae_iff.mpr (by convert hμ using 2; ext y; simp)
  have hbase := integrable_constKhorunzhy_integrand hlam hz hμ hf_cont hCf hf_bdd φ u
  have hmeas_f : AEStronglyMeasurable (fun y : ℝ ↦ (f (x : ℝ) y : ℂ)) (μ_w : Measure ℝ) :=
    (Complex.continuous_ofReal.comp (hf_cont.comp_continuous
      (continuous_const.prodMk (continuous_const.max continuous_id))
      fun y ↦ ⟨x.coe_nonneg, le_max_left 0 y⟩)).aestronglyMeasurable.congr
      (hae.mono fun y hy ↦ by simp [max_eq_right hy])
  have heq : (fun y : ℝ ↦ ((f (x : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) *
      besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
        φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)) =
      fun y ↦ (f (x : ℝ) y : ℂ) * ((Real.exp (-lam * degreeFn f μ_w y) : ℂ) *
        besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
          φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)) := by
    ext y; push_cast; ring
  rw [heq]
  refine Integrable.mono' (hbase.norm.const_mul C_f) (hmeas_f.mul hbase.aestronglyMeasurable) ?_
  filter_upwards [hae] with y hy
  change ‖(f (x : ℝ) y : ℂ) * ((Real.exp (-lam * degreeFn f μ_w y) : ℂ) * besselTransform z
    (fun v ↦ Complex.exp ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ))‖ ≤
    C_f * ‖(Real.exp (-lam * degreeFn f μ_w y) : ℂ) * besselTransform z (fun v ↦ Complex.exp
      ((lam : ℂ) * φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)‖
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf_bdd x.coe_nonneg hy).1]
  exact mul_le_mul_of_nonneg_right (hf_bdd x.coe_nonneg hy).2 (norm_nonneg _)

/-- Global all-`ℂ⁺` Lipschitz continuity of `khorunzhyOp` on pointwise-bounded elements. -/
theorem norm_khorunzhyOp_sub_le_of_pointwise_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam C_f R : ℝ} {z : ℂ} (hlam : 0 < lam) (hz : 0 < z.im)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hCf : 0 ≤ C_f) (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    {φ₁ φ₂ : WeightedContSpace} (hφ₁ : ∀ p, ‖φ₁ p‖ ≤ R) (hφ₂ : ∀ p, ‖φ₂ p‖ ≤ R) :
    ‖khorunzhyOp f μ_w lam z φ₁ - khorunzhyOp f μ_w lam z φ₂‖ ≤
      C_f * lam * Real.exp (2 * lam * R) * (3 / Real.sqrt z.im + (Real.sqrt lam)⁻¹ * z.im⁻¹) *
        ‖φ₁ - φ₂‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (hφ₁ (0, 0))
  have hK : 0 ≤ C_f * lam * Real.exp (2 * lam * R) *
      (3 / Real.sqrt z.im + (Real.sqrt lam)⁻¹ * z.im⁻¹) * ‖φ₁ - φ₂‖ := by positivity
  rw [WeightedContSpace.norm_le_iff hK]; rintro ⟨x, u⟩
  rw [WeightedContSpace.sub_apply, khorunzhyOp_apply hlam hz hμ hf_cont hCf hf_bdd φ₁ x u,
    khorunzhyOp_apply hlam hz hμ hf_cont hCf hf_bdd φ₂ x u, sub_sub_sub_cancel_left]
  have hae : ∀ᵐ y ∂(μ_w : Measure ℝ), 0 ≤ y := ae_iff.mpr (by convert hμ using 2; ext y; simp)
  rw [← integral_sub (integrable_kernel_mul_expDegree_bessel hlam hz hμ hf_cont hCf hf_bdd φ₂ x u)
    (integrable_kernel_mul_expDegree_bessel hlam hz hμ hf_cont hCf hf_bdd φ₁ x u)]
  refine (norm_integral_le_of_norm_le (integrable_const (C_f * lam * Real.exp (2 * lam * R) *
    (3 / Real.sqrt z.im + (Real.sqrt lam)⁻¹ * z.im⁻¹) * ‖φ₁ - φ₂‖ * Real.sqrt (1 + (u : ℝ))))
    (hae.mono fun y hy ↦ ?_)).trans_eq (by simp)
  let E (φ : WeightedContSpace) : ℂ := besselTransform z (fun v ↦ Complex.exp ((lam : ℂ) *
    φ (Real.toNNReal y, Real.toNNReal (v / lam)))) (u : ℝ)
  change ‖((f (x : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) * E φ₂ -
      ((f (x : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) * E φ₁‖ ≤ _
  rw [show ((f (x : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) * E φ₂ -
      ((f (x : ℝ) y * Real.exp (-lam * degreeFn f μ_w y) : ℝ) : ℂ) * E φ₁ =
      (f (x : ℝ) y : ℂ) * ((Real.exp (-lam * degreeFn f μ_w y) : ℂ) * (E φ₂ - E φ₁)) by
      push_cast; ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (hf_bdd x.coe_nonneg hy).1]
  have hb := norm_expDegree_bessel_phi_sub_le hlam hz hμ (fun _ _ hx hy' ↦ (hf_bdd hx hy').1)
    hφ₂ hφ₁ hy u
  rw [norm_sub_rev φ₂ φ₁] at hb
  exact (mul_le_mul (hf_bdd x.coe_nonneg hy).2 hb (norm_nonneg _) hCf).trans_eq (by ring)

/-- Global all-`ℂ⁺` Lipschitz continuity of `constKhorunzhyOp` on pointwise-bounded elements. -/
theorem norm_constKhorunzhyOp_sub_le_of_pointwise_le {f : ℝ → ℝ → ℝ} {μ_w : ProbabilityMeasure ℝ}
    {lam C_f R : ℝ} {z : ℂ} (hlam : 0 < lam) (hz : 0 < z.im)
    (hμ : (μ_w : Measure ℝ) (Set.Iio 0) = 0)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hCf : 0 ≤ C_f) (hf_bdd : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ f x y ∧ f x y ≤ C_f)
    {φ₁ φ₂ : WeightedContSpace} (hφ₁ : ∀ p, ‖φ₁ p‖ ≤ R) (hφ₂ : ∀ p, ‖φ₂ p‖ ≤ R) :
    ‖constKhorunzhyOp f μ_w lam z φ₁ - constKhorunzhyOp f μ_w lam z φ₂‖ ≤
      lam * Real.exp (2 * lam * R) * (3 / Real.sqrt z.im + (Real.sqrt lam)⁻¹ * z.im⁻¹) *
        ‖φ₁ - φ₂‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (hφ₁ (0, 0))
  have hK : 0 ≤ lam * Real.exp (2 * lam * R) *
      (3 / Real.sqrt z.im + (Real.sqrt lam)⁻¹ * z.im⁻¹) * ‖φ₁ - φ₂‖ := by positivity
  rw [WeightedContSpace.norm_le_iff hK]; rintro ⟨x, u⟩
  rw [WeightedContSpace.sub_apply, constKhorunzhyOp_apply hlam hz hμ hf_cont hCf hf_bdd φ₁ x u,
    constKhorunzhyOp_apply hlam hz hμ hf_cont hCf hf_bdd φ₂ x u, sub_sub_sub_cancel_left]
  have hae : ∀ᵐ y ∂(μ_w : Measure ℝ), 0 ≤ y := ae_iff.mpr (by convert hμ using 2; ext y; simp)
  rw [← integral_sub (integrable_constKhorunzhy_integrand hlam hz hμ hf_cont hCf hf_bdd φ₂ u)
    (integrable_constKhorunzhy_integrand hlam hz hμ hf_cont hCf hf_bdd φ₁ u)]
  refine (norm_integral_le_of_norm_le (integrable_const (lam * Real.exp (2 * lam * R) *
    (3 / Real.sqrt z.im + (Real.sqrt lam)⁻¹ * z.im⁻¹) * ‖φ₁ - φ₂‖ * Real.sqrt (1 + (u : ℝ))))
    (hae.mono fun y hy ↦ ?_)).trans_eq (by simp)
  rw [← mul_sub]
  have hb := norm_expDegree_bessel_phi_sub_le hlam hz hμ (fun _ _ hx hy' ↦ (hf_bdd hx hy').1)
    hφ₂ hφ₁ hy u
  rwa [norm_sub_rev φ₂ φ₁] at hb

end Papers.arxiv_2312_02805

end
