module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher and William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617v1, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy3AlphaConv
public import Papers.arxiv_2309_13617.Cauchy3BProfile
public import Papers.arxiv_2309_13617.Cauchy3BModal

import Papers.arxiv_2309_13617.Cauchy3BLimitOps
import Papers.arxiv_2309_13617.Cauchy3BConvEst
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Problem 3b: `α → 1⁻` DAE and Penalized Frozen Newton Convergence (`2309.13617`)

Formalizes Theorem 3.2 (`thm:convfrozenNewtonplus regbyalpha`, `fracCauchy.tex:1262–1272`) under
the intended fractional regularisation limit `α(δ) → 1⁻` for Kaltenbacher and Rundell
(`arXiv:2309.13617v1`), building on `Cauchy3BConvEst`:
1. `thm_regbyalpha_dae_conv`: modal + Wronskian DAE convergence in `H¹(0, L) × L²(0, L)` on strict
   substrips `[0, L] × [0, l_hi]` (`0 < l_hi < lbar`), combining `tendsto_modalDiffSeries_C1`,
   `wronskian_dae_identity_A`, and `wronskianDAE_H1L2_L2coeff_uniform_bound`.
2. `thm_convfrozenNewtonplus_regbyalpha`: coupled noisy frozen-Newton convergence on
   `State3Alpha L lbar s` as `δ → 0⁺` and `α(δ) → 1⁻`, combining
   `exists_isJointRangeInvariantOn_ftilAlphaOp_around`, `thm_regbyalpha_dae_conv`,
   `tendsto_ftilAlphaLinCLM_opNorm`, `ker_ftilAlphaLimitLinCLM_inf_ker_penaltyOp3Alpha_eq_bot`,
   and `tendsto_smul_penalizedNormalEquiv_symm_uniform`.

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

/-! ### 4. Modal + Wronskian DAE Convergence (`α → 1⁻`) -/

private lemma hasDerivAt_pt2_left_conv (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ pt2 t y) e1Plane x :=
  (((hasDerivAt_id x).smul_const e1Plane).add_const (y • e2Plane)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ pt2_eq_add_smul t y) |>.congr_deriv (one_smul ℝ e1Plane)

private lemma hasDerivAt_pt2_right_conv (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ pt2 x t) e2Plane y :=
  (((hasDerivAt_id y).smul_const e2Plane).const_add (x • e1Plane)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ pt2_eq_add_smul x t) |>.congr_deriv (one_smul ℝ e2Plane)

private lemma contDiff1_fderiv_continuous {U : Plane2 → ℝ} (hU : ContDiff ℝ 1 U) (v : Plane2) :
    Continuous (fun p : Plane2 ↦ fderiv ℝ U p v) :=
  (hU.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma contDiff1_hasDerivAt_x {U : Plane2 → ℝ} (hU : ContDiff ℝ 1 U) (x y : ℝ) :
    HasDerivAt (fun t ↦ U (pt2 t y)) (fderiv ℝ U (pt2 x y) e1Plane) x :=
  (hU.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_pt2_left_conv x y)

private lemma contDiff1_hasDerivAt_y {U : Plane2 → ℝ} (hU : ContDiff ℝ 1 U) (x y : ℝ) :
    HasDerivAt (fun t ↦ U (pt2 x t)) (fderiv ℝ U (pt2 x y) e2Plane) y :=
  (hU.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_pt2_right_conv x y)

private lemma contDiff2_fderiv2_continuous {U : Plane2 → ℝ} (hU : ContDiff ℝ 2 U)
    (v w : Plane2) :
    Continuous (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ U q v) p w) :=
  (((hU.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
    contDiff_const).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma contDiff2_hasDerivAt_fderiv_y {U : Plane2 → ℝ} (hU : ContDiff ℝ 2 U)
    (v : Plane2) (x y : ℝ) :
    HasDerivAt (fun t ↦ fderiv ℝ U (pt2 x t) v)
      (fderiv ℝ (fun q ↦ fderiv ℝ U q v) (pt2 x y) e2Plane) y :=
  (((hU.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
    contDiff_const).differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_pt2_right_conv x y)

private lemma memLp_contOn_mul_conv2 {L : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ Icc 0 L, |f x| ≤ M)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 L))) :
    MemLp (fun x ↦ f x * g x) 2 (volume.restrict (Ioo 0 L)) := by
  refine (hg.norm.const_mul M).of_le_mul
    (((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      hg.aestronglyMeasurable) (c := 1) ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun x hx ↦ ?_
  rw [one_mul, Real.norm_eq_abs, abs_mul,
    Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg _)), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hf_bd x (Ioo_subset_Icc_self hx)) (abs_nonneg _)

private lemma norm_toLp_const_conv2 {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C) :
    ‖(memLp_const C (μ := volume.restrict (Ioo 0 L)) (p := 2)).toLp (fun _ ↦ C)‖ =
      √L * C := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hne0 : volume.restrict (Ioo 0 L) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]; linarith
  rw [MeasureTheory.Lp.norm_toLp, MeasureTheory.eLpNorm_const _ (by norm_num) hne0,
    Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_mul,
    Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC, ENNReal.toReal_ofReal hC, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hL.le, Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, one_div]
  ring

private lemma norm_toLp_cont_le_sqrt_conv {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 L))) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ x ∈ Ioo 0 L, |f x| ≤ M) :
    ‖hf.toLp f‖ ≤ √L * M := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  calc ‖hf.toLp f‖ ≤ ‖(memLp_const M (μ := volume.restrict (Ioo 0 L)) (p := 2)).toLp _‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [hf.coeFn_toLp,
          (memLp_const M (μ := volume.restrict (Ioo 0 L)) (p := 2)).coeFn_toLp,
          ae_restrict_mem measurableSet_Ioo] with x hx hc hx_mem
        rw [hx, hc, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM]
        exact hle x hx_mem
    _ = √L * M := norm_toLp_const_conv2 hL hM

private lemma norm_toLp_mul_L2_le_conv {L : ℝ} {f : ℝ → ℝ} (_hf : ContinuousOn f (Icc 0 L))
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ Icc 0 L, |f x| ≤ M) (g : IntervalL2 L)
    (hfg : MemLp (fun x ↦ f x * g x) 2 (volume.restrict (Ioo 0 L))) :
    ‖hfg.toLp (fun x ↦ f x * g x)‖ ≤ M * ‖g‖ := by
  have h1 := Lp.norm_le_add_of_ae_norm_le (f := hfg.toLp _) (g := g) (h := (0 : IntervalL2 L))
    hM zero_le_one (by
      filter_upwards [hfg.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L)),
        ae_restrict_mem measurableSet_Ioo] with x hx hz hx_mem
      rw [hx, hz, Pi.zero_apply, norm_zero, mul_zero, add_zero, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hf_bd x (Ioo_subset_Icc_self hx_mem)) (abs_nonneg _))
  simpa only [norm_zero, mul_zero, add_zero] using h1

private lemma norm_gradient_le_h1 {L : ℝ} (u : IntervalH1 L) :
    ‖TauCeti.W1p.gradient u‖ ≤ ‖u‖ := by
  have hsq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hle : ‖TauCeti.W1p.gradient u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    linarith [sq_nonneg ‖TauCeti.W1p.value u‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

private lemma convex_combo_mem_Ioo {a b y₁ y₂ θ : ℝ} (hy₁ : y₁ ∈ Ioo a b) (hy₂ : y₂ ∈ Ioo a b)
    (hθ : θ ∈ Icc 0 1) : y₁ + θ * (y₂ - y₁) ∈ Ioo a b := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · simpa only [zero_mul, add_zero] using hy₁
  · have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
    have hlow : 0 < (1 - θ) * (y₁ - a) + θ * (y₂ - a) :=
      add_pos_of_nonneg_of_pos (mul_nonneg h1θ (sub_pos.mpr hy₁.1).le)
        (mul_pos hθ_pos (sub_pos.mpr hy₂.1))
    have hhi : 0 < (1 - θ) * (b - y₁) + θ * (b - y₂) :=
      add_pos_of_nonneg_of_pos (mul_nonneg h1θ (sub_pos.mpr hy₁.2).le)
        (mul_pos hθ_pos (sub_pos.mpr hy₂.2))
    constructor <;> linarith

private lemma parametric_intervalIntegral_bound {L l_hi : ℝ} (_hl_hi : 0 < l_hi)
    {F : Plane2 → ℝ} (hFc : Continuous F) {M : ℝ} (_hM : 0 ≤ M)
    (hF_bd : ∀ q ∈ Icc 0 L ×ˢ Icc 0 l_hi, |F (pt2 q.1 q.2)| ≤ M)
    (ℓ_d ℓ_a : IntervalH1 L) (hL : 0 < L)
    (hℓ_d_in : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL ℓ_d ⟨x, hx⟩ ∈ Ioo 0 l_hi)
    (hℓ_a_in : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL ℓ_a ⟨x, hx⟩ ∈ Ioo 0 l_hi) :
    let fn : ℝ → ℝ := fun x ↦ ∫ θ in (0 : ℝ)..1,
      F (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ_d (projIcc 0 L hL.le x) +
        θ * (TauCeti.W1p.intervalRepresentativeL hL ℓ_a (projIcc 0 L hL.le x) -
          TauCeti.W1p.intervalRepresentativeL hL ℓ_d (projIcc 0 L hL.le x))))
    Continuous fn ∧ ∀ x ∈ Icc 0 L, |fn x| ≤ M := by
  intro fn
  let ℓ_d_fn : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL ℓ_d (projIcc 0 L hL.le x)
  let ℓ_a_fn : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL ℓ_a (projIcc 0 L hL.le x)
  have hd_cont : Continuous ℓ_d_fn :=
    (TauCeti.W1p.intervalRepresentativeL hL ℓ_d).continuous.comp continuous_projIcc
  have ha_cont : Continuous ℓ_a_fn :=
    (TauCeti.W1p.intervalRepresentativeL hL ℓ_a).continuous.comp continuous_projIcc
  have hmap_cont : Continuous (fun p : ℝ × ℝ ↦
      F (pt2 p.1 (ℓ_d_fn p.1 + p.2 * (ℓ_a_fn p.1 - ℓ_d_fn p.1)))) := by
    have hy_cont : Continuous (fun p : ℝ × ℝ ↦
        ℓ_d_fn p.1 + p.2 * (ℓ_a_fn p.1 - ℓ_d_fn p.1)) :=
      (hd_cont.comp continuous_fst).add
        (continuous_snd.mul ((ha_cont.comp continuous_fst).sub (hd_cont.comp continuous_fst)))
    have hpt_cont : Continuous (fun p : ℝ × ℝ ↦
        pt2 p.1 (ℓ_d_fn p.1 + p.2 * (ℓ_a_fn p.1 - ℓ_d_fn p.1))) :=
      ((continuous_fst.smul continuous_const).add (hy_cont.smul continuous_const)).congr fun p ↦
        (pt2_eq_add_smul p.1 _).symm
    exact hFc.comp hpt_cont
  refine ⟨intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hmap_cont 0 1,
    fun x hx ↦ ?_⟩
  have hd_in : ℓ_d_fn x ∈ Ioo 0 l_hi := by
    simpa only [ℓ_d_fn, projIcc_of_mem hL.le hx] using hℓ_d_in x hx
  have ha_in : ℓ_a_fn x ∈ Ioo 0 l_hi := by
    simpa only [ℓ_a_fn, projIcc_of_mem hL.le hx] using hℓ_a_in x hx
  have hint_g : IntervalIntegrable (fun θ : ℝ ↦
      F (pt2 x (ℓ_d_fn x + θ * (ℓ_a_fn x - ℓ_d_fn x)))) volume 0 1 :=
    (hmap_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have h1 := intervalIntegral.norm_integral_le_integral_norm (zero_le_one : (0 : ℝ) ≤ 1)
    (f := fun θ : ℝ ↦ F (pt2 x (ℓ_d_fn x + θ * (ℓ_a_fn x - ℓ_d_fn x)))) (μ := volume)
  rw [Real.norm_eq_abs] at h1
  have h2 := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) hint_g.norm
    (intervalIntegrable_const (c := M)) fun θ hθ ↦ by
      rw [Real.norm_eq_abs]
      have hy_in := convex_combo_mem_Ioo hd_in ha_in hθ
      exact hF_bd (x, ℓ_d_fn x + θ * (ℓ_a_fn x - ℓ_d_fn x)) ⟨hx, Ioo_subset_Icc_self hy_in⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h2
  exact h1.trans h2

private lemma dae_modal_derivs_match {L lbar l_hi α₀ α : ℝ} (hL : 0 < L) (hl_hi : 0 < l_hi)
    (hl_lt : l_hi < lbar) (hα₀ : α₀ ∈ Ioo 0 1) (hα : α ∈ Ico α₀ 1)
    {U_d U_a : Plane2 → ℝ} (hU_d : ContDiff ℝ 2 U_d) (hU_a : ContDiff ℝ 1 U_a) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ ↦
      (dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c k|))
    (hmodal : ∀ x ∈ Ioo 0 L, ∀ y ∈ Ioo 0 l_hi,
      U_a (pt2 x y) - U_d (pt2 x y) = modalDiffSeries L lbar α c x y)
    {x y : ℝ} (hx : x ∈ Ioo 0 L) (hy : y ∈ Ioo 0 l_hi) :
    (fderiv ℝ U_a (pt2 x y) e1Plane - fderiv ℝ U_d (pt2 x y) e1Plane =
        modalDiffDerivXSeries L lbar α c x y) ∧
      (fderiv ℝ U_a (pt2 x y) e2Plane - fderiv ℝ U_d (pt2 x y) e2Plane =
        modalDiffDerivYSeries L lbar α c x y) := by
  have hmod_deriv := (tendsto_modalDiffSeries_C1 hL hl_hi hl_lt hα₀.1 hα₀.2 hc).1 hα
  have hUd1 : ContDiff ℝ 1 U_d := hU_d.of_le (by norm_num)
  refine ⟨?_, ?_⟩
  · have hda := (contDiff1_hasDerivAt_x hU_a x y).fun_sub (contDiff1_hasDerivAt_x hUd1 x y)
    have hdm := hmod_deriv.1 x y (Ioo_subset_Icc_self hy)
    have hev : (fun t ↦ U_a (pt2 t y) - U_d (pt2 t y)) =ᶠ[𝓝 x]
        (fun t ↦ modalDiffSeries L lbar α c t y) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦ hmodal t ht y hy
    exact (hda.congr_of_eventuallyEq hev.symm).unique hdm
  · have hda := (contDiff1_hasDerivAt_y hU_a x y).fun_sub (contDiff1_hasDerivAt_y hUd1 x y)
    have hdm := hmod_deriv.2 x y ⟨by linarith [hy.1], hy.2⟩
    have hev : (fun τ ↦ U_a (pt2 x τ) - U_d (pt2 x τ)) =ᶠ[𝓝 y]
        (fun τ ↦ modalDiffSeries L lbar α c x τ) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun τ hτ ↦ hmodal x hx τ hτ
    exact (hda.congr_of_eventuallyEq hev.symm).unique hdm

/-- Modal + Wronskian DAE convergence `‖ℓ^α - ℓ^†‖_{H¹} + ‖γ̃^α - γ̃^†‖_{L²} → 0` as `α → 1⁻`
on a strict substrip `[0, L] × [0, l_hi]` (`0 < l_hi < lbar`) (`fracCauchy.tex:1218–1259`). -/
theorem thm_regbyalpha_dae_conv {L lbar l_hi α₀ : ℝ} (hL : 0 < L) (hl_hi : 0 < l_hi)
    (hl_lt : l_hi < lbar) (hα₀ : α₀ ∈ Ioo 0 1)
    {U₁_d U₂_d : Plane2 → ℝ} (hU₁_d : ContDiff ℝ 2 U₁_d) (hU₂_d : ContDiff ℝ 2 U₂_d)
    (ℓ_d : IntervalH1 L) (gam_d : IntervalL2 L)
    (hℓ_d_in : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL ℓ_d ⟨x, hx⟩ ∈ Ioo 0 l_hi)
    (hBd₁ : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      paperI (fun s y ↦ U₁_d (pt2 s y))
        (fun s y ↦ fderiv ℝ U₁_d (pt2 s y) e2Plane)
        (fun s y ↦ fderiv ℝ U₁_d (pt2 s y) e1Plane)
        (TauCeti.W1p.gradient ℓ_d) gam_d x
        (TauCeti.W1p.intervalRepresentativeL hL ℓ_d (projIcc 0 L hL.le x)) = 0)
    (hBd₂ : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      paperI (fun s y ↦ U₂_d (pt2 s y))
        (fun s y ↦ fderiv ℝ U₂_d (pt2 s y) e2Plane)
        (fun s y ↦ fderiv ℝ U₂_d (pt2 s y) e1Plane)
        (TauCeti.W1p.gradient ℓ_d) gam_d x
        (TauCeti.W1p.intervalRepresentativeL hL ℓ_d (projIcc 0 L hL.le x)) = 0)
    (hW_ne : ∀ x ∈ Icc 0 L,
      fderiv ℝ U₁_d (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ_d
          (projIcc 0 L hL.le x))) e1Plane *
        U₂_d (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ_d
          (projIcc 0 L hL.le x))) -
      fderiv ℝ U₂_d (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ_d
          (projIcc 0 L hL.le x))) e1Plane *
        U₁_d (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ_d
          (projIcc 0 L hL.le x))) ≠ 0)
    {U₁_a U₂_a : ℝ → Plane2 → ℝ}
    (hU₁_a : ∀ ⦃α : ℝ⦄, α ∈ Ico α₀ 1 → ContDiff ℝ 1 (U₁_a α))
    (hU₂_a : ∀ ⦃α : ℝ⦄, α ∈ Ico α₀ 1 → ContDiff ℝ 1 (U₂_a α))
    (ℓ_a : ℝ → IntervalH1 L) (gam_a : ℝ → IntervalL2 L)
    (hℓ_a_in : ∀ ⦃α : ℝ⦄, α ∈ Ico α₀ 1 → ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (ℓ_a α) ⟨x, hx⟩ ∈ Ioo 0 l_hi)
    (hℓ_a_0 : ∀ ⦃α : ℝ⦄, α ∈ Ico α₀ 1 →
      TauCeti.W1p.intervalRepresentativeL hL (ℓ_a α) ⟨0, left_mem_Icc.mpr hL.le⟩ =
        TauCeti.W1p.intervalRepresentativeL hL ℓ_d ⟨0, left_mem_Icc.mpr hL.le⟩)
    {M_lg : ℝ} (h_lg_bd : ∀ ⦃α : ℝ⦄, α ∈ Ico α₀ 1 → ‖ℓ_a α‖ ≤ M_lg ∧ ‖gam_a α‖ ≤ M_lg)
    (hBa₁ : ∀ ⦃α : ℝ⦄, α ∈ Ico α₀ 1 → ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      paperI (fun s y ↦ U₁_a α (pt2 s y))
        (fun s y ↦ fderiv ℝ (U₁_a α) (pt2 s y) e2Plane)
        (fun s y ↦ fderiv ℝ (U₁_a α) (pt2 s y) e1Plane)
        (TauCeti.W1p.gradient (ℓ_a α)) (gam_a α) x
        (TauCeti.W1p.intervalRepresentativeL hL (ℓ_a α) (projIcc 0 L hL.le x)) = 0)
    (hBa₂ : ∀ ⦃α : ℝ⦄, α ∈ Ico α₀ 1 → ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      paperI (fun s y ↦ U₂_a α (pt2 s y))
        (fun s y ↦ fderiv ℝ (U₂_a α) (pt2 s y) e2Plane)
        (fun s y ↦ fderiv ℝ (U₂_a α) (pt2 s y) e1Plane)
        (TauCeti.W1p.gradient (ℓ_a α)) (gam_a α) x
        (TauCeti.W1p.intervalRepresentativeL hL (ℓ_a α) (projIcc 0 L hL.le x)) = 0)
    {c₁ c₂ : ℕ → ℝ}
    (hc₁ : Summable (fun k : ℕ ↦
      (dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c₁ k|))
    (hc₂ : Summable (fun k : ℕ ↦
      (dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c₂ k|))
    (hmodal₁ : ∀ ⦃α : ℝ⦄, α ∈ Ico α₀ 1 → ∀ x ∈ Ioo 0 L, ∀ y ∈ Ioo 0 l_hi,
      U₁_a α (pt2 x y) - U₁_d (pt2 x y) = modalDiffSeries L lbar α c₁ x y)
    (hmodal₂ : ∀ ⦃α : ℝ⦄, α ∈ Ico α₀ 1 → ∀ x ∈ Ioo 0 L, ∀ y ∈ Ioo 0 l_hi,
      U₂_a α (pt2 x y) - U₂_d (pt2 x y) = modalDiffSeries L lbar α c₂ x y) :
    Tendsto (fun α ↦ ‖ℓ_a α - ℓ_d‖ + ‖gam_a α - gam_d‖) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
  have hMlg_nn : 0 ≤ M_lg :=
    (norm_nonneg (ℓ_a α₀)).trans (h_lg_bd (left_mem_Ico.mpr hα₀.2)).1
  let ℓ_d_fn : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL ℓ_d (projIcc 0 L hL.le x)
  let p_d : ℝ → Plane2 := fun x ↦ pt2 x (ℓ_d_fn x)
  have hp_d_cont : Continuous p_d := continuous_graph_pt2 hL ℓ_d
  let U₁_on : ℝ → ℝ := fun x ↦ U₁_d (p_d x)
  let U₂_on : ℝ → ℝ := fun x ↦ U₂_d (p_d x)
  let Ux₁_on : ℝ → ℝ := fun x ↦ fderiv ℝ U₁_d (p_d x) e1Plane
  let Ux₂_on : ℝ → ℝ := fun x ↦ fderiv ℝ U₂_d (p_d x) e1Plane
  let W_on : ℝ → ℝ := fun x ↦ Ux₁_on x * U₂_on x - Ux₂_on x * U₁_on x
  let D_on : ℝ → ℝ := fun x ↦ U₁_on x ^ 2 + U₂_on x ^ 2
  have hUd1_1 : ContDiff ℝ 1 U₁_d := hU₁_d.of_le (by norm_num)
  have hUd2_1 : ContDiff ℝ 1 U₂_d := hU₂_d.of_le (by norm_num)
  have hU₁_c : Continuous U₁_on := hU₁_d.continuous.comp hp_d_cont
  have hU₂_c : Continuous U₂_on := hU₂_d.continuous.comp hp_d_cont
  have hUx₁_c : Continuous Ux₁_on := (contDiff1_fderiv_continuous hUd1_1 e1Plane).comp hp_d_cont
  have hUx₂_c : Continuous Ux₂_on := (contDiff1_fderiv_continuous hUd2_1 e1Plane).comp hp_d_cont
  have hW_c : Continuous W_on := (hUx₁_c.mul hU₂_c).sub (hUx₂_c.mul hU₁_c)
  have hD_c : Continuous D_on := (hU₁_c.pow 2).add (hU₂_c.pow 2)
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hU₁_c.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hU₂_c.continuousOn
  obtain ⟨Mx₁, hMx₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hUx₁_c.continuousOn
  obtain ⟨Mx₂, hMx₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hUx₂_c.continuousOn
  let M_U : ℝ := max (max (max M₁ M₂) (max Mx₁ Mx₂)) 0
  have hMU_nn : 0 ≤ M_U := le_max_right _ _
  have hU_bd : ∀ x ∈ Icc 0 L,
      |U₁_on x| ≤ M_U ∧ |U₂_on x| ≤ M_U ∧ |Ux₁_on x| ≤ M_U ∧ |Ux₂_on x| ≤ M_U := fun x hx ↦ by
    have b1 : |U₁_on x| ≤ M₁ := by simpa only [Real.norm_eq_abs] using hM₁ x hx
    have b2 : |U₂_on x| ≤ M₂ := by simpa only [Real.norm_eq_abs] using hM₂ x hx
    have b3 : |Ux₁_on x| ≤ Mx₁ := by simpa only [Real.norm_eq_abs] using hMx₁ x hx
    have b4 : |Ux₂_on x| ≤ Mx₂ := by simpa only [Real.norm_eq_abs] using hMx₂ x hx
    exact ⟨b1.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
      b2.trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
      b3.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))),
      b4.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  obtain ⟨x_W, hx_W, hmin_W⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hW_c.continuousOn.abs
  let c_W : ℝ := |W_on x_W|
  have hcW : 0 < c_W := abs_pos.mpr (hW_ne x_W hx_W)
  have hD_pos : ∀ x ∈ Icc 0 L, 0 < D_on x := fun x hx ↦ by
    by_contra hle
    push Not at hle
    have hsq1 : U₁_on x ^ 2 = 0 := by nlinarith [sq_nonneg (U₁_on x), sq_nonneg (U₂_on x)]
    have hsq2 : U₂_on x ^ 2 = 0 := by nlinarith [sq_nonneg (U₁_on x), sq_nonneg (U₂_on x)]
    have h1 : U₁_on x = 0 := sq_eq_zero_iff.mp hsq1
    have h2 : U₂_on x = 0 := sq_eq_zero_iff.mp hsq2
    have hW0 : W_on x = 0 := by dsimp only [W_on]; rw [h1, h2, mul_zero, mul_zero, sub_self]
    exact hW_ne x hx hW0
  obtain ⟨x_D, hx_D, hmin_D⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hD_c.continuousOn
  let c_D : ℝ := D_on x_D
  have hcD : 0 < c_D := hD_pos x_D hx_D
  have hW_prop : ∀ x ∈ Icc 0 L, W_on x = Ux₁_on x * U₂_on x - Ux₂_on x * U₁_on x ∧
      c_W ≤ |W_on x| ∧ c_D ≤ D_on x :=
    fun x hx ↦ ⟨rfl, hmin_W hx, hmin_D hx⟩
  let K_box : Set (ℝ × ℝ) := Icc 0 L ×ˢ Icc 0 l_hi
  have hK_box : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  have hpt_pair : Continuous (fun q : ℝ × ℝ ↦ pt2 q.1 q.2) :=
    ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)).congr
      fun q ↦ (pt2_eq_add_smul q.1 q.2).symm
  have hUy1_c : Continuous (fun p : Plane2 ↦ fderiv ℝ U₁_d p e2Plane) :=
    contDiff1_fderiv_continuous hUd1_1 e2Plane
  have hUy2_c : Continuous (fun p : Plane2 ↦ fderiv ℝ U₂_d p e2Plane) :=
    contDiff1_fderiv_continuous hUd2_1 e2Plane
  have hUyy1_c : Continuous (fun p : Plane2 ↦
      fderiv ℝ (fun q ↦ fderiv ℝ U₁_d q e2Plane) p e2Plane) :=
    contDiff2_fderiv2_continuous hU₁_d e2Plane e2Plane
  have hUyy2_c : Continuous (fun p : Plane2 ↦
      fderiv ℝ (fun q ↦ fderiv ℝ U₂_d q e2Plane) p e2Plane) :=
    contDiff2_fderiv2_continuous hU₂_d e2Plane e2Plane
  have hUxy1_c : Continuous (fun p : Plane2 ↦
      fderiv ℝ (fun q ↦ fderiv ℝ U₁_d q e1Plane) p e2Plane) :=
    contDiff2_fderiv2_continuous hU₁_d e1Plane e2Plane
  have hUxy2_c : Continuous (fun p : Plane2 ↦
      fderiv ℝ (fun q ↦ fderiv ℝ U₂_d q e1Plane) p e2Plane) :=
    contDiff2_fderiv2_continuous hU₂_d e1Plane e2Plane
  obtain ⟨My1, hMy1⟩ := hK_box.exists_bound_of_continuousOn (hUy1_c.comp hpt_pair).continuousOn
  obtain ⟨My2, hMy2⟩ := hK_box.exists_bound_of_continuousOn (hUy2_c.comp hpt_pair).continuousOn
  obtain ⟨Myy1, hMyy1⟩ := hK_box.exists_bound_of_continuousOn (hUyy1_c.comp hpt_pair).continuousOn
  obtain ⟨Myy2, hMyy2⟩ := hK_box.exists_bound_of_continuousOn (hUyy2_c.comp hpt_pair).continuousOn
  obtain ⟨Mxy1, hMxy1⟩ := hK_box.exists_bound_of_continuousOn (hUxy1_c.comp hpt_pair).continuousOn
  obtain ⟨Mxy2, hMxy2⟩ := hK_box.exists_bound_of_continuousOn (hUxy2_c.comp hpt_pair).continuousOn
  let M_D2 : ℝ := max (max (max My1 My2) (max Myy1 Myy2)) (max (max Mxy1 Mxy2) 0)
  have hMD2_nn : 0 ≤ M_D2 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMy1_bd : ∀ q ∈ K_box, |fderiv ℝ U₁_d (pt2 q.1 q.2) e2Plane| ≤ M_D2 := fun q hq ↦ by
    have h := hMy1 q hq
    dsimp only [Function.comp_def] at h
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hMy2_bd : ∀ q ∈ K_box, |fderiv ℝ U₂_d (pt2 q.1 q.2) e2Plane| ≤ M_D2 := fun q hq ↦ by
    have h := hMy2 q hq
    dsimp only [Function.comp_def] at h
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hMyy1_bd : ∀ q ∈ K_box,
      |fderiv ℝ (fun p ↦ fderiv ℝ U₁_d p e2Plane) (pt2 q.1 q.2) e2Plane| ≤ M_D2 := fun q hq ↦ by
    have h := hMyy1 q hq
    dsimp only [Function.comp_def] at h
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hMyy2_bd : ∀ q ∈ K_box,
      |fderiv ℝ (fun p ↦ fderiv ℝ U₂_d p e2Plane) (pt2 q.1 q.2) e2Plane| ≤ M_D2 := fun q hq ↦ by
    have h := hMyy2 q hq
    dsimp only [Function.comp_def] at h
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hMxy1_bd : ∀ q ∈ K_box,
      |fderiv ℝ (fun p ↦ fderiv ℝ U₁_d p e1Plane) (pt2 q.1 q.2) e2Plane| ≤ M_D2 := fun q hq ↦ by
    have h := hMxy1 q hq
    dsimp only [Function.comp_def] at h
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hMxy2_bd : ∀ q ∈ K_box,
      |fderiv ℝ (fun p ↦ fderiv ℝ U₂_d p e1Plane) (pt2 q.1 q.2) e2Plane| ≤ M_D2 := fun q hq ↦ by
    have h := hMxy2 q hq
    dsimp only [Function.comp_def] at h
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  let M_d : ℝ := M_D2 * (√L + 2 * M_lg)
  have hMd_nn : 0 ≤ M_d := by positivity
  obtain ⟨C_dae, hC_dae, hDAE_est⟩ :=
    wronskianDAE_H1L2_L2coeff_uniform_bound hL hcW hcD hMU_nn hMd_nn
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  let δ_m : ℝ := η / (4 * C_dae * (√L + 2 * M_lg + 1))
  have hδm_pos : 0 < δ_m := by positivity
  obtain ⟨α₁₁, hα₁₁, hmod₁_est⟩ :=
    (tendsto_modalDiffSeries_C1 hL hl_hi hl_lt hα₀.1 hα₀.2 hc₁).2 δ_m hδm_pos
  obtain ⟨α₁₂, hα₁₂, hmod₂_est⟩ :=
    (tendsto_modalDiffSeries_C1 hL hl_hi hl_lt hα₀.1 hα₀.2 hc₂).2 δ_m hδm_pos
  let α₁ : ℝ := max α₁₁ α₁₂
  have hα₁_lo : α₀ ≤ α₁ := le_trans hα₁₁.1 (le_max_left _ _)
  have hα₁_lt : α₁ < 1 := max_lt hα₁₁.2 hα₁₂.2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨1 - α₁, sub_pos.mpr hα₁_lt, fun {α} hdist hlt ↦ ?_⟩
  have hα_ge₁ : α₁ ≤ α := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hdist; linarith
  have hα_mem : α ∈ Ico α₀ 1 := ⟨hα₁_lo.trans hα_ge₁, hlt⟩
  have hα_11 : α ∈ Ico α₁₁ 1 := ⟨(le_max_left _ _).trans hα_ge₁, hlt⟩
  have hα_12 : α ∈ Ico α₁₂ 1 := ⟨(le_max_right _ _).trans hα_ge₁, hlt⟩
  have hUa₁ := hU₁_a hα_mem
  have hUa₂ := hU₂_a hα_mem
  have hlg_a := h_lg_bd hα_mem
  let ℓ_a_fn : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hL (ℓ_a α) (projIcc 0 L hL.le x)
  have h_diff_ℓ : TauCeti.W1p.intervalRepresentativeL hL (ℓ_a α - ℓ_d)
      ⟨0, left_mem_Icc.mpr hL.le⟩ = 0 := by
    rw [map_sub, ContinuousMap.coe_sub, Pi.sub_apply, hℓ_a_0 hα_mem, sub_self]
  let make_d : (Plane2 → ℝ) → ℝ → ℝ := fun U_d x ↦ ∫ θ in (0 : ℝ)..1,
    paperI
      (fun s y ↦ fderiv ℝ U_d (pt2 s y) e2Plane)
      (fun s y ↦ fderiv ℝ (fun q ↦ fderiv ℝ U_d q e2Plane) (pt2 s y) e2Plane)
      (fun s y ↦ fderiv ℝ (fun q ↦ fderiv ℝ U_d q e1Plane) (pt2 s y) e2Plane)
      (TauCeti.W1p.gradient (ℓ_a α)) (gam_a α) x
      (ℓ_d_fn x + θ * (ℓ_a_fn x - ℓ_d_fn x))
  have h_d_prep : ∀ {U_d : Plane2 → ℝ} (hUd : ContDiff ℝ 2 U_d),
      (∀ q ∈ K_box, |fderiv ℝ U_d (pt2 q.1 q.2) e2Plane| ≤ M_D2) →
      (∀ q ∈ K_box, |fderiv ℝ (fun p ↦ fderiv ℝ U_d p e2Plane) (pt2 q.1 q.2) e2Plane| ≤ M_D2) →
      (∀ q ∈ K_box, |fderiv ℝ (fun p ↦ fderiv ℝ U_d p e1Plane) (pt2 q.1 q.2) e2Plane| ≤ M_D2) →
      ∃ hd : MemLp (make_d U_d) 2 (volume.restrict (Ioo 0 L)), ‖hd.toLp (make_d U_d)‖ ≤ M_d :=
    fun {U_d} hUd hby hbyy hbxy ↦ by
      have h1 : ContDiff ℝ 1 U_d := hUd.of_le (by norm_num)
      obtain ⟨hIyy_c, hIyy_bd⟩ := parametric_intervalIntegral_bound hl_hi
        (contDiff2_fderiv2_continuous hUd e2Plane e2Plane) hMD2_nn hbyy ℓ_d (ℓ_a α) hL
        hℓ_d_in (hℓ_a_in hα_mem)
      obtain ⟨hIxy_c, hIxy_bd⟩ := parametric_intervalIntegral_bound hl_hi
        (contDiff2_fderiv2_continuous hUd e1Plane e2Plane) hMD2_nn hbxy ℓ_d (ℓ_a α) hL
        hℓ_d_in (hℓ_a_in hα_mem)
      obtain ⟨hIy_c, hIy_bd⟩ := parametric_intervalIntegral_bound hl_hi
        (contDiff1_fderiv_continuous h1 e2Plane) hMD2_nn hby ℓ_d (ℓ_a α) hL
        hℓ_d_in (hℓ_a_in hα_mem)
      let Iyy : ℝ → ℝ := fun x ↦ ∫ θ in (0 : ℝ)..1,
        fderiv ℝ (fun q ↦ fderiv ℝ U_d q e2Plane)
          (pt2 x (ℓ_d_fn x + θ * (ℓ_a_fn x - ℓ_d_fn x))) e2Plane
      let Ixy : ℝ → ℝ := fun x ↦ ∫ θ in (0 : ℝ)..1,
        fderiv ℝ (fun q ↦ fderiv ℝ U_d q e1Plane)
          (pt2 x (ℓ_d_fn x + θ * (ℓ_a_fn x - ℓ_d_fn x))) e2Plane
      let Iy : ℝ → ℝ := fun x ↦ ∫ θ in (0 : ℝ)..1,
        fderiv ℝ U_d (pt2 x (ℓ_d_fn x + θ * (ℓ_a_fn x - ℓ_d_fn x))) e2Plane
      have hsplit_eq : make_d U_d =
          fun x ↦ Iyy x - TauCeti.W1p.gradient (ℓ_a α) x * Ixy x + gam_a α x * Iy x := by
        ext x
        have hcyy : Continuous (fun θ : ℝ ↦ fderiv ℝ (fun q ↦ fderiv ℝ U_d q e2Plane)
            (pt2 x (ℓ_d_fn x + θ * (ℓ_a_fn x - ℓ_d_fn x))) e2Plane) :=
          (contDiff2_fderiv2_continuous hUd e2Plane e2Plane).comp
            ((continuous_pt2_right x).comp
              (continuous_const.add (continuous_id.mul continuous_const)))
        have hcxy : Continuous (fun θ : ℝ ↦ fderiv ℝ (fun q ↦ fderiv ℝ U_d q e1Plane)
            (pt2 x (ℓ_d_fn x + θ * (ℓ_a_fn x - ℓ_d_fn x))) e2Plane) :=
          (contDiff2_fderiv2_continuous hUd e1Plane e2Plane).comp
            ((continuous_pt2_right x).comp
              (continuous_const.add (continuous_id.mul continuous_const)))
        have hcy : Continuous (fun θ : ℝ ↦ fderiv ℝ U_d
            (pt2 x (ℓ_d_fn x + θ * (ℓ_a_fn x - ℓ_d_fn x))) e2Plane) :=
          (contDiff1_fderiv_continuous h1 e2Plane).comp
            ((continuous_pt2_right x).comp
              (continuous_const.add (continuous_id.mul continuous_const)))
        have iyy := hcyy.intervalIntegrable (μ := volume) 0 1
        have ixy := hcxy.intervalIntegrable (μ := volume) 0 1
        have iy := hcy.intervalIntegrable (μ := volume) 0 1
        dsimp only [make_d, Iyy, Ixy, Iy]
        simp_rw [paperI_def]
        rw [intervalIntegral.integral_add (iyy.sub (ixy.const_mul _)) (iy.const_mul _),
          intervalIntegral.integral_sub iyy (ixy.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hm0 : MemLp Iyy 2 (volume.restrict (Ioo 0 L)) :=
        hIyy_c.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
          Ioo_subset_Icc_self 2
      have hm1 : MemLp (fun x ↦ Ixy x * TauCeti.W1p.gradient (ℓ_a α) x) 2
          (volume.restrict (Ioo 0 L)) :=
        memLp_contOn_mul_conv2 hIxy_c.continuousOn hMD2_nn hIxy_bd
          (Lp.memLp (TauCeti.W1p.gradient (ℓ_a α)))
      have hm2 : MemLp (fun x ↦ Iy x * gam_a α x) 2 (volume.restrict (Ioo 0 L)) :=
        memLp_contOn_mul_conv2 hIy_c.continuousOn hMD2_nn hIy_bd (Lp.memLp (gam_a α))
      have hd_mem : MemLp (make_d U_d) 2 (volume.restrict (Ioo 0 L)) := by
        rw [hsplit_eq]
        exact (hm0.sub (hm1.ae_eq (Eventually.of_forall fun x ↦ by ring))).add
          (hm2.ae_eq (Eventually.of_forall fun x ↦ by ring))
      refine ⟨hd_mem, ?_⟩
      have h0_bd : ‖hm0.toLp Iyy‖ ≤ √L * M_D2 :=
        norm_toLp_cont_le_sqrt_conv hL hm0 hMD2_nn fun x hx ↦ hIyy_bd x (Ioo_subset_Icc_self hx)
      have h1_bd : ‖hm1.toLp _‖ ≤ M_D2 * M_lg :=
        (norm_toLp_mul_L2_le_conv hIxy_c.continuousOn hMD2_nn hIxy_bd _ hm1).trans
          (mul_le_mul_of_nonneg_left ((norm_gradient_le_h1 (ℓ_a α)).trans hlg_a.1) hMD2_nn)
      have h2_bd : ‖hm2.toLp _‖ ≤ M_D2 * M_lg :=
        (norm_toLp_mul_L2_le_conv hIy_c.continuousOn hMD2_nn hIy_bd _ hm2).trans
          (mul_le_mul_of_nonneg_left hlg_a.2 hMD2_nn)
      have h_lp_eq : hd_mem.toLp (make_d U_d) =
          hm0.toLp Iyy - hm1.toLp _ + hm2.toLp _ := Lp.ext (by
        filter_upwards [hd_mem.coeFn_toLp,
          Lp.coeFn_add (hm0.toLp Iyy - hm1.toLp _) (hm2.toLp _),
          Lp.coeFn_sub (hm0.toLp Iyy) (hm1.toLp _),
          hm0.coeFn_toLp, hm1.coeFn_toLp, hm2.coeFn_toLp] with x ha hb hc h0 h1' h2'
        rw [ha, hb, Pi.add_apply, hc, Pi.sub_apply, h0, h1', h2', hsplit_eq]
        ring)
      rw [h_lp_eq]
      calc ‖hm0.toLp Iyy - hm1.toLp _ + hm2.toLp _‖
          ≤ ‖hm0.toLp Iyy‖ + ‖hm1.toLp _‖ + ‖hm2.toLp _‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ √L * M_D2 + M_D2 * M_lg + M_D2 * M_lg := add_le_add (add_le_add h0_bd h1_bd) h2_bd
        _ = M_d := by dsimp only [M_d]; ring
  obtain ⟨hd₁, hd₁_norm⟩ := h_d_prep hU₁_d hMy1_bd hMyy1_bd hMxy1_bd
  obtain ⟨hd₂, hd₂_norm⟩ := h_d_prep hU₂_d hMy2_bd hMyy2_bd hMxy2_bd
  let make_b : (Plane2 → ℝ) → (Plane2 → ℝ) → ℝ → ℝ := fun U_a U_d x ↦
    -paperI (fun s y ↦ U_a (pt2 s y) - U_d (pt2 s y))
      (fun s y ↦ fderiv ℝ U_a (pt2 s y) e2Plane - fderiv ℝ U_d (pt2 s y) e2Plane)
      (fun s y ↦ fderiv ℝ U_a (pt2 s y) e1Plane - fderiv ℝ U_d (pt2 s y) e1Plane)
      (TauCeti.W1p.gradient (ℓ_a α)) (gam_a α) x (ℓ_a_fn x)
  have h_b_prep : ∀ {U_a U_d : Plane2 → ℝ} (hUa : ContDiff ℝ 1 U_a) (hUd : ContDiff ℝ 2 U_d)
      {c : ℕ → ℝ}
      (hc : Summable (fun k : ℕ ↦
        (dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c k|))
      (hmod : ∀ x ∈ Ioo 0 L, ∀ y ∈ Ioo 0 l_hi,
        U_a (pt2 x y) - U_d (pt2 x y) = modalDiffSeries L lbar α c x y)
      (hmod_bd : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 l_hi,
        |modalDiffSeries L lbar α c x y| < δ_m ∧
        |modalDiffDerivXSeries L lbar α c x y| < δ_m ∧
        |modalDiffDerivYSeries L lbar α c x y| < δ_m),
      ∃ hb : MemLp (make_b U_a U_d) 2 (volume.restrict (Ioo 0 L)),
        ‖hb.toLp (make_b U_a U_d)‖ ≤ δ_m * (√L + 2 * M_lg) :=
    fun {U_a U_d} hUa hUd {c} hc hmod hmod_bd ↦ by
      have hUd1 : ContDiff ℝ 1 U_d := hUd.of_le (by norm_num)
      have hp_a_cont : Continuous (fun x ↦ pt2 x (ℓ_a_fn x)) := continuous_graph_pt2 hL (ℓ_a α)
      let f_val : ℝ → ℝ := fun x ↦ U_a (pt2 x (ℓ_a_fn x)) - U_d (pt2 x (ℓ_a_fn x))
      let f_dx : ℝ → ℝ := fun x ↦
        fderiv ℝ U_a (pt2 x (ℓ_a_fn x)) e1Plane - fderiv ℝ U_d (pt2 x (ℓ_a_fn x)) e1Plane
      let f_dy : ℝ → ℝ := fun x ↦
        fderiv ℝ U_a (pt2 x (ℓ_a_fn x)) e2Plane - fderiv ℝ U_d (pt2 x (ℓ_a_fn x)) e2Plane
      have hfval_c : Continuous f_val :=
        (hUa.continuous.comp hp_a_cont).sub (hUd.continuous.comp hp_a_cont)
      have hfdx_c : Continuous f_dx :=
        ((contDiff1_fderiv_continuous hUa e1Plane).comp hp_a_cont).sub
          ((contDiff1_fderiv_continuous hUd1 e1Plane).comp hp_a_cont)
      have hfdy_c : Continuous f_dy :=
        ((contDiff1_fderiv_continuous hUa e2Plane).comp hp_a_cont).sub
          ((contDiff1_fderiv_continuous hUd1 e2Plane).comp hp_a_cont)
      have hIoo_bd : ∀ x ∈ Ioo 0 L,
          |f_val x| ≤ δ_m ∧ |f_dx x| ≤ δ_m ∧ |f_dy x| ≤ δ_m := fun x hx ↦ by
        have hx_Icc := Ioo_subset_Icc_self hx
        have hy_in : ℓ_a_fn x ∈ Ioo 0 l_hi := by
          simpa only [ℓ_a_fn, projIcc_of_mem hL.le hx_Icc] using hℓ_a_in hα_mem x hx_Icc
        have hd_m := dae_modal_derivs_match hL hl_hi hl_lt hα₀ hα_mem hUd hUa hc hmod hx hy_in
        have hmb := hmod_bd x hx_Icc (ℓ_a_fn x) (Ioo_subset_Icc_self hy_in)
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [f_val]; rw [hmod x hx _ hy_in]; exact hmb.1.le
        · dsimp only [f_dx]; rw [hd_m.1]; exact hmb.2.1.le
        · dsimp only [f_dy]; rw [hd_m.2]; exact hmb.2.2.le
      have hIcc_bd : ∀ x ∈ Icc 0 L, |f_dx x| ≤ δ_m ∧ |f_val x| ≤ δ_m := fun x hx ↦ by
        have hmem_cl : x ∈ closure (Ioo 0 L) := (closure_Ioo hL.ne).symm ▸ hx
        have hlim : Tendsto (fun t ↦ |f_dx t|) (nhdsWithin x (Ioo 0 L)) (𝓝 |f_dx x|) :=
          (hfdx_c.abs.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun t ↦ |f_val t|) (nhdsWithin x (Ioo 0 L)) (𝓝 |f_val x|) :=
          (hfval_c.abs.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have : (nhdsWithin x (Ioo 0 L)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
        exact ⟨le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ (hIoo_bd t ht).2.1),
          le_of_tendsto hlim2 (eventually_nhdsWithin_of_forall fun t ht ↦ (hIoo_bd t ht).1)⟩
      have hm0 : MemLp (fun x ↦ -f_dy x) 2 (volume.restrict (Ioo 0 L)) :=
        hfdy_c.neg.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
          Ioo_subset_Icc_self 2
      have hm1 : MemLp (fun x ↦ f_dx x * TauCeti.W1p.gradient (ℓ_a α) x) 2
          (volume.restrict (Ioo 0 L)) :=
        memLp_contOn_mul_conv2 hfdx_c.continuousOn hδm_pos.le (fun x hx ↦ (hIcc_bd x hx).1)
          (Lp.memLp (TauCeti.W1p.gradient (ℓ_a α)))
      have hm2 : MemLp (fun x ↦ f_val x * gam_a α x) 2 (volume.restrict (Ioo 0 L)) :=
        memLp_contOn_mul_conv2 hfval_c.continuousOn hδm_pos.le (fun x hx ↦ (hIcc_bd x hx).2)
          (Lp.memLp (gam_a α))
      have hsplit_b : make_b U_a U_d =
          fun x ↦ -f_dy x + f_dx x * TauCeti.W1p.gradient (ℓ_a α) x - f_val x * gam_a α x := by
        ext x; dsimp only [make_b, f_dy, f_dx, f_val]; rw [paperI_def]; ring
      have hb_mem : MemLp (make_b U_a U_d) 2 (volume.restrict (Ioo 0 L)) := by
        rw [hsplit_b]; exact (hm0.add hm1).sub hm2
      refine ⟨hb_mem, ?_⟩
      have h0_bd : ‖hm0.toLp _‖ ≤ √L * δ_m :=
        norm_toLp_cont_le_sqrt_conv hL hm0 hδm_pos.le fun x hx ↦ by
          rw [abs_neg]; exact (hIoo_bd x hx).2.2
      have h1_bd : ‖hm1.toLp _‖ ≤ δ_m * M_lg :=
        (norm_toLp_mul_L2_le_conv hfdx_c.continuousOn hδm_pos.le (fun x hx ↦ (hIcc_bd x hx).1)
          _ hm1).trans (mul_le_mul_of_nonneg_left ((norm_gradient_le_h1 (ℓ_a α)).trans hlg_a.1)
            hδm_pos.le)
      have h2_bd : ‖hm2.toLp _‖ ≤ δ_m * M_lg :=
        (norm_toLp_mul_L2_le_conv hfval_c.continuousOn hδm_pos.le (fun x hx ↦ (hIcc_bd x hx).2)
          _ hm2).trans (mul_le_mul_of_nonneg_left hlg_a.2 hδm_pos.le)
      have h_lp_eq : hb_mem.toLp (make_b U_a U_d) = hm0.toLp _ + hm1.toLp _ - hm2.toLp _ :=
        Lp.ext (by
          filter_upwards [hb_mem.coeFn_toLp,
            Lp.coeFn_sub (hm0.toLp _ + hm1.toLp _) (hm2.toLp _),
            Lp.coeFn_add (hm0.toLp _) (hm1.toLp _),
            hm0.coeFn_toLp, hm1.coeFn_toLp, hm2.coeFn_toLp] with x ha hb hc h0 h1' h2'
          rw [ha, hb, Pi.sub_apply, hc, Pi.add_apply, h0, h1', h2', hsplit_b])
      rw [h_lp_eq]
      calc ‖hm0.toLp _ + hm1.toLp _ - hm2.toLp _‖
          ≤ ‖hm0.toLp _‖ + ‖hm1.toLp _‖ + ‖hm2.toLp _‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ √L * δ_m + δ_m * M_lg + δ_m * M_lg := add_le_add (add_le_add h0_bd h1_bd) h2_bd
        _ = δ_m * (√L + 2 * M_lg) := by ring
  obtain ⟨hb₁, hb₁_norm⟩ := h_b_prep hUa₁ hU₁_d hc₁ (hmodal₁ hα_mem) (hmod₁_est hα_11)
  obtain ⟨hb₂, hb₂_norm⟩ := h_b_prep hUa₂ hU₂_d hc₂ (hmodal₂ hα_mem) (hmod₂_est hα_12)
  have hdae_ae : ∀ {U_a U_d : Plane2 → ℝ} (hUd : ContDiff ℝ 2 U_d)
      (hBa : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
        paperI (fun s y ↦ U_a (pt2 s y))
          (fun s y ↦ fderiv ℝ U_a (pt2 s y) e2Plane)
          (fun s y ↦ fderiv ℝ U_a (pt2 s y) e1Plane)
          (TauCeti.W1p.gradient (ℓ_a α)) (gam_a α) x (ℓ_a_fn x) = 0)
      (hBd : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
        paperI (fun s y ↦ U_d (pt2 s y))
          (fun s y ↦ fderiv ℝ U_d (pt2 s y) e2Plane)
          (fun s y ↦ fderiv ℝ U_d (pt2 s y) e1Plane)
          (TauCeti.W1p.gradient ℓ_d) gam_d x (ℓ_d_fn x) = 0)
      (hb : MemLp (make_b U_a U_d) 2 (volume.restrict (Ioo 0 L))),
      ∀ᵐ x ∂volume.restrict (Ioo 0 L),
        -(fderiv ℝ U_d (p_d x) e1Plane) * TauCeti.W1p.gradient (ℓ_a α - ℓ_d) x +
          make_d U_d x * TauCeti.W1p.intervalRepresentativeL hL (ℓ_a α - ℓ_d)
            (projIcc 0 L hL.le x) +
          U_d (p_d x) * (gam_a α - gam_d) x = hb.toLp (make_b U_a U_d) x :=
    fun {U_a U_d} hUd hBa hBd hb ↦ by
      have hUd1 : ContDiff ℝ 1 U_d := hUd.of_le (by norm_num)
      filter_upwards [hBa, hBd, hb.coeFn_toLp,
        Lp.coeFn_sub (TauCeti.W1p.gradient (ℓ_a α)) (TauCeti.W1p.gradient ℓ_d),
        Lp.coeFn_sub (gam_a α) gam_d] with x hba hbd hbx hgr hgm
      have hid := wronskian_dae_identity_A (x := x)
        (U_a := fun s y ↦ U_a (pt2 s y))
        (Uy_a := fun s y ↦ fderiv ℝ U_a (pt2 s y) e2Plane)
        (Ux_a := fun s y ↦ fderiv ℝ U_a (pt2 s y) e1Plane)
        (U_d := fun s y ↦ U_d (pt2 s y))
        (Uy_d := fun s y ↦ fderiv ℝ U_d (pt2 s y) e2Plane)
        (Uyy_d := fun s y ↦ fderiv ℝ (fun q ↦ fderiv ℝ U_d q e2Plane) (pt2 s y) e2Plane)
        (Ux_d := fun s y ↦ fderiv ℝ U_d (pt2 s y) e1Plane)
        (Uxy_d := fun s y ↦ fderiv ℝ (fun q ↦ fderiv ℝ U_d q e1Plane) (pt2 s y) e2Plane)
        (ℓ_a := ℓ_a_fn) (ℓ'_a := TauCeti.W1p.gradient (ℓ_a α)) (gam_a := gam_a α)
        (ℓ_d := ℓ_d_fn) (ℓ'_d := TauCeti.W1p.gradient ℓ_d) (gam_d := gam_d)
        (fun y ↦ contDiff1_hasDerivAt_y hUd1 x y)
        (fun y ↦ contDiff2_hasDerivAt_fderiv_y hUd e2Plane x y)
        (fun y ↦ contDiff2_hasDerivAt_fderiv_y hUd e1Plane x y)
        ((contDiff2_fderiv2_continuous hUd e2Plane e2Plane).comp (continuous_pt2_right x))
        ((contDiff2_fderiv2_continuous hUd e1Plane e2Plane).comp (continuous_pt2_right x))
        ((contDiff1_fderiv_continuous hUd1 e2Plane).comp (continuous_pt2_right x))
        hba hbd
      have hgr' : TauCeti.W1p.gradient (ℓ_a α - ℓ_d) x =
          TauCeti.W1p.gradient (ℓ_a α) x - TauCeti.W1p.gradient ℓ_d x := by
        rw [TauCeti.W1p.gradient_sub, hgr, Pi.sub_apply]
      have hgm' : (gam_a α - gam_d) x = gam_a α x - gam_d x := by rw [hgm, Pi.sub_apply]
      have hrep' : TauCeti.W1p.intervalRepresentativeL hL (ℓ_a α - ℓ_d) (projIcc 0 L hL.le x) =
          ℓ_a_fn x - ℓ_d_fn x := by
        rw [map_sub, ContinuousMap.coe_sub, Pi.sub_apply]
      rw [hgr', hgm', hrep', hbx]
      exact hid
  have heq₁ := hdae_ae hU₁_d (hBa₁ hα_mem) hBd₁ hb₁
  have heq₂ := hdae_ae hU₂_d (hBa₂ hα_mem) hBd₂ hb₂
  have hbound := hDAE_est U₁_on U₂_on Ux₁_on Ux₂_on W_on (make_d U₁_d) (make_d U₂_d)
    (ℓ_a α - ℓ_d) (gam_a α - gam_d) (hb₁.toLp _) (hb₂.toLp _)
    hU₁_c.continuousOn hU₂_c.continuousOn hUx₁_c.continuousOn hUx₂_c.continuousOn
    hU_bd hW_prop hd₁ hd₂ hd₁_norm hd₂_norm heq₁ heq₂
  rw [h_diff_ℓ, abs_zero, zero_add] at hbound
  have hfin : C_dae * (‖hb₁.toLp (make_b (U₁_a α) U₁_d)‖ +
      ‖hb₂.toLp (make_b (U₂_a α) U₂_d)‖) < η := by
    have hsum_bd : ‖hb₁.toLp (make_b (U₁_a α) U₁_d)‖ + ‖hb₂.toLp (make_b (U₂_a α) U₂_d)‖ ≤
        2 * (δ_m * (√L + 2 * M_lg)) := by linarith
    have h1 : C_dae * (2 * (δ_m * (√L + 2 * M_lg))) <
        C_dae * (2 * (δ_m * (√L + 2 * M_lg + 1))) := by
      have : √L + 2 * M_lg < √L + 2 * M_lg + 1 := lt_add_one _
      nlinarith
    have h2 : C_dae * (2 * (δ_m * (√L + 2 * M_lg + 1))) = η / 2 := by
      dsimp only [δ_m]
      have hden : 0 < √L + 2 * M_lg + 1 := by positivity
      field_simp [hC_dae.ne', hden.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hsum_bd hC_dae.le]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hbound.trans_lt hfin

/-! ### 5. Penalized Frozen Newton Convergence under `α(δ) → 1⁻` (Theorem 3.2) -/

private lemma impedanceGraphL2_eq_zero_of_ftilAlphaOp {L lbar s : ℝ} (hL : 0 < L)
    (hl : 0 < lbar) (hs : 3 < s) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {f₁ g₁ f₂ g₂ : IntervalL2 L} {h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar}
    {ξ : State3Alpha L lbar s}
    (hF : ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ = 0) :
    impedanceGraphL2 hL hs (state3AlphaUp1 ξ + state3AlphaUm1 ξ)
        (state3AlphaEll ξ) (state3AlphaGam1 ξ) = 0 ∧
      impedanceGraphL2 hL hs (state3AlphaUp2 ξ + state3AlphaUm2 ξ)
        (state3AlphaEll ξ) (state3AlphaGam2 ξ) = 0 := by
  rw [ftilAlphaOp_def, sub_eq_zero] at hF
  refine ⟨?_, ?_⟩
  · have h := congrArg (fun z : Obs3Alpha L lbar ↦ z.fst.snd.snd.snd) hF
    simpa only [ftilAlphaRawOp_def, ftilAlphaSingleRawOp_def, dataVec3Alpha_def,
      dataVecSingle3Alpha_def, mkObsSingle3Alpha_def, WithLp.toLp_fst, WithLp.toLp_snd] using h
  · have h := congrArg (fun z : Obs3Alpha L lbar ↦ z.snd.snd.snd.snd) hF
    simpa only [ftilAlphaRawOp_def, ftilAlphaSingleRawOp_def, dataVec3Alpha_def,
      dataVecSingle3Alpha_def, mkObsSingle3Alpha_def, WithLp.toLp_snd] using h

private lemma paperI_c2Ext_ae_zero_of_impedanceGraphL2_zero {L lbar s : ℝ} (hL : 0 < L)
    (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u : HoldAllSobolev L lbar s} {ℓ : IntervalH1 L} {gam : IntervalL2 L}
    (hB : impedanceGraphL2 hL hs u ℓ gam = 0) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      paperI
        (fun s y ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar) u (pt2 s y))
        (fun s y ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 s y) e2Plane)
        (fun s y ↦ fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u) (pt2 s y) e1Plane)
        (TauCeti.W1p.gradient ℓ) gam x
        (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x)) = 0 := by
  have hz : (impedanceGraphL2 hL hs u ℓ gam : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] 0 := by
    rw [hB]; exact Lp.coeFn_zero ℝ 2 _
  filter_upwards [impedanceGraphL2_ae_eq hL hs u ℓ gam, hz] with x h1 h2
  have h1' := h1.symm.trans h2
  rw [partialY_toProd_c2Ext_eq_fderiv hs, partialX_toProd_c2Ext_eq_fderiv hs] at h1'
  rw [paperI_def]
  simpa only [Pi.zero_apply] using h1'

private lemma stripWronskianA_iff_fderiv {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₁ u₂ : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (x : ℝ) :
    stripWronskianA hL u₁ u₂ ℓ x =
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u₁)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) e1Plane *
        FractionalSobolev.c2Ext (stripRect L 0 lbar) u₂
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) -
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L 0 lbar) u₂)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) e1Plane *
        FractionalSobolev.c2Ext (stripRect L 0 lbar) u₁
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) := by
  simp only [stripWronskianA_def, wronskianCoeffA_def, toProdFun_apply,
    partialX_toProd_c2Ext_eq_fderiv hs]

private lemma sq_le_of_sum_seven {a b c d e f g h : ℝ}
    (hsq : a ^ 2 = b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    b ≤ a ∧ c ≤ a ∧ d ≤ a ∧ e ≤ a ∧ f ≤ a ∧ g ≤ a ∧ h ≤ a := by
  have sb : 0 ≤ b ^ 2 := sq_nonneg _
  have sc : 0 ≤ c ^ 2 := sq_nonneg _
  have sd : 0 ≤ d ^ 2 := sq_nonneg _
  have se : 0 ≤ e ^ 2 := sq_nonneg _
  have sf : 0 ≤ f ^ 2 := sq_nonneg _
  have sg : 0 ≤ g ^ 2 := sq_nonneg _
  have sh : 0 ≤ h ^ 2 := sq_nonneg _
  exact ⟨(sq_le_sq₀ hb ha).mp (by linarith), (sq_le_sq₀ hc ha).mp (by linarith),
    (sq_le_sq₀ hd ha).mp (by linarith), (sq_le_sq₀ he ha).mp (by linarith),
    (sq_le_sq₀ hf ha).mp (by linarith), (sq_le_sq₀ hg ha).mp (by linarith),
    (sq_le_sq₀ hh ha).mp (by linarith)⟩

private lemma norm_state3Alpha_comps_le {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : State3Alpha L lbar s) :
    ‖state3AlphaUp1 ξ‖ ≤ ‖ξ‖ ∧ ‖state3AlphaUm1 ξ‖ ≤ ‖ξ‖ ∧
      ‖state3AlphaUp2 ξ‖ ≤ ‖ξ‖ ∧ ‖state3AlphaUm2 ξ‖ ≤ ‖ξ‖ ∧
      ‖state3AlphaEll ξ‖ ≤ ‖ξ‖ ∧ ‖state3AlphaGam1 ξ‖ ≤ ‖ξ‖ ∧
      ‖state3AlphaGam2 ξ‖ ≤ ‖ξ‖ :=
  sq_le_of_sum_seven (norm_state3Alpha_sq ξ) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)

private lemma tendsto_state3Alpha_of_comps {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] {ι : Type*} {l : Filter ι}
    {ξ_f : ι → State3Alpha L lbar s} {ξ_lim : State3Alpha L lbar s}
    (h1 : Tendsto (fun i ↦ state3AlphaUp1 (ξ_f i)) l (𝓝 (state3AlphaUp1 ξ_lim)))
    (h2 : Tendsto (fun i ↦ state3AlphaUm1 (ξ_f i)) l (𝓝 (state3AlphaUm1 ξ_lim)))
    (h3 : Tendsto (fun i ↦ state3AlphaUp2 (ξ_f i)) l (𝓝 (state3AlphaUp2 ξ_lim)))
    (h4 : Tendsto (fun i ↦ state3AlphaUm2 (ξ_f i)) l (𝓝 (state3AlphaUm2 ξ_lim)))
    (h5 : Tendsto (fun i ↦ state3AlphaEll (ξ_f i)) l (𝓝 (state3AlphaEll ξ_lim)))
    (h6 : Tendsto (fun i ↦ state3AlphaGam1 (ξ_f i)) l (𝓝 (state3AlphaGam1 ξ_lim)))
    (h7 : Tendsto (fun i ↦ state3AlphaGam2 (ξ_f i)) l (𝓝 (state3AlphaGam2 ξ_lim))) :
    Tendsto ξ_f l (𝓝 ξ_lim) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun i ↦
      √(‖state3AlphaUp1 (ξ_f i) - state3AlphaUp1 ξ_lim‖ ^ 2 +
        ‖state3AlphaUm1 (ξ_f i) - state3AlphaUm1 ξ_lim‖ ^ 2 +
        ‖state3AlphaUp2 (ξ_f i) - state3AlphaUp2 ξ_lim‖ ^ 2 +
        ‖state3AlphaUm2 (ξ_f i) - state3AlphaUm2 ξ_lim‖ ^ 2 +
        ‖state3AlphaEll (ξ_f i) - state3AlphaEll ξ_lim‖ ^ 2 +
        ‖state3AlphaGam1 (ξ_f i) - state3AlphaGam1 ξ_lim‖ ^ 2 +
        ‖state3AlphaGam2 (ξ_f i) - state3AlphaGam2 ξ_lim‖ ^ 2)) l (𝓝 0) := by
    have t1 := (tendsto_iff_norm_sub_tendsto_zero.mp h1).pow 2
    have t2 := (tendsto_iff_norm_sub_tendsto_zero.mp h2).pow 2
    have t3 := (tendsto_iff_norm_sub_tendsto_zero.mp h3).pow 2
    have t4 := (tendsto_iff_norm_sub_tendsto_zero.mp h4).pow 2
    have t5 := (tendsto_iff_norm_sub_tendsto_zero.mp h5).pow 2
    have t6 := (tendsto_iff_norm_sub_tendsto_zero.mp h6).pow 2
    have t7 := (tendsto_iff_norm_sub_tendsto_zero.mp h7).pow 2
    have hadd := ((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).sqrt
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_zero] using hadd
  refine hsum.congr fun i ↦ ?_
  have hsq := norm_state3Alpha_sq (ξ_f i - ξ_lim)
  simp only [map_sub] at hsq
  rw [← Real.sqrt_sq (norm_nonneg (ξ_f i - ξ_lim)), hsq]

private lemma dae_conv_of_solutions {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α₀ α_L : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar) (l0_val : ℝ)
    {l_hi : ℝ} (hl_hi : 0 < l_hi) (hl_lt : l_hi < lbar)
    (ξ_dag : State3Alpha L lbar s)
    (hB_dag₁ : impedanceGraphL2 hL hs (state3AlphaUp1 ξ_dag + state3AlphaUm1 ξ_dag)
      (state3AlphaEll ξ_dag) (state3AlphaGam1 ξ_dag) = 0)
    (hB_dag₂ : impedanceGraphL2 hL hs (state3AlphaUp2 ξ_dag + state3AlphaUm2 ξ_dag)
      (state3AlphaEll ξ_dag) (state3AlphaGam2 ξ_dag) = 0)
    (hP_dag : penaltyOp3Alpha hL lbar s ξ_dag = WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
    (hW_dag : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ_dag + state3AlphaUm1 ξ_dag)
        (state3AlphaUp2 ξ_dag + state3AlphaUm2 ξ_dag) (state3AlphaEll ξ_dag) x ≠ 0)
    (hℓ_dag : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_dag) ⟨x, hx⟩ ∈ Ioo 0 l_hi)
    {α_lo : ℝ} (hα_lo : α_lo ∈ Ioo 0 1) (ξ_alpha : ℝ → State3Alpha L lbar s)
    (hF_alpha : ∀ ⦃α : ℝ⦄ (hα : α ∈ Ico α_lo 1),
      ftilAlphaOp hL hl hs (hα_lo.1.trans_le hα.1) hα.2 α₀ α_L f₁ g₁ f₂ g₂
        h2P₁ h2M₁ h2P₂ h2M₂ (ξ_alpha α) = 0)
    (hP_alpha : ∀ ⦃α : ℝ⦄ (_hα : α ∈ Ico α_lo 1),
      penaltyOp3Alpha hL lbar s (ξ_alpha α) = WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
    (hℓ_alpha : ∀ ⦃α : ℝ⦄, α ∈ Ico α_lo 1 → ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll (ξ_alpha α)) ⟨x, hx⟩ ∈ Ioo 0 l_hi)
    {M_ξ : ℝ} (hξ_bd : ∀ ⦃α : ℝ⦄, α ∈ Ico α_lo 1 → ‖ξ_alpha α‖ ≤ M_ξ)
    (hUp1 : Tendsto (fun α ↦ state3AlphaUp1 (ξ_alpha α))
      (nhdsWithin 1 (Iio 1)) (𝓝 (state3AlphaUp1 ξ_dag)))
    (hUm1 : Tendsto (fun α ↦ state3AlphaUm1 (ξ_alpha α))
      (nhdsWithin 1 (Iio 1)) (𝓝 (state3AlphaUm1 ξ_dag)))
    (hUp2 : Tendsto (fun α ↦ state3AlphaUp2 (ξ_alpha α))
      (nhdsWithin 1 (Iio 1)) (𝓝 (state3AlphaUp2 ξ_dag)))
    (hUm2 : Tendsto (fun α ↦ state3AlphaUm2 (ξ_alpha α))
      (nhdsWithin 1 (Iio 1)) (𝓝 (state3AlphaUm2 ξ_dag)))
    {c₁ c₂ : ℕ → ℝ}
    (hc₁ : Summable (fun k : ℕ ↦
      (dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c₁ k|))
    (hc₂ : Summable (fun k : ℕ ↦
      (dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c₂ k|))
    (hmodal₁ : ∀ ⦃α : ℝ⦄, α ∈ Ico α_lo 1 → ∀ x ∈ Ioo 0 L, ∀ y ∈ Ioo 0 l_hi,
      FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp1 (ξ_alpha α) + state3AlphaUm1 (ξ_alpha α)) (pt2 x y) -
        FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp1 ξ_dag + state3AlphaUm1 ξ_dag) (pt2 x y) =
        modalDiffSeries L lbar α c₁ x y)
    (hmodal₂ : ∀ ⦃α : ℝ⦄, α ∈ Ico α_lo 1 → ∀ x ∈ Ioo 0 L, ∀ y ∈ Ioo 0 l_hi,
      FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp2 (ξ_alpha α) + state3AlphaUm2 (ξ_alpha α)) (pt2 x y) -
        FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp2 ξ_dag + state3AlphaUm2 ξ_dag) (pt2 x y) =
        modalDiffSeries L lbar α c₂ x y) :
    Tendsto (fun α ↦ ‖state3AlphaEll (ξ_alpha α) - state3AlphaEll ξ_dag‖ +
        ‖state3AlphaGam1 (ξ_alpha α) - state3AlphaGam1 ξ_dag‖)
      (nhdsWithin 1 (Iio 1)) (𝓝 0) ∧
      Tendsto ξ_alpha (nhdsWithin 1 (Iio 1)) (𝓝 ξ_dag) := by
  have hgam_dag_eq : state3AlphaGam2 ξ_dag = state3AlphaGam1 ξ_dag := by
    have hp := congrArg WithLp.fst hP_dag
    rw [fst_penaltyOp3Alpha_apply, WithLp.toLp_fst] at hp
    exact (sub_eq_zero.mp hp).symm
  have hgam_alpha_eq : ∀ ⦃α : ℝ⦄, α ∈ Ico α_lo 1 →
      state3AlphaGam2 (ξ_alpha α) = state3AlphaGam1 (ξ_alpha α) := fun {α} hα ↦ by
    have hp := congrArg WithLp.fst (hP_alpha hα)
    rw [fst_penaltyOp3Alpha_apply, WithLp.toLp_fst] at hp
    exact (sub_eq_zero.mp hp).symm
  let U₁_d : Plane2 → ℝ := FractionalSobolev.c2Ext (stripRect L 0 lbar)
    (state3AlphaUp1 ξ_dag + state3AlphaUm1 ξ_dag)
  let U₂_d : Plane2 → ℝ := FractionalSobolev.c2Ext (stripRect L 0 lbar)
    (state3AlphaUp2 ξ_dag + state3AlphaUm2 ξ_dag)
  let U₁_a : ℝ → Plane2 → ℝ := fun α ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar)
    (state3AlphaUp1 (ξ_alpha α) + state3AlphaUm1 (ξ_alpha α))
  let U₂_a : ℝ → Plane2 → ℝ := fun α ↦ FractionalSobolev.c2Ext (stripRect L 0 lbar)
    (state3AlphaUp2 (ξ_alpha α) + state3AlphaUm2 (ξ_alpha α))
  have hcd2_d1 : ContDiff ℝ 2 U₁_d :=
    FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs) _ _
  have hcd2_d2 : ContDiff ℝ 2 U₂_d :=
    FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs) _ _
  have hcd1_a1 : ∀ ⦃α : ℝ⦄, α ∈ Ico α_lo 1 → ContDiff ℝ 1 (U₁_a α) := fun {α} _ ↦
    (FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs) _ _).of_le
      (by norm_num)
  have hcd1_a2 : ∀ ⦃α : ℝ⦄, α ∈ Ico α_lo 1 → ContDiff ℝ 1 (U₂_a α) := fun {α} _ ↦
    (FractionalSobolev.contDiff_c2Ext (plane2_finrank_div_two_lt_sub_two hs) _ _).of_le
      (by norm_num)
  have hW_ne' : ∀ x ∈ Icc 0 L,
      fderiv ℝ U₁_d (pt2 x (TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_dag)
          (projIcc 0 L hL.le x))) e1Plane *
        U₂_d (pt2 x (TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_dag)
          (projIcc 0 L hL.le x))) -
      fderiv ℝ U₂_d (pt2 x (TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_dag)
          (projIcc 0 L hL.le x))) e1Plane *
        U₁_d (pt2 x (TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_dag)
          (projIcc 0 L hL.le x))) ≠ 0 := fun x hx ↦ by
    rw [← stripWronskianA_iff_fderiv hL hs]
    exact hW_dag x hx
  have hBd₂' : ∀ᵐ x ∂volume.restrict (Ioo 0 L),
      paperI (fun s y ↦ U₂_d (pt2 s y)) (fun s y ↦ fderiv ℝ U₂_d (pt2 s y) e2Plane)
        (fun s y ↦ fderiv ℝ U₂_d (pt2 s y) e1Plane)
        (TauCeti.W1p.gradient (state3AlphaEll ξ_dag)) (state3AlphaGam1 ξ_dag) x
        (TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_dag)
          (projIcc 0 L hL.le x)) = 0 := by
    rw [← hgam_dag_eq]
    exact paperI_c2Ext_ae_zero_of_impedanceGraphL2_zero hL hs hB_dag₂
  have h_dae_lim := thm_regbyalpha_dae_conv hL hl_hi hl_lt hα_lo
    (U₁_d := U₁_d) (U₂_d := U₂_d) hcd2_d1 hcd2_d2
    (state3AlphaEll ξ_dag) (state3AlphaGam1 ξ_dag) hℓ_dag
    (paperI_c2Ext_ae_zero_of_impedanceGraphL2_zero hL hs hB_dag₁) hBd₂' hW_ne'
    (U₁_a := U₁_a) (U₂_a := U₂_a) hcd1_a1 hcd1_a2
    (fun α ↦ state3AlphaEll (ξ_alpha α)) (fun α ↦ state3AlphaGam1 (ξ_alpha α))
    hℓ_alpha
    (fun {α} hα ↦ by
      have h1 := congrArg WithLp.snd (hP_alpha hα)
      have h2 := congrArg WithLp.snd hP_dag
      rw [snd_penaltyOp3Alpha_apply, WithLp.toLp_snd] at h1 h2
      exact h1.trans h2.symm)
    (fun {α} hα ↦ ⟨(norm_state3Alpha_comps_le (ξ_alpha α)).2.2.2.2.1.trans (hξ_bd hα),
      (norm_state3Alpha_comps_le (ξ_alpha α)).2.2.2.2.2.1.trans (hξ_bd hα)⟩)
    (fun {α} hα ↦ paperI_c2Ext_ae_zero_of_impedanceGraphL2_zero hL hs
      (impedanceGraphL2_eq_zero_of_ftilAlphaOp hL hl hs (hα_lo.1.trans_le hα.1) hα.2 α₀ α_L
        (hF_alpha hα)).1)
    (fun {α} hα ↦ by
      rw [← hgam_alpha_eq hα]
      exact paperI_c2Ext_ae_zero_of_impedanceGraphL2_zero hL hs
        (impedanceGraphL2_eq_zero_of_ftilAlphaOp hL hl hs (hα_lo.1.trans_le hα.1) hα.2 α₀ α_L
          (hF_alpha hα)).2)
    hc₁ hc₂ hmodal₁ hmodal₂
  have hEll_lim : Tendsto (fun α ↦ state3AlphaEll (ξ_alpha α))
      (nhdsWithin 1 (Iio 1)) (𝓝 (state3AlphaEll ξ_dag)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_dae_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ ↦ le_add_of_nonneg_right (norm_nonneg _))
  have hGam1_lim : Tendsto (fun α ↦ state3AlphaGam1 (ξ_alpha α))
      (nhdsWithin 1 (Iio 1)) (𝓝 (state3AlphaGam1 ξ_dag)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_dae_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ ↦ le_add_of_nonneg_left (norm_nonneg _))
  have hGam2_lim : Tendsto (fun α ↦ state3AlphaGam2 (ξ_alpha α))
      (nhdsWithin 1 (Iio 1)) (𝓝 (state3AlphaGam2 ξ_dag)) := by
    rw [hgam_dag_eq]
    refine hGam1_lim.congr' ?_
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨1 - α_lo, sub_pos.mpr hα_lo.2, fun {α} hdist hlt ↦ ?_⟩
    have hα_ge : α_lo ≤ α := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hdist; linarith
    exact (hgam_alpha_eq ⟨hα_ge, hlt⟩).symm
  exact ⟨h_dae_lim, tendsto_state3Alpha_of_comps hUp1 hUm1 hUp2 hUm2 hEll_lim hGam1_lim hGam2_lim⟩

private lemma dae_norm_le_of_state3Alpha_conv {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {α : ℝ → ℝ} (hα_Iio : Tendsto α (nhdsWithin 0 (Ioi 0)) (nhdsWithin 1 (Iio 1)))
    (ξ_dag : State3Alpha L lbar s) (ξ_alpha : ℝ → State3Alpha L lbar s)
    (h_dae_lim : Tendsto (fun β ↦ ‖state3AlphaEll (ξ_alpha β) - state3AlphaEll ξ_dag‖ +
        ‖state3AlphaGam1 (ξ_alpha β) - state3AlphaGam1 ξ_dag‖)
      (nhdsWithin 1 (Iio 1)) (𝓝 0))
    (x_iter : ∀ {δ : ℝ}, α δ ∈ Ioo 0 1 → State3Alpha L lbar s)
    (hconv_alpha : Tendsto (fun δ ↦
      if hα : α δ ∈ Ioo 0 1 then ‖x_iter hα - ξ_alpha (α δ)‖ else 0)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    Tendsto (fun δ ↦
      if hα : α δ ∈ Ioo 0 1 then
        ‖state3AlphaEll (x_iter hα) - state3AlphaEll ξ_dag‖ +
          ‖state3AlphaGam1 (x_iter hα) - state3AlphaGam1 ξ_dag‖
      else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have h_ub : Tendsto (fun δ ↦
      2 * (if hα : α δ ∈ Ioo 0 1 then ‖x_iter hα - ξ_alpha (α δ)‖ else 0) +
      (‖state3AlphaEll (ξ_alpha (α δ)) - state3AlphaEll ξ_dag‖ +
        ‖state3AlphaGam1 (ξ_alpha (α δ)) - state3AlphaGam1 ξ_dag‖))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have h := (hconv_alpha.const_mul 2).add (h_dae_lim.comp hα_Iio)
    simpa only [Function.comp_def, mul_zero, add_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub
    (Eventually.of_forall fun δ ↦ by
      split_ifs
      · positivity
      · exact le_rfl)
    (Eventually.of_forall fun δ ↦ ?_)
  split_ifs with hα
  · have htri1 : ‖state3AlphaEll (x_iter hα) - state3AlphaEll ξ_dag‖ ≤
        ‖x_iter hα - ξ_alpha (α δ)‖ +
          ‖state3AlphaEll (ξ_alpha (α δ)) - state3AlphaEll ξ_dag‖ := by
      have h1 : ‖state3AlphaEll (x_iter hα - ξ_alpha (α δ))‖ ≤ ‖x_iter hα - ξ_alpha (α δ)‖ :=
        (norm_state3Alpha_comps_le _).2.2.2.2.1
      rw [map_sub] at h1
      have h2 := norm_add_le (state3AlphaEll (x_iter hα) - state3AlphaEll (ξ_alpha (α δ)))
        (state3AlphaEll (ξ_alpha (α δ)) - state3AlphaEll ξ_dag)
      rw [sub_add_sub_cancel] at h2
      linarith
    have htri2 : ‖state3AlphaGam1 (x_iter hα) - state3AlphaGam1 ξ_dag‖ ≤
        ‖x_iter hα - ξ_alpha (α δ)‖ +
          ‖state3AlphaGam1 (ξ_alpha (α δ)) - state3AlphaGam1 ξ_dag‖ := by
      have h1 : ‖state3AlphaGam1 (x_iter hα - ξ_alpha (α δ))‖ ≤ ‖x_iter hα - ξ_alpha (α δ)‖ :=
        (norm_state3Alpha_comps_le _).2.2.2.2.2.1
      rw [map_sub] at h1
      have h2 := norm_add_le (state3AlphaGam1 (x_iter hα) - state3AlphaGam1 (ξ_alpha (α δ)))
        (state3AlphaGam1 (ξ_alpha (α δ)) - state3AlphaGam1 ξ_dag)
      rw [sub_add_sub_cancel] at h2
      linarith
    linarith
  · rw [mul_zero, zero_add]; positivity

private lemma thm_regbyalpha_exists_W_ne {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (α₀ α_L : ℝ) (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar)
    (ξ_dag ξ₀ : State3Alpha L lbar s) {M₁ M₂ : ℝ≥0} {ρ₀ ρ : ℝ}
    (hrange_all : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
      (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar)
      (ξ_star ξ₀ : State3Alpha L lbar s) {ρ : ℝ},
      0 < ρ → ρ ≤ ρ₀ → ‖ξ_star - ξ_dag‖ < ρ / 4 → ‖ξ₀ - ξ_star‖ < ρ / 2 →
      LipschitzOnWith M₁
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L 0 lbar)
            (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
        (closure (stripRect L 0 lbar)) →
      LipschitzOnWith M₂
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L 0 lbar)
            (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
        (closure (stripRect L 0 lbar)) →
      ∃ hW_ne : ∀ x ∈ Icc 0 L,
          stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
            (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0,
        Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
          (ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂)
          (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀)
          (penaltyOp3Alpha hL lbar s) (rangeInvarMap3Alpha hL hs ξ₀ hW_ne)
          (Metric.ball ξ_star ρ) ξ_star (1 / 2))
    (hρ : ρ ∈ Ioo 0 ρ₀) (hξ₀ : ‖ξ₀ - ξ_dag‖ < ρ / 4)
    (hLip₁ : LipschitzOnWith M₁
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
      (closure (stripRect L 0 lbar)))
    (hLip₂ : LipschitzOnWith M₂
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
      (closure (stripRect L 0 lbar))) :
    ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0 := by
  have hξ₀_self : ‖ξ₀ - ξ_dag‖ < ρ / 2 := by linarith [hρ.1]
  have hξ_dag_ball : ‖ξ_dag - ξ_dag‖ < ρ / 4 := by
    simpa only [sub_self, norm_zero] using div_pos hρ.1 (by norm_num : (0 : ℝ) < 4)
  exact (hrange_all (α := 1 / 2) (by norm_num) (by norm_num) α₀ α_L
    f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ_dag ξ₀ hρ.1 hρ.2.le hξ_dag_ball hξ₀_self hLip₁ hLip₂).1

private lemma thm_regbyalpha_range {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (α₀ α_L : ℝ) (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar)
    (ξ_dag ξ₀ : State3Alpha L lbar s) (ξ_alpha : ℝ → State3Alpha L lbar s)
    {M₁ M₂ : ℝ≥0} {ρ₀ ρ : ℝ}
    (hrange_all : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
      (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar)
      (ξ_star ξ₀ : State3Alpha L lbar s) {ρ : ℝ},
      0 < ρ → ρ ≤ ρ₀ → ‖ξ_star - ξ_dag‖ < ρ / 4 → ‖ξ₀ - ξ_star‖ < ρ / 2 →
      LipschitzOnWith M₁
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L 0 lbar)
            (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
        (closure (stripRect L 0 lbar)) →
      LipschitzOnWith M₂
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L 0 lbar)
            (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
        (closure (stripRect L 0 lbar)) →
      ∃ hW_ne : ∀ x ∈ Icc 0 L,
          stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
            (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0,
        Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
          (ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂)
          (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀)
          (penaltyOp3Alpha hL lbar s) (rangeInvarMap3Alpha hL hs ξ₀ hW_ne)
          (Metric.ball ξ_star ρ) ξ_star (1 / 2))
    (hρ : ρ ∈ Ioo 0 ρ₀)
    (hLip₁ : LipschitzOnWith M₁
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
      (closure (stripRect L 0 lbar)))
    (hLip₂ : LipschitzOnWith M₂
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
      (closure (stripRect L 0 lbar))) :
    ∀ {β : ℝ} (hβ : β ∈ Ioo 0 1),
      ‖ξ_alpha β - ξ_dag‖ < ρ / 4 → ‖ξ₀ - ξ_alpha β‖ < ρ / 2 →
      ∃ r : State3Alpha L lbar s → State3Alpha L lbar s,
        Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
          (ftilAlphaRawOp hL hl hs hβ.1 hβ.2 α₀ α_L)
          (ftilAlphaLinCLM hL hl hs hβ.1 hβ.2 α₀ α_L ξ₀)
          (penaltyOp3Alpha hL lbar s) r
          (Metric.ball (ξ_alpha β) ρ) (ξ_alpha β) (1 / 2) := by
  intro β hβ hxa hx0
  obtain ⟨hW_β, hr_β⟩ := hrange_all hβ.1 hβ.2 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂
    (ξ_alpha β) ξ₀ hρ.1 hρ.2.le hxa hx0 hLip₁ hLip₂
  rw [Optimization.RangeInvarianceNewton.isJointRangeInvariantOn_iff] at hr_β
  refine ⟨rangeInvarMap3Alpha hL hs ξ₀ hW_β, ?_⟩
  rw [Optimization.RangeInvarianceNewton.isJointRangeInvariantOn_iff]
  refine ⟨fun ξ hξ ↦ ?_, hr_β.2.1, hr_β.2.2⟩
  rw [← ftilAlphaOp_sub_eq_ftilAlphaRawOp_sub hL hl hs hβ.1 hβ.2 α₀ α_L
    f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ (ξ_alpha β)]
  exact hr_β.1 ξ hξ

private lemma thm_regbyalpha_h_abs {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α₀ α_L : ℝ} (hα₀ : α₀ ≠ 0) (hαL : α_L ≠ 0)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar) (l0_val : ℝ)
    (ξ_dag ξ₀ : State3Alpha L lbar s) {α_lo : ℝ} (hα_lo : α_lo ∈ Ioo 0 1)
    (ξ_alpha : ℝ → State3Alpha L lbar s)
    (hF_alpha : ∀ ⦃α : ℝ⦄ (hα : α ∈ Ico α_lo 1),
      ftilAlphaOp hL hl hs (hα_lo.1.trans_le hα.1) hα.2 α₀ α_L f₁ g₁ f₂ g₂
        h2P₁ h2M₁ h2P₂ h2M₂ (ξ_alpha α) = 0)
    (hP_alpha : ∀ ⦃α : ℝ⦄ (_hα : α ∈ Ico α_lo 1),
      penaltyOp3Alpha hL lbar s (ξ_alpha α) = WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
    (hξ_lim : Tendsto ξ_alpha (nhdsWithin 1 (Iio 1)) (𝓝 ξ_dag))
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hξ₀ : ‖ξ₀ - ξ_dag‖ < ρ / 4)
    (hrange_α : ∀ {β : ℝ} (hβ : β ∈ Ioo 0 1),
      ‖ξ_alpha β - ξ_dag‖ < ρ / 4 → ‖ξ₀ - ξ_alpha β‖ < ρ / 2 →
      ∃ r : State3Alpha L lbar s → State3Alpha L lbar s,
        Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
          (ftilAlphaRawOp hL hl hs hβ.1 hβ.2 α₀ α_L)
          (ftilAlphaLinCLM hL hl hs hβ.1 hβ.2 α₀ α_L ξ₀)
          (penaltyOp3Alpha hL lbar s) r
          (Metric.ball (ξ_alpha β) ρ) (ξ_alpha β) (1 / 2))
    {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {α : ℝ → ℝ}
    (hα_in : ∀ᶠ δ in nhdsWithin 0 (Ioi 0), α δ ∈ Ioo 0 1)
    (hα_lim : Tendsto α (nhdsWithin 0 (Ioi 0)) (𝓝 1))
    {f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 L}
    (hnoise : ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
      √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - g₁‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 + ‖g₂δ δ - g₂‖ ^ 2) ≤ δ)
    {n_star : ℝ → ℕ} (hn_top : Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop)
    (hδ_stop : Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∃ hα : α δ ∈ Ioo 0 1,
      ∀ n ≤ n_star δ,
        Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilAlphaRawOp hL hl hs hα.1 hα.2 α₀ α_L)
          (ftilAlphaLinCLM hL hl hs hα.1 hα.2 α₀ α_L ξ₀)
          (penaltyOp3Alpha hL lbar s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
          ξ₀ (dataVec3Alpha L lbar hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h2P₁ h2M₁ h2P₂ h2M₂)
          (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n ∈
            Metric.ball (ξ_alpha (α δ)) ρ) ∧
    Tendsto (fun δ ↦
      if hα : α δ ∈ Ioo 0 1 then
        ‖Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
            (ftilAlphaRawOp hL hl hs hα.1 hα.2 α₀ α_L)
            (ftilAlphaLinCLM hL hl hs hα.1 hα.2 α₀ α_L ξ₀)
            (penaltyOp3Alpha hL lbar s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
            ξ₀ (dataVec3Alpha L lbar hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h2P₁ h2M₁ h2P₂ h2M₂)
            (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ) -
          ξ_alpha (α δ)‖
      else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  let c : ℝ := max 1 ‖invSqrtNegLapXIntervalCLM hL‖
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h_noisy_le : ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
      ‖dataVec3Alpha L lbar hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h2P₁ h2M₁ h2P₂ h2M₂ -
        dataVec3Alpha L lbar hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂‖ ≤ c * δ :=
    hnoise.mono fun δ hδ ↦
      (norm_dataVec3Alpha_sub_le hL f₁ _ g₁ _ f₂ _ g₂ _ h2P₁ h2M₁ h2P₂ h2M₂).trans
        (mul_le_mul_of_nonneg_left hδ hc_pos.le)
  have hker₁ : ∀ x, ftilAlphaLimitLinCLM hL hl hs α₀ α_L ξ₀ x = 0 →
      penaltyOp3Alpha hL lbar s x = 0 → x = 0 :=
    (Optimization.RangeInvarianceNewton.inf_ker_eq_bot_iff _ _).mp
      (ker_ftilAlphaLimitLinCLM_inf_ker_penaltyOp3Alpha_eq_bot hL hl hs hα₀ hαL ξ₀ hW_ne)
  have hK_lim : Tendsto (fun β ↦ if h : β ∈ Ioo (0 : ℝ) 1 then
      ‖ftilAlphaLinCLM hL hl hs h.1 h.2 α₀ α_L ξ₀ -
        ftilAlphaLimitLinCLM hL hl hs α₀ α_L ξ₀‖ else 0) (nhdsWithin 1 (Iio 1)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
      (tendsto_caputoRevYCLM_opNorm hL hl hs)
      (Eventually.of_forall fun β ↦ by
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl)
      (Eventually.of_forall fun β ↦ by
        split_ifs with h1 h2
        · exact norm_ftilAlphaLinCLM_sub_limit_le hL hl hs h1.1 h1.2 α₀ α_L ξ₀
        · exact absurd ⟨h1.1, h1.2⟩ h2
        · exact norm_nonneg _
        · exact le_rfl)
  have hF_α : ∀ {β : ℝ} (hβ : β ∈ Ioo 0 1), α_lo ≤ β →
      ftilAlphaRawOp hL hl hs hβ.1 hβ.2 α₀ α_L (ξ_alpha β) =
        dataVec3Alpha L lbar hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ :=
    fun {β} hβ hlo ↦ by
      have h0 := hF_alpha ⟨hlo, hβ.2⟩
      rw [ftilAlphaOp_def, sub_eq_zero] at h0
      exact h0
  exact tendsto_frozenNewtonPenaltyIter_varying_alpha
    (X := State3Alpha L lbar s) (Y := Obs3Alpha L lbar) (Z := PenaltySpace3 L)
    (penaltyOp3Alpha hL lbar s) (ftilAlphaLimitLinCLM hL hl hs α₀ α_L ξ₀)
    (fun {β} hβ ↦ ftilAlphaLinCLM hL hl hs hβ.1 hβ.2 α₀ α_L ξ₀)
    (fun {β} hβ ↦ ftilAlphaRawOp hL hl hs hβ.1 hβ.2 α₀ α_L)
    hker₁ hK_lim hα_lo ξ_dag ξ₀ ξ_alpha hξ_lim
    (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
    (dataVec3Alpha L lbar hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂) hρ_pos hξ₀ hF_α
    (fun {β} hβ ↦ hP_alpha hβ) hrange_α
    hε₀ hθ₀ hθ₁ hα_in hα_lim
    (h_noisy := fun δ ↦ dataVec3Alpha L lbar hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ)
      h2P₁ h2M₁ h2P₂ h2M₂)
    hc_pos (h_noisy_le.mono fun δ hδ ↦ by convert hδ) hn_top hδ_stop

private lemma thm_regbyalpha_inner {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α₀ α_L : ℝ} (hα₀ : α₀ ≠ 0) (hαL : α_L ≠ 0)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar) (l0_val : ℝ)
    (ξ_dag : State3Alpha L lbar s) {α_lo : ℝ} (hα_lo : α_lo ∈ Ioo 0 1)
    (ξ_alpha : ℝ → State3Alpha L lbar s)
    (hF_alpha : ∀ ⦃α : ℝ⦄ (hα : α ∈ Ico α_lo 1),
      ftilAlphaOp hL hl hs (hα_lo.1.trans_le hα.1) hα.2 α₀ α_L f₁ g₁ f₂ g₂
        h2P₁ h2M₁ h2P₂ h2M₂ (ξ_alpha α) = 0)
    (hP_alpha : ∀ ⦃α : ℝ⦄ (_hα : α ∈ Ico α_lo 1),
      penaltyOp3Alpha hL lbar s (ξ_alpha α) = WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
    (h_dae_lim : Tendsto (fun α ↦ ‖state3AlphaEll (ξ_alpha α) - state3AlphaEll ξ_dag‖ +
        ‖state3AlphaGam1 (ξ_alpha α) - state3AlphaGam1 ξ_dag‖) (nhdsWithin 1 (Iio 1)) (𝓝 0))
    (hξ_lim : Tendsto ξ_alpha (nhdsWithin 1 (Iio 1)) (𝓝 ξ_dag))
    (M₁ M₂ : ℝ≥0) {ρ₀ : ℝ}
    (hrange_all : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
      (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar)
      (ξ_star ξ₀ : State3Alpha L lbar s) {ρ : ℝ},
      0 < ρ → ρ ≤ ρ₀ → ‖ξ_star - ξ_dag‖ < ρ / 4 → ‖ξ₀ - ξ_star‖ < ρ / 2 →
      LipschitzOnWith M₁
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L 0 lbar)
            (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
        (closure (stripRect L 0 lbar)) →
      LipschitzOnWith M₂
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L 0 lbar)
            (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
        (closure (stripRect L 0 lbar)) →
      ∃ hW_ne : ∀ x ∈ Icc 0 L,
          stripWronskianA hL (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)
            (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) x ≠ 0,
        Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
          (ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂)
          (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀)
          (penaltyOp3Alpha hL lbar s) (rangeInvarMap3Alpha hL hs ξ₀ hW_ne)
          (Metric.ball ξ_star ρ) ξ_star (1 / 2))
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 ρ₀) (ξ₀ : State3Alpha L lbar s) (hξ₀ : ‖ξ₀ - ξ_dag‖ < ρ / 4)
    (hLip₁ : LipschitzOnWith M₁
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
      (closure (stripRect L 0 lbar)))
    (hLip₂ : LipschitzOnWith M₂
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
      (closure (stripRect L 0 lbar)))
    {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {α : ℝ → ℝ}
    (hα_in : ∀ᶠ δ in nhdsWithin 0 (Ioi 0), α δ ∈ Ioo 0 1)
    (hα_lim : Tendsto α (nhdsWithin 0 (Ioi 0)) (𝓝 1))
    {f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 L}
    (hnoise : ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
      √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - g₁‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 + ‖g₂δ δ - g₂‖ ^ 2) ≤ δ)
    {n_star : ℝ → ℕ} (hn_top : Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop)
    (hδ_stop : Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∃ hα : α δ ∈ Ioo 0 1,
      ∀ n ≤ n_star δ,
        Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
          (ftilAlphaRawOp hL hl hs hα.1 hα.2 α₀ α_L)
          (ftilAlphaLinCLM hL hl hs hα.1 hα.2 α₀ α_L ξ₀)
          (penaltyOp3Alpha hL lbar s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
          ξ₀ (dataVec3Alpha L lbar hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h2P₁ h2M₁ h2P₂ h2M₂)
          (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n ∈
            Metric.ball (ξ_alpha (α δ)) ρ) ∧
    Tendsto (fun δ ↦
      if hα : α δ ∈ Ioo 0 1 then
        ‖Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
            (ftilAlphaRawOp hL hl hs hα.1 hα.2 α₀ α_L)
            (ftilAlphaLinCLM hL hl hs hα.1 hα.2 α₀ α_L ξ₀)
            (penaltyOp3Alpha hL lbar s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
            ξ₀ (dataVec3Alpha L lbar hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h2P₁ h2M₁ h2P₂ h2M₂)
            (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ) -
          ξ_alpha (α δ)‖
      else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
    Tendsto (fun δ ↦
      if hα : α δ ∈ Ioo 0 1 then
        ‖state3AlphaEll (Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
            (ftilAlphaRawOp hL hl hs hα.1 hα.2 α₀ α_L)
            (ftilAlphaLinCLM hL hl hs hα.1 hα.2 α₀ α_L ξ₀)
            (penaltyOp3Alpha hL lbar s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
            ξ₀ (dataVec3Alpha L lbar hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h2P₁ h2M₁ h2P₂ h2M₂)
            (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ)) -
          state3AlphaEll ξ_dag‖ +
        ‖state3AlphaGam1 (Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
            (ftilAlphaRawOp hL hl hs hα.1 hα.2 α₀ α_L)
            (ftilAlphaLinCLM hL hl hs hα.1 hα.2 α₀ α_L ξ₀)
            (penaltyOp3Alpha hL lbar s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
            ξ₀ (dataVec3Alpha L lbar hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ) h2P₁ h2M₁ h2P₂ h2M₂)
            (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ)) -
          state3AlphaGam1 ξ_dag‖
      else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hα_Iio : Tendsto α (nhdsWithin 0 (Ioi 0)) (nhdsWithin 1 (Iio 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hα_lim, hα_in.mono fun _ h ↦ h.2⟩
  have hW_ne := thm_regbyalpha_exists_W_ne hL hl hs α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂
    ξ_dag ξ₀ hrange_all hρ hξ₀ hLip₁ hLip₂
  have h_abs := thm_regbyalpha_h_abs hL hl hs hα₀ hαL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ l0_val
    ξ_dag ξ₀ hα_lo ξ_alpha hF_alpha hP_alpha hξ_lim hW_ne hρ.1 hξ₀
    (fun {β} hβ ↦ thm_regbyalpha_range hL hl hs α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂
      ξ_dag ξ₀ ξ_alpha hrange_all hρ hLip₁ hLip₂ hβ)
    hε₀ hθ₀ hθ₁ hα_in hα_lim hnoise hn_top hδ_stop
  refine ⟨h_abs.1, h_abs.2,
    dae_norm_le_of_state3Alpha_conv hα_Iio ξ_dag ξ_alpha h_dae_lim _ h_abs.2⟩

/-- Penalized frozen Newton convergence under fractional regularisation `α(δ) → 1⁻`
(`thm:convfrozenNewtonplus regbyalpha`, `fracCauchy.tex:1262–1272`): for initial guesses
`ξ₀ ∈ B_{ρ/4}(ξ^†)` (`ρ < ρ₀`) and geometric Tikhonov schedule `ε_k = ε₀ θ^k` with stopping
rule `n_*(δ) → ∞`, `δ² / (ε₀ θ^{n_*(δ)-1}) → 0`, all iterates remain in `B_ρ(ξ^{α(δ),†})`,
`‖ξ_{n_*(δ)}^{α(δ),δ} - ξ^{α(δ),†}‖ → 0`, and `‖ℓ_{n_*(δ)}^{α(δ),δ} - ℓ^†‖_{H¹} +
‖γ̃_{n_*(δ)}^{α(δ),δ} - γ̃^†‖_{L²} → 0` as `δ → 0⁺`. -/
theorem thm_convfrozenNewtonplus_regbyalpha {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar)
    (hs : 3 < s) {α₀ α_L : ℝ} (hα₀ : α₀ ≠ 0) (hαL : α_L ≠ 0)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar) (l0_val : ℝ)
    {l_hi : ℝ} (hl_hi : 0 < l_hi) (hl_lt : l_hi < lbar)
    (ξ_dag : State3Alpha L lbar s)
    (hB_dag₁ : impedanceGraphL2 hL hs (state3AlphaUp1 ξ_dag + state3AlphaUm1 ξ_dag)
      (state3AlphaEll ξ_dag) (state3AlphaGam1 ξ_dag) = 0)
    (hB_dag₂ : impedanceGraphL2 hL hs (state3AlphaUp2 ξ_dag + state3AlphaUm2 ξ_dag)
      (state3AlphaEll ξ_dag) (state3AlphaGam2 ξ_dag) = 0)
    (hP_dag : penaltyOp3Alpha hL lbar s ξ_dag = WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
    (hW_dag : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (state3AlphaUp1 ξ_dag + state3AlphaUm1 ξ_dag)
        (state3AlphaUp2 ξ_dag + state3AlphaUm2 ξ_dag) (state3AlphaEll ξ_dag) x ≠ 0)
    (hℓ_dag : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_dag) ⟨x, hx⟩ ∈ Ioo 0 l_hi)
    {α_lo : ℝ} (hα_lo : α_lo ∈ Ioo 0 1) (ξ_alpha : ℝ → State3Alpha L lbar s)
    (hF_alpha : ∀ ⦃α : ℝ⦄ (hα : α ∈ Ico α_lo 1),
      ftilAlphaOp hL hl hs (hα_lo.1.trans_le hα.1) hα.2 α₀ α_L f₁ g₁ f₂ g₂
        h2P₁ h2M₁ h2P₂ h2M₂ (ξ_alpha α) = 0)
    (hP_alpha : ∀ ⦃α : ℝ⦄ (_hα : α ∈ Ico α_lo 1),
      penaltyOp3Alpha hL lbar s (ξ_alpha α) = WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
    (hℓ_alpha : ∀ ⦃α : ℝ⦄, α ∈ Ico α_lo 1 → ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll (ξ_alpha α)) ⟨x, hx⟩ ∈ Ioo 0 l_hi)
    {M_ξ : ℝ} (hξ_bd : ∀ ⦃α : ℝ⦄, α ∈ Ico α_lo 1 → ‖ξ_alpha α‖ ≤ M_ξ)
    (hUp1 : Tendsto (fun α ↦ state3AlphaUp1 (ξ_alpha α))
      (nhdsWithin 1 (Iio 1)) (𝓝 (state3AlphaUp1 ξ_dag)))
    (hUm1 : Tendsto (fun α ↦ state3AlphaUm1 (ξ_alpha α))
      (nhdsWithin 1 (Iio 1)) (𝓝 (state3AlphaUm1 ξ_dag)))
    (hUp2 : Tendsto (fun α ↦ state3AlphaUp2 (ξ_alpha α))
      (nhdsWithin 1 (Iio 1)) (𝓝 (state3AlphaUp2 ξ_dag)))
    (hUm2 : Tendsto (fun α ↦ state3AlphaUm2 (ξ_alpha α))
      (nhdsWithin 1 (Iio 1)) (𝓝 (state3AlphaUm2 ξ_dag)))
    {c₁ c₂ : ℕ → ℝ}
    (hc₁ : Summable (fun k : ℕ ↦
      (dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c₁ k|))
    (hc₂ : Summable (fun k : ℕ ↦
      (dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c₂ k|))
    (hmodal₁ : ∀ ⦃α : ℝ⦄, α ∈ Ico α_lo 1 → ∀ x ∈ Ioo 0 L, ∀ y ∈ Ioo 0 l_hi,
      FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp1 (ξ_alpha α) + state3AlphaUm1 (ξ_alpha α)) (pt2 x y) -
        FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp1 ξ_dag + state3AlphaUm1 ξ_dag) (pt2 x y) =
        modalDiffSeries L lbar α c₁ x y)
    (hmodal₂ : ∀ ⦃α : ℝ⦄, α ∈ Ico α_lo 1 → ∀ x ∈ Ioo 0 L, ∀ y ∈ Ioo 0 l_hi,
      FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp2 (ξ_alpha α) + state3AlphaUm2 (ξ_alpha α)) (pt2 x y) -
        FractionalSobolev.c2Ext (stripRect L 0 lbar)
          (state3AlphaUp2 ξ_dag + state3AlphaUm2 ξ_dag) (pt2 x y) =
        modalDiffSeries L lbar α c₂ x y)
    (M₁ M₂ : ℝ≥0) :
    ∃ ρ₀ > 0, ∀ {ρ : ℝ}, ρ ∈ Ioo 0 ρ₀ → ∀ (ξ₀ : State3Alpha L lbar s),
      ‖ξ₀ - ξ_dag‖ < ρ / 4 →
      LipschitzOnWith M₁
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L 0 lbar)
            (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀)) q e2Plane) p)
        (closure (stripRect L 0 lbar)) →
      LipschitzOnWith M₂
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L 0 lbar)
            (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀)) q e2Plane) p)
        (closure (stripRect L 0 lbar)) →
      ∀ {ε₀ θ : ℝ} (hε₀ : 0 < ε₀) (hθ₀ : 0 < θ), θ < 1 → ∀ {α : ℝ → ℝ},
        (∀ᶠ δ in nhdsWithin 0 (Ioi 0), α δ ∈ Ioo 0 1) →
        Tendsto α (nhdsWithin 0 (Ioi 0)) (𝓝 1) →
        ∀ {f₁δ g₁δ f₂δ g₂δ : ℝ → IntervalL2 L},
          (∀ᶠ δ in nhdsWithin 0 (Ioi 0),
            √(‖f₁δ δ - f₁‖ ^ 2 + ‖g₁δ δ - g₁‖ ^ 2 + ‖f₂δ δ - f₂‖ ^ 2 +
              ‖g₂δ δ - g₂‖ ^ 2) ≤ δ) →
          ∀ {n_star : ℝ → ℕ}, Tendsto n_star (nhdsWithin 0 (Ioi 0)) atTop →
            Tendsto (fun δ ↦ δ ^ 2 / (ε₀ * θ ^ (n_star δ - 1)))
              (nhdsWithin 0 (Ioi 0)) (𝓝 0) →
            (∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∃ hα : α δ ∈ Ioo 0 1,
              ∀ n ≤ n_star δ,
                Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
                  (ftilAlphaRawOp hL hl hs hα.1 hα.2 α₀ α_L)
                  (ftilAlphaLinCLM hL hl hs hα.1 hα.2 α₀ α_L ξ₀)
                  (penaltyOp3Alpha hL lbar s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
                  ξ₀ (dataVec3Alpha L lbar hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ)
                    h2P₁ h2M₁ h2P₂ h2M₂)
                  (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) n ∈
                    Metric.ball (ξ_alpha (α δ)) ρ) ∧
            Tendsto (fun δ ↦
              if hα : α δ ∈ Ioo 0 1 then
                ‖Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
                    (ftilAlphaRawOp hL hl hs hα.1 hα.2 α₀ α_L)
                    (ftilAlphaLinCLM hL hl hs hα.1 hα.2 α₀ α_L ξ₀)
                    (penaltyOp3Alpha hL lbar s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
                    ξ₀ (dataVec3Alpha L lbar hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ)
                      h2P₁ h2M₁ h2P₂ h2M₂)
                    (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ) -
                  ξ_alpha (α δ)‖
              else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
            Tendsto (fun δ ↦
              if hα : α δ ∈ Ioo 0 1 then
                ‖state3AlphaEll (Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
                    (ftilAlphaRawOp hL hl hs hα.1 hα.2 α₀ α_L)
                    (ftilAlphaLinCLM hL hl hs hα.1 hα.2 α₀ α_L ξ₀)
                    (penaltyOp3Alpha hL lbar s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
                    ξ₀ (dataVec3Alpha L lbar hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ)
                      h2P₁ h2M₁ h2P₂ h2M₂)
                    (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ)) -
                  state3AlphaEll ξ_dag‖ +
                ‖state3AlphaGam1 (Optimization.RangeInvarianceNewton.frozenNewtonPenaltyIter
                    (ftilAlphaRawOp hL hl hs hα.1 hα.2 α₀ α_L)
                    (ftilAlphaLinCLM hL hl hs hα.1 hα.2 α₀ α_L ξ₀)
                    (penaltyOp3Alpha hL lbar s) (WithLp.toLp 2 ((0 : IntervalL2 L), l0_val))
                    ξ₀ (dataVec3Alpha L lbar hL (f₁δ δ) (g₁δ δ) (f₂δ δ) (g₂δ δ)
                      h2P₁ h2M₁ h2P₂ h2M₂)
                    (fun k ↦ ε₀ * θ ^ k) (fun k ↦ mul_pos hε₀ (pow_pos hθ₀ k)) (n_star δ)) -
                  state3AlphaGam1 ξ_dag‖
              else 0) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  obtain ⟨h_dae_lim, hξ_lim⟩ := dae_conv_of_solutions hL hl hs f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂
    l0_val hl_hi hl_lt ξ_dag hB_dag₁ hB_dag₂ hP_dag hW_dag hℓ_dag hα_lo ξ_alpha hF_alpha hP_alpha
    hℓ_alpha hξ_bd hUp1 hUm1 hUp2 hUm2 hc₁ hc₂ hmodal₁ hmodal₂
  have hℓ_dag_bar : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ_dag) ⟨x, hx⟩ ∈ Ioo 0 lbar :=
    fun x hx ↦ ⟨(hℓ_dag x hx).1, (hℓ_dag x hx).2.trans hl_lt⟩
  have hex :=
    exists_isJointRangeInvariantOn_ftilAlphaOp_around hL hl hs ξ_dag hW_dag hℓ_dag_bar M₁ M₂
  rcases hex with ⟨ρ₀, hρ₀, hrange_all⟩
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ ξ₀ hξ₀ hLip₁ hLip₂ ε₀ θ hε₀ hθ₀ hθ₁ α hα_in hα_lim f₁δ g₁δ f₂δ g₂δ hnoise n_star
    hn_top hδ_stop
  exact thm_regbyalpha_inner hL hl hs hα₀ hαL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ l0_val ξ_dag
    hα_lo ξ_alpha hF_alpha hP_alpha h_dae_lim hξ_lim M₁ M₂ hrange_all hρ ξ₀ hξ₀ hLip₁ hLip₂ hε₀
    hθ₀ hθ₁ hα_in hα_lim hnoise hn_top hδ_stop

end Papers.arxiv_2309_13617
