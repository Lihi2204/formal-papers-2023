module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Mainini and Danilo Percivale,
   "Newton's second law as limit of variational problems", arXiv:2304.15007,
   https://arxiv.org/abs/2304.15007v1, Advances in Continuous and Discrete Models (2023), 20:2023,
   doi:10.1186/s13662-023-03766-4.
   Original paper copyright (c) 2023 Edoardo Mainini and Danilo Percivale, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_15007.EulerLagrange

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.AELeOfIntegral

/-!
# Uniform $W^{2,\infty}$ Estimates for Physical Minimizers

This module establishes the weighted $L^1$ double-primitive decay inequality (`\eqref{est11}`)
and Lemma 3.1: uniform $L^\infty(\mathbb{R}^+)$ bounds on
$\overline{\mathbf{y}}_h''$ (`\eqref{est14}`, `\eqref{est16}`),
$W^{2,\infty}((0, T); \mathbb{R}^N)$ regularity, and uniform
$W^{2,\infty}((0, T); \mathbb{R}^N)$ bounds on $(\overline{\mathbf{y}}_h)_{h \in \mathbb{N}_+}$
for every $T > 0$ (`\eqref{est17*}`, `\eqref{est18*}`).

## Main declarations

* `Papers.arxiv_2304_15007.integrableOn_and_integral_norm_doublePrimitive_mul_exp_le`,
  `Papers.arxiv_2304_15007.integral_norm_doublePrimitive_mul_exp_le`: weighted $L^1$ bound
  for double primitives of compactly supported functions (`\eqref{est11}`).
* `Papers.arxiv_2304_15007.physicalMinimizer_secondDeriv_memLp_top`,
  `Papers.arxiv_2304_15007.physicalMinimizer_isW2InfOn`,
  `Papers.arxiv_2304_15007.physicalMinimizer_secondDeriv_eLpNorm_top_le`,
  `Papers.arxiv_2304_15007.physicalMinimizer_secondDeriv_eLpNorm_top_le_iSup`,
  `Papers.arxiv_2304_15007.norm_w21FirstDerivRep_physicalMinimizer_le`,
  `Papers.arxiv_2304_15007.norm_physicalMinimizer_le`,
  `Papers.arxiv_2304_15007.physicalMinimizer_equibounded_W2Inf`: Lemma 3.1
  (, `\eqref{est14}`, `\eqref{est16}`, `\eqref{est17*}`, `\eqref{est18*}`).

## Source correspondence

* `main.tex` (, `\eqref{est11}`,
  `\eqref{est14}`, `\eqref{est16}`, `\eqref{est17*}`, `\eqref{est18*}`, lines 603–676).
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2304_15007

variable {N : ℕ}

/-! ### Exponentially weighted $L^1$ double-primitive estimate (`\eqref{est11}`) -/

section WeightedL1Primitive

private lemma lintegral_exp_mul_setLIntegral_le {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * ∫⁻ s in Ioo (0 : ℝ) t, g s ≤
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) * g s := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    if p.2 < p.1 then ENNReal.ofReal (Real.exp (-p.1)) * g p.2 else 0
  have hFm : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (((Real.continuous_exp.comp continuous_neg).measurable.comp
        measurable_fst).ennreal_ofReal.mul (hg.comp measurable_snd)) measurable_const
  have hL : ∫⁻ t, ∫⁻ s, F (t, s) ∂μ₀ ∂μ₀ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * ∫⁻ s in Ioo (0 : ℝ) t, g s := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hset : ∀ s : ℝ, F (t, s) =
        (Iio t).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-t)) * g s) s := fun s ↦ by
      by_cases hs : s < t <;> simp [F, hs]
    simp_rw [hset]
    rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, lintegral_const_mul _ hg]
  have hR : ∫⁻ s, ∫⁻ t, F (t, s) ∂μ₀ ∂μ₀ =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s)) * g s := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hset : ∀ t : ℝ, F (t, s) =
        (Ioi s).indicator (fun t ↦ g s * ENNReal.ofReal (Real.exp (-t))) t := fun t ↦ by
      by_cases ht : s < t <;> simp [F, ht, mul_comm]
    simp_rw [hset]
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hs0.le),
      lintegral_const_mul (g s)
        (by fun_prop : Measurable fun a : ℝ ↦ ENNReal.ofReal (Real.exp (-a)))]
    have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi s) volume := by
      simpa using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) s
    have hval_exp : ∫ t in Ioi s, Real.exp (-t) = Real.exp (-s) := by
      simpa using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) s
    rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), hval_exp, mul_comm]
  rw [← hL, lintegral_lintegral_swap hFm.aemeasurable, hR]

/-- **Exponentially weighted $L^1$ double-primitive integrability and decay (`\eqref{est11}`).**
If `φ : ℝ → EuclideanSpace ℝ (Fin N)` is continuous with compact support, then its double primitive
`ξ := w21FromSecondDeriv 0 0 φ` satisfies `‖ξ(t)‖ e^{-t} ∈ L¹(0, ∞)` and
`∫₀^∞ ‖ξ(t)‖ e^{-t} dt ≤ ∫₀^∞ ‖φ(t)‖ e^{-t} dt`. -/
theorem integrableOn_and_integral_norm_doublePrimitive_mul_exp_le
    {φ : ℝ → EuclideanSpace ℝ (Fin N)} (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    IntegrableOn (fun t ↦ ‖w21FromSecondDeriv 0 0 φ t‖ * Real.exp (-t)) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), ‖w21FromSecondDeriv 0 0 φ t‖ * Real.exp (-t) ≤
        ∫ t in Ioi (0 : ℝ), ‖φ t‖ * Real.exp (-t) := by
  let ξ₁ : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ ∫ r in (0 : ℝ)..s, φ r
  let ξ : ℝ → EuclideanSpace ℝ (Fin N) := w21FromSecondDeriv 0 0 φ
  have hφ_int : Integrable φ volume := hφc.integrable_of_hasCompactSupport hφs
  have hφ_exp_int : IntegrableOn (fun r ↦ ‖φ r‖ * Real.exp (-r)) (Ioi 0) volume := by
    refine (hφ_int.norm.integrableOn).mono'
      (hφc.norm.mul (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hr]))
  have hξ₁_cont : Continuous ξ₁ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hφc.intervalIntegrable a b) 0
  have hξ₁_enorm : ∀ s : ℝ, 0 ≤ s → ‖ξ₁ s‖ₑ ≤ ∫⁻ r in Ioo (0 : ℝ) s, ‖φ r‖ₑ := by
    intro s hs
    have hle : ‖ξ₁ s‖ ≤ ∫ r in (0 : ℝ)..s, ‖φ r‖ :=
      intervalIntegral.norm_integral_le_integral_norm hs
    have h1 : ‖ξ₁ s‖ₑ ≤ ENNReal.ofReal (∫ r in (0 : ℝ)..s, ‖φ r‖) := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hle
    rw [intervalIntegral.integral_of_le hs, ← restrict_Ioo_eq_restrict_Ioc,
      ofReal_integral_eq_lintegral_ofReal hφ_int.norm.integrableOn
        (Eventually.of_forall fun _ ↦ norm_nonneg _)] at h1
    simpa only [ofReal_norm] using h1
  have hξ_enorm : ∀ t : ℝ, 0 ≤ t →
      ‖ξ t‖ₑ ≤ ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ r in Ioo (0 : ℝ) s, ‖φ r‖ₑ := by
    intro t ht
    have hdef : ξ t = ∫ s in (0 : ℝ)..t, ξ₁ s := by simp [ξ, w21FromSecondDeriv_def, ξ₁]
    have hle : ‖ξ t‖ ≤ ∫ s in (0 : ℝ)..t, ‖ξ₁ s‖ := by
      rw [hdef]; exact intervalIntegral.norm_integral_le_integral_norm ht
    have h1 : ‖ξ t‖ₑ ≤ ∫⁻ s in Ioo (0 : ℝ) t, ‖ξ₁ s‖ₑ := by
      have h0 : ‖ξ t‖ₑ ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..t, ‖ξ₁ s‖) := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hle
      rw [intervalIntegral.integral_of_le ht,
        ofReal_integral_eq_lintegral_ofReal hξ₁_cont.norm.integrableOn_Ioc
          (Eventually.of_forall fun _ ↦ norm_nonneg _),
        ← restrict_Ioo_eq_restrict_Ioc] at h0
      simpa only [ofReal_norm] using h0
    refine h1.trans (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_)
    exact hξ₁_enorm s (mem_Ioo.mp hs).1.le
  have hmeas_inner : Measurable (fun s : ℝ ↦ ∫⁻ r in Ioo (0 : ℝ) s, ‖φ r‖ₑ) := by
    have heq : (fun s : ℝ ↦ ∫⁻ r in Ioo (0 : ℝ) s, ‖φ r‖ₑ) =
        fun s ↦ ENNReal.ofReal (if 0 ≤ s then ∫ r in (0 : ℝ)..s, ‖φ r‖ else 0) := by
      ext s
      split_ifs with hs
      · rw [intervalIntegral.integral_of_le hs, ← restrict_Ioo_eq_restrict_Ioc,
          ofReal_integral_eq_lintegral_ofReal hφ_int.norm.integrableOn
            (Eventually.of_forall fun _ ↦ norm_nonneg _)]
        simp [ofReal_norm]
      · simp [Ioo_eq_empty_of_le (not_le.mp hs).le]
    rw [heq]
    exact ((intervalIntegral.continuous_primitive (fun a b ↦ hφc.norm.intervalIntegrable a b)
      0).measurable.ite measurableSet_Ici measurable_const).ennreal_ofReal
  have hstep1 := lintegral_exp_mul_setLIntegral_le hφc.eNorm.measurable
  have hstep0 := lintegral_exp_mul_setLIntegral_le hmeas_inner
  have hξ_lint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖ξ t‖ * Real.exp (-t)) ≤
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (‖φ r‖ * Real.exp (-r)) := by
    calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖ξ t‖ * Real.exp (-t))
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
            ∫⁻ s in Ioo (0 : ℝ) t, ∫⁻ r in Ioo (0 : ℝ) s, ‖φ r‖ₑ := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          rw [ENNReal.ofReal_mul (norm_nonneg _), mul_comm, ofReal_norm]
          gcongr
          exact hξ_enorm t (mem_Ioi.mp ht).le
      _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r)) * ‖φ r‖ₑ := hstep0.trans hstep1
      _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (‖φ r‖ * Real.exp (-r)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
          rw [ENNReal.ofReal_mul (norm_nonneg _), mul_comm, ofReal_norm]
  have hξ_cont : Continuous ξ := by
    have h2 : Continuous (fun t ↦ (0 : EuclideanSpace ℝ (Fin N)) + ∫ s in (0 : ℝ)..t, ξ₁ s) :=
      continuous_const.add
        (intervalIntegral.continuous_primitive (fun a b ↦ hξ₁_cont.intervalIntegrable a b) 0)
    have heq : ξ = fun t ↦ (0 : EuclideanSpace ℝ (Fin N)) + ∫ s in (0 : ℝ)..t, ξ₁ s := by
      funext t
      have hw := w21FromSecondDeriv_def 0 0 φ t
      simpa only [ξ, zero_add, ξ₁] using hw
    rwa [heq]
  have hξ_int : IntegrableOn (fun t ↦ ‖ξ t‖ * Real.exp (-t)) (Ioi 0) volume := by
    refine ⟨(hξ_cont.norm.mul (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable, ?_⟩
    have hlt : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (‖φ r‖ * Real.exp (-r)) < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hφ_exp_int
        (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top
    simpa [HasFiniteIntegral,
      Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
      using hξ_lint.trans_lt hlt
  refine ⟨hξ_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),
    ofReal_integral_eq_lintegral_ofReal hξ_int
      (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),
    ofReal_integral_eq_lintegral_ofReal hφ_exp_int
      (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  exact hξ_lint

/-- Corollary of `integrableOn_and_integral_norm_doublePrimitive_mul_exp_le` (`\eqref{est11}`). -/
theorem integral_norm_doublePrimitive_mul_exp_le {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    ∫ t in Ioi (0 : ℝ), ‖w21FromSecondDeriv 0 0 φ t‖ * Real.exp (-t) ≤
      ∫ t in Ioi (0 : ℝ), ‖φ t‖ * Real.exp (-t) :=
  (integrableOn_and_integral_norm_doublePrimitive_mul_exp_le hφc hφs).2

end WeightedL1Primitive

/-! ### Uniform $L^\infty$ and $W^{2,\infty}$ estimates (Lemma 3.1, ) -/

section Equibound

private lemma continuous_w21FromSecondDeriv {η : ℝ → EuclideanSpace ℝ (Fin N)}
    (hηc : Continuous η) : Continuous (w21FromSecondDeriv 0 0 η) := by
  have h1' := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b ↦ hηc.intervalIntegrable a b) 0
  have h2' := (continuous_const (y := (0 : EuclideanSpace ℝ (Fin N)))).add
    (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ h1'.intervalIntegrable a b) 0)
  have heq : w21FromSecondDeriv 0 0 η = fun r ↦ (0 : EuclideanSpace ℝ (Fin N)) +
      ∫ s in (0 : ℝ)..r, ∫ u in (0 : ℝ)..s, η u := by
    funext r
    have hw := w21FromSecondDeriv_def 0 0 η r
    simpa only [zero_add] using hw
  rwa [heq]

private lemma physicalMinimizer_integral_inner_test_eq {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) (h : ℕ+)
    {φ : ℝ → EuclideanSpace ℝ (Fin N)} (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    ∫ t in Ioi (0 : ℝ),
        ⟪φ t, w21SecondDeriv (physicalMinimizer m hm u₀ v₀ hf_h h) t⟫_ℝ =
      (m * (h : ℝ))⁻¹ *
        ∫ s in Ioi (0 : ℝ),
          ⟪f_h ((h : ℝ)⁻¹ * s),
            w21FromSecondDeriv 0 0 (fun r ↦ Real.exp r • φ ((h : ℝ)⁻¹ * r)) s⟫_ℝ *
            Real.exp (-s) := by
  have hb : (0 : ℝ) < h := by positivity
  let η : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ Real.exp s • φ ((h : ℝ)⁻¹ * s)
  have hη_cont : Continuous η :=
    Real.continuous_exp.smul (hφc.comp (continuous_const.mul continuous_id))
  have hη_loc : ∀ T : ℝ, 0 < T → IntegrableOn η (Ioo 0 T) volume := fun _ _ ↦
    (hη_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hξ_deriv := hasW21LocDeriv_w21FromSecondDeriv 0 0 hη_loc
  let ψ : ℝ → EuclideanSpace ℝ (Fin N) :=
    ((h : ℝ) ^ 2)⁻¹ • fun t ↦ w21FromSecondDeriv 0 0 η ((h : ℝ) * t)
  have hψ_w21 : IsW21Loc ψ := (hξ_deriv.isW21Loc.scale hb).smul _
  have hψ0 : w21TraceZero ψ = 0 := by
    change w21TraceZero (((h : ℝ) ^ 2)⁻¹ • fun t ↦ w21FromSecondDeriv 0 0 η ((h : ℝ) * t)) = 0
    rw [w21TraceZero_smul (hξ_deriv.isW21Loc.scale hb), w21TraceZero_scale hξ_deriv.isW21Loc hb,
      w21TraceZero_w21FromSecondDeriv 0 0 hη_loc, smul_zero]
  have hψ1 : w21DerivTraceZero ψ = 0 := by
    change w21DerivTraceZero (((h : ℝ) ^ 2)⁻¹ • fun t ↦ w21FromSecondDeriv 0 0 η ((h : ℝ) * t)) = 0
    rw [w21DerivTraceZero_smul (hξ_deriv.isW21Loc.scale hb),
      w21DerivTraceZero_scale hξ_deriv.isW21Loc hb,
      w21DerivTraceZero_w21FromSecondDeriv 0 0 hη_loc, smul_zero, smul_zero]
  have hψ_sec : w21SecondDeriv ψ =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ Real.exp ((h : ℝ) * t) • φ t := by
    refine (w21SecondDeriv_ae_eq_smul (hξ_deriv.isW21Loc.scale hb) (((h : ℝ) ^ 2)⁻¹)).trans ?_
    have hsc := w21SecondDeriv_ae_eq_scale hξ_deriv.isW21Loc hb
    have hfrom :=
      (ae_comp_mul_left_Ioi_iff hb).2 (w21SecondDeriv_ae_eq_w21FromSecondDeriv 0 0 hη_loc)
    filter_upwards [hsc, hfrom] with t ht1 ht2
    simp only [Pi.smul_apply] at ht1 ⊢
    rw [ht1, ht2, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hb.ne'), one_smul]
    simp [η]
  have hψ_adm : IsAdmissibleAt (h : ℝ) ψ := by
    rw [isAdmissibleAt_iff]
    refine ⟨hψ_w21, ?_⟩
    have hcomp_cont : Continuous (fun t ↦ Real.exp ((h : ℝ) * t) • φ t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul hφc
    have hmem : MemLp (fun t ↦ Real.exp ((h : ℝ) * t) • φ t) 2 (expWeightMeasure (h : ℝ)) := by
      refine (memLp_two_expWeightMeasure_iff (h : ℝ) hcomp_cont.aestronglyMeasurable).2 ?_
      have hsupp_prod : HasCompactSupport
          (fun t ↦ ‖Real.exp ((h : ℝ) * t) • φ t‖ ^ 2 * Real.exp (-(h : ℝ) * t)) :=
        hφs.mono' fun t ht ↦ subset_tsupport φ (by
          rw [Function.mem_support] at ht ⊢
          intro hφ0
          exact ht (by simp [hφ0]))
      have h_int : Integrable
          (fun t ↦ ‖Real.exp ((h : ℝ) * t) • φ t‖ ^ 2 * Real.exp (-(h : ℝ) * t)) volume :=
        ((hcomp_cont.norm.pow 2).mul
          (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
          hsupp_prod
      exact h_int.integrableOn
    exact hmem.ae_eq (ae_expWeightMeasure_iff.2 hψ_sec.symm)
  have hel := physicalMinimizer_eulerLagrange (u₀ := u₀) (v₀ := v₀) hm hf_h hψ_adm hψ0 hψ1
  obtain ⟨y_h, hy_eq⟩ : ∃ y_h, y_h = physicalMinimizer m hm u₀ v₀ hf_h h := ⟨_, rfl⟩
  rw [← hy_eq] at hel ⊢
  have hL_eq :
      (m / (h : ℝ) ^ 2) *
          ∫ t in Ioi (0 : ℝ),
            ⟪w21SecondDeriv y_h t, w21SecondDeriv ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t) =
        (m / (h : ℝ) ^ 2) *
          ∫ t in Ioi (0 : ℝ), ⟪φ t, w21SecondDeriv y_h t⟫_ℝ := by
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hψ_sec] with t ht
    rw [ht, inner_smul_right, real_inner_comm]
    have hexp : Real.exp ((h : ℝ) * t) * Real.exp (-(h : ℝ) * t) = 1 := by
      rw [← Real.exp_add, show (h : ℝ) * t + -(h : ℝ) * t = 0 by ring, Real.exp_zero]
    calc Real.exp ((h : ℝ) * t) * ⟪φ t, w21SecondDeriv y_h t⟫_ℝ * Real.exp (-(h : ℝ) * t)
        = (Real.exp ((h : ℝ) * t) * Real.exp (-(h : ℝ) * t)) * ⟪φ t, w21SecondDeriv y_h t⟫_ℝ := by
          ring
      _ = ⟪φ t, w21SecondDeriv y_h t⟫_ℝ := by rw [hexp, one_mul]
  have hR_eq :
      ∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t) =
        ((h : ℝ) ^ 3)⁻¹ *
          ∫ s in Ioi (0 : ℝ),
            ⟪f_h ((h : ℝ)⁻¹ * s), w21FromSecondDeriv 0 0 η s⟫_ℝ * Real.exp (-s) := by
    have hξ_cont : Continuous (w21FromSecondDeriv 0 0 η) := continuous_w21FromSecondDeriv hη_cont
    have hcongr :
        ∫ t in Ioi (0 : ℝ), ⟪f_h t, w21Rep ψ t⟫_ℝ * Real.exp (-(h : ℝ) * t) =
          ∫ t in Ioi (0 : ℝ),
            ((h : ℝ) ^ 2)⁻¹ *
              (⟪f_h ((h : ℝ)⁻¹ * ((h : ℝ) * t)), w21FromSecondDeriv 0 0 η ((h : ℝ) * t)⟫_ℝ *
                Real.exp (-((h : ℝ) * t))) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      have hcont : ContinuousOn
          (fun r ↦ ((h : ℝ) ^ 2)⁻¹ • w21FromSecondDeriv 0 0 η ((h : ℝ) * r)) (Ici 0) :=
        ((hξ_cont.comp (continuous_const.mul continuous_id)).const_smul
          (((h : ℝ) ^ 2)⁻¹)).continuousOn
      have hrep_t : w21Rep ψ t = ((h : ℝ) ^ 2)⁻¹ • w21FromSecondDeriv 0 0 η ((h : ℝ) * t) :=
        (eqOn_w21Rep_of_continuousOn hψ_w21 hcont EventuallyEq.rfl ht0).symm
      rw [hrep_t, inner_smul_right, inv_mul_cancel_left₀ hb.ne', neg_mul]
      ring
    rw [hcongr, integral_const_mul,
      integral_comp_mul_left_Ioi
        (fun s ↦ ⟪f_h ((h : ℝ)⁻¹ * s), w21FromSecondDeriv 0 0 η s⟫_ℝ * Real.exp (-s)) 0 hb,
      mul_zero, smul_eq_mul, ← mul_assoc]
    congr 1
    ring
  rw [hL_eq, hR_eq] at hel
  have hmne : m ≠ 0 := hm.ne'
  have hhne : (h : ℝ) ≠ 0 := hb.ne'
  have hmul := congrArg (fun z : ℝ ↦ ((h : ℝ) ^ 2 / m) * z) hel
  have hL' : ((h : ℝ) ^ 2 / m) * ((m / (h : ℝ) ^ 2) *
      ∫ t in Ioi (0 : ℝ), ⟪φ t, w21SecondDeriv y_h t⟫_ℝ) =
      ∫ t in Ioi (0 : ℝ), ⟪φ t, w21SecondDeriv y_h t⟫_ℝ := by
    rw [← mul_assoc, div_mul_div_cancel₀ hmne, div_self (pow_ne_zero 2 hhne), one_mul]
  have hR' : ((h : ℝ) ^ 2 / m) * (((h : ℝ) ^ 3)⁻¹ *
      ∫ s in Ioi (0 : ℝ),
        ⟪f_h ((h : ℝ)⁻¹ * s), w21FromSecondDeriv 0 0 η s⟫_ℝ * Real.exp (-s)) =
      (m * (h : ℝ))⁻¹ *
        ∫ s in Ioi (0 : ℝ),
          ⟪f_h ((h : ℝ)⁻¹ * s), w21FromSecondDeriv 0 0 η s⟫_ℝ * Real.exp (-s) := by
    rw [← mul_assoc]
    congr 1
    field_simp [hmne, hhne]
  rw [hL', hR'] at hmul
  simpa only [η] using hmul

private lemma physicalMinimizer_enorm_integral_inner_test_le {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) (h : ℕ+)
    {φ : ℝ → EuclideanSpace ℝ (Fin N)} (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    ‖∫ t in Ioi (0 : ℝ),
        ⟪φ t, w21SecondDeriv (physicalMinimizer m hm u₀ v₀ hf_h h) t⟫_ℝ‖ₑ ≤
      ENNReal.ofReal m⁻¹ * eLpNorm f_h ∞ (volume.restrict (Ioi 0)) *
        ∫⁻ t in Ioi (0 : ℝ), ‖φ t‖ₑ := by
  have hb : (0 : ℝ) < h := by positivity
  obtain ⟨η, hη_eq⟩ :
      ∃ η : ℝ → EuclideanSpace ℝ (Fin N), η = fun s ↦ Real.exp s • φ ((h : ℝ)⁻¹ * s) := ⟨_, rfl⟩
  have hη_cont : Continuous η := by
    rw [hη_eq]
    exact Real.continuous_exp.smul (hφc.comp (continuous_const.mul continuous_id))
  have hη_supp : HasCompactSupport η := by
    obtain ⟨R, hR⟩ := hφs.isCompact.bddAbove
    obtain ⟨L, hL⟩ := hφs.isCompact.bddBelow
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (h : ℝ) * L) (b := (h : ℝ) * R)) fun s hs ↦ ?_
    rw [hη_eq, Function.mem_support] at hs
    have hφ0 : φ ((h : ℝ)⁻¹ * s) ≠ 0 := fun h0 ↦ hs (by simp [h0])
    have hmem : (h : ℝ)⁻¹ * s ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hφ0)
    exact ⟨(le_inv_mul_iff₀ hb).mp (hL hmem), (inv_mul_le_iff₀ hb).mp (hR hmem)⟩
  have hid :
      ∫ t in Ioi (0 : ℝ), ⟪φ t, w21SecondDeriv (physicalMinimizer m hm u₀ v₀ hf_h h) t⟫_ℝ =
        (m * (h : ℝ))⁻¹ *
          ∫ s in Ioi (0 : ℝ),
            ⟪f_h ((h : ℝ)⁻¹ * s), w21FromSecondDeriv 0 0 η s⟫_ℝ * Real.exp (-s) := by
    rw [hη_eq]
    exact physicalMinimizer_integral_inner_test_eq hm u₀ v₀ hf_h h hφc hφs
  obtain ⟨y_h, hy_eq⟩ : ∃ y_h, y_h = physicalMinimizer m hm u₀ v₀ hf_h h := ⟨_, rfl⟩
  rw [← hy_eq] at hid ⊢
  obtain ⟨hξ_int, hξ_bound⟩ := integrableOn_and_integral_norm_doublePrimitive_mul_exp_le
    hη_cont hη_supp
  obtain ⟨M_f, hMf_eq⟩ : ∃ M_f, M_f = (eLpNorm f_h ∞ (volume.restrict (Ioi 0))).toReal := ⟨_, rfl⟩
  have hMf_nn : 0 ≤ M_f := hMf_eq ▸ ENNReal.toReal_nonneg
  have hscaled_ess : ∀ᵐ s ∂volume.restrict (Ioi 0), ‖f_h ((h : ℝ)⁻¹ * s)‖ ≤ M_f := by
    have hae := (ae_comp_mul_left_Ioi_iff (inv_pos.mpr hb)).2
      (ae_le_eLpNormEssSup (f := f_h) (μ := volume.restrict (Ioi 0)))
    filter_upwards [hae] with s hs
    rw [← eLpNorm_exponent_top hf_h.aestronglyMeasurable] at hs
    rw [hMf_eq]
    exact ENNReal.toReal_mono hf_h.eLpNorm_lt_top.ne hs
  have hint_bound :
      ‖∫ s in Ioi (0 : ℝ), ⟪f_h ((h : ℝ)⁻¹ * s), w21FromSecondDeriv 0 0 η s⟫_ℝ * Real.exp (-s)‖ ≤
        M_f * ∫ s in Ioi (0 : ℝ), ‖w21FromSecondDeriv 0 0 η s‖ * Real.exp (-s) := by
    calc ‖∫ s in Ioi (0 : ℝ), ⟪f_h ((h : ℝ)⁻¹ * s), w21FromSecondDeriv 0 0 η s⟫_ℝ * Real.exp (-s)‖
        ≤ ∫ s in Ioi (0 : ℝ),
            ‖⟪f_h ((h : ℝ)⁻¹ * s), w21FromSecondDeriv 0 0 η s⟫_ℝ * Real.exp (-s)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioi (0 : ℝ), M_f * (‖w21FromSecondDeriv 0 0 η s‖ * Real.exp (-s)) := by
          refine integral_mono_ae ?_ (hξ_int.const_mul M_f) ?_
          · refine (hξ_int.const_mul M_f).mono' ?_ ?_
            · have hm1 := (aestronglyMeasurable_comp_mul_left_Ioi_iff (inv_pos.mpr hb)).2
                hf_h.aestronglyMeasurable
              exact ((continuous_inner.comp_aestronglyMeasurable
                (hm1.prodMk (continuous_w21FromSecondDeriv hη_cont).aestronglyMeasurable)).mul
                (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable).norm
            · filter_upwards [hscaled_ess] with s hs
              rw [norm_norm, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
                (Real.exp_pos _).le
          · filter_upwards [hscaled_ess] with s hs
            rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
              (Real.exp_pos _).le
      _ = M_f * ∫ s in Ioi (0 : ℝ), ‖w21FromSecondDeriv 0 0 η s‖ * Real.exp (-s) :=
          integral_const_mul _ _
  have hη_scale_int :
      ∫ s in Ioi (0 : ℝ), ‖η s‖ * Real.exp (-s) = (h : ℝ) * ∫ t in Ioi (0 : ℝ), ‖φ t‖ := by
    have heq : (fun s : ℝ ↦ ‖η s‖ * Real.exp (-s)) = fun s ↦ ‖φ ((h : ℝ)⁻¹ * s)‖ := by
      ext s
      simp only [hη_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [mul_comm (Real.exp s), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        mul_one]
    rw [heq, integral_comp_mul_left_Ioi (fun t ↦ ‖φ t‖) 0 (inv_pos.mpr hb), mul_zero,
      inv_inv, smul_eq_mul]
  have hreal_bound :
      ‖∫ t in Ioi (0 : ℝ), ⟪φ t, w21SecondDeriv y_h t⟫_ℝ‖ ≤
        m⁻¹ * M_f * ∫ t in Ioi (0 : ℝ), ‖φ t‖ := by
    rw [hid, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hm.le hb.le))]
    have hstep := mul_le_mul_of_nonneg_left
      (hint_bound.trans (mul_le_mul_of_nonneg_left (hξ_bound.trans_eq hη_scale_int) hMf_nn))
      (inv_nonneg.mpr (mul_nonneg hm.le hb.le))
    refine hstep.trans_eq ?_
    rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_right_comm m⁻¹ (h : ℝ)⁻¹ M_f,
      mul_assoc (m⁻¹ * M_f) (h : ℝ)⁻¹ (h : ℝ), inv_mul_cancel₀ hb.ne', mul_one]
  have hφ_norm_int : IntegrableOn (fun t ↦ ‖φ t‖) (Ioi 0) volume :=
    (hφc.integrable_of_hasCompactSupport hφs).norm.integrableOn
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hreal_bound).trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr hm.le), ENNReal.ofReal_mul hMf_nn,
    hMf_eq, ENNReal.ofReal_toReal hf_h.eLpNorm_lt_top.ne,
    ofReal_integral_eq_lintegral_ofReal hφ_norm_int (Eventually.of_forall fun _ ↦ norm_nonneg _),
    ← mul_assoc]
  simp only [ofReal_norm]
  exact le_rfl

/-- **Uniform $L^\infty(\mathbb{R}^+)$ bound on $\overline{\mathbf{y}}_h''$
(`Lemma 3.1`, , `\eqref{est16}`).** For every `h : ℕ+`,
`‖y_h''‖_{L^∞(0, ∞)} ≤ m⁻¹ ‖f_h‖_{L^∞(0, ∞)}`. -/
theorem physicalMinimizer_secondDeriv_eLpNorm_top_le {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) (h : ℕ+) :
    eLpNorm (w21SecondDeriv (physicalMinimizer m hm u₀ v₀ hf_h h)) ∞
        (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal m⁻¹ * eLpNorm f_h ∞ (volume.restrict (Ioi 0)) := by
  have hy_mem := mem_physicalAdmissibleSet_iff.mp (physicalMinimizer_mem m hm u₀ v₀ hf_h h)
  obtain ⟨y_h, hy_eq⟩ : ∃ y_h, y_h = physicalMinimizer m hm u₀ v₀ hf_h h := ⟨_, rfl⟩
  rw [← hy_eq] at hy_mem ⊢
  let Ω : TopologicalSpace.Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let ρ : Measure Ω := Measure.comap Subtype.val volume
  let C : ℝ≥0∞ := ENNReal.ofReal m⁻¹ * eLpNorm f_h ∞ (volume.restrict (Ioi 0))
  have hC_ne_top : C ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_h.eLpNorm_lt_top.ne
  have hloc : LocallyIntegrable (fun x : Ω ↦ w21SecondDeriv y_h x.1) ρ := by
    refine locallyIntegrable_iff.2 fun K hK ↦ ?_
    obtain ⟨R, hR⟩ := (hK.image continuous_subtype_val).isBounded.subset_closedBall (0 : ℝ)
    set T : ℝ := max R 0 + 1
    have hT : 0 < T := by positivity
    have hsub : Subtype.val '' K ⊆ Ioo 0 T := by
      rintro _ ⟨x, hx, rfl⟩
      have hx_le : x.1 ≤ R := by
        have hd : dist x.1 0 ≤ R := hR ⟨x, hx, rfl⟩
        rw [Real.dist_eq, sub_zero] at hd
        exact le_trans (le_abs_self _) hd
      exact ⟨x.2, lt_of_le_of_lt (hx_le.trans (le_max_left R 0)) (lt_add_one _)⟩
    have hint_T : IntegrableOn (w21SecondDeriv y_h) (Subtype.val '' K ∩ Ioi 0) volume :=
      (hy_mem.1.isW21Loc.hasW21LocDeriv.integrableOn_Ioo hT).mono_set
        (inter_subset_left.trans hsub)
    have hint_ind : IntegrableOn ((Subtype.val '' K).indicator (w21SecondDeriv y_h))
        (Ioi 0) volume :=
      (integrableOn_indicator_iff
        (hK.image continuous_subtype_val).measurableSet.nullMeasurableSet).2 hint_T
    have hint_comap := (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hint_ind
    rw [← inter_univ K]
    refine (integrableOn_indicator_iff hK.measurableSet.nullMeasurableSet).1
      (integrableOn_univ.2 (hint_comap.congr (Eventually.of_forall fun x ↦ ?_)))
    by_cases hx : x ∈ K
    · simp [hx]
    · have hnot : x.1 ∉ Subtype.val '' K := fun ⟨y, hy, hyx⟩ ↦ hx (Subtype.ext hyx ▸ hy)
      simp [hx, hnot]
  have hae_Ω : ∀ᵐ x : Ω ∂ρ, ‖w21SecondDeriv y_h x.1‖ₑ ≤ C := by
    refine TauCeti.ae_enorm_le_of_forall_enorm_integral_inner_le hloc measurable_const
      (fun K hK ↦ ?_) fun U hU φ hφU hφ1 ↦ ?_
    · rw [setLIntegral_const]
      have hK_fin : ρ K < ∞ := by
        change (Measure.comap Subtype.val volume) K < ∞
        rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply]
        exact (hK.image continuous_subtype_val).measure_lt_top
      exact ENNReal.mul_ne_top hC_ne_top hK_fin.ne
    have hint_eq : ∫ x : Ω, ⟪φ x, w21SecondDeriv y_h x.1⟫_ℝ ∂ρ =
        ∫ t in Ioi (0 : ℝ), ⟪(φ : ℝ → EuclideanSpace ℝ (Fin N)) t, w21SecondDeriv y_h t⟫_ℝ :=
      integral_subtype_comap measurableSet_Ioi
        (fun t ↦ ⟪(φ : ℝ → EuclideanSpace ℝ (Fin N)) t, w21SecondDeriv y_h t⟫_ℝ)
    rw [hint_eq]
    have hbound := physicalMinimizer_enorm_integral_inner_test_le hm u₀ v₀ hf_h h
      φ.continuous φ.hasCompactSupport
    rw [← hy_eq] at hbound
    refine hbound.trans ?_
    have hsupp : ∫⁻ t in Ioi (0 : ℝ), ‖(φ : ℝ → EuclideanSpace ℝ (Fin N)) t‖ₑ ≤
        ∫⁻ x : Ω in Subtype.val ⁻¹' (U : Set ℝ), (1 : ℝ≥0∞) ∂ρ := by
      have h1 : ∫⁻ t in Ioi (0 : ℝ), ‖(φ : ℝ → EuclideanSpace ℝ (Fin N)) t‖ₑ ≤
          ∫⁻ t in (U : Set ℝ), (1 : ℝ≥0∞) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator U.isOpen.measurableSet]
        refine lintegral_mono fun t ↦ ?_
        by_cases htU : t ∈ (U : Set ℝ)
        · rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from hU htU),
            Set.indicator_of_mem htU, ← ofReal_norm]
          exact ENNReal.ofReal_le_one.mpr (hφ1 t)
        · have h0 : (φ : ℝ → EuclideanSpace ℝ (Fin N)) t = 0 :=
            image_eq_zero_of_notMem_tsupport fun hmem ↦ htU (hφU hmem)
          simp [Set.indicator_of_notMem htU, h0]
      refine h1.trans_eq ?_
      rw [setLIntegral_const, setLIntegral_const, one_mul, one_mul]
      change volume (U : Set ℝ) = (Measure.comap Subtype.val volume) (Subtype.val ⁻¹' (U : Set ℝ))
      rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply]
      congr 1
      ext x
      change x ∈ (U : Set ℝ) ↔ ∃ y : Ω, y.1 ∈ (U : Set ℝ) ∧ y.1 = x
      exact ⟨fun hx ↦ ⟨⟨x, hU hx⟩, hx, rfl⟩, fun ⟨y, hyU, hyx⟩ ↦ hyx ▸ hyU⟩
    rw [setLIntegral_const, one_mul] at hsupp
    rw [setLIntegral_const]
    dsimp only [C]
    gcongr
  have hae_Ioi : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖w21SecondDeriv y_h t‖ₑ ≤ C := by
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
    rw [ae_iff] at hae_Ω
    change (Measure.comap Subtype.val volume) {x : Ω | ¬ ‖w21SecondDeriv y_h x.1‖ₑ ≤ C} = 0 at hae_Ω
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply] at hae_Ω
    have hpre : Subtype.val '' {x : Ω | ¬ ‖w21SecondDeriv y_h x.1‖ₑ ≤ C} =
        {t | t ∈ Ioi (0 : ℝ) ∧ ¬ ‖w21SecondDeriv y_h t‖ₑ ≤ C} := by
      ext t
      change (∃ x : Ω, ¬ ‖w21SecondDeriv y_h x.1‖ₑ ≤ C ∧ x.1 = t) ↔
        t ∈ Ioi (0 : ℝ) ∧ ¬ ‖w21SecondDeriv y_h t‖ₑ ≤ C
      exact ⟨fun ⟨x, hnot, hxt⟩ ↦ ⟨hxt ▸ x.2, hxt ▸ hnot⟩,
        fun ⟨ht, hnot⟩ ↦ ⟨⟨t, ht⟩, hnot, rfl⟩⟩
    simp only [not_imp]
    rwa [← hpre]
  rw [eLpNorm_exponent_top hy_mem.1.isW21Loc.aestronglyMeasurable_secondDeriv]
  exact essSup_le_of_ae_le C hae_Ioi

/-- `w21SecondDeriv (physicalMinimizer ...)` belongs to `L^∞(0, ∞)`
(`Lemma 3.1`, ). -/
theorem physicalMinimizer_secondDeriv_memLp_top {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) (h : ℕ+) :
    MemLp (w21SecondDeriv (physicalMinimizer m hm u₀ v₀ hf_h h)) ∞
      (volume.restrict (Ioi 0)) := by
  rw [memLp_iff]
  exact (physicalMinimizer_secondDeriv_eLpNorm_top_le hm u₀ v₀ hf_h h).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_h.eLpNorm_lt_top)

/-- For every `T > 0`, `physicalMinimizer m hm u₀ v₀ hf_h h` belongs to
`W^{2,∞}((0, T); ℝ^N)` (`Lemma 3.1`, ). -/
theorem physicalMinimizer_isW2InfOn {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) (h : ℕ+) {T : ℝ} (hT : 0 < T) :
    MeasureTheory.IsW2InfOn (physicalMinimizer m hm u₀ v₀ hf_h h) T := by
  have hy_mem := mem_physicalAdmissibleSet_iff.mp (physicalMinimizer_mem m hm u₀ v₀ hf_h h)
  have hsec := physicalMinimizer_secondDeriv_memLp_top hm u₀ v₀ hf_h h
  exact hy_mem.1.isW21Loc.isW2InfOn_of_memLp_secondDeriv hT
    (hsec.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))

/-- Uniform $L^\infty(\mathbb{R}^+)$ bound in terms of `⨆ k, ‖f_k‖_{L^∞(0, ∞)}`
(`Lemma 3.1`, ). -/
theorem physicalMinimizer_secondDeriv_eLpNorm_top_le_iSup {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : ∀ k : ℕ+, MemLp (f_h k) ∞ (volume.restrict (Ioi 0))) (h : ℕ+) :
    eLpNorm (w21SecondDeriv (physicalMinimizer m hm u₀ v₀ (hf_h h) h)) ∞
        (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal m⁻¹ * ⨆ k : ℕ+, eLpNorm (f_h k) ∞ (volume.restrict (Ioi 0)) := by
  refine (physicalMinimizer_secondDeriv_eLpNorm_top_le hm u₀ v₀ (hf_h h) h).trans ?_
  gcongr
  exact le_iSup (fun k ↦ eLpNorm (f_h k) ∞ (volume.restrict (Ioi 0))) h

/-- Pointwise bound `\eqref{est18*}` on the first derivative `y_h'` on `[0, T]`:
`‖y_h'(t)‖ ≤ ‖v₀‖ + (T / m) ‖f_h‖_{L^∞(0, ∞)}` for all `t ∈ [0, T]`. -/
theorem norm_w21FirstDerivRep_physicalMinimizer_le {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) (h : ℕ+)
    {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖w21FirstDerivRep (physicalMinimizer m hm u₀ v₀ hf_h h) t‖ ≤
      ‖v₀‖ + (T / m) * (eLpNorm f_h ∞ (volume.restrict (Ioi 0))).toReal := by
  have hy_mem := mem_physicalAdmissibleSet_iff.mp (physicalMinimizer_mem m hm u₀ v₀ hf_h h)
  have hsec := physicalMinimizer_secondDeriv_eLpNorm_top_le hm u₀ v₀ hf_h h
  obtain ⟨y_h, hy_eq⟩ : ∃ y_h, y_h = physicalMinimizer m hm u₀ v₀ hf_h h := ⟨_, rfl⟩
  rw [← hy_eq] at hy_mem hsec ⊢
  obtain ⟨M_f, hMf_eq⟩ : ∃ M_f, M_f = (eLpNorm f_h ∞ (volume.restrict (Ioi 0))).toReal := ⟨_, rfl⟩
  rw [← hMf_eq]
  have hae_bound : ∀ᵐ s ∂volume.restrict (Ioi 0), ‖w21SecondDeriv y_h s‖ ≤ m⁻¹ * M_f := by
    have hae := ae_le_eLpNormEssSup (f := w21SecondDeriv y_h) (μ := volume.restrict (Ioi 0))
    rw [← eLpNorm_exponent_top hy_mem.1.isW21Loc.aestronglyMeasurable_secondDeriv] at hae
    filter_upwards [hae] with s hs
    have h1 := hs.trans hsec
    rw [← ENNReal.ofReal_toReal hf_h.eLpNorm_lt_top.ne, ← hMf_eq,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le), ← ofReal_norm] at h1
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hm.le) (hMf_eq ▸ ENNReal.toReal_nonneg))]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  have hrep : w21FirstDerivRep y_h t = v₀ + ∫ s in (0 : ℝ)..t, w21SecondDeriv y_h s := by
    have hae_d :
        ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt (w21FirstDerivRep y_h) (w21SecondDeriv y_h s) s := by
      rw [uIoc_of_le ht0]
      exact ((ae_restrict_iff' measurableSet_Icc).1
        (ae_hasDerivAt_w21FirstDerivRep hy_mem.1.isW21Loc ht0)).mono
        fun _ hs hmem ↦ hs (Ioc_subset_Icc_self hmem)
    have hibp := (absolutelyContinuousOnInterval_w21FirstDerivRep
      hy_mem.1.isW21Loc ht0).integral_eq_sub_of_ae_hasDerivAt hae_d
    rw [w21FirstDerivRep_zero, hy_mem.2.2] at hibp
    exact eq_add_of_sub_eq' hibp.symm
  rw [hrep]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (intervalIntegral.norm_integral_le_integral_norm ht0).trans ?_
  rw [intervalIntegral.integral_of_le ht0]
  have hint_norm : IntegrableOn (fun s ↦ ‖w21SecondDeriv y_h s‖) (Ioc 0 t) volume := by
    rcases ht0.eq_or_lt with rfl | htpos
    · simp
    · have hi : IntegrableOn (fun s ↦ ‖w21SecondDeriv y_h s‖) (Ioo 0 t) volume :=
        (hy_mem.1.isW21Loc.hasW21LocDeriv.integrableOn_Ioo htpos).norm
      exact hi.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hsub_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖w21SecondDeriv y_h s‖ ≤ m⁻¹ * M_f :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hae_bound
  have hle_const : ∫ s in Ioc (0 : ℝ) t, ‖w21SecondDeriv y_h s‖ ≤ ∫ _ in Ioc (0 : ℝ) t, m⁻¹ * M_f :=
    integral_mono_ae hint_norm (integrableOn_const (by simp)) hsub_ae
  refine hle_const.trans ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal ht0]
  have hMf_nn : 0 ≤ M_f := hMf_eq ▸ ENNReal.toReal_nonneg
  calc t * (m⁻¹ * M_f) ≤ T * (m⁻¹ * M_f) :=
        mul_le_mul_of_nonneg_right htT (mul_nonneg (inv_nonneg.mpr hm.le) hMf_nn)
    _ = (T / m) * M_f := by ring

/-- Pointwise bound `\eqref{est17*}` on `y_h` on `[0, T]`:
`‖y_h(t)‖ ≤ ‖u₀‖ + T ‖v₀‖ + (T^2 / (2 m)) ‖f_h‖_{L^∞(0, ∞)}` for all `t ∈ [0, T]`. -/
theorem norm_physicalMinimizer_le {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : MemLp f_h ∞ (volume.restrict (Ioi 0))) (h : ℕ+)
    {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖physicalMinimizer m hm u₀ v₀ hf_h h t‖ ≤
      ‖u₀‖ + T * ‖v₀‖ + (T ^ 2 / (2 * m)) * (eLpNorm f_h ∞ (volume.restrict (Ioi 0))).toReal := by
  have hy_mem := mem_physicalAdmissibleSet_iff.mp (physicalMinimizer_mem m hm u₀ v₀ hf_h h)
  have hsec := physicalMinimizer_secondDeriv_eLpNorm_top_le hm u₀ v₀ hf_h h
  have hrep_eq := w21Rep_physicalMinimizer m hm u₀ v₀ hf_h h ht0
  obtain ⟨y_h, hy_eq⟩ : ∃ y_h, y_h = physicalMinimizer m hm u₀ v₀ hf_h h := ⟨_, rfl⟩
  rw [← hy_eq] at hy_mem hsec hrep_eq ⊢
  have htaylor := w21Rep_eq_taylor_integral hy_mem.1.isW21Loc ht0
  rw [hrep_eq, hy_mem.2.1, hy_mem.2.2] at htaylor
  rw [htaylor]
  obtain ⟨M_f, hMf_eq⟩ : ∃ M_f, M_f = (eLpNorm f_h ∞ (volume.restrict (Ioi 0))).toReal := ⟨_, rfl⟩
  rw [← hMf_eq]
  have hMf_nn : 0 ≤ M_f := hMf_eq ▸ ENNReal.toReal_nonneg
  have hae_bound : ∀ᵐ s ∂volume.restrict (Ioi 0), ‖w21SecondDeriv y_h s‖ ≤ m⁻¹ * M_f := by
    have hae := ae_le_eLpNormEssSup (f := w21SecondDeriv y_h) (μ := volume.restrict (Ioi 0))
    rw [← eLpNorm_exponent_top hy_mem.1.isW21Loc.aestronglyMeasurable_secondDeriv] at hae
    filter_upwards [hae] with s hs
    have h1 := hs.trans hsec
    rw [← ENNReal.ofReal_toReal hf_h.eLpNorm_lt_top.ne, ← hMf_eq,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le), ← ofReal_norm] at h1
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hm.le) hMf_nn)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  have h1 : ‖u₀ + t • v₀ + ∫ s in (0 : ℝ)..t, (t - s) • w21SecondDeriv y_h s‖ ≤
      ‖u₀‖ + t * ‖v₀‖ + ∫ s in (0 : ℝ)..t, ‖(t - s) • w21SecondDeriv y_h s‖ := by
    calc ‖u₀ + t • v₀ + ∫ s in (0 : ℝ)..t, (t - s) • w21SecondDeriv y_h s‖
        ≤ ‖u₀ + t • v₀‖ + ‖∫ s in (0 : ℝ)..t, (t - s) • w21SecondDeriv y_h s‖ := norm_add_le _ _
      _ ≤ (‖u₀‖ + ‖t • v₀‖) + ∫ s in (0 : ℝ)..t, ‖(t - s) • w21SecondDeriv y_h s‖ :=
          add_le_add (norm_add_le _ _) (intervalIntegral.norm_integral_le_integral_norm ht0)
      _ = ‖u₀‖ + t * ‖v₀‖ + ∫ s in (0 : ℝ)..t, ‖(t - s) • w21SecondDeriv y_h s‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht0]
  have h2 : ∫ s in (0 : ℝ)..t, ‖(t - s) • w21SecondDeriv y_h s‖ ≤
      ∫ s in (0 : ℝ)..t, (t - s) * (m⁻¹ * M_f) := by
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
    have hint_l : IntegrableOn (fun s ↦ ‖(t - s) • w21SecondDeriv y_h s‖) (Ioc 0 t) volume := by
      rcases ht0.eq_or_lt with rfl | htpos
      · simp
      · have hi : IntegrableOn (w21SecondDeriv y_h) (Icc 0 t) volume :=
          (integrableOn_Icc_iff_integrableOn_Ioo (by simp) (by simp)).2
            (hy_mem.1.isW21Loc.hasW21LocDeriv.integrableOn_Ioo htpos)
        exact ((hi.continuousOn_smul (continuous_const.sub continuous_id).continuousOn
          isCompact_Icc).mono_set Ioc_subset_Icc_self).norm
    have hint_r : IntegrableOn (fun s ↦ (t - s) * (m⁻¹ * M_f)) (Ioc 0 t) volume :=
      ((continuous_const.sub continuous_id).mul
        continuous_const).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine integral_mono_ae hint_l hint_r ?_
    have hsub : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖w21SecondDeriv y_h s‖ ≤ m⁻¹ * M_f :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hae_bound
    exact (ae_restrict_mem measurableSet_Ioc).mp (hsub.mono fun s hbound hs ↦ by
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
      exact mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hs.2))
  have h3 : ∫ s in (0 : ℝ)..t, (t - s) * (m⁻¹ * M_f) = (t ^ 2 / (2 * m)) * M_f := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x) t, sub_self, sub_zero,
      integral_id, zero_pow two_ne_zero, sub_zero]
    ring
  have hT_nonneg : 0 ≤ T := ht0.trans htT
  calc ‖u₀ + t • v₀ + ∫ s in (0 : ℝ)..t, (t - s) • w21SecondDeriv y_h s‖
      ≤ ‖u₀‖ + t * ‖v₀‖ + (t ^ 2 / (2 * m)) * M_f := by linarith
    _ ≤ ‖u₀‖ + T * ‖v₀‖ + (T ^ 2 / (2 * m)) * M_f := by
        have hv : t * ‖v₀‖ ≤ T * ‖v₀‖ := mul_le_mul_of_nonneg_right htT (norm_nonneg _)
        have hsq : t ^ 2 ≤ T ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg ht0, abs_of_nonneg hT_nonneg]; exact htT)
        have hf : (t ^ 2 / (2 * m)) * M_f ≤ (T ^ 2 / (2 * m)) * M_f :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by positivity)) hMf_nn
        linarith

/-- **Equiboundedness in $W^{2,\infty}((0, T); \mathbb{R}^N)$ (`Lemma 3.1`, ).**
If `(f_h)_{h : ℕ+}` is uniformly bounded in `L^∞(0, ∞)` by `M ≥ 0`, then for every `T > 0`,
each `y_h` belongs to `W^{2,∞}((0, T); ℝ^N)` and there exist uniform constants `C₀, C₁, C₂ ≥ 0`
bounding `‖y_h(t)‖`, `‖y_h'(t)‖` on `[0, T]` and `‖y_h''‖_{L^∞(0, ∞)}` for all `h : ℕ+`. -/
theorem physicalMinimizer_equibounded_W2Inf {m : ℝ} (hm : 0 < m)
    (u₀ v₀ : EuclideanSpace ℝ (Fin N)) {f_h : ℕ+ → ℝ → EuclideanSpace ℝ (Fin N)}
    (hf_h : ∀ h : ℕ+, MemLp (f_h h) ∞ (volume.restrict (Ioi 0)))
    {M : ℝ} (hM : 0 ≤ M)
    (hf_bdd : ∀ h : ℕ+, eLpNorm (f_h h) ∞ (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal M)
    {T : ℝ} (hT : 0 < T) :
    (∀ h : ℕ+, MeasureTheory.IsW2InfOn (physicalMinimizer m hm u₀ v₀ (hf_h h) h) T) ∧
      ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
        ∀ h : ℕ+,
          (∀ t ∈ Icc (0 : ℝ) T, ‖physicalMinimizer m hm u₀ v₀ (hf_h h) h t‖ ≤ C₀) ∧
          (∀ t ∈ Icc (0 : ℝ) T,
            ‖w21FirstDerivRep (physicalMinimizer m hm u₀ v₀ (hf_h h) h) t‖ ≤ C₁) ∧
          eLpNorm (w21SecondDeriv (physicalMinimizer m hm u₀ v₀ (hf_h h) h)) ∞
            (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal C₂ := by
  refine ⟨fun h ↦ physicalMinimizer_isW2InfOn hm u₀ v₀ (hf_h h) h hT,
    ‖u₀‖ + T * ‖v₀‖ + (T ^ 2 / (2 * m)) * M,
    ‖v₀‖ + (T / m) * M, m⁻¹ * M,
    by positivity, by positivity, by positivity, fun h ↦ ?_⟩
  have hM_h : (eLpNorm (f_h h) ∞ (volume.restrict (Ioi 0))).toReal ≤ M :=
    ENNReal.toReal_le_of_le_ofReal hM (hf_bdd h)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · refine (norm_physicalMinimizer_le hm u₀ v₀ (hf_h h) h ht.1 ht.2).trans ?_
    gcongr
  · refine (norm_w21FirstDerivRep_physicalMinimizer_le hm u₀ v₀ (hf_h h) h ht.1 ht.2).trans ?_
    gcongr
  · refine (physicalMinimizer_secondDeriv_eLpNorm_top_le hm u₀ v₀ (hf_h h) h).trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hm.le)]
    gcongr
    exact hf_bdd h

end Equibound

end Papers.arxiv_2304_15007
