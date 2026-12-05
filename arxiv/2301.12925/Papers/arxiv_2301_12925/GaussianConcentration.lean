module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12925.GaussianMeasure

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pisier's Gaussian Concentration Inequality

Proves Pisier's MGF, lower-tail, upper-tail, and variance bounds for arbitrary Euclidean-Lipschitz
functions under `gaussPi ι`, first for `C¹` functions via 2D rotational invariance on `[0, π/2]`
and then for general Lipschitz functions via Gaussian convolution smoothing.

## Main results

- `gaussPi_lipschitz_mgf_le`: `E[exp (t (f X - E[f X]))] ≤ exp (π² t² K² / 8)`.
- `gaussPi_lipschitz_lower_tail`: `P(f X - E[f X] ≤ -s) ≤ exp (-2 s² / (π² K²))`.
- `gaussPi_lipschitz_upper_tail`: `P(f X - E[f X] ≥ s) ≤ exp (-2 s² / (π² K²))`.
- `gaussPi_lipschitz_var_le`: `Var(f X) ≤ π² K²`.
-/

public section

namespace Papers.arxiv_2301_12925

open MeasureTheory Finset Filter Topology
open scoped BigOperators ENNReal Real

section PisierConcentration

private local instance instIsProbGaussPiConc (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussPi ι) :=
  isProbabilityMeasure_gaussPi ι

/-- **Pisier's Gaussian MGF bound for `C¹` functions** with Euclidean gradient norm `≤ K`. -/
private theorem gaussPi_smooth_mgf_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ)
    (hf_deriv : ∀ x, HasFDerivAt f (f' x) x)
    (hf'_cont : Continuous f')
    {K : ℝ} (hK : 0 ≤ K)
    (hgrad : ∀ x, ∑ i : ι, (f' x (Pi.single i 1)) ^ 2 ≤ K ^ 2)
    (hlip : ∀ x y, |f x - f y| ≤ K * eucNorm (x - y))
    (t : ℝ) :
    (∫ x, Real.exp (t * (f x - ∫ y, f y ∂gaussPi ι)) ∂gaussPi ι) ≤
      Real.exp (Real.pi ^ 2 * t ^ 2 * K ^ 2 / 8) := by
  let μ := gaussPi ι
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gaussPi ι
  have hf_int : Integrable f μ := integrable_of_eucLipschitz hK hlip
  have hexp_f_int : ∀ s : ℝ, Integrable (fun x ↦ Real.exp (s * f x)) μ := fun s ↦ by
    simpa only [sub_zero] using integrable_exp_of_eucLipschitz hK hlip s 0
  let m : ℝ := ∫ y, f y ∂μ
  -- Step 1: Jensen over independent copy `y ~ μ`
  have hstep1 : (∫ x, Real.exp (t * (f x - m)) ∂μ) ≤
      ∫ p : (ι → ℝ) × (ι → ℝ), Real.exp (t * (f p.1 - f p.2)) ∂(μ.prod μ) := by
    have hint_L : Integrable (fun x ↦ Real.exp (t * (f x - m))) μ :=
      integrable_exp_of_eucLipschitz hK hlip t m
    have hint_prod : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ Real.exp (t * (f p.1 - f p.2)))
        (μ.prod μ) := by
      have hrew : (fun p : (ι → ℝ) × (ι → ℝ) ↦ Real.exp (t * (f p.1 - f p.2))) =
          fun p ↦ Real.exp (t * f p.1) * Real.exp ((-t) * f p.2) := funext fun p ↦ by
        rw [← Real.exp_add]; congr 1; ring
      rw [hrew]
      exact (hexp_f_int t).mul_prod (hexp_f_int (-t))
    rw [integral_prod _ hint_prod]
    refine integral_mono hint_L hint_prod.integral_prod_left fun x ↦ ?_
    have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.exp (t * (f x - u))) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      have harg : t * (f x - (a * u + b * v)) =
          a * (t * (f x - u)) + b * (t * (f x - v)) := by
        calc t * (f x - (a * u + b * v))
            = t * ((a + b) * f x - (a * u + b * v)) := by rw [hab, one_mul]
          _ = a * (t * (f x - u)) + b * (t * (f x - v)) := by ring
      dsimp only
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, harg]
      exact convexOn_exp.2 trivial trivial ha hb hab
    have hcont_g : Continuous (fun u : ℝ ↦ Real.exp (t * (f x - u))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hint_g : Integrable (fun y ↦ Real.exp (t * (f x - f y))) μ := by
      have hrew : (fun y ↦ Real.exp (t * (f x - f y))) =
          fun y ↦ Real.exp (t * f x) * Real.exp ((-t) * f y) := funext fun y ↦ by
        rw [← Real.exp_add]; congr 1; ring
      rw [hrew]; exact (hexp_f_int (-t)).const_mul _
    exact hconv.map_integral_le hcont_g.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ trivial) hf_int hint_g
  -- Step 2: FTC along `γ(θ) = sin θ • x + cos θ • y` + Jensen over `Uniform([0, π/2])`
  let ν : Measure ℝ := (ENNReal.ofReal (Real.pi / 2))⁻¹ • volume.restrict (Set.Icc 0 (Real.pi / 2))
  have hpi2_pos : 0 < Real.pi / 2 := by positivity
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    dsimp only [ν]
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpi2_pos).ne' ENNReal.ofReal_ne_top
  let γ : ℝ → (ι → ℝ) × (ι → ℝ) → (ι → ℝ) := fun θ p ↦ Real.sin θ • p.1 + Real.cos θ • p.2
  let γ' : ℝ → (ι → ℝ) × (ι → ℝ) → (ι → ℝ) := fun θ p ↦ Real.cos θ • p.1 - Real.sin θ • p.2
  have hbound_f' : ∀ u v : ι → ℝ, |f' u v| ≤ K * eucNorm v := fun u v ↦ by
    have hlin : f' u v = ∑ i : ι, f' u (Pi.single i 1) * v i := by
      have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [hlin]
    refine (abs_sum_mul_le_eucNorm (fun i ↦ f' u (Pi.single i 1)) v).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (eucNorm_nonneg v)
    have hsq : eucNorm (fun i ↦ f' u (Pi.single i 1)) ^ 2 ≤ K ^ 2 := by
      rw [eucNorm_sq]; exact hgrad u
    nlinarith [eucNorm_nonneg (fun i ↦ f' u (Pi.single i 1))]
  have hγ'_norm : ∀ θ p, eucNorm (γ' θ p) ≤ eucNorm p.1 + eucNorm p.2 := fun θ p ↦ by
    refine (eucNorm_sub_le _ _).trans ?_
    rw [eucNorm_smul, eucNorm_smul]
    have hc : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have hs : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    nlinarith [eucNorm_nonneg p.1, eucNorm_nonneg p.2]
  have hcont_G : Continuous (fun q : ℝ × ((ι → ℝ) × (ι → ℝ)) ↦
      Real.exp (t * (Real.pi / 2) * f' (γ q.1 q.2) (γ' q.1 q.2))) := by
    have hcγ : Continuous (fun q : ℝ × ((ι → ℝ) × (ι → ℝ)) ↦ γ q.1 q.2) :=
      ((Real.continuous_sin.comp continuous_fst).smul (continuous_fst.comp continuous_snd)).add
        ((Real.continuous_cos.comp continuous_fst).smul (continuous_snd.comp continuous_snd))
    have hcγ' : Continuous (fun q : ℝ × ((ι → ℝ) × (ι → ℝ)) ↦ γ' q.1 q.2) :=
      ((Real.continuous_cos.comp continuous_fst).smul (continuous_fst.comp continuous_snd)).sub
        ((Real.continuous_sin.comp continuous_fst).smul (continuous_snd.comp continuous_snd))
    have heval : Continuous (fun q : ℝ × ((ι → ℝ) × (ι → ℝ)) ↦ f' (γ q.1 q.2) (γ' q.1 q.2)) :=
      (isBoundedBilinearMap_apply.continuous).comp ((hf'_cont.comp hcγ).prodMk hcγ')
    exact Real.continuous_exp.comp (continuous_const.mul heval)
  have hint_G_prod : Integrable (fun q : ℝ × ((ι → ℝ) × (ι → ℝ)) ↦
      Real.exp (t * (Real.pi / 2) * f' (γ q.1 q.2) (γ' q.1 q.2)))
      (ν.prod (μ.prod μ)) := by
    let c : ℝ := |t| * (Real.pi / 2) * K
    have hdom_μ : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
        Real.exp (c * eucNorm p.1) * Real.exp (c * eucNorm p.2)) (μ.prod μ) :=
      (integrable_exp_mul_eucNorm_gaussPi (ι := ι) c).mul_prod
        (integrable_exp_mul_eucNorm_gaussPi (ι := ι) c)
    have hdom_all : Integrable (fun q : ℝ × ((ι → ℝ) × (ι → ℝ)) ↦
        Real.exp (c * eucNorm q.2.1) * Real.exp (c * eucNorm q.2.2)) (ν.prod (μ.prod μ)) :=
      hdom_μ.comp_snd ν
    refine hdom_all.mono' hcont_G.aestronglyMeasurable (ae_of_all _ fun ⟨θ, p⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := hbound_f' (γ θ p) (γ' θ p)
    have h2 := hγ'_norm θ p
    have h3 : t * (Real.pi / 2) * f' (γ θ p) (γ' θ p) ≤
        |t| * (Real.pi / 2) * |f' (γ θ p) (γ' θ p)| := by
      have habs : |t * (Real.pi / 2) * f' (γ θ p) (γ' θ p)| =
          |t| * (Real.pi / 2) * |f' (γ θ p) (γ' θ p)| := by
        rw [abs_mul, abs_mul, abs_of_pos hpi2_pos]
      exact (le_abs_self _).trans_eq habs
    have h4 : |t| * (Real.pi / 2) * |f' (γ θ p) (γ' θ p)| ≤
        c * (eucNorm p.1 + eucNorm p.2) := by
      have : |f' (γ θ p) (γ' θ p)| ≤ K * (eucNorm p.1 + eucNorm p.2) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hK)
      have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ |t| * (Real.pi / 2) by positivity)
      dsimp only [c]
      linarith
    linarith
  have hpointwise : ∀ p : (ι → ℝ) × (ι → ℝ),
      Real.exp (t * (f p.1 - f p.2)) ≤
      ∫ θ, Real.exp (t * (Real.pi / 2) * f' (γ θ p) (γ' θ p)) ∂ν := fun p ↦ by
    have hderiv_γ : ∀ θ : ℝ, HasDerivAt (fun s ↦ γ s p) (γ' θ p) θ := fun θ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin s • p.1) (Real.cos θ • p.1) θ :=
        (Real.hasDerivAt_sin θ).smul_const p.1
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos s • p.2) ((-Real.sin θ) • p.2) θ :=
        (Real.hasDerivAt_cos θ).smul_const p.2
      convert h1.add h2 using 1
      ext i; simp [γ', sub_eq_add_neg]
    have hderiv_fγ : ∀ θ : ℝ, HasDerivAt (fun s ↦ f (γ s p)) (f' (γ θ p) (γ' θ p)) θ := fun θ ↦
      (hf_deriv (γ θ p)).comp_hasDerivAt θ (hderiv_γ θ)
    have hcont_d : Continuous (fun θ : ℝ ↦ f' (γ θ p) (γ' θ p)) :=
      (isBoundedBilinearMap_apply.continuous).comp
        ((hf'_cont.comp (((Real.continuous_sin.smul continuous_const).add
          (Real.continuous_cos.smul continuous_const)))).prodMk
          (((Real.continuous_cos.smul continuous_const).sub
            (Real.continuous_sin.smul continuous_const))))
    have hftc : f p.1 - f p.2 = ∫ θ in (0 : ℝ)..(Real.pi / 2), f' (γ θ p) (γ' θ p) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi / 2)
        (fun θ _ ↦ hderiv_fγ θ) (hcont_d.intervalIntegrable 0 (Real.pi / 2))
      have h0 : γ 0 p = p.2 := by ext i; simp [γ]
      have h1 : γ (Real.pi / 2) p = p.1 := by ext i; simp [γ]
      rw [h0, h1] at h
      exact h.symm
    have hint_ν : (∫ θ, f' (γ θ p) (γ' θ p) ∂ν) =
        (Real.pi / 2)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), f' (γ θ p) (γ' θ p) := by
      dsimp only [ν]
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpi2_pos.le,
        smul_eq_mul, intervalIntegral.integral_of_le hpi2_pos.le,
        MeasureTheory.integral_Icc_eq_integral_Ioc]
    have harg : t * (f p.1 - f p.2) = t * (Real.pi / 2) * ∫ θ, f' (γ θ p) (γ' θ p) ∂ν := by
      rw [hint_ν, ← hftc]; field_simp [hpi2_pos.ne']
    rw [harg]
    have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.exp (t * (Real.pi / 2) * u)) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      dsimp only
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hl : t * (Real.pi / 2) * (a * u + b * v) =
          a * (t * (Real.pi / 2) * u) + b * (t * (Real.pi / 2) * v) := by ring
      rw [hl]
      exact convexOn_exp.2 trivial trivial ha hb hab
    have hint_d_ν : Integrable (fun θ : ℝ ↦ f' (γ θ p) (γ' θ p)) ν := by
      dsimp only [ν]
      exact (hcont_d.integrableOn_Icc).smul_measure
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpi2_pos).ne')
    have hint_exp_ν : Integrable (fun θ : ℝ ↦
        Real.exp (t * (Real.pi / 2) * f' (γ θ p) (γ' θ p))) ν := by
      dsimp only [ν]
      exact ((Real.continuous_exp.comp
        (continuous_const.mul hcont_d)).integrableOn_Icc).smul_measure
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpi2_pos).ne')
    exact hconv.map_integral_le
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      isClosed_univ (ae_of_all _ fun _ ↦ trivial) hint_d_ν hint_exp_ν
  -- Step 3: Integrate over `(μ.prod μ)`, swap with `ν`, rotate, and integrate out `v ~ μ`
  have hint_prod_L : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ Real.exp (t * (f p.1 - f p.2)))
      (μ.prod μ) := by
    have hrew : (fun p : (ι → ℝ) × (ι → ℝ) ↦ Real.exp (t * (f p.1 - f p.2))) =
        fun p ↦ Real.exp (t * f p.1) * Real.exp ((-t) * f p.2) := funext fun p ↦ by
      rw [← Real.exp_add]; congr 1; ring
    rw [hrew]; exact (hexp_f_int t).mul_prod (hexp_f_int (-t))
  have hstep2 : (∫ p : (ι → ℝ) × (ι → ℝ), Real.exp (t * (f p.1 - f p.2)) ∂(μ.prod μ)) ≤
      ∫ θ, (∫ p : (ι → ℝ) × (ι → ℝ),
        Real.exp (t * (Real.pi / 2) * f' (γ θ p) (γ' θ p)) ∂(μ.prod μ)) ∂ν := by
    have hswap := integral_integral_swap
      (f := fun θ p ↦ Real.exp (t * (Real.pi / 2) * f' (γ θ p) (γ' θ p))) hint_G_prod
    rw [hswap]
    exact integral_mono hint_prod_L hint_G_prod.integral_prod_right hpointwise
  have hinner_rot : ∀ θ : ℝ,
      (∫ p : (ι → ℝ) × (ι → ℝ),
        Real.exp (t * (Real.pi / 2) * f' (γ θ p) (γ' θ p)) ∂(μ.prod μ)) ≤
      Real.exp (Real.pi ^ 2 * t ^ 2 * K ^ 2 / 8) := fun θ ↦ by
    have hmp := measurePreserving_rot_gaussPi (ι := ι) θ
    have hcont_uv : Continuous (fun q : (ι → ℝ) × (ι → ℝ) ↦
        Real.exp (t * (Real.pi / 2) * f' q.1 q.2)) :=
      Real.continuous_exp.comp (continuous_const.mul
        ((isBoundedBilinearMap_apply.continuous).comp
          ((hf'_cont.comp continuous_fst).prodMk continuous_snd)))
    have hrot_eq : (∫ p : (ι → ℝ) × (ι → ℝ),
          Real.exp (t * (Real.pi / 2) * f' (γ θ p) (γ' θ p)) ∂(μ.prod μ)) =
        ∫ q : (ι → ℝ) × (ι → ℝ), Real.exp (t * (Real.pi / 2) * f' q.1 q.2) ∂(μ.prod μ) := by
      have h1 := integral_map (μ := μ.prod μ) hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hcont_uv.aestronglyMeasurable)
      rw [hmp.map_eq] at h1
      exact h1.symm
    rw [hrot_eq]
    have hint_uv : Integrable (fun q : (ι → ℝ) × (ι → ℝ) ↦
        Real.exp (t * (Real.pi / 2) * f' q.1 q.2)) (μ.prod μ) := by
      have hdom : Integrable (fun q : (ι → ℝ) × (ι → ℝ) ↦
          Real.exp (|t| * (Real.pi / 2) * K * eucNorm q.2)) (μ.prod μ) :=
        (integrable_exp_mul_eucNorm_gaussPi (ι := ι) (|t| * (Real.pi / 2) * K)).comp_snd μ
      refine hdom.mono' hcont_uv.aestronglyMeasurable (ae_of_all _ fun ⟨u, v⟩ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have h1 : t * (Real.pi / 2) * f' u v ≤ |t| * (Real.pi / 2) * |f' u v| := by
        have habs : |t * (Real.pi / 2) * f' u v| = |t| * (Real.pi / 2) * |f' u v| := by
          rw [abs_mul, abs_mul, abs_of_pos hpi2_pos]
        exact (le_abs_self _).trans_eq habs
      have h2 := mul_le_mul_of_nonneg_left (hbound_f' u v)
        (show (0 : ℝ) ≤ |t| * (Real.pi / 2) by positivity)
      linarith
    rw [integral_prod _ hint_uv]
    have hv_le : ∀ u : ι → ℝ,
        (∫ v : ι → ℝ, Real.exp (t * (Real.pi / 2) * f' u v) ∂μ) ≤
        Real.exp (Real.pi ^ 2 * t ^ 2 * K ^ 2 / 8) := fun u ↦ by
      let a : ι → ℝ := fun i ↦ t * (Real.pi / 2) * f' u (Pi.single i 1)
      have hlin : ∀ v : ι → ℝ, t * (Real.pi / 2) * f' u v = ∑ i : ι, a i * v i := fun v ↦ by
        have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
          ext j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
          · intro h; exact (h (Finset.mem_univ _)).elim
        conv_lhs => rw [hv]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [a]; rw [map_smul, smul_eq_mul]; ring
      simp_rw [hlin]
      rw [integral_exp_dot_gaussPi]
      refine Real.exp_le_exp.mpr ?_
      have hsum_a : ∑ i : ι, (a i) ^ 2 =
          (t * (Real.pi / 2)) ^ 2 * ∑ i : ι, (f' u (Pi.single i 1)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [a, mul_pow]
      rw [hsum_a]
      have hle := mul_le_mul_of_nonneg_left (hgrad u) (sq_nonneg (t * (Real.pi / 2)))
      linarith
    calc ∫ u, (∫ v, Real.exp (t * (Real.pi / 2) * f' u v) ∂μ) ∂μ
        ≤ ∫ _u, Real.exp (Real.pi ^ 2 * t ^ 2 * K ^ 2 / 8) ∂μ :=
          integral_mono hint_uv.integral_prod_left (integrable_const _) hv_le
      _ = Real.exp (Real.pi ^ 2 * t ^ 2 * K ^ 2 / 8) := by
          rw [integral_const, probReal_univ, one_smul]
  calc (∫ x, Real.exp (t * (f x - m)) ∂μ)
      ≤ ∫ θ, (∫ p : (ι → ℝ) × (ι → ℝ),
          Real.exp (t * (Real.pi / 2) * f' (γ θ p) (γ' θ p)) ∂(μ.prod μ)) ∂ν :=
        hstep1.trans hstep2
    _ ≤ ∫ _θ, Real.exp (Real.pi ^ 2 * t ^ 2 * K ^ 2 / 8) ∂ν :=
        integral_mono hint_G_prod.integral_prod_left (integrable_const _) hinner_rot
    _ = Real.exp (Real.pi ^ 2 * t ^ 2 * K ^ 2 / 8) := by
        rw [integral_const, probReal_univ, one_smul]

/-- Gaussian convolution smoothing `f_δ(x) = E_Z[f(x + δ Z)]`. -/
private noncomputable def gaussSmooth {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) (δ : ℝ) (x : ι → ℝ) : ℝ :=
  ∫ z, f (x + δ • z) ∂gaussPi ι

/-- Continuous linear inner-product functional `v ↦ ∑ i, w i * v i`. -/
private noncomputable def dotCLM {ι : Type*} [Fintype ι] (w : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ∑ i : ι, w i * v i
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }

/-- Change-of-variables representation of `gaussSmooth f δ x` as a Lebesgue integral. -/
private theorem gaussSmooth_eq_lebesgue {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) (hf_cont : Continuous f) {δ : ℝ} (hδ : 0 < δ) (x : ι → ℝ) :
    gaussSmooth f δ x =
      (gaussZ * δ) ^ (-(Fintype.card ι : ℤ)) *
        ∫ y : ι → ℝ, f y * Real.exp (-(eucNorm (y - x) ^ 2) / (2 * δ ^ 2)) := by
  rw [gaussSmooth, gaussPi_eq_withDensity, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (pow_nonneg gaussZ_pos.le _), smul_eq_mul]
  have hmeas_d : Measurable (fun z : ι → ℝ ↦
      ENNReal.ofReal (Real.exp (-(∑ i : ι, (z i) ^ 2) / 2))) := by
    have heq : (fun z : ι → ℝ ↦ ENNReal.ofReal (Real.exp (-(∑ i : ι, (z i) ^ 2) / 2))) =
        fun z ↦ ENNReal.ofReal (Real.exp (-(eucNorm z ^ 2) / 2)) :=
      funext fun z ↦ by rw [eucNorm_sq]
    rw [heq]
    exact ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp ((continuous_eucNorm.pow 2).neg.div_const 2)).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew1 : (∫ z : ι → ℝ,
      (ENNReal.ofReal (Real.exp (-(∑ i : ι, (z i) ^ 2) / 2))).toReal • f (x + δ • z)) =
      ∫ z : ι → ℝ, f (x + δ • z) * Real.exp (-(eucNorm z ^ 2) / 2) := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm, eucNorm_sq]
  rw [hrew1]
  let S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := δ • LinearMap.id
  have hdet_S : LinearMap.det S = δ ^ Fintype.card ι := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi]
  have hdet_ne : LinearMap.det S ≠ 0 := by rw [hdet_S]; positivity
  have hmap_S : Measure.map S (volume : Measure (ι → ℝ)) =
      ENNReal.ofReal ((δ ^ Fintype.card ι)⁻¹) • volume := by
    rw [Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet_ne volume, hdet_S,
      abs_of_pos (inv_pos.mpr (pow_pos hδ _))]
  have hcont_g : Continuous (fun w : ι → ℝ ↦
      f (x + w) * Real.exp (-(eucNorm w ^ 2) / (2 * δ ^ 2))) :=
    (hf_cont.comp (continuous_const.add continuous_id)).mul
      (Real.continuous_exp.comp ((continuous_eucNorm.pow 2).neg.div_const _))
  have hchg_S : (∫ w : ι → ℝ, f (x + w) * Real.exp (-(eucNorm w ^ 2) / (2 * δ ^ 2))
      ∂Measure.map S volume) =
      ∫ z : ι → ℝ, f (x + δ • z) * Real.exp (-(eucNorm z ^ 2) / 2) := by
    rw [integral_map (S.continuous_of_finiteDimensional.measurable.aemeasurable)
      hcont_g.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hSz : S z = δ • z := rfl
    rw [hSz, eucNorm_smul, abs_of_pos hδ, mul_pow]
    congr 2; field_simp [hδ.ne']
  rw [← hchg_S, hmap_S, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hshift : (∫ w : ι → ℝ, f (x + w) * Real.exp (-(eucNorm w ^ 2) / (2 * δ ^ 2))) =
      ∫ y : ι → ℝ, f y * Real.exp (-(eucNorm (y - x) ^ 2) / (2 * δ ^ 2)) := by
    have h := integral_sub_right_eq_self (μ := (volume : Measure (ι → ℝ))) (fun y : ι → ℝ ↦
      f y * Real.exp (-(eucNorm (y - x) ^ 2) / (2 * δ ^ 2))) (-x)
    have hrew : (fun y : ι → ℝ ↦
        f (y - -x) * Real.exp (-(eucNorm (y - -x - x) ^ 2) / (2 * δ ^ 2))) =
        fun w ↦ f (x + w) * Real.exp (-(eucNorm w ^ 2) / (2 * δ ^ 2)) := funext fun w ↦ by
      have h1 : w - -x = x + w := by abel
      have h2 : w - -x - x = w := by abel
      rw [h2, h1]
    rw [← h, hrew]
  rw [hshift, ← mul_assoc, zpow_neg, zpow_natCast, mul_pow, mul_inv]

/-- Shared uniform domination bound for the parametric Gaussian-kernel Fréchet derivative on any
unit ball `Metric.ball x₀ 1`. -/
private theorem gaussSmooth_fderiv_norm_le {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ)
    (hlip : ∀ x y, |f x - f y| ≤ K * eucNorm (x - y))
    (x₀ x y : ι → ℝ) (hx : x ∈ Metric.ball x₀ 1) :
    let c₀ : ℝ := (gaussZ * δ) ^ (-(Fintype.card ι : ℤ))
    let R0 : ℝ := eucNorm x₀ + Real.sqrt (Fintype.card ι : ℝ)
    let Mcard : ℝ := Real.sqrt (Fintype.card ι : ℝ)
    let E : ℝ := (|c₀| * Real.exp (R0 ^ 2 / (2 * δ ^ 2)) / δ ^ 2) *
      (|f 0| + K) * (Mcard * (1 + R0)) * 4
    ‖(c₀ * f y * Real.exp (-(eucNorm (y - x) ^ 2) / (2 * δ ^ 2)) / δ ^ 2) •
        dotCLM (y - x)‖ ≤
      E * Real.exp (2 * eucNorm y - (1 / (4 * δ ^ 2)) * eucNorm y ^ 2) := by
  intro c₀ R0 Mcard E
  let C0 : ℝ := |c₀| * Real.exp (R0 ^ 2 / (2 * δ ^ 2)) / δ ^ 2
  let a0 : ℝ := 1 / (4 * δ ^ 2)
  have hM_nn : 0 ≤ Mcard := Real.sqrt_nonneg _
  have hR0_nn : 0 ≤ R0 := add_nonneg (eucNorm_nonneg x₀) (Real.sqrt_nonneg _)
  have hC0_nn : 0 ≤ C0 :=
    div_nonneg (mul_nonneg (abs_nonneg c₀) (Real.exp_pos _).le) (sq_nonneg δ)
  have hx_euc : eucNorm x ≤ R0 := by
    have hdist : ‖x - x₀‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hx; exact hx.le
    have hsub : eucNorm (x - x₀) ≤ Mcard :=
      (eucNorm_le_sqrt_card_mul_norm _).trans
        (by nlinarith [Real.sqrt_nonneg (Fintype.card ι : ℝ)])
    have htri : eucNorm x ≤ eucNorm x₀ + eucNorm (x - x₀) := by
      simpa [add_sub_cancel] using eucNorm_add_le x₀ (x - x₀)
    dsimp only [R0, Mcard]; linarith
  have hdot_norm : ‖dotCLM (y - x)‖ ≤ Mcard * (eucNorm y + R0) := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hM_nn (add_nonneg (eucNorm_nonneg y) hR0_nn)) fun v ↦ ?_
    rw [Real.norm_eq_abs]
    change |∑ i : ι, (y i - x i) * v i| ≤ _
    calc |∑ i : ι, (y i - x i) * v i|
        ≤ eucNorm (y - x) * eucNorm v := abs_sum_mul_le_eucNorm (y - x) v
      _ ≤ (eucNorm y + eucNorm x) * (Mcard * ‖v‖) :=
          mul_le_mul (eucNorm_sub_le y x) (eucNorm_le_sqrt_card_mul_norm v)
            (eucNorm_nonneg v) (add_nonneg (eucNorm_nonneg y) (eucNorm_nonneg x))
      _ ≤ (eucNorm y + R0) * (Mcard * ‖v‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM_nn (norm_nonneg v))
      _ = Mcard * (eucNorm y + R0) * ‖v‖ := by ring
  have hquad : -(eucNorm (y - x) ^ 2) / (2 * δ ^ 2) ≤
      R0 ^ 2 / (2 * δ ^ 2) - a0 * eucNorm y ^ 2 := by
    have htri : eucNorm y ≤ eucNorm (y - x) + R0 := by
      have := eucNorm_add_le (y - x) x; rw [sub_add_cancel] at this; linarith
    have hsq : eucNorm y ^ 2 ≤ 2 * eucNorm (y - x) ^ 2 + 2 * R0 ^ 2 := by
      nlinarith [sq_nonneg (eucNorm (y - x) - R0), eucNorm_nonneg y]
    dsimp only [a0]
    have h1 : -(eucNorm (y - x) ^ 2) / (2 * δ ^ 2) =
        -(2 * eucNorm (y - x) ^ 2) / (4 * δ ^ 2) := by field_simp [hδ.ne']; ring
    have h2 : R0 ^ 2 / (2 * δ ^ 2) - 1 / (4 * δ ^ 2) * eucNorm y ^ 2 =
        (2 * R0 ^ 2 - eucNorm y ^ 2) / (4 * δ ^ 2) := by field_simp [hδ.ne']; ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hf_y : |f y| ≤ |f 0| + K * eucNorm y := by
    have h0 : |f y - f 0| ≤ K * eucNorm y := by simpa using hlip y 0
    have := abs_add_le (f y - f 0) (f 0); simp only [sub_add_cancel] at this; linarith
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (sq_pos_of_pos hδ)]
  have hexp_le : Real.exp (-(eucNorm (y - x) ^ 2) / (2 * δ ^ 2)) ≤
      Real.exp (R0 ^ 2 / (2 * δ ^ 2)) * Real.exp (-a0 * eucNorm y ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hcoef_le : |c₀| * |f y| * Real.exp (-(eucNorm (y - x) ^ 2) / (2 * δ ^ 2)) / δ ^ 2 ≤
      C0 * (|f 0| + K * eucNorm y) * Real.exp (-a0 * eucNorm y ^ 2) := by
    have hnum := mul_le_mul (mul_le_mul_of_nonneg_left hf_y (abs_nonneg c₀)) hexp_le
      (Real.exp_pos _).le
      (mul_nonneg (abs_nonneg c₀)
        (add_nonneg (abs_nonneg (f 0)) (mul_nonneg hK (eucNorm_nonneg y))))
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg δ)
    dsimp only [C0]
    linarith [show |c₀| * (|f 0| + K * eucNorm y) *
      (Real.exp (R0 ^ 2 / (2 * δ ^ 2)) * Real.exp (-a0 * eucNorm y ^ 2)) / δ ^ 2 =
      (|c₀| * Real.exp (R0 ^ 2 / (2 * δ ^ 2)) / δ ^ 2) * (|f 0| + K * eucNorm y) *
        Real.exp (-a0 * eucNorm y ^ 2) by ring]
  have hexp1 : 1 + eucNorm y ≤ Real.exp (eucNorm y) := by
    linarith [Real.add_one_le_exp (eucNorm y)]
  have hsq_exp : (1 + eucNorm y) ^ 2 ≤ Real.exp (2 * eucNorm y) := by
    have := mul_le_mul hexp1 hexp1 (by linarith [eucNorm_nonneg y]) (Real.exp_pos _).le
    rw [← Real.exp_add, ← sq, show eucNorm y + eucNorm y = 2 * eucNorm y by ring] at this
    exact this
  have h1 : |f 0| + K * eucNorm y ≤ (|f 0| + K) * (1 + eucNorm y) := by
    nlinarith [abs_nonneg (f 0), eucNorm_nonneg y]
  have h2 : eucNorm y + R0 ≤ (1 + R0) * (1 + eucNorm y) := by
    nlinarith [eucNorm_nonneg y]
  have hprod_le : C0 * (|f 0| + K * eucNorm y) * (Mcard * (eucNorm y + R0)) ≤
      E * Real.exp (2 * eucNorm y) := by
    have hM2 : Mcard * (eucNorm y + R0) ≤ Mcard * ((1 + R0) * (1 + eucNorm y)) :=
      mul_le_mul_of_nonneg_left h2 hM_nn
    have hmul1 := mul_le_mul h1 hM2
      (mul_nonneg hM_nn (add_nonneg (eucNorm_nonneg y) hR0_nn))
      (mul_nonneg (add_nonneg (abs_nonneg (f 0)) hK) (by linarith [eucNorm_nonneg y]))
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 hC0_nn
    have hpos_coef : 0 ≤ C0 * (|f 0| + K) * (Mcard * (1 + R0)) :=
      mul_nonneg (mul_nonneg hC0_nn (add_nonneg (abs_nonneg (f 0)) hK))
        (mul_nonneg hM_nn (by linarith))
    have hmul3 := mul_le_mul_of_nonneg_left hsq_exp hpos_coef
    have hEdef : E = C0 * (|f 0| + K) * (Mcard * (1 + R0)) * 4 := rfl
    rw [hEdef]
    nlinarith [Real.exp_pos (2 * eucNorm y)]
  calc |c₀| * |f y| * Real.exp (-(eucNorm (y - x) ^ 2) / (2 * δ ^ 2)) / δ ^ 2 *
        ‖dotCLM (y - x)‖
      ≤ (C0 * (|f 0| + K * eucNorm y) * Real.exp (-a0 * eucNorm y ^ 2)) *
        (Mcard * (eucNorm y + R0)) :=
        mul_le_mul hcoef_le hdot_norm (norm_nonneg _)
          (mul_nonneg (mul_nonneg hC0_nn
            (add_nonneg (abs_nonneg (f 0)) (mul_nonneg hK (eucNorm_nonneg y))))
            (Real.exp_pos _).le)
    _ = C0 * (|f 0| + K * eucNorm y) * (Mcard * (eucNorm y + R0)) *
        Real.exp (-a0 * eucNorm y ^ 2) := by ring
    _ ≤ (E * Real.exp (2 * eucNorm y)) * Real.exp (-a0 * eucNorm y ^ 2) :=
        mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
    _ = E * Real.exp (2 * eucNorm y - a0 * eucNorm y ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- `gaussSmooth f δ` is `C¹` with Euclidean gradient norm `≤ K` whenever `f` is `K`-Lipschitz. -/
private theorem gaussSmooth_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |f x - f y| ≤ K * eucNorm (x - y))
    {δ : ℝ} (hδ : 0 < δ) :
    let g := gaussSmooth f δ
    (∀ x y, |g x - g y| ≤ K * eucNorm (x - y)) ∧
    (∀ x, |g x - f x| ≤ K * δ * Real.sqrt (Fintype.card ι : ℝ)) ∧
    ∃ g' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ,
      (∀ x, HasFDerivAt g (g' x) x) ∧
      Continuous g' ∧
      (∀ x, ∑ i : ι, (g' x (Pi.single i 1)) ^ 2 ≤ K ^ 2) := by
  intro g
  have hf_cont : Continuous f := continuous_of_eucLipschitz hK hlip
  have hint_euc1 : Integrable (fun z : ι → ℝ ↦ eucNorm z) (gaussPi ι) := by
    simpa using integrable_eucNorm_pow_gaussPi (ι := ι) 1
  have hf_shift_int : ∀ x : ι → ℝ, Integrable (fun z : ι → ℝ ↦ f (x + δ • z)) (gaussPi ι) := by
    intro x
    have hdom := ((integrable_eucNorm_pow_gaussPi (ι := ι) 1).const_mul (K * δ)).add
      (integrable_const |f x|)
    have hcont_shift : Continuous (fun z : ι → ℝ ↦ f (x + δ • z)) :=
      hf_cont.comp (continuous_const.add (continuous_const_smul δ))
    refine hdom.mono' hcont_shift.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    have h0 := hlip (x + δ • z) x
    rw [add_sub_cancel_left, eucNorm_smul, abs_of_pos hδ] at h0
    have htri : |f (x + δ • z)| ≤ |f (x + δ • z) - f x| + |f x| := by
      simpa [sub_add_cancel] using abs_add_le (f (x + δ • z) - f x) (f x)
    change |f (x + δ • z)| ≤ K * δ * eucNorm z ^ 1 + |f x|
    rw [pow_one]
    linarith
  -- 1. `g` is `K`-Lipschitz
  have hg_lip : ∀ x y, |g x - g y| ≤ K * eucNorm (x - y) := fun x y ↦ by
    rw [show g x - g y = ∫ z, (f (x + δ • z) - f (y + δ • z)) ∂gaussPi ι from
      (integral_sub (hf_shift_int x) (hf_shift_int y)).symm]
    calc |∫ z, (f (x + δ • z) - f (y + δ • z)) ∂gaussPi ι|
        ≤ ∫ z, |f (x + δ • z) - f (y + δ • z)| ∂gaussPi ι := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun z ↦ f (x + δ • z) - f (y + δ • z))
      _ ≤ ∫ _z, K * eucNorm (x - y) ∂gaussPi ι := by
          refine integral_mono ((hf_shift_int x).sub (hf_shift_int y)).norm (integrable_const _)
            fun z ↦ ?_
          have h := hlip (x + δ • z) (y + δ • z)
          rwa [add_sub_add_right_eq_sub] at h
      _ = K * eucNorm (x - y) := by rw [integral_const, probReal_univ, one_smul]
  -- 2. Uniform approximation `|g x - f x| ≤ K * δ * √(card ι)`
  have hg_approx : ∀ x, |g x - f x| ≤ K * δ * Real.sqrt (Fintype.card ι : ℝ) := fun x ↦ by
    have hsub : g x - f x = ∫ z, (f (x + δ • z) - f x) ∂gaussPi ι := by
      rw [integral_sub (hf_shift_int x) (integrable_const _), integral_const, probReal_univ,
        one_smul]; rfl
    rw [hsub]
    calc |∫ z, (f (x + δ • z) - f x) ∂gaussPi ι|
        ≤ ∫ z, |f (x + δ • z) - f x| ∂gaussPi ι := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun z ↦ f (x + δ • z) - f x)
      _ ≤ ∫ z, (K * δ) * eucNorm z ∂gaussPi ι := by
          refine integral_mono ((hf_shift_int x).sub (integrable_const _)).norm
            (hint_euc1.const_mul _) fun z ↦ ?_
          have h := hlip (x + δ • z) x
          rw [add_sub_cancel_left, eucNorm_smul, abs_of_pos hδ] at h
          linarith
      _ = (K * δ) * ∫ z, eucNorm z ∂gaussPi ι := integral_const_mul _ _
      _ ≤ K * δ * Real.sqrt (Fintype.card ι : ℝ) :=
          mul_le_mul_of_nonneg_left integral_eucNorm_gaussPi_le (by positivity)
  -- 3. Parametric differentiation of the Lebesgue representation
  let c₀ : ℝ := (gaussZ * δ) ^ (-(Fintype.card ι : ℤ))
  let F : (ι → ℝ) → (ι → ℝ) → ℝ := fun x y ↦
    c₀ * (f y * Real.exp (-(eucNorm (y - x) ^ 2) / (2 * δ ^ 2)))
  let F' : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ := fun x y ↦
    (c₀ * f y * Real.exp (-(eucNorm (y - x) ^ 2) / (2 * δ ^ 2)) / δ ^ 2) • dotCLM (y - x)
  have hF_deriv : ∀ x y : ι → ℝ, HasFDerivAt (fun u ↦ F u y) (F' x y) x := fun x y ↦ by
    have hq_deriv : HasFDerivAt (fun u : ι → ℝ ↦ -(eucNorm (y - u) ^ 2) / (2 * δ ^ 2))
        ((1 / δ ^ 2) • dotCLM (y - x)) x := by
      have hsum_deriv : HasFDerivAt (fun u : ι → ℝ ↦ ∑ i : ι, (y i - u i) ^ 2)
          ((-2 : ℝ) • dotCLM (y - x)) x := by
        have hterm : ∀ i : ι, HasFDerivAt (fun u : ι → ℝ ↦ (y i - u i) ^ 2)
            ((-2 * (y i - x i)) • ContinuousLinearMap.proj (R := ℝ) i) x := fun i ↦ by
          have hp : HasFDerivAt (fun u : ι → ℝ ↦ y i - u i)
              (-(ContinuousLinearMap.proj (R := ℝ) i)) x := by
            convert (hasFDerivAt_const (y i) x).sub
              (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt using 1
            · funext u; rfl
            · exact (zero_sub _).symm
          have hsq_d : HasDerivAt (fun s : ℝ ↦ s * s) (2 * (y i - x i)) (y i - x i) := by
            convert (hasDerivAt_id (y i - x i)).mul (hasDerivAt_id (y i - x i)) using 1
            · funext s; rfl
            · simp only [id_eq]; ring
          have hsq := hsq_d.comp_hasFDerivAt x hp
          convert hsq using 1
          · funext u; exact sq _
          · ext v; simp
        have hs := HasFDerivAt.sum (u := (univ : Finset ι)) fun i _ ↦ hterm i
        convert hs using 1
        · funext u; simp [Finset.sum_apply]
        · ext v
          simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul]
          change (-2 : ℝ) * ∑ i : ι, (y i - x i) * v i = _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hrew : (fun u : ι → ℝ ↦ -(eucNorm (y - u) ^ 2) / (2 * δ ^ 2)) =
          fun u ↦ (-(1 / (2 * δ ^ 2))) * ∑ i : ι, (y i - u i) ^ 2 := funext fun u ↦ by
        rw [eucNorm_sq]; simp only [Pi.sub_apply]; ring
      rw [hrew]
      have hmul := hsum_deriv.const_mul (-(1 / (2 * δ ^ 2)))
      convert hmul using 1
      ext v
      simp only [smul_apply, smul_eq_mul]
      have hcoef : (1 / δ ^ 2 : ℝ) = -(1 / (2 * δ ^ 2)) * (-2) := by
        field_simp [hδ.ne']
      rw [hcoef, mul_assoc]
    have hexp_d := (Real.hasDerivAt_exp _).comp_hasFDerivAt x hq_deriv
    have hfinal := (hexp_d.const_mul (f y)).const_mul c₀
    convert hfinal using 1
    · funext u; rfl
    · ext v
      change (c₀ * f y * Real.exp (-(eucNorm (y - x) ^ 2) / (2 * δ ^ 2)) / δ ^ 2) *
          dotCLM (y - x) v =
        c₀ * (f y * (Real.exp (-(eucNorm (y - x) ^ 2) / (2 * δ ^ 2)) *
          ((1 / δ ^ 2) * dotCLM (y - x) v)))
      ring
  have hF'_cont_y : ∀ x : ι → ℝ, Continuous (F' x) := fun x ↦ by
    have hdot_cont : Continuous (fun y : ι → ℝ ↦ dotCLM (y - x)) :=
      (({ toFun := dotCLM
          map_add' := fun u v ↦ by ext w; simp [dotCLM, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r u ↦ by
            ext w; simp [dotCLM, Finset.mul_sum, mul_assoc] } :
        (ι → ℝ) →ₗ[ℝ] ((ι → ℝ) →L[ℝ] ℝ)).continuous_of_finiteDimensional).comp
        (continuous_id.sub continuous_const)
    exact (((continuous_const.mul hf_cont).mul
      (Real.continuous_exp.comp
        (((continuous_eucNorm.comp (continuous_id.sub continuous_const)).pow 2).neg.div_const
          _))).div_const _).smul hdot_cont
  have hF'_int : ∀ x : ι → ℝ, Integrable (F' x) volume := fun x ↦ by
    have ha0 : (0 : ℝ) < 1 / (4 * δ ^ 2) := by positivity
    let R0 : ℝ := eucNorm x + Real.sqrt (Fintype.card ι : ℝ)
    let Mcard : ℝ := Real.sqrt (Fintype.card ι : ℝ)
    let E : ℝ := (|c₀| * Real.exp (R0 ^ 2 / (2 * δ ^ 2)) / δ ^ 2) *
      (|f 0| + K) * (Mcard * (1 + R0)) * 4
    refine ((integrable_exp_neg_quad_pi (ι := ι) ha0 2).const_mul E).mono'
      (hF'_cont_y x).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    exact gaussSmooth_fderiv_norm_le f hK hδ hlip x x y (Metric.mem_ball_self zero_lt_one)
  have hg_fderiv_at : ∀ x₀ : ι → ℝ, HasFDerivAt g (∫ y, F' x₀ y ∂volume) x₀ := fun x₀ ↦ by
    have hg_eq : g = fun x ↦ ∫ y, F x y ∂volume := funext fun x ↦ by
      rw [show g x = gaussSmooth f δ x from rfl, gaussSmooth_eq_lebesgue f hf_cont hδ x,
        ← integral_const_mul]
    rw [hg_eq]
    have ha0 : (0 : ℝ) < 1 / (4 * δ ^ 2) := by positivity
    let R0 : ℝ := eucNorm x₀ + Real.sqrt (Fintype.card ι : ℝ)
    let Mcard : ℝ := Real.sqrt (Fintype.card ι : ℝ)
    let E : ℝ := (|c₀| * Real.exp (R0 ^ 2 / (2 * δ ^ 2)) / δ ^ 2) *
      (|f 0| + K) * (Mcard * (1 + R0)) * 4
    have hF_cont_y : ∀ x : ι → ℝ, Continuous (F x) := fun x ↦
      continuous_const.mul (hf_cont.mul (Real.continuous_exp.comp
        (((continuous_eucNorm.comp (continuous_id.sub continuous_const)).pow 2).neg.div_const _)))
    have hF_int_x0 : Integrable (F x₀) volume := by
      refine ((integrable_exp_neg_quad_pi (ι := ι) ha0 1).const_mul
        (|c₀| * Real.exp (R0 ^ 2 / (2 * δ ^ 2)) * (|f 0| + K))).mono'
        (hF_cont_y x₀).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hf_y : |f y| ≤ (|f 0| + K) * Real.exp (eucNorm y) := by
        have h0 : |f y - f 0| ≤ K * eucNorm y := by simpa using hlip y 0
        have htri : |f y| ≤ |f 0| + K * eucNorm y := by
          have := abs_add_le (f y - f 0) (f 0); simp only [sub_add_cancel] at this; linarith
        have hexp1 : 1 + eucNorm y ≤ Real.exp (eucNorm y) := by
          linarith [Real.add_one_le_exp (eucNorm y)]
        nlinarith [abs_nonneg (f 0), eucNorm_nonneg y]
      have hquad : -(eucNorm (y - x₀) ^ 2) / (2 * δ ^ 2) ≤
          R0 ^ 2 / (2 * δ ^ 2) - (1 / (4 * δ ^ 2)) * eucNorm y ^ 2 := by
        have htri : eucNorm y ≤ eucNorm (y - x₀) + eucNorm x₀ := by
          simpa [sub_add_cancel] using eucNorm_add_le (y - x₀) x₀
        have hx0_le : eucNorm x₀ ≤ R0 := by
          dsimp only [R0]; linarith [Real.sqrt_nonneg (Fintype.card ι : ℝ)]
        have hsq : eucNorm y ^ 2 ≤ 2 * eucNorm (y - x₀) ^ 2 + 2 * R0 ^ 2 := by
          have : eucNorm y ≤ eucNorm (y - x₀) + R0 := by linarith
          nlinarith [sq_nonneg (eucNorm (y - x₀) - R0), eucNorm_nonneg y]
        have h1 : -(eucNorm (y - x₀) ^ 2) / (2 * δ ^ 2) =
            -(2 * eucNorm (y - x₀) ^ 2) / (4 * δ ^ 2) := by field_simp [hδ.ne']; ring
        have h2 : R0 ^ 2 / (2 * δ ^ 2) - 1 / (4 * δ ^ 2) * eucNorm y ^ 2 =
            (2 * R0 ^ 2 - eucNorm y ^ 2) / (4 * δ ^ 2) := by field_simp [hδ.ne']; ring
        rw [h1, h2]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc |c₀| * (|f y| * Real.exp (-(eucNorm (y - x₀) ^ 2) / (2 * δ ^ 2)))
          ≤ |c₀| * (((|f 0| + K) * Real.exp (eucNorm y)) *
              Real.exp (R0 ^ 2 / (2 * δ ^ 2) - (1 / (4 * δ ^ 2)) * eucNorm y ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hf_y (Real.exp_le_exp.mpr hquad) (Real.exp_pos _).le (by positivity))
              (abs_nonneg _)
        _ = |c₀| * Real.exp (R0 ^ 2 / (2 * δ ^ 2)) * (|f 0| + K) *
              Real.exp (1 * eucNorm y - (1 / (4 * δ ^ 2)) * eucNorm y ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]
            have : eucNorm y + (R0 ^ 2 / (2 * δ ^ 2) - (1 / (4 * δ ^ 2)) * eucNorm y ^ 2) =
                R0 ^ 2 / (2 * δ ^ 2) + (1 * eucNorm y - (1 / (4 * δ ^ 2)) * eucNorm y ^ 2) := by
              ring
            rw [this, Real.exp_add]; ring
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x ↦ (hF_cont_y x).aestronglyMeasurable)
      hF_int_x0 (hF'_cont_y x₀).aestronglyMeasurable
      (ae_of_all _ fun y x hx ↦ gaussSmooth_fderiv_norm_le f hK hδ hlip x₀ x y hx)
      ((integrable_exp_neg_quad_pi (ι := ι) ha0 2).const_mul E)
      (ae_of_all _ fun y x _ ↦ hF_deriv x y)
  -- 4. Gradient bound and Lipschitz continuity of `g'` via Stein's identity
  let g' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ := fun x ↦ ∫ y, F' x y ∂volume
  have hg'_bound : ∀ x v, |g' x v| ≤ K * eucNorm v := fun x v ↦ by
    have hd : HasDerivAt (fun h : ℝ ↦ g (x + h • v)) (g' x v) 0 := by
      have hline : HasDerivAt (fun h : ℝ ↦ x + h • v) v 0 := by
        convert (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1
        · funext h; rfl
        · simp
      have hx0 : x + (0 : ℝ) • v = x := by simp
      have hcomp := (hg_fderiv_at (x + (0 : ℝ) • v)).comp_hasDerivAt 0 hline
      rwa [hx0] at hcomp
    have htend := continuous_abs.tendsto (g' x v) |>.comp hd.tendsto_slope_zero_right
    have hle : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        |h⁻¹ • (g (x + (0 + h) • v) - g (x + (0 : ℝ) • v))| ≤ K * eucNorm v := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hh)]
      have h1 := hg_lip (x + h • v) x
      rw [add_sub_cancel_left, eucNorm_smul, abs_of_pos hh] at h1
      calc h⁻¹ * |g (x + h • v) - g x|
          ≤ h⁻¹ * (K * (h * eucNorm v)) := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hh).le
        _ = K * eucNorm v := by field_simp [hh.ne']
    exact le_of_tendsto htend hle
  have hg'_grad : ∀ x, ∑ i : ι, (g' x (Pi.single i 1)) ^ 2 ≤ K ^ 2 := fun x ↦ by
    let v : ι → ℝ := fun i ↦ g' x (Pi.single i 1)
    have hval : g' x v = ∑ i : ι, (v i) ^ 2 := by
      have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, sq]
    have h1 := hg'_bound x v
    rw [hval, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← eucNorm_sq] at h1
    have hn : 0 ≤ eucNorm v := eucNorm_nonneg v
    have hle : eucNorm v ≤ K := by nlinarith
    rw [← eucNorm_sq]
    exact pow_le_pow_left₀ hn hle 2
  have hg'_stein : ∀ x v,
      g' x v = δ⁻¹ * ∫ z, f (x + δ • z) * (∑ i : ι, z i * v i) ∂gaussPi ι := fun x v ↦ by
    have heval_clm : g' x v = ∫ y, F' x y v ∂volume :=
      ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm (hF'_int x)).symm
    rw [heval_clm, gaussPi_eq_withDensity, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (pow_nonneg gaussZ_pos.le _), smul_eq_mul]
    have hmeas_d : Measurable (fun z : ι → ℝ ↦
        ENNReal.ofReal (Real.exp (-(∑ i : ι, (z i) ^ 2) / 2))) := by
      have heq : (fun z : ι → ℝ ↦ ENNReal.ofReal (Real.exp (-(∑ i : ι, (z i) ^ 2) / 2))) =
          fun z ↦ ENNReal.ofReal (Real.exp (-(eucNorm z ^ 2) / 2)) :=
        funext fun z ↦ by rw [eucNorm_sq]
      rw [heq]
      exact ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp ((continuous_eucNorm.pow 2).neg.div_const 2)).measurable
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_d
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hrew1 : (∫ z : ι → ℝ, (ENNReal.ofReal (Real.exp (-(∑ i : ι, (z i) ^ 2) / 2))).toReal •
        (f (x + δ • z) * ∑ i : ι, z i * v i)) =
        ∫ z : ι → ℝ, f (x + δ • z) * (∑ i : ι, z i * v i) *
          Real.exp (-(eucNorm z ^ 2) / 2) := by
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm, eucNorm_sq]
    rw [hrew1]
    let S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := δ • LinearMap.id
    have hdet_S : LinearMap.det S = δ ^ Fintype.card ι := by
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi]
    have hdet_ne : LinearMap.det S ≠ 0 := by rw [hdet_S]; positivity
    have hmap_S : Measure.map S (volume : Measure (ι → ℝ)) =
        ENNReal.ofReal ((δ ^ Fintype.card ι)⁻¹) • volume := by
      rw [Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hdet_ne volume, hdet_S,
        abs_of_pos (inv_pos.mpr (pow_pos hδ _))]
    have hcont_g : Continuous (fun w : ι → ℝ ↦
        f (x + w) * (δ⁻¹ * ∑ i : ι, w i * v i) *
          Real.exp (-(eucNorm w ^ 2) / (2 * δ ^ 2))) := by
      have hdot : Continuous (fun w : ι → ℝ ↦ ∑ i : ι, w i * v i) := by
        have hsum : ∀ s : Finset ι, Continuous (fun w : ι → ℝ ↦ ∑ i ∈ s, w i * v i) := by
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact ((continuous_apply a).mul continuous_const).add ih
        exact hsum univ
      exact ((hf_cont.comp (continuous_const.add continuous_id)).mul
        (continuous_const.mul hdot)).mul
        (Real.continuous_exp.comp ((continuous_eucNorm.pow 2).neg.div_const _))
    have hchg_S : (∫ w : ι → ℝ,
        f (x + w) * (δ⁻¹ * ∑ i : ι, w i * v i) *
          Real.exp (-(eucNorm w ^ 2) / (2 * δ ^ 2)) ∂Measure.map S volume) =
        ∫ z : ι → ℝ, f (x + δ • z) * (∑ i : ι, z i * v i) *
          Real.exp (-(eucNorm z ^ 2) / 2) := by
      rw [integral_map (S.continuous_of_finiteDimensional.measurable.aemeasurable)
        hcont_g.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only
      have hSz : S z = δ • z := rfl
      rw [hSz, eucNorm_smul, abs_of_pos hδ, mul_pow]
      have hsum : δ⁻¹ * ∑ i : ι, (δ • z) i * v i = ∑ i : ι, z i * v i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hδ.ne']
      rw [hsum]; congr 2; field_simp [hδ.ne']
    rw [← hchg_S, hmap_S, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hshift : (∫ w : ι → ℝ,
        f (x + w) * (δ⁻¹ * ∑ i : ι, w i * v i) *
          Real.exp (-(eucNorm w ^ 2) / (2 * δ ^ 2))) =
        ∫ y : ι → ℝ,
          f y * (δ⁻¹ * ∑ i : ι, (y i - x i) * v i) *
            Real.exp (-(eucNorm (y - x) ^ 2) / (2 * δ ^ 2)) := by
      have h := integral_sub_right_eq_self (μ := (volume : Measure (ι → ℝ))) (fun y : ι → ℝ ↦
        f y * (δ⁻¹ * ∑ i : ι, (y i - x i) * v i) *
          Real.exp (-(eucNorm (y - x) ^ 2) / (2 * δ ^ 2))) (-x)
      have hrew : (fun y : ι → ℝ ↦
          f (y - -x) * (δ⁻¹ * ∑ i : ι, ((y - -x) i - x i) * v i) *
            Real.exp (-(eucNorm (y - -x - x) ^ 2) / (2 * δ ^ 2))) =
          fun w ↦ f (x + w) * (δ⁻¹ * ∑ i : ι, w i * v i) *
            Real.exp (-(eucNorm w ^ 2) / (2 * δ ^ 2)) := funext fun w ↦ by
        have h1 : w - -x = x + w := by abel
        have h2 : w - -x - x = w := by abel
        have h3 : ∀ i : ι, (w - -x) i - x i = w i := fun i ↦ by simp
        simp_rw [h3]; rw [h2, h1]
      rw [← h, hrew]
    rw [hshift, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [F', dotCLM, c₀]
    change (gaussZ * δ) ^ (-(Fintype.card ι : ℤ)) * f y *
        Real.exp (-(eucNorm (y - x) ^ 2) / (2 * δ ^ 2)) / δ ^ 2 *
        (∑ i : ι, (y i - x i) * v i) = _
    rw [zpow_neg, zpow_natCast, mul_pow, mul_inv]
    field_simp [hδ.ne', gaussZ_pos.ne']
  have hg'_cont : Continuous g' := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let Mcard : ℝ := Real.sqrt (Fintype.card ι : ℝ)
    let L : ℝ := K * Mcard ^ 3 / δ
    have hMcard : 0 ≤ Mcard := Real.sqrt_nonneg _
    have hL_nn : 0 ≤ L := div_nonneg (mul_nonneg hK (pow_nonneg hMcard 3)) hδ.le
    have hL_pos : 0 < L + 1 := by linarith
    refine ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hnorm_le : ‖g' y - g' x‖ ≤ L * ‖y - x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL_nn (norm_nonneg _)) fun v ↦ ?_
      rw [sub_apply, Real.norm_eq_abs, hg'_stein y v, hg'_stein x v,
        ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
      have hint_z : ∀ u : ι → ℝ,
          Integrable (fun z : ι → ℝ ↦ f (u + δ • z) * ∑ i : ι, z i * v i) (gaussPi ι) := by
        intro u
        have hdom := ((integrable_eucNorm_pow_gaussPi (ι := ι) 2).const_mul
          (K * δ * eucNorm v)).add
          (hint_euc1.const_mul (|f u| * eucNorm v))
        have hdot_cont : Continuous (fun z : ι → ℝ ↦ ∑ i : ι, z i * v i) := by
          have hsum : ∀ s : Finset ι, Continuous (fun z : ι → ℝ ↦ ∑ i ∈ s, z i * v i) := by
            intro s; induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | @insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact ((continuous_apply a).mul continuous_const).add ih
          exact hsum univ
        have hcont_z : Continuous (fun z : ι → ℝ ↦ f (u + δ • z) * ∑ i : ι, z i * v i) :=
          (hf_cont.comp (continuous_const.add (continuous_const_smul δ))).mul hdot_cont
        refine hdom.mono' hcont_z.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have h0 : |f (u + δ • z)| ≤ |f u| + K * δ * eucNorm z := by
          have h := hlip (u + δ • z) u
          rw [add_sub_cancel_left, eucNorm_smul, abs_of_pos hδ] at h
          have htri := abs_add_le (f (u + δ • z) - f u) (f u)
          simp only [sub_add_cancel] at htri; linarith
        have hcs := abs_sum_mul_le_eucNorm z v
        have hmul := mul_le_mul h0 hcs (abs_nonneg _)
          (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hK hδ.le) (eucNorm_nonneg z)))
        change |f (u + δ • z)| * |∑ i : ι, z i * v i| ≤
          K * δ * eucNorm v * eucNorm z ^ 2 + |f u| * eucNorm v * eucNorm z
        linarith [sq (eucNorm z)]
      rw [← integral_sub (hint_z y) (hint_z x)]
      have hsub_eq : (fun z : ι → ℝ ↦ f (y + δ • z) * (∑ i : ι, z i * v i) -
          f (x + δ • z) * (∑ i : ι, z i * v i)) =
          fun z ↦ (f (y + δ • z) - f (x + δ • z)) * (∑ i : ι, z i * v i) := funext fun z ↦ by
        ring
      rw [hsub_eq]
      have hint_sub : Integrable (fun z : ι → ℝ ↦
          |(f (y + δ • z) - f (x + δ • z)) * (∑ i : ι, z i * v i)|) (gaussPi ι) := by
        exact ((hint_z y).sub (hint_z x)).norm.congr (ae_of_all _ fun z ↦ by
          change |f (y + δ • z) * (∑ i : ι, z i * v i) -
            f (x + δ • z) * (∑ i : ι, z i * v i)| = _
          ring_nf)
      calc δ⁻¹ * |∫ z, (f (y + δ • z) - f (x + δ • z)) * (∑ i : ι, z i * v i) ∂gaussPi ι|
          ≤ δ⁻¹ * ∫ z, |(f (y + δ • z) - f (x + δ • z)) * (∑ i : ι, z i * v i)| ∂gaussPi ι := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hδ).le
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (fun z ↦ (f (y + δ • z) - f (x + δ • z)) * (∑ i : ι, z i * v i))
        _ ≤ δ⁻¹ * ∫ z, (K * eucNorm (y - x) * eucNorm v) * eucNorm z ∂gaussPi ι := by
            refine mul_le_mul_of_nonneg_left
              (integral_mono hint_sub (hint_euc1.const_mul _) fun z ↦ ?_)
              (inv_pos.mpr hδ).le
            rw [abs_mul]
            have h1 := hlip (y + δ • z) (x + δ • z)
            rw [add_sub_add_right_eq_sub] at h1
            have h2 := abs_sum_mul_le_eucNorm z v
            calc |f (y + δ • z) - f (x + δ • z)| * |∑ i : ι, z i * v i|
                ≤ (K * eucNorm (y - x)) * (eucNorm z * eucNorm v) :=
                  mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hK (eucNorm_nonneg _))
              _ = (K * eucNorm (y - x) * eucNorm v) * eucNorm z := by ring
        _ = δ⁻¹ * ((K * eucNorm (y - x) * eucNorm v) * ∫ z, eucNorm z ∂gaussPi ι) := by
            rw [integral_const_mul]
        _ ≤ δ⁻¹ * ((K * (Mcard * ‖y - x‖) * (Mcard * ‖v‖)) * Mcard) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hδ).le
            refine mul_le_mul ?_ integral_eucNorm_gaussPi_le
              (integral_nonneg fun z ↦ eucNorm_nonneg z)
              (mul_nonneg (mul_nonneg hK (mul_nonneg hMcard (norm_nonneg _)))
                (mul_nonneg hMcard (norm_nonneg _)))
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (eucNorm_le_sqrt_card_mul_norm (y - x)) hK)
              (eucNorm_le_sqrt_card_mul_norm v) (eucNorm_nonneg v)
              (mul_nonneg hK (mul_nonneg hMcard (norm_nonneg _)))
        _ = L * ‖y - x‖ * ‖v‖ := by dsimp only [L]; ring
    calc ‖g' y - g' x‖ ≤ L * ‖y - x‖ := hnorm_le
      _ ≤ (L + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  exact ⟨hg_lip, hg_approx, g', hg_fderiv_at, hg'_cont, hg'_grad⟩

/-- **Pisier's Gaussian concentration MGF bound**: for every `K`-Lipschitz function
`f : (ι → ℝ) → ℝ` (with respect to Euclidean `ℓ₂` norm `eucNorm`) and every `t : ℝ`,
`E[exp (t (f X - E[f X]))] ≤ exp (π² t² K² / 8)`. -/
theorem gaussPi_lipschitz_mgf_le {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |f x - f y| ≤ K * eucNorm (x - y)) (t : ℝ) :
    (∫ x, Real.exp (t * (f x - ∫ y, f y ∂gaussPi ι)) ∂gaussPi ι) ≤
      Real.exp (Real.pi ^ 2 * t ^ 2 * K ^ 2 / 8) := by
  classical
  let μ := gaussPi ι
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gaussPi ι
  have hf_int : Integrable f μ := integrable_of_eucLipschitz hK hlip
  have hexp_int : Integrable (fun x ↦ Real.exp (t * (f x - ∫ y, f y ∂μ))) μ :=
    integrable_exp_of_eucLipschitz hK hlip t (∫ y, f y ∂μ)
  let C : ℝ := 2 * |t| * K * Real.sqrt (Fintype.card ι : ℝ)
  have hδ_bound : ∀ δ : ℝ, 0 < δ →
      Real.exp (-(C * δ)) * (∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ) ≤
        Real.exp (Real.pi ^ 2 * t ^ 2 * K ^ 2 / 8) := fun δ hδ ↦ by
    obtain ⟨hg_lip, hg_approx, g', hg'_d, hg'_c, hg'_g⟩ := gaussSmooth_properties f hK hlip hδ
    let g := gaussSmooth f δ
    have hg_int : Integrable g μ := integrable_of_eucLipschitz hK hg_lip
    have hm_diff : |(∫ y, g y ∂μ) - (∫ y, f y ∂μ)| ≤ K * δ * Real.sqrt (Fintype.card ι : ℝ) := by
      rw [← integral_sub hg_int hf_int]
      calc |∫ y, (g y - f y) ∂μ|
          ≤ ∫ y, |g y - f y| ∂μ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ g y - f y)
        _ ≤ ∫ _y, K * δ * Real.sqrt (Fintype.card ι : ℝ) ∂μ :=
            integral_mono (hg_int.sub hf_int).norm (integrable_const _) hg_approx
        _ = K * δ * Real.sqrt (Fintype.card ι : ℝ) := by
            rw [integral_const, probReal_univ, one_smul]
    have hexp_g_int : Integrable (fun x ↦ Real.exp (t * (g x - ∫ y, g y ∂μ))) μ :=
      integrable_exp_of_eucLipschitz hK hg_lip t (∫ y, g y ∂μ)
    have hcomp : Real.exp (-(C * δ)) * (∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ) ≤
        ∫ x, Real.exp (t * (g x - ∫ y, g y ∂μ)) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (hexp_int.const_mul _) hexp_g_int fun x ↦ ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiff : |(g x - ∫ y, g y ∂μ) - (f x - ∫ y, f y ∂μ)| ≤
          2 * K * δ * Real.sqrt (Fintype.card ι : ℝ) := by
        have hrew : (g x - ∫ y, g y ∂μ) - (f x - ∫ y, f y ∂μ) =
            (g x - f x) - ((∫ y, g y ∂μ) - (∫ y, f y ∂μ)) := by ring
        rw [hrew]
        have htri := abs_sub (g x - f x) ((∫ y, g y ∂μ) - (∫ y, f y ∂μ))
        linarith [hg_approx x, hm_diff]
      have hmul : |t * ((g x - ∫ y, g y ∂μ) - (f x - ∫ y, f y ∂μ))| ≤ C * δ := by
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left hdiff (abs_nonneg t)
        dsimp only [C]; linarith
      have hneg := neg_le_of_abs_le hmul
      linarith
    exact hcomp.trans (gaussPi_smooth_mgf_le g g' hg'_d hg'_c hK hg'_g hg_lip t)
  have htend : Tendsto (fun n : ℕ ↦
      Real.exp (-(C * ((n : ℝ) + 1)⁻¹)) * (∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ))
      atTop (𝓝 (Real.exp (-(C * 0)) * (∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ))) := by
    refine ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg).tendsto 0 |>.comp ?_).mul_const _
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hle := le_of_tendsto htend (Eventually.of_forall fun n : ℕ ↦
    hδ_bound ((n : ℝ) + 1)⁻¹ (by positivity))
  simpa using hle

/-- **Pisier's Gaussian lower-tail inequality**: for `K > 0`, `s ≥ 0`, and any `K`-Lipschitz
`f : (ι → ℝ) → ℝ`, `P(f X - E[f X] ≤ -s) ≤ exp (-2 s² / (π² K²))`. -/
theorem gaussPi_lipschitz_lower_tail {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s)
    (hlip : ∀ x y, |f x - f y| ≤ K * eucNorm (x - y)) :
    (gaussPi ι).real {x | f x - ∫ y, f y ∂gaussPi ι ≤ -s} ≤
      Real.exp (-2 * s ^ 2 / (Real.pi ^ 2 * K ^ 2)) := by
  let μ := gaussPi ι
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gaussPi ι
  let m : ℝ := ∫ y, f y ∂μ
  let t : ℝ := 4 * s / (Real.pi ^ 2 * K ^ 2)
  have ht_nn : 0 ≤ t := by positivity
  have hf_cont : Continuous f := continuous_of_eucLipschitz hK.le hlip
  have hexp_int : Integrable (fun x ↦ Real.exp ((-t) * (f x - m))) μ :=
    integrable_exp_of_eucLipschitz hK.le hlip (-t) m
  have hS_meas : MeasurableSet {x : ι → ℝ | f x - m ≤ -s} :=
    measurableSet_le (hf_cont.measurable.sub measurable_const) measurable_const
  have hmarkov : Real.exp (t * s) * μ.real {x | f x - m ≤ -s} ≤
      ∫ x, Real.exp ((-t) * (f x - m)) ∂μ := by
    have h1 : Real.exp (t * s) * μ.real {x | f x - m ≤ -s} =
        ∫ x in {x | f x - m ≤ -s}, Real.exp (t * s) ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [h1]
    calc ∫ x in {x | f x - m ≤ -s}, Real.exp (t * s) ∂μ
        ≤ ∫ x in {x | f x - m ≤ -s}, Real.exp ((-t) * (f x - m)) ∂μ := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hexp_int.integrableOn
            hS_meas fun x hx ↦ Real.exp_le_exp.mpr ?_
          simp only [Set.mem_ofPred_eq] at hx
          nlinarith
      _ ≤ ∫ x, Real.exp ((-t) * (f x - m)) ∂μ :=
          setIntegral_le_integral hexp_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hmgf := gaussPi_lipschitz_mgf_le f hK.le hlip (-t)
  have hcomb : Real.exp (t * s) * μ.real {x | f x - m ≤ -s} ≤
      Real.exp (Real.pi ^ 2 * (-t) ^ 2 * K ^ 2 / 8) := hmarkov.trans hmgf
  calc μ.real {x | f x - m ≤ -s}
      ≤ Real.exp (Real.pi ^ 2 * (-t) ^ 2 * K ^ 2 / 8) / Real.exp (t * s) :=
        (le_div_iff₀' (Real.exp_pos _)).mpr hcomb
    _ = Real.exp (Real.pi ^ 2 * (-t) ^ 2 * K ^ 2 / 8 - t * s) := (Real.exp_sub _ _).symm
    _ = Real.exp (-2 * s ^ 2 / (Real.pi ^ 2 * K ^ 2)) := by
        congr 1; dsimp only [t]; field_simp [Real.pi_ne_zero, hK.ne']; ring

/-- **Pisier's Gaussian upper-tail inequality**: for `K > 0`, `s ≥ 0`, and any `K`-Lipschitz
`f : (ι → ℝ) → ℝ`, `P(f X - E[f X] ≥ s) ≤ exp (-2 s² / (π² K²))`. -/
theorem gaussPi_lipschitz_upper_tail {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) {K s : ℝ} (hK : 0 < K) (hs : 0 ≤ s)
    (hlip : ∀ x y, |f x - f y| ≤ K * eucNorm (x - y)) :
    (gaussPi ι).real {x | s ≤ f x - ∫ y, f y ∂gaussPi ι} ≤
      Real.exp (-2 * s ^ 2 / (Real.pi ^ 2 * K ^ 2)) := by
  have hlip_neg : ∀ x y, |(-f x) - (-f y)| ≤ K * eucNorm (x - y) := fun x y ↦ by
    rw [show (-f x) - (-f y) = -(f x - f y) by ring, abs_neg]; exact hlip x y
  have h := gaussPi_lipschitz_lower_tail (fun x ↦ -f x) hK hs hlip_neg
  have hset : {x : ι → ℝ | -f x - ∫ y, -f y ∂gaussPi ι ≤ -s} =
      {x : ι → ℝ | s ≤ f x - ∫ y, f y ∂gaussPi ι} := by
    ext x
    rw [integral_neg]
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hx <;> linarith
  rwa [hset] at h

/-- **Gaussian Poincaré / variance bound**: for every `K`-Lipschitz `f : (ι → ℝ) → ℝ` (`K ≥ 0`),
`Var(f X) ≤ π² K²`. -/
theorem gaussPi_lipschitz_var_le {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |f x - f y| ≤ K * eucNorm (x - y)) :
    (∫ x, (f x - ∫ y, f y ∂gaussPi ι) ^ 2 ∂gaussPi ι) ≤ Real.pi ^ 2 * K ^ 2 := by
  let μ := gaussPi ι
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gaussPi ι
  let m : ℝ := ∫ y, f y ∂μ
  by_cases hK0 : K = 0
  · subst hK0
    have hconst : ∀ x, f x = f 0 := fun x ↦ by
      have h := hlip x 0; rw [zero_mul] at h
      have h0 : |f x - f 0| = 0 := le_antisymm h (abs_nonneg _)
      linarith [abs_eq_zero.mp h0]
    have hm : m = f 0 := by
      dsimp only [m]; simp_rw [hconst, integral_const, probReal_univ, one_smul]
    have h0 : (fun x ↦ (f x - m) ^ 2) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
      rw [hconst x, hm, sub_self, sq, mul_zero]
    rw [h0, integral_zero]
    norm_num
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    let t : ℝ := (Real.pi * K)⁻¹
    have ht_pos : 0 < t := by positivity
    have hf_cont : Continuous f := continuous_of_eucLipschitz hK hlip
    have hint_sq : Integrable (fun x ↦ (f x - m) ^ 2) μ := by
      have hdom := ((integrable_eucNorm_pow_gaussPi (ι := ι) 2).const_mul (2 * K ^ 2)).add
        (integrable_const (2 * (f 0 - m) ^ 2))
      refine hdom.mono' ((hf_cont.sub continuous_const).pow 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h0 : |f x - f 0| ≤ K * eucNorm x := by simpa using hlip x 0
      have htri : |f x - m| ≤ |f 0 - m| + K * eucNorm x := by
        have := abs_add_le (f x - f 0) (f 0 - m)
        have heq : (f x - f 0) + (f 0 - m) = f x - m := by ring
        rw [heq] at this; linarith
      rw [← sq_abs]
      have h1 : |f x - m| ^ 2 ≤ (|f 0 - m| + K * eucNorm x) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) htri 2
      have h2 : (|f 0 - m| + K * eucNorm x) ^ 2 ≤
        2 * (f 0 - m) ^ 2 + 2 * K ^ 2 * eucNorm x ^ 2 := by
        nlinarith [sq_nonneg (|f 0 - m| - K * eucNorm x), sq_abs (f 0 - m)]
      change |f x - m| ^ 2 ≤ 2 * K ^ 2 * eucNorm x ^ 2 + 2 * (f 0 - m) ^ 2
      linarith
    have hint_exp : ∀ s : ℝ, Integrable (fun x ↦ Real.exp (s * (f x - m))) μ :=
      fun s ↦ integrable_exp_of_eucLipschitz hK hlip s m
    have hpt : ∀ u : ℝ, u ^ 2 / 2 ≤ Real.exp u + Real.exp (-u) - 2 := fun u ↦ by
      rcases le_total 0 u with hu | hu
      · have h1 := Real.sum_le_exp_of_nonneg hu 3
        simp [Finset.sum_range_succ, Nat.factorial] at h1
        have h2 := Real.add_one_le_exp (-u)
        linarith
      · have h1 := Real.sum_le_exp_of_nonneg (neg_nonneg.mpr hu) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h1
        have h2 := Real.add_one_le_exp u
        linarith
    have hmgf_pos := gaussPi_lipschitz_mgf_le f hK hlip t
    have hmgf_neg := gaussPi_lipschitz_mgf_le f hK hlip (-t)
    have h18 : Real.pi ^ 2 * t ^ 2 * K ^ 2 / 8 = 1 / 8 := by
      dsimp only [t]; field_simp [Real.pi_ne_zero, hKpos.ne']
    have h18n : Real.pi ^ 2 * (-t) ^ 2 * K ^ 2 / 8 = 1 / 8 := by
      dsimp only [t]; field_simp [Real.pi_ne_zero, hKpos.ne']
    rw [h18] at hmgf_pos; rw [h18n] at hmgf_neg
    have hint_ineq : (t ^ 2 / 2) * ∫ x, (f x - m) ^ 2 ∂μ ≤ 2 * Real.exp (1 / 8 : ℝ) - 2 := by
      calc (t ^ 2 / 2) * ∫ x, (f x - m) ^ 2 ∂μ
          = ∫ x, (t * (f x - m)) ^ 2 / 2 ∂μ := by
            rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
        _ ≤ ∫ x, (Real.exp (t * (f x - m)) + Real.exp (-(t * (f x - m))) - 2) ∂μ := by
            have hL : Integrable (fun x ↦ (t * (f x - m)) ^ 2 / 2) μ := by
              have hrew : (fun x ↦ (t * (f x - m)) ^ 2 / 2) =
                  fun x ↦ (t ^ 2 / 2) * (f x - m) ^ 2 := funext fun x ↦ by ring
              rw [hrew]; exact hint_sq.const_mul _
            have hR : Integrable (fun x ↦ Real.exp (t * (f x - m)) +
                Real.exp (-(t * (f x - m))) - 2) μ := by
              have hneg : ∀ x, Real.exp (-(t * (f x - m))) =
                  Real.exp ((-t) * (f x - m)) := fun x ↦ by congr 1; ring
              simp_rw [hneg]
              exact ((hint_exp t).add (hint_exp (-t))).sub (integrable_const 2)
            exact integral_mono hL hR fun x ↦ hpt (t * (f x - m))
        _ = (∫ x, Real.exp (t * (f x - m)) ∂μ) + (∫ x, Real.exp ((-t) * (f x - m)) ∂μ) - 2 := by
            have hneg : ∀ x, Real.exp (-(t * (f x - m))) =
                Real.exp ((-t) * (f x - m)) := fun x ↦ by congr 1; ring
            simp_rw [hneg]
            have hadd : Integrable
                (fun x ↦ Real.exp (t * (f x - m)) + Real.exp ((-t) * (f x - m))) μ :=
              (hint_exp t).add (hint_exp (-t))
            rw [integral_sub hadd (integrable_const 2),
              integral_add (hint_exp t) (hint_exp (-t)), integral_const, probReal_univ, one_smul]
        _ ≤ 2 * Real.exp (1 / 8 : ℝ) - 2 := by linarith
    have hexp18 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
      have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
      linarith
    have hvar_mul : (t ^ 2 / 2) * ∫ x, (f x - m) ^ 2 ∂μ ≤ 1 / 2 := by linarith
    have ht2 : t ^ 2 = (Real.pi ^ 2 * K ^ 2)⁻¹ := by
      dsimp only [t]; rw [inv_pow, mul_pow]
    rw [ht2] at hvar_mul
    have hpos : 0 < Real.pi ^ 2 * K ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hvar_mul (show (0 : ℝ) ≤ 2 * (Real.pi ^ 2 * K ^ 2) by
      positivity)
    have hL : 2 * (Real.pi ^ 2 * K ^ 2) * ((Real.pi ^ 2 * K ^ 2)⁻¹ / 2 * ∫ x, (f x - m) ^ 2 ∂μ) =
        ∫ x, (f x - m) ^ 2 ∂μ := by field_simp [hpos.ne']
    linarith

end PisierConcentration

end Papers.arxiv_2301_12925
