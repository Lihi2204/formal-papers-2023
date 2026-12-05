module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Nonergodic Brownian
   oscillator: High-frequency response", arXiv:2304.07371 (v1),
   https://arxiv.org/abs/2304.07371, DOI: https://doi.org/10.1103/PhysRevE.107.044107. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07371.GreenRegularity

import PaperLib.Analysis.LaplaceTransform.DampedTrigonometric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral Density Cosine Transform

Formalizes the spectral-density cosine transform (Eq. (3)) from Alex V. Plyukhin,
*"Nonergodic Brownian oscillator: High-frequency response"*, `arXiv:2304.07371v1`
(Phys. Rev. E 107, 044107, 2023), lines 164–172, and re-exports the Green's function $C^2$
regularity and polynomial growth bounds (Eq. (11)) from
`Papers.arxiv_2304_07371.GreenRegularity`.

## Main declarations

- `Papers.arxiv_2304_07371.spectralDensity_eq_integral_dissipationKernel_mul_cos`
- Re-exported from `GreenRegularity`: `Papers.arxiv_2304_07371.greenFn_contDiff_and_bounds`

## Source correspondence

From `paper.tex` (`arXiv:2304.07371v1`, lines 164–283):
- Eq. (3): `spectralDensity_eq_integral_dissipationKernel_mul_cos`.
- Eq. (11): `greenFn_contDiff_and_bounds` (in `GreenRegularity.lean`).

## Formalization Notes

None in Section 2 (`paper.tex:164-283`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2304_07371

/-- Spectral density cosine transform (Eq. (3)):
$\int_0^\infty K(t)\cos(\nu t)\,dt = \rho(\nu) =
\frac{1}{2}\sqrt{\omega_0^2 - \nu^2}\,\theta(\omega_0 - \nu)$
for $\omega_0 > 0$ and $\nu \ge 0$. -/
theorem spectralDensity_eq_integral_dissipationKernel_mul_cos {ω₀ ν : ℝ}
    (hω₀ : 0 < ω₀) (hν : 0 ≤ ν) :
    ∫ t in Ioi (0 : ℝ), dissipationKernel ω₀ t * Real.cos (ν * t) = spectralDensity ω₀ ν := by
  obtain ⟨C₁, hC₁, hK_decay⟩ := exists_abs_dissipationKernel_le_rpow hω₀
  let B : ℝ → ℝ := fun t ↦ if t ≤ 1 / ω₀ then dissipationKernel ω₀ 0 else C₁ * t ^ (-(3 / 2 : ℝ))
  have hB_int : IntegrableOn B (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (one_div_pos.mpr hω₀).le]
    refine IntegrableOn.union ?_ ?_
    · refine IntegrableOn.congr_fun
        (integrableOn_const (C := dissipationKernel ω₀ 0) (hs := measure_Ioc_lt_top.ne))
        (fun t ht ↦ by dsimp [B]; exact (ite_eq_left ht.2).symm) measurableSet_Ioc
    · refine IntegrableOn.congr_fun
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1)
          (one_div_pos.mpr hω₀)).const_mul C₁)
        (fun t ht ↦ by dsimp [B]; exact (ite_eq_right (not_le.mpr ht)).symm) measurableSet_Ioi
  have hdom : ∀ t ∈ Ioi (0 : ℝ), |dissipationKernel ω₀ t * Real.cos (ν * t)| ≤ B t := by
    intro t _
    have h1 : |dissipationKernel ω₀ t * Real.cos (ν * t)| ≤ |dissipationKernel ω₀ t| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    dsimp [B]; split_ifs with ht
    · exact h1.trans (abs_dissipationKernel_le_zero ω₀ t)
    · exact h1.trans (hK_decay t (le_of_not_ge ht))
  have hmeas_base : AEStronglyMeasurable (fun t : ℝ ↦ dissipationKernel ω₀ t * Real.cos (ν * t))
      (volume.restrict (Ioi 0)) := by
    have hc : Continuous (dissipationKernel ω₀) := by
      rw [show dissipationKernel ω₀ = fun t ↦
          ω₀ ^ 2 / 4 * (Real.besselJ 0 (ω₀ * t) + Real.besselJ 2 (ω₀ * t)) from
        funext (dissipationKernel_def ω₀)]
      have hb0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_int 0
      have hb2 : Continuous (Real.besselJ 2) := by simpa using Real.continuous_besselJ_int 2
      fun_prop
    exact (hc.mul (by fun_prop)).aestronglyMeasurable
  have hlim_time : Tendsto
      (fun s : ℝ ↦
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (dissipationKernel ω₀ t * Real.cos (ν * t)))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), dissipationKernel ω₀ t * Real.cos (ν * t))) := by
    refine tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall fun _ ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hmeas_base)
      ?_ hB_int ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-s * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.out, ht.out])
      calc Real.exp (-s * t) * |dissipationKernel ω₀ t * Real.cos (ν * t)|
          ≤ 1 * B t := mul_le_mul hexp (hdom t ht) (abs_nonneg _) zero_le_one
        _ = B t := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have h0 : Tendsto (fun s : ℝ ↦ Real.exp (-s * t)) (𝓝[>] 0) (𝓝 1) := by
        have h1 : Tendsto (fun s : ℝ ↦ Real.exp (-s * t)) (𝓝 0) (𝓝 (Real.exp (-0 * t))) :=
          (Real.continuous_exp.tendsto _).comp ((tendsto_id.neg).mul_const t)
        simpa using h1.mono_left nhdsWithin_le_nhds
      simpa using h0.mul_const (dissipationKernel ω₀ t * Real.cos (ν * t))
  let g : ℝ → ℝ := fun x ↦ if |x| ≤ 1 then ω₀ / 2 * Real.sqrt (1 - x ^ 2) else 0
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hlt : |x| < 1
    · have hev : g =ᶠ[𝓝 x] fun y : ℝ ↦ ω₀ / 2 * Real.sqrt (1 - y ^ 2) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with y hy
        simp [g, le_of_lt hy]
      exact (Continuous.continuousAt (by fun_prop)).congr_of_eventuallyEq hev
    · by_cases hgt : 1 < |x|
      · have hev : g =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with y hy
          simp [g, not_le.mpr hy]
        exact continuousAt_const.congr_of_eventuallyEq hev
      · have habs1 : |x| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hgx : g x = 0 := by
          dsimp [g]; rw [ite_eq_left (le_of_eq habs1)]
          have : 1 - x ^ 2 = 0 := by nlinarith [sq_abs x, habs1]
          simp [this]
        rw [Metric.continuousAt_iff]
        intro ε hε
        let δ := min 1 ((ε / (ω₀ + 1)) ^ 2 / 2)
        have hδ : 0 < δ := by positivity
        refine ⟨δ, hδ, fun y hy ↦ ?_⟩
        rw [Real.dist_eq, hgx, sub_zero]
        dsimp [g]; split_ifs with hy1
        · rw [abs_mul, abs_of_pos (half_pos hω₀), abs_of_nonneg (Real.sqrt_nonneg _)]
          have hy_dist : |y - x| < δ := by simpa [Real.dist_eq] using hy
          have h1y : 1 - y ^ 2 ≤ 2 * δ := by
            have hdiff : 1 - y ^ 2 = x ^ 2 - y ^ 2 := by nlinarith [sq_abs x, habs1]
            have hsum : |x + y| ≤ 2 := by
              calc |x + y| ≤ |x| + |y| := abs_add_le x y
                _ ≤ 1 + 1 := by linarith [habs1, hy1]
                _ = 2 := by norm_num
            have hprod : |x ^ 2 - y ^ 2| ≤ 2 * δ := by
              rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul, abs_sub_comm]
              exact mul_le_mul hsum hy_dist.le (abs_nonneg _) zero_le_two
            linarith [le_abs_self (x ^ 2 - y ^ 2)]
          have hsqrt_le : Real.sqrt (1 - y ^ 2) ≤ ε / (ω₀ + 1) := by
            rw [Real.sqrt_le_left (by positivity)]
            exact h1y.trans (by linarith [min_le_right (1 : ℝ) ((ε / (ω₀ + 1)) ^ 2 / 2)])
          calc ω₀ / 2 * Real.sqrt (1 - y ^ 2) ≤ ω₀ / 2 * (ε / (ω₀ + 1)) := by gcongr
            _ = (ω₀ * ε) / (2 * (ω₀ + 1)) := by field_simp
            _ < ε := by rw [div_lt_iff₀ (by positivity)]; nlinarith [hε, hω₀]
        · simpa using hε
  have hg_bd : ∀ x : ℝ, |g x| ≤ ω₀ / 2 := by
    intro x; dsimp [g]; split_ifs with hx
    · rw [abs_mul, abs_of_pos (half_pos hω₀), abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq : Real.sqrt (1 - x ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_left zero_le_one]; nlinarith [sq_nonneg x]
      nlinarith
    · simp only [abs_zero]; positivity
  have hlap_eq : ∀ s : ℝ, 0 < s →
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (dissipationKernel ω₀ t * Real.cos (ν * t)) =
        1 / Real.pi * ∫ x : ℝ, g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2)) := by
    intro s hs
    have hsqrt_int : IntegrableOn (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) (Ioo 0 1) :=
      ((by fun_prop : ContinuousOn (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
        (Icc 0 1)).intervalIntegrable_of_Icc zero_le_one).1.mono_set Ioo_subset_Ioc_self
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        Real.exp (-s * p.1) * (Real.sqrt (1 - p.2 ^ 2) *
          (Real.cos (p.2 * ω₀ * p.1) * Real.cos (ν * p.1))))
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_prod hsqrt_int).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      refine Eventually.of_forall fun p ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hcos : |Real.cos (p.2 * ω₀ * p.1)| * |Real.cos (ν * p.1)| ≤ 1 := by
        calc |Real.cos (p.2 * ω₀ * p.1)| * |Real.cos (ν * p.1)|
            ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg _) hcos)
        (Real.exp_pos _).le
    have hfun : ∀ u : ℝ, Real.exp (-s * u) * (dissipationKernel ω₀ u * Real.cos (ν * u)) =
        ω₀ ^ 2 / Real.pi * ∫ x in Ioo (0 : ℝ) 1,
          Real.exp (-s * u) * (Real.sqrt (1 - x ^ 2) *
            (Real.cos (x * ω₀ * u) * Real.cos (ν * u))) := by
      intro u
      rw [dissipationKernel_eq_poisson, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo,
        show Real.exp (-s * u) * ((ω₀ ^ 2 / Real.pi *
            ∫ x in Ioo (0 : ℝ) 1, Real.sqrt (1 - x ^ 2) * Real.cos (x * ω₀ * u)) *
            Real.cos (ν * u)) =
          ω₀ ^ 2 / Real.pi * (Real.exp (-s * u) * Real.cos (ν * u) *
            ∫ x in Ioo (0 : ℝ) 1, Real.sqrt (1 - x ^ 2) * Real.cos (x * ω₀ * u)) by ring,
        ← integral_const_mul]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
    simp_rw [hfun]
    rw [integral_const_mul, MeasureTheory.integral_integral_swap hprod_int]
    have hswap :
        ∫ x in Ioo (0 : ℝ) 1, ∫ u in Ioi (0 : ℝ),
            Real.exp (-s * u) * (Real.sqrt (1 - x ^ 2) *
              (Real.cos (x * ω₀ * u) * Real.cos (ν * u))) =
          1 / 2 * ∫ x in Ioo (0 : ℝ) 1, Real.sqrt (1 - x ^ 2) *
            (s / (s ^ 2 + (x * ω₀ - ν) ^ 2) + s / (s ^ 2 + (x * ω₀ + ν) ^ 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      have htrig : ∀ u : ℝ,
          Real.exp (-s * u) * (Real.sqrt (1 - x ^ 2) *
            (Real.cos (x * ω₀ * u) * Real.cos (ν * u))) =
          1 / 2 * Real.sqrt (1 - x ^ 2) *
            (Real.exp (-s * u) * Real.cos ((x * ω₀ - ν) * u) +
              Real.exp (-s * u) * Real.cos ((x * ω₀ + ν) * u)) := by
        intro u
        have hc := Real.two_mul_cos_mul_cos (x * ω₀ * u) (ν * u)
        have h1 : x * ω₀ * u - ν * u = (x * ω₀ - ν) * u := by ring
        have h2 : x * ω₀ * u + ν * u = (x * ω₀ + ν) * u := by ring
        rw [mul_assoc, h1, h2] at hc
        linear_combination 1 / 2 * Real.sqrt (1 - x ^ 2) * Real.exp (-s * u) * hc
      simp_rw [htrig]
      have hint_m : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * Real.cos ((x * ω₀ - ν) * u))
          (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono'
          (Continuous.aestronglyMeasurable (by fun_prop))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
      have hint_p : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * Real.cos ((x * ω₀ + ν) * u))
          (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mono'
          (Continuous.aestronglyMeasurable (by fun_prop))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
      rw [integral_const_mul, integral_add hint_m hint_p,
        Real.integral_Ioi_exp_neg_mul_cos hs (x * ω₀ - ν),
        Real.integral_Ioi_exp_neg_mul_cos hs (x * ω₀ + ν)]
      ring
    rw [hswap]
    have hsplit_univ : ∫ x : ℝ, g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2)) =
        (∫ x in Ioo (-1 : ℝ) 0, g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2))) +
        ∫ x in Ioo (0 : ℝ) 1, g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2)) := by
      have hg_int_all : Integrable fun x : ℝ ↦
          g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2)) := by
        have hker : Integrable fun x : ℝ ↦ (s / ω₀) / ((s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2) := by
          have h1 := (integrable_inv_one_add_sq.comp_div (div_pos hs hω₀).ne').comp_sub_right
            (ν / ω₀)
          refine (h1.const_mul (1 / (s / ω₀))).congr (Eventually.of_forall fun x ↦ ?_)
          field_simp [hs.ne', hω₀.ne']
        exact hker.bdd_mul hg_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ hg_bd x)
      have hsupp : Function.support (fun x : ℝ ↦
          g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2))) ⊆ Icc (-1) 1 := by
        intro x hx; by_contra hnot
        have habs : 1 < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h1 | h2
          · exact lt_abs.mpr (Or.inr (by linarith))
          · exact lt_abs.mpr (Or.inl h2)
        have hgx0 : g x = 0 := by dsimp [g]; exact ite_eq_right (not_le.mpr habs)
        exact hx (by simp [hgx0])
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
          Function.notMem_support.mp fun hmem ↦ hx (hsupp hmem),
        integral_Icc_eq_integral_Ioo]
      have hae_split : Ioo (-1 : ℝ) 1 =ᵐ[volume] (Ioo (-1) 0 ∪ Ioo 0 1 : Set ℝ) := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton (0 : ℝ)),
          measure_mono_null (fun x hx ↦ ?_) measure_empty⟩
        · simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hx
          rcases hx with ⟨⟨h1, h2⟩, h3, h4⟩
          have h0a : 0 ≤ x := h3.resolve_left (by linarith)
          have h0b : x ≤ 0 := h4.resolve_right (by linarith)
          exact mem_singleton_of_eq (le_antisymm h0b h0a)
        · simp only [Set.mem_sdiff, mem_union, mem_Ioo, not_and_or, not_lt] at hx
          rcases hx with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3 | h4⟩ <;> linarith
      rw [setIntegral_congr_set hae_split,
        setIntegral_union (by rw [disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1])
          measurableSet_Ioo hg_int_all.integrableOn hg_int_all.integrableOn]
    have hneg_part :
        ∫ x in Ioo (-1 : ℝ) 0, g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2)) =
          ∫ x in Ioo (0 : ℝ) 1, g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (-x - ν / ω₀) ^ 2)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hneg := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
        (fun x : ℝ ↦ g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2)))).symm
      rw [neg_zero] at hneg; rw [hneg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hge : g (-x) = g x := by dsimp [g]; simp [abs_neg]
      rw [hge]
    have hint_pos1 : IntegrableOn
        (fun x : ℝ ↦ g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2))) (Ioo 0 1) :=
      ((hg_cont.continuousOn.mul (ContinuousOn.div continuousOn_const (by fun_prop)
        fun x _ ↦
          (by positivity : 0 < (s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2).ne')).intervalIntegrable_of_Icc
        zero_le_one).1.mono_set Ioo_subset_Ioc_self
    have hint_pos2 : IntegrableOn
        (fun x : ℝ ↦ g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (-x - ν / ω₀) ^ 2))) (Ioo 0 1) :=
      ((hg_cont.continuousOn.mul (ContinuousOn.div continuousOn_const (by fun_prop)
        fun x _ ↦
          (by positivity : 0 < (s / ω₀) ^ 2 + (-x - ν / ω₀) ^ 2).ne')).intervalIntegrable_of_Icc
        zero_le_one).1.mono_set Ioo_subset_Ioc_self
    rw [hsplit_univ, hneg_part, ← integral_add hint_pos2 hint_pos1, ← mul_assoc,
      ← integral_const_mul, ← integral_const_mul]
    have hint_eq :
        (∫ x in Ioo (0 : ℝ) 1, ω₀ ^ 2 / Real.pi * (1 / 2) *
          (Real.sqrt (1 - x ^ 2) * (s / (s ^ 2 + (x * ω₀ - ν) ^ 2) +
            s / (s ^ 2 + (x * ω₀ + ν) ^ 2)))) =
        ∫ x in Ioo (0 : ℝ) 1,
          (1 / Real.pi) * (g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (-x - ν / ω₀) ^ 2)) +
            g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hgx : g x = ω₀ / 2 * Real.sqrt (1 - x ^ 2) := by
        dsimp [g]; refine ite_eq_left (abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩)
      rw [hgx]
      have hd1 : 0 < s ^ 2 + (x * ω₀ - ν) ^ 2 := by positivity
      have hd2 : 0 < s ^ 2 + (x * ω₀ + ν) ^ 2 := by positivity
      have hd3 : 0 < (s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2 := by positivity
      have hd4 : 0 < (s / ω₀) ^ 2 + (-x - ν / ω₀) ^ 2 := by positivity
      field_simp [hω₀.ne', hd1.ne', hd2.ne', hd3.ne', hd4.ne']; ring
    exact hint_eq
  have hpoisson : Tendsto
      (fun s : ℝ ↦ 1 / Real.pi * ∫ x : ℝ, g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2)))
      (𝓝[>] 0) (𝓝 (g (ν / ω₀))) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := ν / ω₀))
      (η / 2) (half_pos hη)
    let M₀ := (ω₀ + 1) * Real.pi / (η / 2)
    have hM₀ : 0 < M₀ := by positivity
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ω₀ * δ / (M₀ + 1))] with s hs
    have hs_pos : 0 < s := hs.1
    let ε := s / ω₀
    have hε_pos : 0 < ε := div_pos hs_pos hω₀
    have hε_lt : ε * (M₀ + 1) < δ := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < M₀ + 1)).mp hs.2
      dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ hω₀]; linarith
    have hk_int : Integrable fun x : ℝ ↦ ε / (ε ^ 2 + (x - ν / ω₀) ^ 2) := by
      have h1 := (integrable_inv_one_add_sq.comp_div hε_pos.ne').comp_sub_right (ν / ω₀)
      refine (h1.const_mul (1 / ε)).congr (Eventually.of_forall fun x ↦ ?_)
      field_simp [hε_pos.ne']
    have hk_val : ∫ x : ℝ, ε / (ε ^ 2 + (x - ν / ω₀) ^ 2) = Real.pi := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := ν / ω₀),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hk_int.integrableOn hk_int.integrableOn]
      have hpos_half : ∫ x in Ioi (ν / ω₀), ε / (ε ^ 2 + (x - ν / ω₀) ^ 2) = Real.pi / 2 := by
        let F : ℝ → ℝ := fun x ↦ Real.arctan ((x - ν / ω₀) / ε)
        have hdF : ∀ x ∈ Ici (ν / ω₀), HasDerivAt F (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2)) x := by
          intro x _; refine (((hasDerivAt_id' x).sub_const _).div_const ε).arctan.congr_deriv ?_
          field_simp [hε_pos.ne']
        have hlimF : Tendsto F atTop (𝓝 (Real.pi / 2)) := by
          have harg : Tendsto (fun x : ℝ ↦ (x - ν / ω₀) / ε) atTop atTop := by
            simpa [sub_eq_add_neg] using
              ((Filter.tendsto_id : Tendsto id atTop atTop).atTop_add
                (tendsto_const_nhds (x := -(ν / ω₀)))).atTop_div_const hε_pos
          exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
        simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' hdF hk_int.integrableOn hlimF
      have hneg_half : ∫ x in Iic (ν / ω₀), ε / (ε ^ 2 + (x - ν / ω₀) ^ 2) = Real.pi / 2 := by
        rw [← integral_indicator measurableSet_Iic, ← MeasureTheory.integral_neg_eq_self]
        have hind : (fun x : ℝ ↦ (Iic (ν / ω₀)).indicator
            (fun y : ℝ ↦ ε / (ε ^ 2 + (y - ν / ω₀) ^ 2)) (-x)) =
            (Ici (-(ν / ω₀))).indicator (fun x : ℝ ↦ ε / (ε ^ 2 + (-x - ν / ω₀) ^ 2)) := by
          ext x; simp only [indicator, mem_Iic, mem_Ici]
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; apply h2; linarith
          · exfalso; apply h1; linarith
          · rfl
        rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
        let F : ℝ → ℝ := fun x ↦ Real.arctan ((x + ν / ω₀) / ε)
        have hdF : ∀ x ∈ Ici (-(ν / ω₀)),
            HasDerivAt F (ε / (ε ^ 2 + (-x - ν / ω₀) ^ 2)) x := by
          intro x _; refine (((hasDerivAt_id' x).add_const _).div_const ε).arctan.congr_deriv ?_
          field_simp [hε_pos.ne']; ring
        have hlimF : Tendsto F atTop (𝓝 (Real.pi / 2)) := by
          have harg : Tendsto (fun x : ℝ ↦ (x + ν / ω₀) / ε) atTop atTop :=
            ((Filter.tendsto_id : Tendsto id atTop atTop).atTop_add
              (tendsto_const_nhds (x := ν / ω₀))).atTop_div_const hε_pos
          exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
        simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' hdF
          (hk_int.comp_neg.integrableOn) hlimF
      rw [hneg_half, hpos_half]; ring
    have hdiff_eq :
        (1 / Real.pi * ∫ x : ℝ, g x * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2))) - g (ν / ω₀) =
        1 / Real.pi * ∫ x : ℝ, (g x - g (ν / ω₀)) * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2)) := by
      have hg_k : Integrable fun x : ℝ ↦ g x * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2)) :=
        hk_int.bdd_mul hg_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ hg_bd x)
      have hsub_int : ∫ x : ℝ, (g x - g (ν / ω₀)) * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2)) =
          (∫ x : ℝ, g x * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2))) -
            g (ν / ω₀) * ∫ x : ℝ, ε / (ε ^ 2 + (x - ν / ω₀) ^ 2) := by
        have h1 : (fun x : ℝ ↦ (g x - g (ν / ω₀)) * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2))) =
            fun x : ℝ ↦ g x * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2)) -
              g (ν / ω₀) * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2)) := by ext x; ring
        rw [h1, integral_sub hg_k (hk_int.const_mul _), integral_const_mul]
      have hpi_cancel : 1 / Real.pi * (g (ν / ω₀) * Real.pi) = g (ν / ω₀) := by
        field_simp [Real.pi_ne_zero]
      rw [hsub_int, hk_val, mul_sub, hpi_cancel]
    rw [Real.dist_eq]
    have hdiff_eq' :
        (1 / Real.pi * ∫ x : ℝ, g x * (s / ω₀ / ((s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2))) - g (ν / ω₀) =
        1 / Real.pi * ∫ x : ℝ, (g x - g (ν / ω₀)) * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2)) := by
      dsimp [ε] at hdiff_eq ⊢; exact hdiff_eq
    rw [hdiff_eq', abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    let S := Metric.ball (ν / ω₀) δ
    have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet
    have hint_split :
        ∫ x : ℝ, (g x - g (ν / ω₀)) * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2)) =
          (∫ x in S, (g x - g (ν / ω₀)) * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2))) +
          ∫ x in Sᶜ, (g x - g (ν / ω₀)) * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2)) := by
      have hint_all : Integrable fun x : ℝ ↦
          (g x - g (ν / ω₀)) * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2)) :=
        hk_int.bdd_mul (hg_cont.sub continuous_const).aestronglyMeasurable
          (Eventually.of_forall fun x ↦
            (abs_sub (g x) (g (ν / ω₀))).trans
              (by linarith [hg_bd x, hg_bd (ν / ω₀)] : |g x| + |g (ν / ω₀)| ≤ ω₀))
      rw [← setIntegral_union disjoint_compl_right hS_meas.compl hint_all.integrableOn
        hint_all.integrableOn, union_compl_self, setIntegral_univ]
    have hnear : |∫ x in S, (g x - g (ν / ω₀)) * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2))| ≤
        (η / 2) * Real.pi := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hk_int.integrableOn.const_mul (η / 2)) ?_).trans ?_
      · filter_upwards [ae_restrict_mem hS_meas] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hε_pos (by positivity))]
        exact mul_le_mul_of_nonneg_right (hδ hx).le (by positivity)
      · rw [integral_const_mul, ← hk_val]
        refine mul_le_mul_of_nonneg_left (setIntegral_le_integral hk_int
          (Eventually.of_forall fun _ ↦ by positivity)) (by positivity)
    have hfar_tail :
        ∫ x in Sᶜ, ε / (ε ^ 2 + (x - ν / ω₀) ^ 2) ≤ 2 * (Real.pi / 2 - Real.arctan (δ / ε)) := by
      have hSc : Sᶜ = Iic (ν / ω₀ - δ) ∪ Ici (ν / ω₀ + δ) := by
        ext x; simp only [S, mem_compl_iff, Metric.mem_ball, Real.dist_eq, mem_union, mem_Iic,
          mem_Ici, not_lt, le_abs]
        constructor
        · rintro (h | h)
          · right; linarith
          · left; linarith
        · rintro (h | h)
          · right; linarith
          · left; linarith
      rw [hSc, setIntegral_union (Set.Iic_disjoint_Ici.mpr (by linarith)) measurableSet_Ici
        hk_int.integrableOn hk_int.integrableOn]
      have hright : ∫ x in Ici (ν / ω₀ + δ), ε / (ε ^ 2 + (x - ν / ω₀) ^ 2) =
          Real.pi / 2 - Real.arctan (δ / ε) := by
        rw [integral_Ici_eq_integral_Ioi]
        let F : ℝ → ℝ := fun x ↦ Real.arctan ((x - ν / ω₀) / ε)
        have hdF : ∀ x ∈ Ici (ν / ω₀ + δ), HasDerivAt F (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2)) x := by
          intro x _; refine (((hasDerivAt_id' x).sub_const _).div_const ε).arctan.congr_deriv ?_
          field_simp [hε_pos.ne']
        have hlimF : Tendsto F atTop (𝓝 (Real.pi / 2)) := by
          have harg : Tendsto (fun x : ℝ ↦ (x - ν / ω₀) / ε) atTop atTop := by
            simpa [sub_eq_add_neg] using
              ((Filter.tendsto_id : Tendsto id atTop atTop).atTop_add
                (tendsto_const_nhds (x := -(ν / ω₀)))).atTop_div_const hε_pos
          exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
        simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' hdF hk_int.integrableOn hlimF
      have hleft : ∫ x in Iic (ν / ω₀ - δ), ε / (ε ^ 2 + (x - ν / ω₀) ^ 2) =
          Real.pi / 2 - Real.arctan (δ / ε) := by
        rw [← integral_indicator measurableSet_Iic, ← MeasureTheory.integral_neg_eq_self]
        have hind : (fun x : ℝ ↦ (Iic (ν / ω₀ - δ)).indicator
            (fun y : ℝ ↦ ε / (ε ^ 2 + (y - ν / ω₀) ^ 2)) (-x)) =
            (Ici (-(ν / ω₀) + δ)).indicator (fun x : ℝ ↦ ε / (ε ^ 2 + (-x - ν / ω₀) ^ 2)) := by
          ext x; simp only [indicator, mem_Iic, mem_Ici]
          split_ifs with h1 h2 h2
          · rfl
          · exfalso; apply h2; linarith
          · exfalso; apply h1; linarith
          · rfl
        rw [hind, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
        let F : ℝ → ℝ := fun x ↦ Real.arctan ((x + ν / ω₀) / ε)
        have hdF : ∀ x ∈ Ici (-(ν / ω₀) + δ),
            HasDerivAt F (ε / (ε ^ 2 + (-x - ν / ω₀) ^ 2)) x := by
          intro x _; refine (((hasDerivAt_id' x).add_const _).div_const ε).arctan.congr_deriv ?_
          field_simp [hε_pos.ne']; ring
        have hlimF : Tendsto F atTop (𝓝 (Real.pi / 2)) := by
          have harg : Tendsto (fun x : ℝ ↦ (x + ν / ω₀) / ε) atTop atTop :=
            ((Filter.tendsto_id : Tendsto id atTop atTop).atTop_add
              (tendsto_const_nhds (x := ν / ω₀))).atTop_div_const hε_pos
          exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
        have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hdF
          (hk_int.comp_neg.integrableOn) hlimF
        simpa [F, show -(ν / ω₀) + δ + ν / ω₀ = δ by ring] using hres
      linarith
    have harctan_bd : Real.pi / 2 - Real.arctan (δ / ε) < 1 / M₀ := by
      have hinv := Real.arctan_inv_of_pos (div_pos hδ_pos hε_pos)
      rw [inv_div] at hinv
      have hlt := Real.arctan_lt_self (div_pos hε_pos hδ_pos)
      have hdiv : ε / δ < 1 / M₀ := by rw [div_lt_div_iff₀ hδ_pos hM₀]; nlinarith
      linarith
    have hfar : |∫ x in Sᶜ, (g x - g (ν / ω₀)) * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2))| ≤
        ω₀ * (2 * (1 / M₀)) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hk_int.integrableOn.const_mul ω₀) ?_).trans ?_
      · filter_upwards [ae_restrict_mem hS_meas.compl] with x _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hε_pos (by positivity))]
        have hgd : |g x - g (ν / ω₀)| ≤ ω₀ :=
          (abs_sub (g x) (g (ν / ω₀))).trans
            (by linarith [hg_bd x, hg_bd (ν / ω₀)] : |g x| + |g (ν / ω₀)| ≤ ω₀)
        exact mul_le_mul_of_nonneg_right hgd (by positivity)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hfar_tail.trans (by linarith)) hω₀.le
    have hM0_val : ω₀ * (2 * (1 / M₀)) < (η / 2) * Real.pi := by
      have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
      dsimp [M₀]; field_simp [hω₀.ne', Real.pi_ne_zero, hη.ne']; nlinarith [hω₀, hpi2]
    have htri : |∫ x : ℝ, (g x - g (ν / ω₀)) * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2))| ≤
        (η / 2) * Real.pi + ω₀ * (2 * (1 / M₀)) := by
      rw [hint_split]; exact (abs_add_le _ _).trans (add_le_add hnear hfar)
    calc 1 / Real.pi * |∫ x : ℝ, (g x - g (ν / ω₀)) * (ε / (ε ^ 2 + (x - ν / ω₀) ^ 2))|
        ≤ 1 / Real.pi * ((η / 2) * Real.pi + ω₀ * (2 * (1 / M₀))) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ < 1 / Real.pi * ((η / 2) * Real.pi + (η / 2) * Real.pi) := by gcongr
      _ = η := by field_simp [Real.pi_ne_zero]; ring
  have hlim_eq : Tendsto
      (fun s : ℝ ↦ 1 / Real.pi * ∫ x : ℝ, g x * ((s / ω₀) / ((s / ω₀) ^ 2 + (x - ν / ω₀) ^ 2)))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), dissipationKernel ω₀ t * Real.cos (ν * t))) :=
    hlim_time.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hlap_eq s hs.out)
  rw [tendsto_nhds_unique hlim_eq hpoisson]
  dsimp [g]; simp only [spectralDensity_def]
  split_ifs with habs hle hle
  · have hsq : 1 - (ν / ω₀) ^ 2 = (ω₀ ^ 2 - ν ^ 2) / ω₀ ^ 2 := by field_simp [hω₀.ne']
    rw [hsq, Real.sqrt_div (by nlinarith), Real.sqrt_sq hω₀.le]; field_simp [hω₀.ne']
  · exfalso; apply hle; have := (div_le_one hω₀).mp (abs_le.mp habs).2; linarith
  · exfalso; apply habs
    exact abs_le.mpr ⟨by linarith [div_nonneg hν hω₀.le], (div_le_one hω₀).mpr hle⟩
  · rfl

end Papers.arxiv_2304_07371

end
end
