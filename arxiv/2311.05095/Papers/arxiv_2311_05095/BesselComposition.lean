module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05095.BesselKernelProps
public import Papers.arxiv_2311_05095.HelmholtzLaplacian

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.NormalFamilies
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Bessel Kernel Composition Formula (Theorem 4.1) and Heat-Kernel Subordination (Remark 4.5)

This module formalizes the Bessel kernel composition formula (Theorem 4.1,
equations `(4.1)`–`(4.3)` and `(1.6)`–`(1.7)`) and the direct heat-kernel subordination proof
and `(4.17)` self-convolution discrepancy (Remark 4.5) from Section 4
(`main.tex:1110–1140` and `1247–1264`) of Christoph Fischbacher, Fritz Gesztesy, and Roger
Nichols, *"A Bessel Analog of the Riesz Composition Formula"* (`arXiv:2311.05095v1`,
`main.tex`), under standard Lean axioms.

## Main declarations

* **Operator semigroup and Bessel composition (Theorem 4.1)**:
  `convOpLp_besselPotentialKernel_comp`, `helmholtzNegPow_comp_ae_eq_double_integral`,
  `integrable_besselPotentialKernel_mul_besselPotentialKernel`, `besselPotentialKernel_convolution`,
  `integrable_macdonaldK_div_mul_macdonaldK_div`, `besselComposition_macdonaldK`,
  `besselComposition_macdonaldK_neg_ofReal`, `besselComposition_macdonaldK_neg_ofReal_409`.
* **Heat-kernel subordination for Bessel composition and `(4.17)` discrepancy
  (Remark 4.5)**:
  `besselPotentialKernel_convolution_via_heatKernel`, `besselPotentialKernel_self_convolution`,
  `besselPotentialKernel_self_convolution_dim_one_at_two`,
  `besselPotentialKernel_self_convolution_ne_printed_417`.

## Source correspondence

All references are to `main.tex` (`arXiv:2311.05095v1`):

* Section 1, eqs. `(1.6)`–`(1.7)`, `(1.11)` and Section 4, eqs. `(4.1)`–`(4.3)` (lines 1114–1139):
  `convOpLp_besselPotentialKernel_comp`, `besselPotentialKernel_convolution`,
  `besselComposition_macdonaldK`, `besselComposition_macdonaldK_neg_ofReal`.
* Section 4, eq. `(4.8)` (lines 1170–1174): `besselComposition_macdonaldK_neg_ofReal_409`.
* Section 4, Remark 4.5 (eqs. `(4.16)`–`(4.17)`, lines 1247–1264):
  `besselPotentialKernel_convolution_via_heatKernel`, `besselPotentialKernel_self_convolution`,
  `besselPotentialKernel_self_convolution_dim_one_at_two`,
  `besselPotentialKernel_self_convolution_ne_printed_417`.

## Formalization notes

* Section 4, Remark 4.5 (eq. `(4.17)`, `arXiv:2311.05095v1`,
  `main.tex`, lines 1258–1260): prints
  `\int_{\mathbb{R}^n} d^n y \, g_{\alpha,n}^{\vee}(z; y) g_{\alpha,n}^{\vee}(z; x - y) =
  g_{\alpha,n}^{\vee}(z; x)` with `g_{\alpha,n}^{\vee}(z; x)` instead of
  `g_{2\alpha,n}^{\vee}(z; x)` on the right-hand side. The repaired identity is
  `besselPotentialKernel_self_convolution`, and the printed equality is refuted at `n = 1`,
  `\alpha = 1`, `z = -1`, `x = EuclideanSpace.single 0 2` (giving `(3/4)e^{-2} ≠ (1/2)e^{-2}`)
  by `besselPotentialKernel_self_convolution_ne_printed_417`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal FourierTransform Laplacian LinearPMap Real

namespace Papers.arxiv_2311_05095

/-! ### Shared Measurability, Heat-Kernel Subordination, and Slit-Plane Helpers -/

section Helpers

/-- `EuclideanSpace ℝ (Fin n)` is nontrivial whenever `0 < n`. -/
lemma nontrivial_euclideanSpace_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h⟩⟩

/-- Almost every point of `ℝⁿ` (`0 < n`) differs from two fixed points `x` and `y`. -/
lemma ae_ne_two_points {n : ℕ} (hn : 0 < n) (x y : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ x' : EuclideanSpace ℝ (Fin n) ∂volume, x' ≠ x ∧ x' ≠ y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_pos hn
  have h1 : ∀ᵐ x' : EuclideanSpace ℝ (Fin n) ∂volume, x' ≠ x :=
    compl_mem_ae_iff.mpr (measure_singleton x)
  have h2 : ∀ᵐ x' : EuclideanSpace ℝ (Fin n) ∂volume, x' ≠ y :=
    compl_mem_ae_iff.mpr (measure_singleton y)
  exact h1.and h2

/-- Complex power `w ↦ w ^ c` with fixed exponent `c : ℂ` is Borel measurable. -/
lemma measurable_cpow_const_left (c : ℂ) : Measurable (fun w : ℂ ↦ w ^ c) := by
  simp_rw [Complex.cpow_def]
  exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    ((measurable_id.clog.mul_const c).cexp)

private lemma measurable_heatKernel_prod_pair {n : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ TauCeti.heatKernel p.2 p.1) := by
  simp_rw [TauCeti.heatKernel_apply]
  exact ((measurable_const.mul measurable_snd).pow_const _).mul
    ((((continuous_norm.pow 2).comp continuous_fst).measurable.neg.div
      (measurable_const.mul measurable_snd)).exp)

private lemma intervalIntegrable_cpow_mul_sub_cpow {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {u : ℝ} (hu : 0 < u) :
    IntervalIntegrable
      (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * ((u : ℂ) - (t : ℂ)) ^ (β - 1)) volume 0 u := by
  have h1 : IntervalIntegrable
      (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * ((u : ℂ) - (t : ℂ)) ^ (β - 1)) volume 0 (u / 2) := by
    apply IntervalIntegrable.mul_continuousOn
    · refine intervalIntegral.intervalIntegrable_cpow' ?_
      simpa using hα
    · apply continuousOn_of_forall_continuousAt
      intro t ht
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ u / 2)] at ht
      have hpos : 0 < u - t := by linarith [ht.2]
      refine (ContinuousAt.cpow (f := fun s : ℝ ↦ (u : ℂ) - (s : ℂ))
        (continuousAt_const.sub Complex.continuous_ofReal.continuousAt) continuousAt_const ?_)
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_mem_slitPlane.mpr hpos
  have h2 : IntervalIntegrable
      (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * ((u : ℂ) - (t : ℂ)) ^ (β - 1)) volume (u / 2) u := by
    have hpow : IntervalIntegrable (fun t : ℝ ↦ ((u : ℂ) - (t : ℂ)) ^ (β - 1))
        volume (u / 2) u := by
      have hi : IntervalIntegrable (fun s : ℝ ↦ (s : ℂ) ^ (β - 1)) volume 0 (u / 2) :=
        intervalIntegral.intervalIntegrable_cpow' (by simpa using hβ)
      have hc := hi.comp_sub_left u
      rw [sub_zero, show u - u / 2 = u / 2 by ring] at hc
      exact (hc.symm).congr (fun t _ ↦ by simp only [Complex.ofReal_sub])
    have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (α - 1)) (uIcc (u / 2) u) := by
      intro t ht
      rw [uIcc_of_le (by linarith : u / 2 ≤ u)] at ht
      have hpos : 0 < t := by linarith [ht.1]
      exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr hpos)).continuousWithinAt
    exact hpow.continuousOn_mul hcont
  exact h1.trans h2

private lemma integrableOn_rpow_mul_sub_rpow_Ioo {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (u - t) ^ (b - 1)) (Ioo 0 u) volume := by
  have hi := ((intervalIntegrable_cpow_mul_sub_cpow (α := (a : ℂ)) (β := (b : ℂ))
    (by simpa using ha) (by simpa using hb) hu).1).re
  refine (hi.mono_set Ioo_subset_Ioc_self).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have ht0 : 0 < t := ht.1
  have hut : 0 < u - t := sub_pos.mpr ht.2
  have h1 : ((t : ℂ) ^ ((a : ℂ) - 1)) = ((t ^ (a - 1) : ℝ) : ℂ) := by
    rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow ht0.le]
  have h2 : (((u : ℂ) - (t : ℂ)) ^ ((b : ℂ) - 1)) = (((u - t) ^ (b - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow hut.le]
  dsimp only
  rw [h1, h2, ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

private lemma integral_Ioo_rpow_mul_sub_rpow {a b u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) :
    ∫ t in Ioo (0 : ℝ) u, t ^ (a - 1) * (u - t) ^ (b - 1) =
      u ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have hsc := Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) hu
  rw [intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo] at hsc
  have hC : ∫ t in Ioo (0 : ℝ) u, (t : ℂ) ^ ((a : ℂ) - 1) * ((u : ℂ) - (t : ℂ)) ^ ((b : ℂ) - 1) =
      ((∫ t in Ioo (0 : ℝ) u, t ^ (a - 1) * (u - t) ^ (b - 1) : ℝ) : ℂ) := by
    refine (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans integral_ofReal
    have ht0 : 0 < t := ht.1
    have hut : 0 < u - t := sub_pos.mpr ht.2
    rw [← Complex.ofReal_sub,
      show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_cpow hut.le, ← Complex.ofReal_mul]
    rfl
  have hB : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa using ha)
      (by simpa using hb), Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      show (a : ℂ) + (b : ℂ) = ((a + b : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
    push_cast; rfl
  have huC : (u : ℂ) ^ ((a : ℂ) + (b : ℂ) - 1) = ((u ^ (a + b - 1) : ℝ) : ℂ) := by
    rw [show (a : ℂ) + (b : ℂ) - 1 = ((a + b - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow hu.le]
  rw [hC, hB, huC, ← Complex.ofReal_mul] at hsc
  exact Complex.ofReal_injective hsc

/-- Laplace-heat integrability on `(0, ∞)` for `u^(a - 1) exp(-λ u) W(v, u)`. -/
lemma integrableOn_rpow_mul_exp_neg_mul_heatKernel {n : ℕ} {a lam : ℝ}
    (hlam : 0 ≤ lam) (hcond : 0 < lam ∧ 0 < a ∨ a < (n : ℝ) / 2)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-lam * u) * TauCeti.heatKernel u v)
      (Ioi 0) volume := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hc : 0 < ‖v‖ ^ 2 / 4 := by positivity
  have hcont : ContinuousOn
      (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-lam * u) * TauCeti.heatKernel u v) (Ioi 0) := by
    intro u (hu : 0 < u)
    have h4piu : 4 * Real.pi * u ≠ 0 := (by positivity : 0 < 4 * Real.pi * u).ne'
    have h4u : 4 * u ≠ 0 := (by positivity : 0 < 4 * u).ne'
    have hk : ContinuousAt (fun t : ℝ ↦ TauCeti.heatKernel t v) u := by
      simp_rw [TauCeti.heatKernel_apply]
      exact ((continuousAt_const.mul continuousAt_id).rpow continuousAt_const
        (Or.inl h4piu)).mul (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div (continuousAt_const.mul continuousAt_id) h4u))
    exact (((continuousAt_id.rpow continuousAt_const (Or.inl hu.ne')).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))).mul
      hk).continuousWithinAt
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · let m : ℕ := Nat.ceil (max 0 (1 + (n : ℝ) / 2 - a)) + 1
    have hm_ge : 0 ≤ a - 1 - (n : ℝ) / 2 + (m : ℝ) := by
      have hceil := (le_max_right 0 (1 + (n : ℝ) / 2 - a)).trans (Nat.le_ceil _)
      dsimp only [m]; push_cast; linarith
    let C₁ : ℝ := (4 * Real.pi) ^ (-(n : ℝ) / 2) * ((m.factorial : ℝ) / (‖v‖ ^ 2 / 4) ^ m)
    refine (integrableOn_const (C := C₁) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hnn : 0 ≤ u ^ (a - 1) * Real.exp (-lam * u) * TauCeti.heatKernel u v :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)
        (TauCeti.heatKernel_pos hu0 v).le
    have hexp_lam : Real.exp (-lam * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hu0.le)
    have hexp_c : Real.exp (-‖v‖ ^ 2 / (4 * u)) ≤
        ((m.factorial : ℝ) / (‖v‖ ^ 2 / 4) ^ m) * u ^ m := by
      have hpow := Real.pow_div_factorial_le_exp (‖v‖ ^ 2 / 4 / u) (div_pos hc hu0).le m
      have hrec := inv_anti₀ (div_pos (pow_pos (div_pos hc hu0) m) (by positivity)) hpow
      rw [← Real.exp_neg, show -((‖v‖ ^ 2 / 4) / u) = -‖v‖ ^ 2 / (4 * u) by ring] at hrec
      refine hrec.trans_eq ?_
      rw [div_pow]; field_simp [hc.ne', hu0.ne']
    rw [Real.norm_of_nonneg hnn, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
      show 4 * Real.pi * u = (4 * Real.pi) * u by ring,
      Real.mul_rpow (by positivity) hu0.le]
    calc u ^ (a - 1) * Real.exp (-lam * u) *
          ((4 * Real.pi) ^ (-(n : ℝ) / 2) * u ^ (-(n : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (4 * u)))
        ≤ u ^ (a - 1) * 1 *
            ((4 * Real.pi) ^ (-(n : ℝ) / 2) * u ^ (-(n : ℝ) / 2) *
              (((m.factorial : ℝ) / (‖v‖ ^ 2 / 4) ^ m) * u ^ m)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_lam (Real.rpow_nonneg hu0.le _))
            (mul_le_mul_of_nonneg_left hexp_c (by positivity)) (by positivity) (by positivity)
      _ = C₁ * u ^ (a - 1 - (n : ℝ) / 2 + (m : ℝ)) := by
          rw [mul_one, ← Real.rpow_natCast u m]
          have hadd : u ^ (a - 1) * u ^ (-(n : ℝ) / 2) * u ^ (m : ℝ) =
              u ^ (a - 1 - (n : ℝ) / 2 + (m : ℝ)) := by
            rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; congr 1; ring
          dsimp only [C₁]; linear_combination C₁ * hadd
      _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one hu0.le hu1 hm_ge) (by positivity)
      _ = C₁ := mul_one _
  · rcases hcond with ⟨hlam_pos, ha_pos⟩ | ha_lt
    · let C₂ : ℝ := (4 * Real.pi) ^ (-(n : ℝ) / 2)
      have hint_base : IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-lam * u)) (Ioi 0) :=
        Integrable.of_integral_ne_zero <| by
          have heq : (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-lam * u)) =
              fun u ↦ u ^ (a - 1) * Real.exp (-(lam * u)) := by ext u; ring_nf
          rw [heq, Real.integral_rpow_mul_exp_neg_mul_Ioi ha_pos hlam_pos]; positivity
      refine ((hint_base.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul C₂).mono'
        ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hnn : 0 ≤ u ^ (a - 1) * Real.exp (-lam * u) * TauCeti.heatKernel u v :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)
          (TauCeti.heatKernel_pos hu0 v).le
      have hk_le : TauCeti.heatKernel u v ≤ C₂ := by
        refine (TauCeti.heatKernel_le hu0 v).trans ?_
        rw [finrank_euclideanSpace_fin, show 4 * Real.pi * u = (4 * Real.pi) * u by ring,
          Real.mul_rpow (by positivity) hu0.le]
        have hu_le : u ^ (-(n : ℝ) / 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hu.le
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) zero_le_two)
        simpa [C₂] using mul_le_of_le_one_right (by positivity) hu_le
      rw [Real.norm_of_nonneg hnn, mul_comm C₂]
      exact mul_le_mul_of_nonneg_left hk_le (by positivity)
    · let C₂ : ℝ := (4 * Real.pi) ^ (-(n : ℝ) / 2)
      have hint_rpow : IntegrableOn (fun u : ℝ ↦ C₂ * u ^ (a - (n : ℝ) / 2 - 1)) (Ioi 1) := by
        refine ((integrableOn_Ioi_rpow_iff (s := a - (n : ℝ) / 2 - 1) zero_lt_one).mpr
          (by linarith)).const_mul C₂
      refine hint_rpow.mono'
        ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hnn : 0 ≤ u ^ (a - 1) * Real.exp (-lam * u) * TauCeti.heatKernel u v :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_pos _).le)
          (TauCeti.heatKernel_pos hu0 v).le
      have hexp_lam : Real.exp (-lam * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hu0.le)
      have hexp_c : Real.exp (-‖v‖ ^ 2 / (4 * u)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))
      rw [Real.norm_of_nonneg hnn, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
        show 4 * Real.pi * u = (4 * Real.pi) * u by ring,
        Real.mul_rpow (by positivity) hu0.le]
      calc u ^ (a - 1) * Real.exp (-lam * u) *
            ((4 * Real.pi) ^ (-(n : ℝ) / 2) * u ^ (-(n : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (4 * u)))
          ≤ u ^ (a - 1) * 1 * ((4 * Real.pi) ^ (-(n : ℝ) / 2) * u ^ (-(n : ℝ) / 2) * 1) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_lam (Real.rpow_nonneg hu0.le _))
              (mul_le_mul_of_nonneg_left hexp_c (by positivity)) (by positivity) (by positivity)
        _ = C₂ * u ^ (a - (n : ℝ) / 2 - 1) := by
            rw [mul_one, mul_one, show u ^ (a - 1) * (C₂ * u ^ (-(n : ℝ) / 2)) =
              C₂ * (u ^ (a - 1) * u ^ (-(n : ℝ) / 2)) by ring, ← Real.rpow_add hu0]
            congr 2; ring

/-- Convolution of two Laplace-heat subordination integrals via Fubini and Euler Beta. -/
lemma convolution_heatKernel_laplace_subord {n : ℕ} {α β z : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y)
    (hint_u : IntegrableOn (fun u : ℝ ↦
      u ^ (α.re + β.re - 1) * Real.exp (z.re * u) * TauCeti.heatKernel u (x - y))
      (Ioi 0) volume) :
    ∫ x' : EuclideanSpace ℝ (Fin n),
      ((Complex.Gamma α)⁻¹ * ∫ t in Ioi (0 : ℝ),
        (t : ℂ) ^ (α - 1) * Complex.exp (z * (t : ℂ)) *
          (TauCeti.heatKernel t (x - x') : ℂ)) *
      ((Complex.Gamma β)⁻¹ * ∫ s in Ioi (0 : ℝ),
        (s : ℂ) ^ (β - 1) * Complex.exp (z * (s : ℂ)) *
          (TauCeti.heatKernel s (x' - y) : ℂ)) =
    (Complex.Gamma (α + β))⁻¹ * ∫ u in Ioi (0 : ℝ),
      (u : ℂ) ^ (α + β - 1) * Complex.exp (z * (u : ℂ)) *
        (TauCeti.heatKernel u (x - y) : ℂ) := by
  have hn : 0 < n := by
    by_contra! hn0; rw [Nat.le_zero] at hn0; subst hn0; exact hxy (Subsingleton.elim x y)
  let μn : Measure (EuclideanSpace ℝ (Fin n)) := volume
  let μpos : Measure ℝ := volume.restrict (Ioi 0)
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ → ℂ := fun x' t ↦
    (t : ℂ) ^ (α - 1) * Complex.exp (z * (t : ℂ)) * (TauCeti.heatKernel t (x - x') : ℂ)
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℂ := fun x' s ↦
    (s : ℂ) ^ (β - 1) * Complex.exp (z * (s : ℂ)) * (TauCeti.heatKernel s (x' - y) : ℂ)
  let K : ℝ → ℝ → ℂ := fun t s ↦
    (t : ℂ) ^ (α - 1) * (s : ℂ) ^ (β - 1) * Complex.exp (z * ((t + s : ℝ) : ℂ)) *
      (TauCeti.heatKernel (t + s) (x - y) : ℂ)
  let G : ℝ → ℝ → ℂ := fun u t ↦
    if 0 < t ∧ t < u then
      (t : ℂ) ^ (α - 1) * ((u - t : ℝ) : ℂ) ^ (β - 1) * Complex.exp (z * (u : ℂ)) *
        (TauCeti.heatKernel u (x - y) : ℂ)
    else 0
  have hG_meas : Measurable (Function.uncurry G) := by
    have hset : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    exact (((((measurable_cpow_const_left (α - 1)).comp
      (Complex.continuous_ofReal.comp continuous_snd).measurable).mul
      ((measurable_cpow_const_left (β - 1)).comp
        (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_snd)).measurable)).mul
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_fst))).measurable)).mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_heatKernel_prod_pair.comp (measurable_const.prodMk measurable_fst)))).ite
      hset measurable_const
  have hG_norm : ∀ u : ℝ, 0 < u → ∀ t : ℝ, ‖G u t‖ₑ =
      if 0 < t ∧ t < u then
        ENNReal.ofReal (Real.exp (z.re * u) * TauCeti.heatKernel u (x - y)) *
          ENNReal.ofReal (t ^ (α.re - 1) * (u - t) ^ (β.re - 1))
      else 0 := by
    intro u hu t; dsimp only [G]; split_ifs with ht
    · have hnorm : ‖(t : ℂ) ^ (α - 1) * ((u - t : ℝ) : ℂ) ^ (β - 1) *
            Complex.exp (z * (u : ℂ)) * (TauCeti.heatKernel u (x - y) : ℂ)‖ =
          (Real.exp (z.re * u) * TauCeti.heatKernel u (x - y)) *
            (t ^ (α.re - 1) * (u - t) ^ (β.re - 1)) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
          Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2), Complex.norm_exp,
          Complex.norm_real, Real.norm_of_nonneg (TauCeti.heatKernel_pos hu (x - y)).le]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]; ring
      rw [← ofReal_norm, hnorm,
        ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (TauCeti.heatKernel_pos hu _).le)]
    · simp
  have hG_lintegral : ∫⁻ q : ℝ × ℝ, ‖G q.1 q.2‖ₑ ∂(μpos.prod volume) < ⊤ := by
    change ∫⁻ q : ℝ × ℝ, ‖Function.uncurry G q‖ₑ ∂(μpos.prod volume) < ⊤
    rw [lintegral_prod _ hG_meas.eNorm.aemeasurable]
    have hinner : ∀ u ∈ Ioi (0 : ℝ), (∫⁻ t : ℝ, ‖G u t‖ₑ) =
        ENNReal.ofReal (u ^ (α.re + β.re - 1) * Real.exp (z.re * u) *
          TauCeti.heatKernel u (x - y) *
          (Real.Gamma α.re * Real.Gamma β.re / Real.Gamma (α.re + β.re))) := by
      intro u (hu : 0 < u)
      have heq_t : (fun t : ℝ ↦ ‖G u t‖ₑ) = (Ioo 0 u).indicator (fun t : ℝ ↦
          ENNReal.ofReal (Real.exp (z.re * u) * TauCeti.heatKernel u (x - y)) *
            ENNReal.ofReal (t ^ (α.re - 1) * (u - t) ^ (β.re - 1))) := by
        ext t; rw [hG_norm u hu t]; simp [indicator, mem_Ioo]
      rw [heq_t, lintegral_indicator measurableSet_Ioo,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_mul_sub_rpow_Ioo hα hβ hu)
          ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
            mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)),
        integral_Ioo_rpow_mul_sub_rpow hα hβ hu,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (TauCeti.heatKernel_pos hu _).le)]
      congr 1; ring
    dsimp only [Function.uncurry]
    rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hinner),
      ← ofReal_integral_eq_lintegral_ofReal (hint_u.mul_const _)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) ↦
          mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
            (TauCeti.heatKernel_pos hu _).le) (div_nonneg (mul_nonneg
              (Real.Gamma_pos_of_pos hα).le (Real.Gamma_pos_of_pos hβ).le)
              (Real.Gamma_pos_of_pos (add_pos hα hβ)).le))]
    exact ENNReal.ofReal_lt_top
  have hG_int : Integrable (Function.uncurry G) (μpos.prod volume) :=
    ⟨hG_meas.aestronglyMeasurable, hG_lintegral⟩
  have hK_meas : Measurable (fun p : ℝ × ℝ ↦ K p.1 p.2) :=
    ((((measurable_cpow_const_left (α - 1)).comp
      (Complex.continuous_ofReal.comp continuous_fst).measurable).mul
      ((measurable_cpow_const_left (β - 1)).comp
        (Complex.continuous_ofReal.comp continuous_snd).measurable)).mul
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_fst.add continuous_snd)))).measurable)).mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_heatKernel_prod_pair.comp
          (measurable_const.prodMk (measurable_fst.add measurable_snd))))
  have hind_shift : ∀ {t s : ℝ}, 0 < t →
      (Ioi t).indicator (fun u ↦ G u t) (t + s) = (Ioi 0).indicator (K t) s := by
    intro t s ht
    by_cases hs : 0 < s
    · rw [indicator_of_mem (by simp [mem_Ioi, hs]), indicator_of_mem (mem_Ioi.mpr hs)]
      dsimp only [G, K]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨ht, by linarith⟩ h, add_sub_cancel_left]
    · rw [indicator_of_notMem (by simp [mem_Ioi, hs]), indicator_of_notMem (mem_Ioi.not.mpr hs)]
  have hind_self : ∀ {t u : ℝ}, 0 ≤ t → (Ioi t).indicator (fun w ↦ G w t) u =
      (Ioi 0).indicator (fun w ↦ G w t) u := by
    intro t u ht0
    by_cases hu : 0 < u
    · rw [indicator_of_mem (mem_Ioi.mpr hu)]
      by_cases hut : t < u
      · rw [indicator_of_mem (mem_Ioi.mpr hut)]
      · rw [indicator_of_notMem (mem_Ioi.not.mpr hut)]; simp [G, hut]
    · rw [indicator_of_notMem (mem_Ioi.not.mpr hu),
        indicator_of_notMem (mem_Ioi.not.mpr (by linarith : ¬ t < u))]
  have hK_lintegral : ∫⁻ p : ℝ × ℝ, ‖K p.1 p.2‖ₑ ∂(μpos.prod μpos) < ⊤ := by
    rw [lintegral_prod _ hK_meas.eNorm.aemeasurable]
    have hinner_t : ∀ t ∈ Ioi (0 : ℝ), (∫⁻ s : ℝ, ‖K t s‖ₑ ∂μpos) = ∫⁻ u : ℝ, ‖G u t‖ₑ ∂μpos := by
      intro t (ht : 0 < t)
      have hshift := lintegral_add_left_eq_self (μ := volume)
        (fun u : ℝ ↦ (Ioi t).indicator (fun w ↦ ‖G w t‖ₑ) u) t
      have hL : ∫⁻ u : ℝ, (Ioi t).indicator (fun w ↦ ‖G w t‖ₑ) (t + u) =
          ∫⁻ s : ℝ, ‖K t s‖ₑ ∂μpos := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr_ae (.of_forall fun s ↦ ?_)
        have h1 : (Ioi t).indicator (fun w ↦ ‖G w t‖ₑ) (t + s) =
            ‖(Ioi t).indicator (fun w ↦ G w t) (t + s)‖ₑ := by
          by_cases h : t + s ∈ Ioi t <;> simp [h]
        have h2 : (Ioi 0).indicator (fun s ↦ ‖K t s‖ₑ) s =
            ‖(Ioi 0).indicator (K t) s‖ₑ := by
          by_cases h : s ∈ Ioi (0 : ℝ) <;> simp [h]
        dsimp only; rw [h1, h2, hind_shift ht]
      have hR : ∫⁻ u : ℝ, (Ioi t).indicator (fun w ↦ ‖G w t‖ₑ) u = ∫⁻ u : ℝ, ‖G u t‖ₑ ∂μpos := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr_ae (.of_forall fun u ↦ ?_)
        have h1 : (Ioi t).indicator (fun w ↦ ‖G w t‖ₑ) u =
            ‖(Ioi t).indicator (fun w ↦ G w t) u‖ₑ := by
          by_cases h : u ∈ Ioi t <;> simp [h]
        have h2 : (Ioi 0).indicator (fun u ↦ ‖G u t‖ₑ) u =
            ‖(Ioi 0).indicator (fun w ↦ G w t) u‖ₑ := by
          by_cases h : u ∈ Ioi (0 : ℝ) <;> simp [h]
        rw [h1, h2, hind_self ht.le]
      exact (hL.symm.trans hshift).trans hR
    rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hinner_t),
      lintegral_lintegral_swap (f := fun t u ↦ ‖G u t‖ₑ)
        ((hG_meas.comp measurable_swap).eNorm.aemeasurable)]
    refine (lintegral_mono fun u ↦ setLIntegral_le_lintegral (Ioi 0) _).trans_lt ?_
    have hG_swap := lintegral_prod (μ := μpos) (ν := volume)
      (fun q : ℝ × ℝ ↦ ‖G q.1 q.2‖ₑ) hG_meas.eNorm.aemeasurable
    exact hG_swap ▸ hG_lintegral
  have hK_int : Integrable (fun p : ℝ × ℝ ↦ K p.1 p.2) (μpos.prod μpos) :=
    ⟨hK_meas.aestronglyMeasurable, hK_lintegral⟩
  let F : EuclideanSpace ℝ (Fin n) → ℝ × ℝ → ℂ := fun x' p ↦ f₁ x' p.1 * f₂ x' p.2
  have hF_meas : Measurable (Function.uncurry F) :=
    ((((measurable_cpow_const_left (α - 1)).comp
      (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).measurable).mul
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)))).measurable)).mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_heatKernel_prod_pair.comp
          ((measurable_const.sub measurable_fst).prodMk (measurable_fst.comp measurable_snd))))).mul
    ((((measurable_cpow_const_left (β - 1)).comp
      (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).measurable).mul
      ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)))).measurable)).mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_heatKernel_prod_pair.comp
          ((measurable_fst.sub measurable_const).prodMk (measurable_snd.comp measurable_snd)))))
  have hheat_int : ∀ (t s : ℝ), 0 < t → 0 < s →
      Integrable (fun x' : EuclideanSpace ℝ (Fin n) ↦
        TauCeti.heatKernel t (x - x') * TauCeti.heatKernel s (x' - y)) μn := by
    intro t s ht hs
    have h1 := (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) ht).comp_sub_left x
    refine (h1.const_mul ((4 * Real.pi * s) ^ (-(n : ℝ) / 2))).mono'
      (h1.aestronglyMeasurable.mul
        ((TauCeti.contDiff_heatKernel (k := ⊤) s).continuous.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable) (.of_forall fun x' ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (TauCeti.heatKernel_pos ht _).le
      (TauCeti.heatKernel_pos hs _).le), mul_comm ((4 * Real.pi * s) ^ (-(n : ℝ) / 2))]
    exact mul_le_mul_of_nonneg_left
      (by simpa [finrank_euclideanSpace_fin] using TauCeti.heatKernel_le hs (x' - y))
      (TauCeti.heatKernel_pos ht _).le
  have hheat_conv : ∀ (t s : ℝ), 0 < t → 0 < s →
      ∫ x' : EuclideanSpace ℝ (Fin n),
        TauCeti.heatKernel t (x - x') * TauCeti.heatKernel s (x' - y) =
        TauCeti.heatKernel (t + s) (x - y) := by
    intro t s ht hs
    have hsub := integral_sub_left_eq_self
      (fun u : EuclideanSpace ℝ (Fin n) ↦
        TauCeti.heatKernel t u * TauCeti.heatKernel s ((x - y) - u)) μn x
    have heq : (fun x' : EuclideanSpace ℝ (Fin n) ↦
        TauCeti.heatKernel t (x - x') * TauCeti.heatKernel s ((x - y) - (x - x'))) =
        fun x' ↦ TauCeti.heatKernel t (x - x') * TauCeti.heatKernel s (x' - y) := by
      ext x'; congr 2; abel
    rw [heq] at hsub
    have hconv := congrFun
      (TauCeti.heatKernel_convolution_heatKernel (E := EuclideanSpace ℝ (Fin n)) ht hs) (x - y)
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hconv
    exact hsub.trans hconv
  have hF_int : Integrable (Function.uncurry F) (μn.prod (μpos.prod μpos)) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    change ∫⁻ q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ,
        ‖Function.uncurry F q‖ₑ ∂(μn.prod (μpos.prod μpos)) < ⊤
    rw [lintegral_prod _ hF_meas.eNorm.aemeasurable,
      lintegral_lintegral_swap hF_meas.eNorm.aemeasurable]
    have hp_pos : ∀ᵐ p : ℝ × ℝ ∂(μpos.prod μpos), 0 < p.1 ∧ 0 < p.2 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
    have hinner_p : ∀ᵐ p : ℝ × ℝ ∂(μpos.prod μpos),
        (∫⁻ x' : EuclideanSpace ℝ (Fin n), ‖F x' p‖ₑ ∂μn) = ‖K p.1 p.2‖ₑ := by
      refine hp_pos.mono fun ⟨t, s⟩ ⟨ht, hs⟩ ↦ ?_
      have hnorm_x : ∀ x' : EuclideanSpace ℝ (Fin n), ‖F x' (t, s)‖ₑ =
          ENNReal.ofReal (t ^ (α.re - 1) * s ^ (β.re - 1) * Real.exp (z.re * (t + s))) *
            ENNReal.ofReal (TauCeti.heatKernel t (x - x') * TauCeti.heatKernel s (x' - y)) := by
        intro x'
        have hnorm : ‖F x' (t, s)‖ =
            (t ^ (α.re - 1) * s ^ (β.re - 1) * Real.exp (z.re * (t + s))) *
              (TauCeti.heatKernel t (x - x') * TauCeti.heatKernel s (x' - y)) := by
          dsimp only [F, f₁, f₂]
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_cpow_eq_rpow_re_of_pos hs,
            Complex.norm_exp, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (TauCeti.heatKernel_pos ht _).le,
            Real.norm_of_nonneg (TauCeti.heatKernel_pos hs _).le]
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          have hexp_add : Real.exp (z.re * t) * Real.exp (z.re * s) =
              Real.exp (z.re * (t + s)) := by rw [← Real.exp_add]; congr 1; ring
          linear_combination t ^ (α.re - 1) * s ^ (β.re - 1) * TauCeti.heatKernel t (x - x') *
            TauCeti.heatKernel s (x' - y) * hexp_add
        rw [← ofReal_norm, hnorm, ENNReal.ofReal_mul (by positivity)]
      simp_rw [hnorm_x]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal (hheat_int t s ht hs)
          (.of_forall fun x' ↦ mul_nonneg (TauCeti.heatKernel_pos ht _).le
            (TauCeti.heatKernel_pos hs _).le),
        hheat_conv t s ht hs, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      congr 1; dsimp only [K]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (TauCeti.heatKernel_pos (add_pos ht hs) _).le]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    dsimp only [Function.uncurry]; rw [lintegral_congr_ae hinner_p]; exact hK_lintegral
  have hLHS_eq :
      (∫ x' : EuclideanSpace ℝ (Fin n),
        ((Complex.Gamma α)⁻¹ * ∫ t in Ioi (0 : ℝ), f₁ x' t) *
        ((Complex.Gamma β)⁻¹ * ∫ s in Ioi (0 : ℝ), f₂ x' s)) =
      (Complex.Gamma α)⁻¹ * (Complex.Gamma β)⁻¹ *
        ∫ x' : EuclideanSpace ℝ (Fin n), ∫ p : ℝ × ℝ, F x' p ∂(μpos.prod μpos) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x' ↦ ?_); dsimp only
    calc ((Complex.Gamma α)⁻¹ * ∫ t in Ioi (0 : ℝ), f₁ x' t) *
          ((Complex.Gamma β)⁻¹ * ∫ s in Ioi (0 : ℝ), f₂ x' s)
        = (Complex.Gamma α)⁻¹ * (Complex.Gamma β)⁻¹ *
            ((∫ t : ℝ, f₁ x' t ∂μpos) * (∫ s : ℝ, f₂ x' s ∂μpos)) := by ring
      _ = (Complex.Gamma α)⁻¹ * (Complex.Gamma β)⁻¹ *
            ∫ p : ℝ × ℝ, F x' p ∂(μpos.prod μpos) := by
          rw [← integral_prod_mul (f := f₁ x') (g := f₂ x')]
  have hRHS_p :
      ∫ p : ℝ × ℝ, (∫ x' : EuclideanSpace ℝ (Fin n), F x' p ∂μn) ∂(μpos.prod μpos) =
      ∫ p : ℝ × ℝ, K p.1 p.2 ∂(μpos.prod μpos) := by
    have hp_pos : ∀ᵐ p : ℝ × ℝ ∂(μpos.prod μpos), 0 < p.1 ∧ 0 < p.2 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
    refine integral_congr_ae (hp_pos.mono fun ⟨t, s⟩ ⟨ht, hs⟩ ↦ ?_); dsimp only
    have hpull : ∫ x' : EuclideanSpace ℝ (Fin n), F x' (t, s) ∂μn =
        ((t : ℂ) ^ (α - 1) * (s : ℂ) ^ (β - 1) * Complex.exp (z * ((t + s : ℝ) : ℂ))) *
          ∫ x' : EuclideanSpace ℝ (Fin n),
            ((TauCeti.heatKernel t (x - x') * TauCeti.heatKernel s (x' - y) : ℝ) : ℂ) := by
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x' ↦ ?_)
      dsimp only [F, f₁, f₂]; rw [Complex.ofReal_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
    rw [hpull, integral_complex_ofReal, hheat_conv t s ht hs]
  have hK_eval2 : ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), K t s =
      ∫ t : ℝ, ∫ u in Ioi (0 : ℝ), G u t := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.mpr ht)]
      have hshift := integral_add_left_eq_self (μ := volume)
        (fun u : ℝ ↦ (Ioi t).indicator (fun w ↦ G w t) u) t
      have hL : ∫ u : ℝ, (Ioi t).indicator (fun w ↦ G w t) (t + u) =
          ∫ s in Ioi (0 : ℝ), K t s := by
        rw [← integral_indicator measurableSet_Ioi]
        exact integral_congr_ae (.of_forall fun _ ↦ hind_shift ht)
      have hR : ∫ u : ℝ, (Ioi t).indicator (fun w ↦ G w t) u = ∫ u in Ioi (0 : ℝ), G u t := by
        rw [← integral_indicator measurableSet_Ioi]
        exact integral_congr_ae (.of_forall fun _ ↦ hind_self ht.le)
      exact (hL.symm.trans hshift).trans hR
    · rw [indicator_of_notMem (mem_Ioi.not.mpr ht)]; symm
      exact integral_eq_zero_of_ae
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ by simp [G, ht])
  have hK_eval4 : ∫ u in Ioi (0 : ℝ), ∫ t : ℝ, G u t =
      Complex.betaIntegral α β * ∫ u in Ioi (0 : ℝ),
        (u : ℂ) ^ (α + β - 1) * Complex.exp (z * (u : ℂ)) * (TauCeti.heatKernel u (x - y) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have heq_t : (fun t : ℝ ↦ G u t) = (Ioo 0 u).indicator (fun t ↦
        ((t : ℂ) ^ (α - 1) * ((u : ℂ) - (t : ℂ)) ^ (β - 1)) *
          (Complex.exp (z * (u : ℂ)) * (TauCeti.heatKernel u (x - y) : ℂ))) := by
      ext t; by_cases ht : t ∈ Ioo 0 u
      · rw [indicator_of_mem ht]; dsimp only [G]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioo.mp ht) h, Complex.ofReal_sub]; ring
      · rw [indicator_of_notMem ht]; dsimp only [G]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (mem_Ioo.mpr h) ht]
    rw [heq_t, integral_indicator measurableSet_Ioo, integral_mul_const,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le,
      Complex.betaIntegral_scaled α β hu]; ring
  have hgam_id : (Complex.Gamma α)⁻¹ * (Complex.Gamma β)⁻¹ * Complex.betaIntegral α β =
      (Complex.Gamma (α + β))⁻¹ := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div α β hα hβ]
    field_simp [Complex.Gamma_ne_zero_of_re_pos hα, Complex.Gamma_ne_zero_of_re_pos hβ,
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith : 0 < (α + β).re)]
  rw [hLHS_eq, integral_integral_swap hF_int, hRHS_p,
    integral_prod (fun p : ℝ × ℝ ↦ K p.1 p.2) hK_int, hK_eval2,
    (integral_integral_swap hG_int).symm, hK_eval4, ← mul_assoc, hgam_id]

private lemma exists_bound_besselPotentialKernel_compact_slitPlane_away (n : ℕ) (α : ℂ)
    {K : Set ℂ} (hKc : IsCompact K) (hKne : K.Nonempty) (hKsub : K ⊆ Complex.slitPlane)
    {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ K, ∀ u : EuclideanSpace ℝ (Fin n), r ≤ ‖u‖ →
      ‖besselPotentialKernel n α (-w) u‖ ≤ M := by
  obtain ⟨w_min, hw_min_mem, hw_min_le⟩ := hKc.exists_isMinOn hKne fun w hw ↦
    (Complex.continuous_re.continuousAt.comp
      (continuousAt_id.cpow continuousAt_const (hKsub hw))).continuousWithinAt
  let δ : ℝ := (w_min ^ (1 / 2 : ℂ)).re
  have hδ : 0 < δ := re_cpow_half_pos_of_mem_slitPlane (hKsub hw_min_mem)
  obtain ⟨M₀, hM₀⟩ := hKc.exists_bound_of_continuousOn
    (f := fun w : ℂ ↦ w ^ (((n : ℂ) - 2 * α) / 4)) fun w hw ↦
      (continuousAt_id.cpow continuousAt_const (hKsub hw)).continuousWithinAt
  let ν : ℝ := (n : ℝ) / 2 - α.re
  let k : ℕ := Nat.ceil (max 0 (α.re - (n : ℝ) / 2))
  have hk_ge : α.re - (n : ℝ) / 2 ≤ (k : ℝ) :=
    (le_max_right 0 (α.re - (n : ℝ) / 2)).trans (Nat.le_ceil _)
  let A : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2) * ‖(2 : ℂ) ^ (1 - α)‖ *
    ‖(Complex.Gamma α)⁻¹‖ * max M₀ 0
  let B : ℝ := r ^ (α.re - (n : ℝ) / 2 - (k : ℝ)) * Real.sqrt (2 * Real.pi / (δ * r)) *
    Real.exp (ν ^ 2 / (2 * (δ * r))) * ((k.factorial : ℝ) / δ ^ k)
  refine ⟨A * B, by positivity, fun w hwK u hur ↦ ?_⟩
  have hu0 : 0 < ‖u‖ := hr.trans_le hur
  have hδu : 0 < δ * ‖u‖ := mul_pos hδ hu0
  have hwu : δ * ‖u‖ ≤ ((w ^ (1 / 2 : ℂ) * (‖u‖ : ℂ))).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (hw_min_le hwK) hu0.le
  have hK_le : ‖macdonaldK ((n : ℂ) / 2 - α) (w ^ (1 / 2 : ℂ) * (‖u‖ : ℂ))‖ ≤
      Real.sqrt (2 * Real.pi / (δ * ‖u‖)) *
        Real.exp (-(δ * ‖u‖) + ν ^ 2 / (2 * (δ * ‖u‖))) := by
    have hre1 : ((n : ℂ) / 2 - α).re = ν := by simp [ν]
    have hanti : Real.besselK ((n : ℂ) / 2 - α).re (w ^ (1 / 2 : ℂ) * (‖u‖ : ℂ)).re ≤
        Real.besselK ν (δ * ‖u‖) := by rw [hre1]; exact Real.besselK_anti_right ν hδu hwu
    exact (norm_macdonaldK_le _ _).trans
      (hanti.trans (Real.besselK_le_sqrt_two_mul_pi_div_mul_exp ν hδu))
  have hpow_u : ‖u‖ ^ (α.re - (n : ℝ) / 2) ≤ r ^ (α.re - (n : ℝ) / 2 - (k : ℝ)) * ‖u‖ ^ k := by
    have hpow1 : (‖u‖ / r) ^ (α.re - (n : ℝ) / 2) ≤ (‖u‖ / r) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ((one_le_div hr).mpr hur) hk_ge
    rw [Real.div_rpow hu0.le hr.le, Real.div_rpow hu0.le hr.le, Real.rpow_natCast ‖u‖ k,
      Real.rpow_natCast r k] at hpow1
    have hle := (le_div_iff₀ (pow_pos hr k)).mpr
      ((div_le_div_iff₀ (Real.rpow_pos_of_pos hr _) (pow_pos hr k)).mp hpow1)
    refine hle.trans_eq ?_
    rw [← Real.rpow_natCast r k, div_eq_mul_inv, ← Real.rpow_neg hr.le, mul_assoc,
      ← Real.rpow_add hr, mul_comm (‖u‖ ^ k)]
    congr 2
  have hsqrt_le : Real.sqrt (2 * Real.pi / (δ * ‖u‖)) ≤ Real.sqrt (2 * Real.pi / (δ * r)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (mul_pos hδ hr)
      (mul_le_mul_of_nonneg_left hur hδ.le))
  have hexp_nu : Real.exp (ν ^ 2 / (2 * (δ * ‖u‖))) ≤ Real.exp (ν ^ 2 / (2 * (δ * r))) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith))
  have hexp_k : Real.exp (-(δ * ‖u‖)) * ‖u‖ ^ k ≤ (k.factorial : ℝ) / δ ^ k := by
    have hrec := inv_anti₀ (div_pos (pow_pos hδu k) (by positivity))
      (Real.pow_div_factorial_le_exp (δ * ‖u‖) hδu.le k)
    rw [← Real.exp_neg, inv_div, mul_pow] at hrec
    exact (mul_le_mul_of_nonneg_right hrec (pow_nonneg hu0.le k)).trans_eq
      (by field_simp [(pow_pos hδ k).ne', (pow_pos hu0 k).ne'])
  have hK_prod : ‖u‖ ^ (α.re - (n : ℝ) / 2) *
      ‖macdonaldK ((n : ℂ) / 2 - α) (w ^ (1 / 2 : ℂ) * (‖u‖ : ℂ))‖ ≤ B := by
    calc ‖u‖ ^ (α.re - (n : ℝ) / 2) *
          ‖macdonaldK ((n : ℂ) / 2 - α) (w ^ (1 / 2 : ℂ) * (‖u‖ : ℂ))‖
        ≤ (r ^ (α.re - (n : ℝ) / 2 - (k : ℝ)) * ‖u‖ ^ k) *
            (Real.sqrt (2 * Real.pi / (δ * r)) *
              (Real.exp (-(δ * ‖u‖)) * Real.exp (ν ^ 2 / (2 * (δ * r))))) := by
          refine mul_le_mul hpow_u (hK_le.trans ?_) (norm_nonneg _) (by positivity)
          rw [Real.exp_add]
          exact mul_le_mul hsqrt_le
            (mul_le_mul_of_nonneg_left hexp_nu (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.sqrt_nonneg _)
      _ = r ^ (α.re - (n : ℝ) / 2 - (k : ℝ)) * Real.sqrt (2 * Real.pi / (δ * r)) *
            Real.exp (ν ^ 2 / (2 * (δ * r))) * (Real.exp (-(δ * ‖u‖)) * ‖u‖ ^ k) := by ring
      _ ≤ B := mul_le_mul_of_nonneg_left hexp_k (by positivity)
  rw [besselPotentialKernel_def, neg_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Complex.norm_cpow_eq_rpow_re_of_pos hu0]
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re]
  calc (2 * Real.pi) ^ (-(n : ℝ) / 2) * ‖(2 : ℂ) ^ (1 - α)‖ * ‖(Complex.Gamma α)⁻¹‖ *
        ‖w ^ (((n : ℂ) - 2 * α) / 4)‖ * ‖u‖ ^ (α.re - (n : ℝ) / 2) *
        ‖macdonaldK ((n : ℂ) / 2 - α) (w ^ (1 / 2 : ℂ) * (‖u‖ : ℂ))‖
      = ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ‖(2 : ℂ) ^ (1 - α)‖ * ‖(Complex.Gamma α)⁻¹‖ *
          ‖w ^ (((n : ℂ) - 2 * α) / 4)‖) *
        (‖u‖ ^ (α.re - (n : ℝ) / 2) *
          ‖macdonaldK ((n : ℂ) / 2 - α) (w ^ (1 / 2 : ℂ) * (‖u‖ : ℂ))‖) := by ring
    _ ≤ A * (‖u‖ ^ (α.re - (n : ℝ) / 2) *
          ‖macdonaldK ((n : ℂ) / 2 - α) (w ^ (1 / 2 : ℂ) * (‖u‖ : ℂ))‖) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((hM₀ w hwK).trans (le_max_left M₀ 0)) (by positivity))
          (by positivity)
    _ ≤ A * B := mul_le_mul_of_nonneg_left hK_prod (by positivity)

private lemma exists_bound_besselPotentialKernel_mul_compact_slitPlane {n : ℕ}
    {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {K : Set ℂ} (hKc : IsCompact K) (hKne : K.Nonempty) (hKsub : K ⊆ Complex.slitPlane)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ∃ F : EuclideanSpace ℝ (Fin n) → ℝ, Integrable F volume ∧
      ∀ w ∈ K, ∀ x' : EuclideanSpace ℝ (Fin n), x' ≠ x → x' ≠ y →
        ‖besselPotentialKernel n α (-w) (x - x') *
          besselPotentialKernel n β (-w) (x' - y)‖ ≤ F x' := by
  have hr : 0 < ‖x - y‖ / 2 := half_pos (norm_sub_pos_iff.mpr hxy)
  obtain ⟨C₁, F₁, hC₁, hF₁_int, hbd₁⟩ :=
    exists_bound_besselPotentialKernel_compact_slitPlane n hα hKc hKne hKsub
  obtain ⟨C₂, F₂, hC₂, hF₂_int, hbd₂⟩ :=
    exists_bound_besselPotentialKernel_compact_slitPlane n hβ hKc hKne hKsub
  obtain ⟨M₁, hM₁, haway₁⟩ :=
    exists_bound_besselPotentialKernel_compact_slitPlane_away n α hKc hKne hKsub hr
  obtain ⟨M₂, hM₂, haway₂⟩ :=
    exists_bound_besselPotentialKernel_compact_slitPlane_away n β hKc hKne hKsub hr
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x' ↦
    (C₁ * M₂) * ‖F₁ (x - x')‖ + (M₁ * C₂) * ‖F₂ (x' - y)‖
  refine ⟨F, ((hF₁_int.norm.comp_sub_left x).const_mul _).add
    ((hF₂_int.norm.comp_sub_right y).const_mul _), fun w hwK x' hx'x hx'y ↦ ?_⟩
  have htri : ‖x - y‖ ≤ ‖x - x'‖ + ‖x' - y‖ :=
    (show ‖x - y‖ = ‖(x - x') + (x' - y)‖ by congr 1; abel) ▸ norm_add_le _ _
  have hor : ‖x - y‖ / 2 ≤ ‖x - x'‖ ∨ ‖x - y‖ / 2 ≤ ‖x' - y‖ := by
    by_contra! hnot; linarith [hnot.1, hnot.2]
  rw [norm_mul]
  rcases hor with hx_far | hy_far
  · have h2' : ‖besselPotentialKernel n β (-w) (x' - y)‖ ≤ C₂ * ‖F₂ (x' - y)‖ :=
      (hbd₂ w hwK (x' - y) (sub_ne_zero.mpr hx'y)).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans_eq (Real.norm_eq_abs _).symm) hC₂)
    calc ‖besselPotentialKernel n α (-w) (x - x')‖ * ‖besselPotentialKernel n β (-w) (x' - y)‖
        ≤ M₁ * (C₂ * ‖F₂ (x' - y)‖) :=
          mul_le_mul (haway₁ w hwK (x - x') hx_far) h2' (norm_nonneg _) hM₁
      _ ≤ F x' := (mul_assoc M₁ C₂ _).symm.le.trans
          (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hC₁ hM₂) (norm_nonneg _)))
  · have h1' : ‖besselPotentialKernel n α (-w) (x - x')‖ ≤ C₁ * ‖F₁ (x - x')‖ :=
      (hbd₁ w hwK (x - x') (sub_ne_zero.mpr hx'x.symm)).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans_eq (Real.norm_eq_abs _).symm) hC₁)
    calc ‖besselPotentialKernel n α (-w) (x - x')‖ * ‖besselPotentialKernel n β (-w) (x' - y)‖
        ≤ (C₁ * ‖F₁ (x - x')‖) * M₂ :=
          mul_le_mul h1' (haway₂ w hwK (x' - y) hy_far) (norm_nonneg _) (by positivity)
      _ ≤ F x' := (by ring : (C₁ * ‖F₁ (x - x')‖) * M₂ = (C₁ * M₂) * ‖F₁ (x - x')‖).le.trans
          (le_add_of_nonneg_right (by positivity))

end Helpers

/-! ### 1. Operator Semigroup `(4.1)` and Bessel Kernel Composition (Theorem 4.1) -/

section BesselComposition

/-- **Operator semigroup `(1.11)` / `(4.1)` in convolution form**: on `L²(ℝⁿ)`, composing the
convolution operators with kernels `g_{α,n}^∨(z; ·)` and `g_{β,n}^∨(z; ·)` yields the convolution
operator with kernel `g_{α + β,n}^∨(z; ·)`. -/
theorem convOpLp_besselPotentialKernel_comp (n : ℕ) [NeZero n] {α β z : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    (convOpLp n 2 (besselPotentialKernel n α z) (helmholtzNegPow_integrable_kernel n hα hz)).comp
        (convOpLp n 2 (besselPotentialKernel n β z)
          (helmholtzNegPow_integrable_kernel n hβ hz)) =
      convOpLp n 2 (besselPotentialKernel n (α + β) z)
        (helmholtzNegPow_integrable_kernel n (by simp; linarith) hz) := by
  rw [← helmholtzNegPow_eq_convOpLp n hα hz,
    ← helmholtzNegPow_eq_convOpLp n hβ hz,
    ← helmholtzNegPow_eq_convOpLp n (by simp; linarith) hz]
  exact helmholtzNegPow_comp n hα hβ hz

/-- Iterated convolution representation of the semigroup identity `(4.1)` on `L²(ℝⁿ)`. -/
theorem helmholtzNegPow_comp_ae_eq_double_integral (n : ℕ) [NeZero n] {α β z : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ((helmholtzNegPow n α z hα hz (helmholtzNegPow n β z hβ hz f) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ x' : EuclideanSpace ℝ (Fin n), besselPotentialKernel n α z (x - x') *
        ∫ y : EuclideanSpace ℝ (Fin n), besselPotentialKernel n β z (x' - y) * f y) ∧
    ((helmholtzNegPow n α z hα hz (helmholtzNegPow n β z hβ hz f) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ ∫ y : EuclideanSpace ℝ (Fin n), besselPotentialKernel n (α + β) z (x - y) * f y) := by
  refine ⟨?_, ?_⟩
  · refine (helmholtzNegPow_ae_eq_convolution n hα hz
      (helmholtzNegPow n β z hβ hz f)).trans (.of_forall fun x ↦ ?_)
    refine integral_congr_ae ?_
    filter_upwards [helmholtzNegPow_ae_eq_convolution n hβ hz f] with x' hx'
    rw [hx']
  · change ((helmholtzNegPow n α z hα hz).comp (helmholtzNegPow n β z hβ hz) f :
      EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] _
    rw [helmholtzNegPow_comp n hα hβ hz]
    exact helmholtzNegPow_ae_eq_convolution n (by simp; linarith) hz f

/-- Integrability of the Bessel kernel convolution integrand `x' ↦ g_{α,n}^∨(z; x - x') *
g_{β,n}^∨(z; x' - y)` for `0 < α.re`, `0 < β.re`, `z ∉ [0, ∞)`, and `x ≠ y`. -/
theorem integrable_besselPotentialKernel_mul_besselPotentialKernel {n : ℕ} {α β z : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    Integrable (fun x' : EuclideanSpace ℝ (Fin n) ↦
      besselPotentialKernel n α z (x - x') * besselPotentialKernel n β z (x' - y)) volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (Subsingleton.elim x y) hxy
  have hslit : -z ∈ Complex.slitPlane := (neg_mem_slitPlane_iff z).mpr hz
  obtain ⟨F, hF_int, hF_bd⟩ := exists_bound_besselPotentialKernel_mul_compact_slitPlane
    hα hβ isCompact_singleton (Set.singleton_nonempty (-z)) (Set.singleton_subset_iff.mpr hslit)
    hxy
  have hm : AEStronglyMeasurable (fun x' : EuclideanSpace ℝ (Fin n) ↦
      besselPotentialKernel n α z (x - x') * besselPotentialKernel n β z (x' - y)) volume :=
    ((integrable_besselPotentialKernel n hα hz).comp_sub_left x).aestronglyMeasurable.mul
      ((integrable_besselPotentialKernel n hβ hz).comp_sub_right y).aestronglyMeasurable
  refine hF_int.mono' hm ?_
  filter_upwards [ae_ne_two_points hn x y] with x' ⟨hx'x, hx'y⟩
  simpa only [neg_neg] using hF_bd (-z) rfl x' hx'x hx'y

/-- **Bessel kernel composition identity**: for all `n : ℕ`, `0 < α.re`, `0 < β.re`,
`z ∉ [0, ∞)`, and `x ≠ y`,
`∫ x', g_{α,n}^∨(z; x - x') * g_{β,n}^∨(z; x' - y) = g_{α + β,n}^∨(z; x - y)`. -/
theorem besselPotentialKernel_convolution {n : ℕ} {α β z : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ∫ x' : EuclideanSpace ℝ (Fin n),
      besselPotentialKernel n α z (x - x') * besselPotentialKernel n β z (x' - y) =
      besselPotentialKernel n (α + β) z (x - y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (Subsingleton.elim x y) hxy
  let Φ : ℂ → ℂ := fun w ↦ ∫ x' : EuclideanSpace ℝ (Fin n),
    besselPotentialKernel n α (-w) (x - x') * besselPotentialKernel n β (-w) (x' - y)
  let Ψ : ℂ → ℂ := fun w ↦ besselPotentialKernel n (α + β) (-w) (x - y)
  have hΦ_diff : DifferentiableOn ℂ Φ Complex.slitPlane := by
    intro w₀ hw₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Complex.isOpen_slitPlane w₀ hw₀
    let ρ : ℝ := r / 4
    have hρ : 0 < ρ := by positivity
    have hcb : Metric.closedBall w₀ (2 * ρ) ⊆ Complex.slitPlane := fun u hu ↦
      hball (Metric.closedBall_subset_ball (by dsimp only [ρ]; linarith) hu)
    obtain ⟨F, hF_int, hF_bd⟩ := exists_bound_besselPotentialKernel_mul_compact_slitPlane
      hα hβ (isCompact_closedBall w₀ (2 * ρ)) (Metric.nonempty_closedBall.mpr (by positivity))
      hcb hxy
    let G : ℂ → EuclideanSpace ℝ (Fin n) → ℂ := fun w x' ↦
      besselPotentialKernel n α (-w) (x - x') * besselPotentialKernel n β (-w) (x' - y)
    let G' : ℂ → EuclideanSpace ℝ (Fin n) → ℂ := fun w x' ↦ deriv (fun u ↦ G u x') w
    have hG_diff (x' : EuclideanSpace ℝ (Fin n)) (hx'x : x' ≠ x) (hx'y : x' ≠ y) :
        DifferentiableOn ℂ (fun u ↦ G u x') Complex.slitPlane := fun u hu ↦
      ((analyticAt_besselPotentialKernel_slitPlane (sub_ne_zero.mpr hx'x.symm) hu).mul
        (analyticAt_besselPotentialKernel_slitPlane (sub_ne_zero.mpr hx'y) hu)).differentiableAt
        |>.differentiableWithinAt
    have hG_meas_of (w : ℂ) (hw : w ∈ Complex.slitPlane) :
        AEStronglyMeasurable (G w) volume := by
      have hw' : -w ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := by
        rwa [← neg_mem_slitPlane_iff, neg_neg]
      exact ((integrable_besselPotentialKernel n hα hw').comp_sub_left x).aestronglyMeasurable.mul
        ((integrable_besselPotentialKernel n hβ hw').comp_sub_right y).aestronglyMeasurable
    have hG_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (G w) volume :=
      Filter.Eventually.mono (Complex.isOpen_slitPlane.mem_nhds hw₀) hG_meas_of
    have hG_int : Integrable (G w₀) volume :=
      integrable_besselPotentialKernel_mul_besselPotentialKernel hα hβ
        (by rwa [← neg_mem_slitPlane_iff, neg_neg]) hxy
    have hG'_meas : AEStronglyMeasurable (G' w₀) volume := by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ρ)
      have hN_mem : ∀ m ≥ N, w₀ + (((m + 1 : ℕ) : ℝ) : ℂ)⁻¹ ∈ Complex.slitPlane := fun m hm ↦
        hcb (Metric.mem_closedBall.mpr <| by
          rw [dist_eq_norm, add_sub_cancel_left, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hm1 : 2 / ρ < (m : ℝ) + 1 :=
            lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hm)
          have hm2 : ((m : ℝ) + 1)⁻¹ < ρ / 2 :=
            (inv_lt_comm₀ (by positivity) (by positivity)).mpr (by
              rw [show (ρ / 2)⁻¹ = 2 / ρ by ring]; exact hm1)
          push_cast; linarith)
      let seq : ℕ → EuclideanSpace ℝ (Fin n) → ℂ := fun k x' ↦
        (((k + N + 1 : ℕ) : ℝ) : ℂ) * (G (w₀ + (((k + N + 1 : ℕ) : ℝ) : ℂ)⁻¹) x' - G w₀ x')
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := seq) (fun k ↦ ?_)
        ((ae_ne_two_points hn x y).mono fun x' ⟨hx'x, hx'y⟩ ↦ ?_)
      · exact ((hG_meas_of _ (hN_mem (k + N) (Nat.le_add_left N k))).sub
          (hG_meas_of w₀ hw₀)).const_mul _
      · have hslope := hasDerivAt_iff_tendsto_slope.mp
          (((hG_diff x' hx'x hx'y w₀ hw₀).differentiableAt
            (Complex.isOpen_slitPlane.mem_nhds hw₀)).hasDerivAt)
        have htend : Tendsto (fun k : ℕ ↦ w₀ + (((k + N + 1 : ℕ) : ℝ) : ℂ)⁻¹) atTop
            (𝓝[≠] w₀) := tendsto_nhdsWithin_iff.mpr ⟨by
          have hreal : Tendsto (fun k : ℕ ↦ ((k + N + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N + 1)))
          simpa using (tendsto_const_nhds (x := w₀)).add
            ((Complex.continuous_ofReal.tendsto 0).comp hreal),
          Eventually.of_forall fun k ↦ by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, inv_eq_zero,
              Complex.ofReal_eq_zero]
            exact Nat.cast_ne_zero.mpr (by omega)⟩
        exact (hslope.comp htend).congr fun k ↦ by simp [seq, slope]
    have hbound : ∀ᵐ x' ∂volume, ∀ w ∈ Metric.ball w₀ ρ, ‖G' w x'‖ ≤ (1 / ρ) * F x' :=
      (ae_ne_two_points hn x y).mono fun x' ⟨hx'x, hx'y⟩ w hw ↦
        (TauCeti.norm_deriv_le_of_forall_mem_closedBall_two_mul_norm_le
          (hG_diff x' hx'x hx'y) hρ hcb (fun u hu ↦ hF_bd u hu x' hx'x hx'y) hw).trans_eq
          (by ring)
    have hdiff : ∀ᵐ x' ∂volume, ∀ w ∈ Metric.ball w₀ ρ,
        HasDerivAt (fun u ↦ G u x') (G' w x') w :=
      (ae_ne_two_points hn x y).mono fun x' ⟨hx'x, hx'y⟩ w hw ↦
        have hws : w ∈ Complex.slitPlane :=
          hcb (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by linarith)) hw)
        ((hG_diff x' hx'x hx'y w hws).differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds hws)).hasDerivAt
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds w₀ hρ) hG_meas hG_int hG'_meas hbound (hF_int.const_mul (1 / ρ))
      hdiff).2
    exact hd_int.differentiableAt.differentiableWithinAt
  have hΨ_an : AnalyticOnNhd ℂ Ψ Complex.slitPlane := fun w hw ↦
    analyticAt_besselPotentialKernel_slitPlane (sub_ne_zero.mpr hxy) hw
  have heq_pos : ∀ lam : ℝ, 0 < lam → Φ (lam : ℂ) = Ψ (lam : ℂ) := fun lam hlam ↦ by
    have hre_neg : (-(lam : ℂ)).re < 0 := by simpa using hlam
    have hae : (fun x' : EuclideanSpace ℝ (Fin n) ↦
        besselPotentialKernel n α (-(lam : ℂ)) (x - x') *
          besselPotentialKernel n β (-(lam : ℂ)) (x' - y)) =ᵐ[volume]
        fun x' ↦
          ((Complex.Gamma α)⁻¹ * ∫ t in Ioi (0 : ℝ),
            (t : ℂ) ^ (α - 1) * Complex.exp (-(lam : ℂ) * (t : ℂ)) *
              (TauCeti.heatKernel t (x - x') : ℂ)) *
          ((Complex.Gamma β)⁻¹ * ∫ s in Ioi (0 : ℝ),
            (s : ℂ) ^ (β - 1) * Complex.exp (-(lam : ℂ) * (s : ℂ)) *
              (TauCeti.heatKernel s (x' - y) : ℂ)) :=
      (ae_ne_two_points hn x y).mono fun x' ⟨hx'x, hx'y⟩ ↦ by
        dsimp only
        rw [besselPotentialKernel_eq_integral_heatKernel α hre_neg (sub_ne_zero.mpr hx'x.symm),
          besselPotentialKernel_eq_integral_heatKernel β hre_neg (sub_ne_zero.mpr hx'y)]
    have hint_u : IntegrableOn (fun u : ℝ ↦
        u ^ (α.re + β.re - 1) * Real.exp ((-(lam : ℂ)).re * u) *
          TauCeti.heatKernel u (x - y)) (Ioi 0) volume := by
      have hcond : 0 < lam ∧ 0 < α.re + β.re ∨ α.re + β.re < (n : ℝ) / 2 :=
        Or.inl ⟨hlam, add_pos hα hβ⟩
      simpa only [Complex.neg_re, Complex.ofReal_re] using
        integrableOn_rpow_mul_exp_neg_mul_heatKernel hlam.le hcond (sub_ne_zero.mpr hxy)
    dsimp only [Φ, Ψ]
    rw [integral_congr_ae hae,
      convolution_heatKernel_laplace_subord hα hβ hxy hint_u,
      ← besselPotentialKernel_eq_integral_heatKernel (α + β) hre_neg (sub_ne_zero.mpr hxy)]
  have hres := (hΦ_diff.analyticOnNhd Complex.isOpen_slitPlane).eqOn_slitPlane_of_ofReal_pos_eq
    hΨ_an heq_pos ((neg_mem_slitPlane_iff z).mpr hz)
  simpa only [Φ, Ψ, neg_neg] using hres

private lemma besselCompConst_factor_ratio (n : ℕ) {α β z : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    ((((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (2 : ℂ) ^ (1 - (α + β)) *
        (Complex.Gamma (α + β))⁻¹ * (-z) ^ (((n : ℂ) - 2 * (α + β)) / 4)) =
      ((((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (2 : ℂ) ^ (1 - α) *
          (Complex.Gamma α)⁻¹ * (-z) ^ (((n : ℂ) - 2 * α) / 4)) *
        ((((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (2 : ℂ) ^ (1 - β) *
          (Complex.Gamma β)⁻¹ * (-z) ^ (((n : ℂ) - 2 * β) / 4)) *
        (besselCompConst α β n / (-z) ^ ((n : ℂ) / 4)) := by
  have hslit : -z ∈ Complex.slitPlane := (neg_mem_slitPlane_iff z).mpr hz
  have hnz : -z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have h2pow : (2 : ℂ) ^ (1 - α) * (2 : ℂ) ^ (1 - β) * (2 : ℂ) ^ (-1 : ℂ) =
      (2 : ℂ) ^ (1 - (α + β)) := by
    rw [← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero]
    congr 1; ring
  have hzpow : (-z) ^ (((n : ℂ) - 2 * α) / 4) * (-z) ^ (((n : ℂ) - 2 * β) / 4) *
      ((-z) ^ ((n : ℂ) / 4))⁻¹ = (-z) ^ (((n : ℂ) - 2 * (α + β)) / 4) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hnz, ← Complex.cpow_add _ _ hnz]
    congr 1; ring
  have hGa : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα
  have hGb : Complex.Gamma β ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hβ
  have hGab : Complex.Gamma (α + β) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hzp0 : (-z) ^ ((n : ℂ) / 4) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnz)
  rw [besselCompConst_def]
  have hpi_cast : (((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ)) ^ (-(n : ℂ) / 2) := by
    have h1 := Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (-(n : ℝ) / 2)
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_natCast] using h1
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpi_cancel : (2 * (Real.pi : ℂ)) ^ (-(n : ℂ) / 2) * (2 * (Real.pi : ℂ)) ^ (-(n : ℂ) / 2) *
      (2 * (Real.pi : ℂ)) ^ ((n : ℂ) / 2) = (2 * (Real.pi : ℂ)) ^ (-(n : ℂ) / 2) := by
    rw [← Complex.cpow_add _ _ h2pi_ne, ← Complex.cpow_add _ _ h2pi_ne]
    congr 1; ring
  rw [hpi_cast]
  calc (2 * (Real.pi : ℂ)) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (1 - (α + β)) *
        (Complex.Gamma (α + β))⁻¹ * (-z) ^ (((n : ℂ) - 2 * (α + β)) / 4)
      = ((2 * (Real.pi : ℂ)) ^ (-(n : ℂ) / 2) * (2 * (Real.pi : ℂ)) ^ (-(n : ℂ) / 2) *
          (2 * (Real.pi : ℂ)) ^ ((n : ℂ) / 2)) *
        ((2 : ℂ) ^ (1 - α) * (2 : ℂ) ^ (1 - β) * (2 : ℂ) ^ (-1 : ℂ)) *
        ((Complex.Gamma α)⁻¹ * (Complex.Gamma β)⁻¹ *
          (Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β))) *
        ((-z) ^ (((n : ℂ) - 2 * α) / 4) * (-z) ^ (((n : ℂ) - 2 * β) / 4) *
          ((-z) ^ ((n : ℂ) / 4))⁻¹) := by
        rw [hpi_cancel, h2pow, hzpow]
        field_simp [hGa, hGb, hGab]
    _ = _ := by field_simp [hzp0]

/-- Integrability of the printed `(4.2)` Macdonald quotient integrand. -/
theorem integrable_macdonaldK_div_mul_macdonaldK_div {n : ℕ} {α β z : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    Integrable (fun x' : EuclideanSpace ℝ (Fin n) ↦
      (macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x - x'‖ : ℂ)) *
        macdonaldK ((n : ℂ) / 2 - β) ((-z) ^ (1 / 2 : ℂ) * (‖x' - y‖ : ℂ))) /
      ((‖x - x'‖ : ℂ) ^ ((n : ℂ) / 2 - α) * (‖x' - y‖ : ℂ) ^ ((n : ℂ) / 2 - β))) volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (Subsingleton.elim x y) hxy
  have hslit : -z ∈ Complex.slitPlane := (neg_mem_slitPlane_iff z).mpr hz
  let cα : ℂ := ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (2 : ℂ) ^ (1 - α) *
    (Complex.Gamma α)⁻¹ * (-z) ^ (((n : ℂ) - 2 * α) / 4)
  let cβ : ℂ := ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (2 : ℂ) ^ (1 - β) *
    (Complex.Gamma β)⁻¹ * (-z) ^ (((n : ℂ) - 2 * β) / 4)
  have hcα : cα ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')
    (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)))
    (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos hα)))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hslit)))
  have hcβ : cβ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')
    (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)))
    (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos hβ)))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hslit)))
  have hint := (integrable_besselPotentialKernel_mul_besselPotentialKernel hα hβ hz hxy).const_mul
    ((cα * cβ)⁻¹)
  refine hint.congr ?_
  filter_upwards [ae_ne_two_points hn x y] with x' ⟨_, _⟩
  have h1 : (‖x - x'‖ : ℂ) ^ (α - (n : ℂ) / 2) =
      ((‖x - x'‖ : ℂ) ^ ((n : ℂ) / 2 - α))⁻¹ := by
    rw [← Complex.cpow_neg]; congr 1; ring
  have h2 : (‖x' - y‖ : ℂ) ^ (β - (n : ℂ) / 2) =
      ((‖x' - y‖ : ℂ) ^ ((n : ℂ) / 2 - β))⁻¹ := by
    rw [← Complex.cpow_neg]; congr 1; ring
  rw [besselPotentialKernel_def, besselPotentialKernel_def, h1, h2]
  change (cα * cβ)⁻¹ *
    (cα * ((‖x - x'‖ : ℂ) ^ ((n : ℂ) / 2 - α))⁻¹ * _ *
      (cβ * ((‖x' - y‖ : ℂ) ^ ((n : ℂ) / 2 - β))⁻¹ * _)) = _
  field_simp [hcα, hcβ]

/-- **Theorem 4.1 (Bessel composition formula `(4.2)`–`(4.3)`)**: for `n : ℕ`,
`0 < α.re`, `0 < β.re`, `z ∉ [0, ∞)`, and `x ≠ y`,
`∫ x', K_{(n/2)-α}((-z)^{1/2}‖x-x'‖) K_{(n/2)-β}((-z)^{1/2}‖x'-y‖) /`
`  (‖x-x'‖^{(n/2)-α} ‖x'-y‖^{(n/2)-β}) =`
`  (κ_{α,β,n} / (-z)^{n/4}) * K_{(n/2)-α-β}((-z)^{1/2}‖x-y‖) / ‖x-y‖^{(n/2)-α-β}`. -/
theorem besselComposition_macdonaldK {n : ℕ} {α β z : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ∫ x' : EuclideanSpace ℝ (Fin n),
      (macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x - x'‖ : ℂ)) *
        macdonaldK ((n : ℂ) / 2 - β) ((-z) ^ (1 / 2 : ℂ) * (‖x' - y‖ : ℂ))) /
      ((‖x - x'‖ : ℂ) ^ ((n : ℂ) / 2 - α) * (‖x' - y‖ : ℂ) ^ ((n : ℂ) / 2 - β)) =
      (besselCompConst α β n / (-z) ^ ((n : ℂ) / 4)) *
        macdonaldK ((n : ℂ) / 2 - α - β) ((-z) ^ (1 / 2 : ℂ) * (‖x - y‖ : ℂ)) /
        (‖x - y‖ : ℂ) ^ ((n : ℂ) / 2 - α - β) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (Subsingleton.elim x y) hxy
  have hslit : -z ∈ Complex.slitPlane := (neg_mem_slitPlane_iff z).mpr hz
  let cα : ℂ := ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (2 : ℂ) ^ (1 - α) *
    (Complex.Gamma α)⁻¹ * (-z) ^ (((n : ℂ) - 2 * α) / 4)
  let cβ : ℂ := ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (2 : ℂ) ^ (1 - β) *
    (Complex.Gamma β)⁻¹ * (-z) ^ (((n : ℂ) - 2 * β) / 4)
  let cαβ : ℂ := ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (2 : ℂ) ^ (1 - (α + β)) *
    (Complex.Gamma (α + β))⁻¹ * (-z) ^ (((n : ℂ) - 2 * (α + β)) / 4)
  have hcα : cα ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')
    (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)))
    (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos hα)))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hslit)))
  have hcβ : cβ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')
    (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)))
    (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos hβ)))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hslit)))
  have hconv := besselPotentialKernel_convolution hα hβ hz hxy
  have hae : (fun x' : EuclideanSpace ℝ (Fin n) ↦
      (macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x - x'‖ : ℂ)) *
        macdonaldK ((n : ℂ) / 2 - β) ((-z) ^ (1 / 2 : ℂ) * (‖x' - y‖ : ℂ))) /
      ((‖x - x'‖ : ℂ) ^ ((n : ℂ) / 2 - α) * (‖x' - y‖ : ℂ) ^ ((n : ℂ) / 2 - β))) =ᵐ[volume]
      fun x' ↦ (cα * cβ)⁻¹ *
        (besselPotentialKernel n α z (x - x') * besselPotentialKernel n β z (x' - y)) := by
    filter_upwards [ae_ne_two_points hn x y] with x' _
    have h1 : (‖x - x'‖ : ℂ) ^ (α - (n : ℂ) / 2) =
        ((‖x - x'‖ : ℂ) ^ ((n : ℂ) / 2 - α))⁻¹ := by
      rw [← Complex.cpow_neg]; congr 1; ring
    have h2 : (‖x' - y‖ : ℂ) ^ (β - (n : ℂ) / 2) =
        ((‖x' - y‖ : ℂ) ^ ((n : ℂ) / 2 - β))⁻¹ := by
      rw [← Complex.cpow_neg]; congr 1; ring
    rw [besselPotentialKernel_def, besselPotentialKernel_def, h1, h2]
    change _ = (cα * cβ)⁻¹ *
      (cα * ((‖x - x'‖ : ℂ) ^ ((n : ℂ) / 2 - α))⁻¹ * _ *
        (cβ * ((‖x' - y‖ : ℂ) ^ ((n : ℂ) / 2 - β))⁻¹ * _))
    field_simp [hcα, hcβ]
  rw [integral_congr_ae hae, integral_const_mul, hconv, besselPotentialKernel_def]
  have hxy_pow : (‖x - y‖ : ℂ) ^ (α + β - (n : ℂ) / 2) =
      ((‖x - y‖ : ℂ) ^ ((n : ℂ) / 2 - α - β))⁻¹ := by
    rw [← Complex.cpow_neg]; congr 1; ring
  have hratio : cαβ = cα * cβ * (besselCompConst α β n / (-z) ^ ((n : ℂ) / 4)) :=
    besselCompConst_factor_ratio n hα hβ hz
  rw [hxy_pow, show (n : ℂ) / 2 - (α + β) = (n : ℂ) / 2 - α - β by ring]
  change (cα * cβ)⁻¹ *
    (cαβ * ((‖x - y‖ : ℂ) ^ ((n : ℂ) / 2 - α - β))⁻¹ *
      macdonaldK ((n : ℂ) / 2 - α - β) ((-z) ^ (1 / 2 : ℂ) * (‖x - y‖ : ℂ))) = _
  rw [hratio]
  field_simp [hcα, hcβ]

/-- Negative real specialization `(1.6)` of the Bessel composition formula for `λ > 0`. -/
theorem besselComposition_macdonaldK_neg_ofReal {n : ℕ} {α β : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) {lam : ℝ} (hlam : 0 < lam)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ∫ x' : EuclideanSpace ℝ (Fin n),
      ((lam : ℂ) ^ (((n : ℂ) - 2 * α) / 4) *
          macdonaldK ((n : ℂ) / 2 - α) ((lam : ℂ) ^ (1 / 2 : ℂ) * (‖x - x'‖ : ℂ)) *
        ((lam : ℂ) ^ (((n : ℂ) - 2 * β) / 4) *
          macdonaldK ((n : ℂ) / 2 - β) ((lam : ℂ) ^ (1 / 2 : ℂ) * (‖x' - y‖ : ℂ)))) /
      ((‖x - x'‖ : ℂ) ^ ((n : ℂ) / 2 - α) * (‖x' - y‖ : ℂ) ^ ((n : ℂ) / 2 - β)) =
      besselCompConst α β n * (lam : ℂ) ^ (((n : ℂ) - 2 * α - 2 * β) / 4) *
        macdonaldK ((n : ℂ) / 2 - α - β) ((lam : ℂ) ^ (1 / 2 : ℂ) * (‖x - y‖ : ℂ)) /
        (‖x - y‖ : ℂ) ^ ((n : ℂ) / 2 - α - β) := by
  have hz : -(lam : ℂ) ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := neg_ofReal_notMem_Ici hlam
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have h1 : ∫ x' : EuclideanSpace ℝ (Fin n),
      ((lam : ℂ) ^ (((n : ℂ) - 2 * α) / 4) *
          macdonaldK ((n : ℂ) / 2 - α) ((lam : ℂ) ^ (1 / 2 : ℂ) * (‖x - x'‖ : ℂ)) *
        ((lam : ℂ) ^ (((n : ℂ) - 2 * β) / 4) *
          macdonaldK ((n : ℂ) / 2 - β) ((lam : ℂ) ^ (1 / 2 : ℂ) * (‖x' - y‖ : ℂ)))) /
      ((‖x - x'‖ : ℂ) ^ ((n : ℂ) / 2 - α) * (‖x' - y‖ : ℂ) ^ ((n : ℂ) / 2 - β)) =
      ((lam : ℂ) ^ (((n : ℂ) - 2 * α) / 4) * (lam : ℂ) ^ (((n : ℂ) - 2 * β) / 4)) *
        ∫ x' : EuclideanSpace ℝ (Fin n),
          (macdonaldK ((n : ℂ) / 2 - α) ((-(-(lam : ℂ))) ^ (1 / 2 : ℂ) * (‖x - x'‖ : ℂ)) *
            macdonaldK ((n : ℂ) / 2 - β) ((-(-(lam : ℂ))) ^ (1 / 2 : ℂ) * (‖x' - y‖ : ℂ))) /
          ((‖x - x'‖ : ℂ) ^ ((n : ℂ) / 2 - α) * (‖x' - y‖ : ℂ) ^ ((n : ℂ) / 2 - β)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x' ↦ ?_)
    dsimp only; rw [neg_neg]; ring
  rw [h1, besselComposition_macdonaldK hα hβ hz hxy, neg_neg]
  have hpow : (lam : ℂ) ^ (((n : ℂ) - 2 * α) / 4) * (lam : ℂ) ^ (((n : ℂ) - 2 * β) / 4) *
      ((lam : ℂ) ^ ((n : ℂ) / 4))⁻¹ =
      (lam : ℂ) ^ (((n : ℂ) - 2 * α - 2 * β) / 4) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hlamC, ← Complex.cpow_add _ _ hlamC]
    congr 1; ring
  have hln : (lam : ℂ) ^ ((n : ℂ) / 4) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hlamC)
  calc ((lam : ℂ) ^ (((n : ℂ) - 2 * α) / 4) * (lam : ℂ) ^ (((n : ℂ) - 2 * β) / 4)) *
        (besselCompConst α β n / (lam : ℂ) ^ ((n : ℂ) / 4) *
          macdonaldK ((n : ℂ) / 2 - α - β) ((lam : ℂ) ^ (1 / 2 : ℂ) * (‖x - y‖ : ℂ)) /
          (‖x - y‖ : ℂ) ^ ((n : ℂ) / 2 - α - β))
      = besselCompConst α β n *
          ((lam : ℂ) ^ (((n : ℂ) - 2 * α) / 4) * (lam : ℂ) ^ (((n : ℂ) - 2 * β) / 4) *
            ((lam : ℂ) ^ ((n : ℂ) / 4))⁻¹) *
          macdonaldK ((n : ℂ) / 2 - α - β) ((lam : ℂ) ^ (1 / 2 : ℂ) * (‖x - y‖ : ℂ)) /
          (‖x - y‖ : ℂ) ^ ((n : ℂ) / 2 - α - β) := by
        field_simp [hln]
    _ = _ := by rw [hpow]

/-- Identity `(4.8)` with combined prefactor `λ^{(n - α - β)/2}` used in the `λ ↓ 0` proof of
Theorem 4.2. -/
theorem besselComposition_macdonaldK_neg_ofReal_409 {n : ℕ} {α β : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) {lam : ℝ} (hlam : 0 < lam)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ∫ x' : EuclideanSpace ℝ (Fin n),
      (lam : ℂ) ^ (((n : ℂ) - α - β) / 2) *
        ((macdonaldK ((n : ℂ) / 2 - α) ((lam : ℂ) ^ (1 / 2 : ℂ) * (‖x - x'‖ : ℂ)) *
          macdonaldK ((n : ℂ) / 2 - β) ((lam : ℂ) ^ (1 / 2 : ℂ) * (‖x' - y‖ : ℂ))) /
        ((‖x - x'‖ : ℂ) ^ ((n : ℂ) / 2 - α) * (‖x' - y‖ : ℂ) ^ ((n : ℂ) / 2 - β))) =
      besselCompConst α β n * (lam : ℂ) ^ (((n : ℂ) - 2 * α - 2 * β) / 4) *
        macdonaldK ((n : ℂ) / 2 - α - β) ((lam : ℂ) ^ (1 / 2 : ℂ) * (‖x - y‖ : ℂ)) /
        (‖x - y‖ : ℂ) ^ ((n : ℂ) / 2 - α - β) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hsplit : (lam : ℂ) ^ (((n : ℂ) - α - β) / 2) =
      (lam : ℂ) ^ (((n : ℂ) - 2 * α) / 4) * (lam : ℂ) ^ (((n : ℂ) - 2 * β) / 4) := by
    rw [← Complex.cpow_add _ _ hlamC]; congr 1; ring
  refine (integral_congr_ae (.of_forall fun x' ↦ ?_)).trans
    (besselComposition_macdonaldK_neg_ofReal hα hβ hlam hxy)
  rw [hsplit]; ring

end BesselComposition

/-! ### 5. Bessel Heat-Kernel Subordination and `(4.17)` Counterexample (Remark 4.5) -/

section Remark45

/-- **Remark 4.5 (Direct Bessel Subordination Proof)**: for `0 < α.re, 0 < β.re`,
`z.re < 0`, and `x ≠ y`, `(g_{α,n}^∨(z; ·) * g_{β,n}^∨(z; ·))(x - y) = g_{α+β,n}^∨(z; x - y)`
directly from Bochner's subordination identity `(2.31)` / `(4.16)`
(`besselPotentialKernel_eq_integral_heatKernel`) and the Beta integral. -/
theorem besselPotentialKernel_convolution_via_heatKernel {n : ℕ} {α β z : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hz : z.re < 0)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ∫ x' : EuclideanSpace ℝ (Fin n),
      besselPotentialKernel n α z (x - x') * besselPotentialKernel n β z (x' - y) =
      besselPotentialKernel n (α + β) z (x - y) := by
  have hn : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
    subst hn0; exact hxy (Subsingleton.elim x y)
  have hae : (fun x' : EuclideanSpace ℝ (Fin n) ↦
      besselPotentialKernel n α z (x - x') * besselPotentialKernel n β z (x' - y)) =ᵐ[volume]
      fun x' ↦
        ((Complex.Gamma α)⁻¹ * ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (α - 1) * Complex.exp (z * (t : ℂ)) *
            (TauCeti.heatKernel t (x - x') : ℂ)) *
        ((Complex.Gamma β)⁻¹ * ∫ s in Ioi (0 : ℝ),
          (s : ℂ) ^ (β - 1) * Complex.exp (z * (s : ℂ)) *
            (TauCeti.heatKernel s (x' - y) : ℂ)) :=
    (ae_ne_two_points hn x y).mono fun x' ⟨hx'x, hx'y⟩ ↦ by
      dsimp only
      rw [besselPotentialKernel_eq_integral_heatKernel α hz (sub_ne_zero.mpr hx'x.symm),
        besselPotentialKernel_eq_integral_heatKernel β hz (sub_ne_zero.mpr hx'y)]
  have hint_u : IntegrableOn (fun u : ℝ ↦
      u ^ (α.re + β.re - 1) * Real.exp (z.re * u) *
        TauCeti.heatKernel u (x - y)) (Ioi 0) volume := by
    have hz_pos : 0 < -z.re := neg_pos.mpr hz
    have hcond : 0 < -z.re ∧ 0 < α.re + β.re ∨ α.re + β.re < (n : ℝ) / 2 :=
      Or.inl ⟨hz_pos, add_pos hα hβ⟩
    simpa only [neg_neg] using
      integrableOn_rpow_mul_exp_neg_mul_heatKernel hz_pos.le hcond (sub_ne_zero.mpr hxy)
  rw [integral_congr_ae hae, convolution_heatKernel_laplace_subord hα hβ hxy hint_u,
    ← besselPotentialKernel_eq_integral_heatKernel (α + β) hz (sub_ne_zero.mpr hxy)]

/-- **Remark 4.5 (Repaired `(4.17)`, Self-Convolution)**: for `0 < α.re`, `z ∉ [0, ∞)`, and
`x ≠ 0`, `∫ y, g_{α,n}^∨(z; y) g_{α,n}^∨(z; x - y) dy = g_{2α,n}^∨(z; x)` (with index `2α`,
correcting the misprinted index `α` on the right-hand side of `(4.17)` in `arXiv:2311.05095v1`). -/
theorem besselPotentialKernel_self_convolution {n : ℕ} {α z : ℂ}
    (hα : 0 < α.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      besselPotentialKernel n α z y * besselPotentialKernel n α z (x - y) =
      besselPotentialKernel n (2 * α) z x := by
  have hconv := besselPotentialKernel_convolution hα hα hz hx
  rw [sub_zero, ← two_mul] at hconv
  refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans hconv
  simp only [sub_zero, mul_comm]

/-- **Remark 4.5 Discrepancy Counterexample (Exact Value)**: at `n = 1`, `α = 1`, `z = -1`, and
`x = EuclideanSpace.single 0 2`, both `g_{2,1}^∨(-1; x)` and the self-convolution integral equal
`(3 / 4) * exp(-2)`. -/
theorem besselPotentialKernel_self_convolution_dim_one_at_two :
    (∫ y : EuclideanSpace ℝ (Fin 1),
        besselPotentialKernel 1 1 (-1) y *
          besselPotentialKernel 1 1 (-1) (EuclideanSpace.single 0 (2 : ℝ) - y)) =
      (((3 / 4 : ℝ) * Real.exp (-2) : ℝ) : ℂ) ∧
    besselPotentialKernel 1 2 (-1) (EuclideanSpace.single 0 (2 : ℝ)) =
      (((3 / 4 : ℝ) * Real.exp (-2) : ℝ) : ℂ) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 : ℝ)
  have hx₀ : x₀ ≠ 0 := by simp [x₀]
  have hm1 : (-1 : ℂ) ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := by
    simpa using neg_ofReal_notMem_Ici zero_lt_one
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)))
  have he_mp : MeasurePreserving e volume volume := hmp.symm
  have he_apply : ∀ t : ℝ, e t = EuclideanSpace.single 0 t := fun t ↦ by
    ext i; fin_cases i; simp [e]
  have hkern : ∀ t : ℝ, t ≠ 0 →
      besselPotentialKernel 1 1 (-1) (EuclideanSpace.single 0 t) =
        (((1 / 2 : ℝ) * Real.exp (-|t|) : ℝ) : ℂ) := fun t ht ↦ by
    have hne : EuclideanSpace.single (0 : Fin 1) t ≠ (0 : EuclideanSpace ℝ (Fin 1)) := by simp [ht]
    rw [besselPotentialKernel_one_dim_one hm1 hne]
    have hnorm : ‖EuclideanSpace.single (0 : Fin 1) t‖ = |t| := by simp
    have h1 : (-(-1 : ℂ)) ^ (1 / 2 : ℂ) = 1 := by simp
    rw [hnorm, h1, mul_one, neg_one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast; ring
  have hae_real : (fun t : ℝ ↦
      besselPotentialKernel 1 1 (-1) (e t) * besselPotentialKernel 1 1 (-1) (x₀ - e t)) =ᵐ[volume]
      fun t : ℝ ↦
        ((((1 / 2 : ℝ) * Real.exp (-|t|)) * ((1 / 2 : ℝ) * Real.exp (-|2 - t|)) : ℝ) : ℂ) := by
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
    have hne2 : ∀ᵐ t : ℝ, t ≠ 2 := compl_mem_ae_iff.mpr (measure_singleton 2)
    refine (hne0.and hne2).mono fun t ⟨ht0, ht2⟩ ↦ ?_
    have hsub : x₀ - e t = EuclideanSpace.single 0 (2 - t) := by
      ext i; fin_cases i; simp [x₀, he_apply]
    dsimp only
    rw [hsub, he_apply, hkern t ht0, hkern (2 - t) (sub_ne_zero.mpr ht2.symm), ← Complex.ofReal_mul]
  let g : ℝ → ℝ := fun t ↦ ((1 / 2 : ℝ) * Real.exp (-|t|)) * ((1 / 2 : ℝ) * Real.exp (-|2 - t|))
  have hg_int : Integrable g volume := by
    have h1 : Integrable (fun t : ℝ ↦ Real.exp (-|t|)) volume := by
      rw [← integrableOn_univ, ← Set.union_compl_self (Iic (0 : ℝ)), compl_Iic]
      refine IntegrableOn.union ?_ ?_
      · refine (integrableOn_exp_mul_Iic zero_lt_one 0).congr_fun (fun t (ht : t ≤ 0) ↦ ?_)
          measurableSet_Iic
        simp [abs_of_nonpos ht]
      · refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
          (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
        simp [abs_of_pos ht]
    refine ((h1.const_mul (1 / 4 : ℝ)).mono'
      (by fun_prop : Continuous g).aestronglyMeasurable ?_)
    filter_upwards with t
    dsimp only [g]
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : Real.exp (-|2 - t|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
    nlinarith [Real.exp_pos (-|t|)]
  have hg_val : ∫ t : ℝ, g t = (3 / 4 : ℝ) * Real.exp (-2) := by
    have hsplit1 : ∫ t : ℝ, g t = (∫ t in Iic (0 : ℝ), g t) + ∫ t in (Iic (0 : ℝ))ᶜ, g t :=
      (integral_add_compl measurableSet_Iic hg_int).symm
    have hsplit2 : ∫ t in (Iic (0 : ℝ))ᶜ, g t =
        (∫ t in (Iic (0 : ℝ))ᶜ ∩ Ioc (0 : ℝ) 2, g t) +
          ∫ t in (Iic (0 : ℝ))ᶜ \ Ioc (0 : ℝ) 2, g t := by
      have h := (integral_add_compl (s := Ioc (0 : ℝ) 2) (μ := volume.restrict (Iic (0 : ℝ))ᶜ)
        (measurableSet_Ioc (a := (0 : ℝ)) (b := 2)) hg_int.integrableOn).symm
      simpa only [Measure.restrict_restrict (measurableSet_Ioc (a := (0 : ℝ)) (b := 2)),
        Measure.restrict_restrict (measurableSet_Ioc (a := (0 : ℝ)) (b := 2)).compl,
        Set.inter_comm, Set.sdiff_eq] using h
    rw [hsplit1, hsplit2]
    have hIic : ∫ t in Iic (0 : ℝ), g t = (1 / 8 : ℝ) * Real.exp (-2) := by
      have heq : EqOn g (fun t : ℝ ↦ ((1 / 4 : ℝ) * Real.exp (-2)) * Real.exp (2 * t)) (Iic 0) :=
        fun t (ht : t ≤ 0) ↦ by
          dsimp only [g]; rw [abs_of_nonpos ht, abs_of_nonneg (by linarith : 0 ≤ 2 - t)]
          calc ((1 / 2 : ℝ) * Real.exp (- -t)) * ((1 / 2 : ℝ) * Real.exp (-(2 - t)))
              = (1 / 4 : ℝ) * (Real.exp (- -t) * Real.exp (-(2 - t))) := by ring
            _ = (1 / 4 : ℝ) * Real.exp (-2 + 2 * t) := by rw [← Real.exp_add]; congr 2; ring
            _ = ((1 / 4 : ℝ) * Real.exp (-2)) * Real.exp (2 * t) := by rw [Real.exp_add]; ring
      rw [setIntegral_congr_fun measurableSet_Iic heq, integral_const_mul,
        integral_exp_mul_Iic zero_lt_two 0]
      simp; ring
    have hcompl_Iic : (Iic (0 : ℝ))ᶜ \ Ioc (0 : ℝ) 2 = Ioi (2 : ℝ) := by
      ext t; simp only [Set.mem_sdiff, mem_compl_iff, mem_Iic, not_le, mem_Ioc, mem_Ioi]
      constructor
      · rintro ⟨ht0, hnot⟩; exact not_le.mp fun h2 ↦ hnot ⟨ht0, h2⟩
      · intro ht2; exact ⟨by linarith, fun ⟨_, h2⟩ ↦ by linarith⟩
    have hIoc : ∫ t in (Iic (0 : ℝ))ᶜ ∩ Ioc (0 : ℝ) 2, g t = (1 / 2 : ℝ) * Real.exp (-2) := by
      have hinter : (Iic (0 : ℝ))ᶜ ∩ Ioc (0 : ℝ) 2 = Ioc (0 : ℝ) 2 := by
        ext t; simp only [mem_inter_iff, mem_compl_iff, mem_Iic, not_le, mem_Ioc]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith [h.1], h⟩⟩
      rw [hinter]
      have heq : EqOn g (fun _ : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-2)) (Ioc 0 2) :=
        fun t ⟨ht0, ht2⟩ ↦ by
          dsimp only [g]; rw [abs_of_pos ht0, abs_of_nonneg (by linarith : 0 ≤ 2 - t)]
          calc ((1 / 2 : ℝ) * Real.exp (-t)) * ((1 / 2 : ℝ) * Real.exp (-(2 - t)))
              = (1 / 4 : ℝ) * (Real.exp (-t) * Real.exp (-(2 - t))) := by ring
            _ = (1 / 4 : ℝ) * Real.exp (-2) := by rw [← Real.exp_add]; congr 2; ring
      rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const, Measure.real,
        Real.volume_Ioc, smul_eq_mul]
      norm_num; ring
    have hIoi : ∫ t in (Iic (0 : ℝ))ᶜ \ Ioc (0 : ℝ) 2, g t = (1 / 8 : ℝ) * Real.exp (-2) := by
      rw [hcompl_Iic]
      have heq : EqOn g (fun t : ℝ ↦ ((1 / 4 : ℝ) * Real.exp 2) * Real.exp (-2 * t)) (Ioi 2) :=
        fun t (ht2 : 2 < t) ↦ by
          dsimp only [g]; rw [abs_of_pos (by linarith : 0 < t),
            abs_of_neg (by linarith : 2 - t < 0)]
          calc ((1 / 2 : ℝ) * Real.exp (-t)) * ((1 / 2 : ℝ) * Real.exp (- -(2 - t)))
              = (1 / 4 : ℝ) * (Real.exp (-t) * Real.exp (- -(2 - t))) := by ring
            _ = (1 / 4 : ℝ) * Real.exp (2 + -2 * t) := by rw [← Real.exp_add]; congr 2; ring
            _ = ((1 / 4 : ℝ) * Real.exp 2) * Real.exp (-2 * t) := by rw [Real.exp_add]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
        integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 2]
      calc ((1 / 4 : ℝ) * Real.exp 2) * (-Real.exp (-2 * 2) / -2)
          = (1 / 8 : ℝ) * (Real.exp 2 * Real.exp (-4)) := by norm_num; ring
        _ = (1 / 8 : ℝ) * Real.exp (-2) := by rw [← Real.exp_add]; congr 2; norm_num
    rw [hIic, hIoc, hIoi]; ring
  have hLHS : (∫ y : EuclideanSpace ℝ (Fin 1),
      besselPotentialKernel 1 1 (-1) y * besselPotentialKernel 1 1 (-1) (x₀ - y)) =
      (((3 / 4 : ℝ) * Real.exp (-2) : ℝ) : ℂ) := by
    rw [← he_mp.integral_comp', integral_congr_ae hae_real, integral_complex_ofReal, hg_val]
  have hself := besselPotentialKernel_self_convolution (n := 1) (α := 1) (z := -1)
    (by simp) hm1 hx₀
  rw [mul_one] at hself
  exact ⟨hLHS, hself.symm.trans hLHS⟩

/-- **Remark 4.5 Discrepancy Counterexample (Strict Inequality Refuting Printed `(4.17)`)**:
at `n = 1`, `α = 1`, `z = -1`, and `x = EuclideanSpace.single 0 2`, the self-convolution
`∫ y, g_{1,1}^∨(-1; y) g_{1,1}^∨(-1; x - y) dy = (3/4) e^{-2}` is strictly unequal to the
printed right-hand side `g_{1,1}^∨(-1; x) = (1/2) e^{-2}` of `(4.17)`. -/
theorem besselPotentialKernel_self_convolution_ne_printed_417 :
    (∫ y : EuclideanSpace ℝ (Fin 1),
        besselPotentialKernel 1 1 (-1) y *
          besselPotentialKernel 1 1 (-1) (EuclideanSpace.single 0 (2 : ℝ) - y)) ≠
      besselPotentialKernel 1 1 (-1) (EuclideanSpace.single 0 (2 : ℝ)) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 : ℝ)
  have hm1 : (-1 : ℂ) ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := by
    simpa using neg_ofReal_notMem_Ici zero_lt_one
  have hx₀ : x₀ ≠ 0 := by simp [x₀]
  have hRHS : besselPotentialKernel 1 1 (-1) x₀ = (((1 / 2 : ℝ) * Real.exp (-2) : ℝ) : ℂ) := by
    rw [besselPotentialKernel_one_dim_one hm1 hx₀]
    have hnorm : ‖x₀‖ = 2 := by simp [x₀]
    have h1 : (-(-1 : ℂ)) ^ (1 / 2 : ℂ) = 1 := by simp
    rw [hnorm, h1, mul_one, neg_one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast; ring
  rw [besselPotentialKernel_self_convolution_dim_one_at_two.1, hRHS]
  intro heq
  have hre := Complex.ofReal_injective heq
  linarith [Real.exp_pos (-2)]

end Remark45

end Papers.arxiv_2311_05095
end
