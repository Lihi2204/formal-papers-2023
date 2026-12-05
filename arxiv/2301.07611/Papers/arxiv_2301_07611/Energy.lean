module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2301_07611.ConvexTools
public import Papers.arxiv_2301_07611.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Variational Energy Properties and Differentiability for $PV_e$-and-$M$ Inversion

This module formalizes Section 4 (`sec:var_form_and_prop_en`, lines 571–790) of
`JMFM_resubmission.tex` (`arXiv:2301.07611v2`), under standard Lean
axioms:

1. **Strong convexity of the energy density** (`lemma:strg_cnvx_e`):
   `hasFDerivAt_energyDensity`, `contDiff_energyDensity`, and `strongConvexOn_energyDensity`
   establish that `energyDensity r` is $C^1$ and $\frac{1}{2}$-strongly convex on $\mathbb{R}^3$.
2. **Convexity, weak lower semi-continuity, and coercivity of the energy** (`prop:prop_en`,
   `rmk:pos_en`):
   `strongConvexOn_energy`, `energy_weak_lsc`, `energy_sub_dual_coercive`, `energy_coercive`,
   `energy_zero_add_half_norm_sq_nonneg`, and `energy_zero_eq_of_eq_neg_partialDeriv`.
3. **Gâteaux and Fréchet differentiability** (`lemma:Gateaux_diff_energy`, `cor:Frechet_diff_en`):
   `energyDeriv` (the continuous linear functional $DE(p) \in H^{-1}$), `hasDerivAt_energy`,
   `norm_energyDeriv_sub_le`, and `hasFDerivAt_energy`.
4. **Near-minimizer norm estimate and variational formulation** (`lemma:en_is_norm_near_min`,
   `lemma:var_form_PV_and_M_inv`):
   `norm_sub_sq_le_four_mul_energy_sub` and `isGlobalMin_energy_iff_weakSolution`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

/-! ### 1. Strong Convexity of the Energy Density -/

private lemma abs_min0_le (s : ℝ) : |min0 s| ≤ |s| := by
  rw [min0_apply]
  rcases le_total s 0 with hs | hs
  · rw [min_eq_left hs]
  · rw [min_eq_right hs, abs_zero]
    exact abs_nonneg s

/-- The squared negative-part function `s ↦ min0 s ^ 2` is differentiable everywhere with
derivative `2 * min0 s`. -/
theorem hasDerivAt_min0_sq (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ min0 t ^ 2) (2 * min0 s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * min0 s) s := by
      rw [min0_apply, min_eq_left hs.le]
      simpa using hasDerivAt_pow 2 s
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with t ht
    rw [min0_apply, min_eq_left ht.le]
  · rw [min0_apply, min_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero,
      Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds 0 hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, min0_apply, min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, smul_zero, Real.norm_eq_abs]
    rw [abs_pow, sq]
    have hmin : |min h 0| ≤ |h| := by simpa [min0_apply] using abs_min0_le h
    calc |min h 0| * |min h 0| ≤ |h| * |h| := mul_le_mul hmin hmin (abs_nonneg _) (abs_nonneg _)
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)
  · have hderiv : HasDerivAt (fun _t : ℝ ↦ (0 : ℝ)) (2 * min0 s) s := by
      rw [min0_apply, min_eq_right hs.le, mul_zero]
      exact hasDerivAt_const s (0 : ℝ)
    refine hderiv.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [min0_apply, min_eq_right ht.le, zero_pow (by norm_num)]

/-- Fréchet derivative of `energyDensity r` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem hasFDerivAt_energyDensity (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (energyDensity r)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (u + ((1 / 2 : ℝ) * min0 (r - u 2)) • EuclideanSpace.single 2 (1 : ℝ))) u := by
  let e3 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
  have hnorm : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2)
      (innerSL ℝ u) u := by
    convert (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  have hcoord : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ r - v 2) (-innerSL ℝ e3) u := by
    have hlin : (fun v : EuclideanSpace ℝ (Fin 3) ↦ r - v 2) = fun v ↦ r - innerSL ℝ e3 v := by
      ext v; simp [e3, EuclideanSpace.inner_single_left]
    rw [hlin]
    simpa only [Pi.sub_def, zero_sub] using
      (hasFDerivAt_const r u).sub (innerSL ℝ e3).hasFDerivAt
  have hmin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) ↦ (1 / 4 : ℝ) * min0 (r - v 2) ^ 2)
      ((1 / 4 : ℝ) • ((2 * min0 (r - u 2)) • (-innerSL ℝ e3))) u :=
    ((hasDerivAt_min0_sq (r - u 2)).comp_hasFDerivAt u hcoord).const_mul (1 / 4 : ℝ)
  have hfun : energyDensity r =
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) -
        fun v : EuclideanSpace ℝ (Fin 3) ↦ (1 / 4 : ℝ) * min0 (r - v 2) ^ 2 := by
    ext v; rw [energyDensity_apply, Pi.sub_apply]
  rw [hfun]
  convert hnorm.sub hmin using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
    starRingEnd_apply, star_trivial, sub_apply, smul_apply, neg_apply, innerSL_apply_apply,
    smul_eq_mul, e3, EuclideanSpace.inner_single_left, one_mul]
  ring

/-- The energy density `energyDensity r` is continuously Fréchet differentiable (`C¹`) on `ℝ³`. -/
theorem contDiff_energyDensity (r : ℝ) : ContDiff ℝ 1 (energyDensity r) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_energyDensity r u).differentiableAt, ?_⟩
  have hfd : fderiv ℝ (energyDensity r) = fun u : EuclideanSpace ℝ (Fin 3) ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        (u + ((1 / 2 : ℝ) * min0 (r - u 2)) • EuclideanSpace.single 2 (1 : ℝ)) := by
    ext u v; rw [(hasFDerivAt_energyDensity r u).fderiv]
  rw [hfd]
  have hcoord : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) := by
    simpa [EuclideanSpace.inner_single_left] using
      (innerSL ℝ (EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) (1 : ℝ))).continuous
  have hmin : Continuous (fun u : EuclideanSpace ℝ (Fin 3) ↦
      ((1 / 2 : ℝ) * min0 (r - u 2)) • EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) (1 : ℝ)) :=
    (continuous_const.mul (lipschitzWith_min0.continuous.comp
      (continuous_const.sub hcoord))).smul continuous_const
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).continuous.comp
    (continuous_id.add hmin)

/-- Strong convexity of `energyDensity r` with parameter `1 / 2` on `ℝ³`. -/
theorem strongConvexOn_energyDensity (r : ℝ) :
    StrongConvexOn Set.univ (1 / 2 : ℝ) (energyDensity r) := by
  rw [strongConvexOn_univ_iff_monotone_fderiv
    (fun u ↦ (hasFDerivAt_energyDensity r u).differentiableAt)]
  intro u v
  rw [(hasFDerivAt_energyDensity r u).fderiv, (hasFDerivAt_energyDensity r v).fderiv]
  simp only [InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
    starRingEnd_apply, star_trivial, EuclideanSpace.inner_single_left, one_mul, PiLp.sub_apply]
  have hin : ⟪u, u - v⟫_ℝ - ⟪v, u - v⟫_ℝ = ‖u - v‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have hlip : |min0 (r - u 2) - min0 (r - v 2)| ≤ |u 2 - v 2| := by
    have h := lipschitzWith_min0.dist_le_mul (r - u 2) (r - v 2)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    have hsub : (r - u 2) - (r - v 2) = -(u 2 - v 2) := by ring
    rwa [hsub, abs_neg] at h
  have hprod : -((1 / 2 : ℝ) * (u 2 - v 2) ^ 2) ≤
      (1 / 2 : ℝ) * (min0 (r - u 2) - min0 (r - v 2)) * (u 2 - v 2) := by
    refine neg_le_of_abs_le ?_
    calc |(1 / 2 : ℝ) * (min0 (r - u 2) - min0 (r - v 2)) * (u 2 - v 2)|
        = (1 / 2 : ℝ) * (|min0 (r - u 2) - min0 (r - v 2)| * |u 2 - v 2|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
      _ ≤ (1 / 2 : ℝ) * (|u 2 - v 2| * |u 2 - v 2|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlip (abs_nonneg _)) (by norm_num)
      _ = (1 / 2 : ℝ) * (u 2 - v 2) ^ 2 := by rw [← sq, sq_abs]
  have hcomp : (u 2 - v 2) ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h2 : (u 2 - v 2) ^ 2 = ‖(u - v) 2‖ ^ 2 := by
      simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [h2]
    exact Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖(u - v) i‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (2 : Fin 3))
  linarith [hin, hprod, hcomp]

/-! ### 2. Convexity, Weak Lower Semi-Continuity, and Coercivity of the Energy -/

private lemma energy_eq_integral_add (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    energy M PV_e p =
      (∫ x : T3, energyDensity (M x) (gradH1 p.toH1 x) ∂torusMeasure) + PV_e p := by
  rw [energy_def]

private lemma integrable_add_pt {f g : T3 → ℝ} (hf : Integrable f torusMeasure)
    (hg : Integrable g torusMeasure) : Integrable (fun x ↦ f x + g x) torusMeasure := by
  simpa only [Pi.add_def] using hf.add hg

private lemma integrable_sub_pt {f g : T3 → ℝ} (hf : Integrable f torusMeasure)
    (hg : Integrable g torusMeasure) : Integrable (fun x ↦ f x - g x) torusMeasure := by
  simpa only [Pi.sub_def] using hf.sub hg

private lemma integrable_mul_memLp {f g : T3 → ℝ} (hf : MemLp f 2 torusMeasure)
    (hg : MemLp g 2 torusMeasure) : Integrable (fun x ↦ f x * g x) torusMeasure := by
  simpa only [Pi.mul_def] using hf.integrable_mul hg

private lemma gradH1_add_ae (u v : H1Torus) :
    gradH1 (u + v) =ᵐ[torusMeasure] fun x ↦ gradH1 u x + gradH1 v x := by
  have hcomp : ∀ j : Fin 3, ∀ᵐ x ∂torusMeasure,
      (partialDeriv j (u + v)).val x = (partialDeriv j u).val x + (partialDeriv j v).val x :=
    fun j ↦ by rw [map_add]; exact Lp.coeFn_add (partialDeriv j u).val (partialDeriv j v).val
  rw [← ae_all_iff] at hcomp
  filter_upwards [hcomp] with x hx
  apply WithLp.ofLp_injective 2; funext j
  simp only [gradH1_apply, WithLp.ofLp_add, Pi.add_apply]; exact hx j

private lemma gradH1_smul_ae (c : ℝ) (u : H1Torus) :
    gradH1 (c • u) =ᵐ[torusMeasure] fun x ↦ c • gradH1 u x := by
  have hcomp : ∀ j : Fin 3, ∀ᵐ x ∂torusMeasure,
      (partialDeriv j (c • u)).val x = c * (partialDeriv j u).val x := fun j ↦ by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (partialDeriv j u).val] with x hx
    simpa [smul_eq_mul] using hx
  rw [← ae_all_iff] at hcomp
  filter_upwards [hcomp] with x hx
  apply WithLp.ofLp_injective 2; funext j
  simp only [gradH1_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; exact hx j

private lemma memLp_comp_two (u : T3 → EuclideanSpace ℝ (Fin 3))
    (hu : MemLp u 2 torusMeasure) : MemLp (fun x : T3 ↦ u x 2) 2 torusMeasure := by
  have hlin : (fun x : T3 ↦ u x 2) =
      (innerSL ℝ (EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) (1 : ℝ))) ∘ u := by
    ext x; simp [EuclideanSpace.inner_single_left]
  rw [hlin]
  exact (innerSL ℝ (EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) (1 : ℝ))).comp_memLp' hu

private lemma memLp_min0_sub_comp (M : L2Torus) (u : T3 → EuclideanSpace ℝ (Fin 3))
    (hu : MemLp u 2 torusMeasure) :
    MemLp (fun x : T3 ↦ min0 (M x - u x 2)) 2 torusMeasure := by
  have hdiff : MemLp (fun x : T3 ↦ M x - u x 2) 2 torusMeasure :=
    (Lp.memLp M).sub (memLp_comp_two u hu)
  refine MemLp.of_le_mul (c := 1) hdiff ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact lipschitzWith_min0.continuous.comp_aestronglyMeasurable hdiff.aestronglyMeasurable
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]; exact abs_min0_le _

private lemma memLp_min0_sub_partialDeriv (M : L2Torus) (p : ZeroMeanH1Dot) :
    MemLp (fun x : T3 ↦ min0 (M x - (partialDeriv 2 p.toH1).val x)) 2 torusMeasure := by
  simpa only [← gradH1_apply] using memLp_min0_sub_comp M (gradH1 p.toH1) (memLp_gradH1 p.toH1)

private lemma memLp_abs_L2 (f : L2Torus) : MemLp (fun x : T3 ↦ |f x|) 2 torusMeasure := by
  simpa only [Real.norm_eq_abs] using (Lp.memLp f).norm

private lemma integral_sq_L2 (f : L2Torus) :
    ∫ x : T3, (f x) ^ 2 ∂torusMeasure = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma norm_partialDeriv_toL2_le (j : Fin 3) (q : ZeroMeanH1Dot) :
    ‖PeriodicSobolev.toL2 (partialDeriv j q.toH1)‖ ≤ ‖q‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy, ← sum_norm_sq_partialDeriv_eq_periodicGradEnergy]
  exact Finset.single_le_sum (f := fun i : Fin 3 ↦
    ‖PeriodicSobolev.toL2 (partialDeriv i q.toH1)‖ ^ 2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)

/-- Composition of `energyDensity (M ·)` with any $L^2(\mathbb{T}^3, \mathbb{R}^3)$ field is
integrable on $\mathbb{T}^3$. -/
theorem integrable_energyDensity_comp (M : L2Torus) (u : T3 → EuclideanSpace ℝ (Fin 3))
    (hu : MemLp u 2 torusMeasure) :
    Integrable (fun x : T3 ↦ energyDensity (M x) (u x)) torusMeasure := by
  have h1 : Integrable (fun x : T3 ↦ (1 / 2 : ℝ) * ‖u x‖ ^ 2) torusMeasure :=
    ((integrable_mul_memLp hu.norm hu.norm).congr
      (Eventually.of_forall fun x ↦ by simp [sq])).const_mul (1 / 2 : ℝ)
  have hmin := memLp_min0_sub_comp M u hu
  have h2 : Integrable (fun x : T3 ↦ (1 / 4 : ℝ) * min0 (M x - u x 2) ^ 2) torusMeasure :=
    ((integrable_mul_memLp hmin hmin).congr
      (Eventually.of_forall fun x ↦ by simp [sq])).const_mul (1 / 4 : ℝ)
  simpa only [energyDensity_apply] using integrable_sub_pt h1 h2

/-- The pointwise gradient `x ↦ gradient (energyDensity (M x)) (u x)` belongs to
$L^2(\mathbb{T}^3, \mathbb{R}^3)$ whenever `u ∈ L²`. -/
theorem memLp_gradient_energyDensity_comp (M : L2Torus) (u : T3 → EuclideanSpace ℝ (Fin 3))
    (hu : MemLp u 2 torusMeasure) :
    MemLp (fun x : T3 ↦ gradient (energyDensity (M x)) (u x)) 2 torusMeasure := by
  have heq : (fun x : T3 ↦ gradient (energyDensity (M x)) (u x)) =
      fun x ↦ u x + ((1 / 2 : ℝ) * min0 (M x - u x 2)) •
        EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) (1 : ℝ) := by
    ext x i
    simp only [gradient, (hasFDerivAt_energyDensity (M x) (u x)).fderiv,
      LinearIsometryEquiv.symm_apply_apply]
  rw [heq]
  have hclm : MemLp (fun x : T3 ↦ ((1 / 2 : ℝ) * min0 (M x - u x 2)) •
      EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) (1 : ℝ)) 2 torusMeasure :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.single (𝕜 := ℝ) (2 : Fin 3) (1 : ℝ))).comp_memLp'
      ((memLp_min0_sub_comp M u hu).const_mul (1 / 2 : ℝ))
  exact hu.add hclm

/-- The variational energy `energy M PV_e` is $\frac{1}{2}$-strongly convex on
$\mathring{H}^1$. -/
theorem strongConvexOn_energy (M : L2Torus) (PV_e : HMinus1) :
    StrongConvexOn Set.univ (1 / 2 : ℝ) (energy M PV_e) := by
  rw [strongConvexOn_univ_iff_ineq]
  intro p q θ hθ
  have hcomb_ae : gradH1 (θ • p + (1 - θ) • q).toH1 =ᵐ[torusMeasure]
      fun x ↦ θ • gradH1 p.toH1 x + (1 - θ) • gradH1 q.toH1 x := by
    rw [ZeroMeanH1Dot.toH1_add, ZeroMeanH1Dot.toH1_smul, ZeroMeanH1Dot.toH1_smul]
    filter_upwards [gradH1_add_ae (θ • p.toH1) ((1 - θ) • q.toH1),
      gradH1_smul_ae θ p.toH1, gradH1_smul_ae (1 - θ) q.toH1] with x hadd h1 h2
    rw [hadd, h1, h2]
  have hsub_ae : gradH1 (p - q).toH1 =ᵐ[torusMeasure]
      fun x ↦ gradH1 p.toH1 x - gradH1 q.toH1 x := by
    rw [ZeroMeanH1Dot.toH1_sub]; exact gradH1_sub_ae p.toH1 q.toH1
  have hp_int := integrable_energyDensity_comp M (gradH1 p.toH1) (memLp_gradH1 p.toH1)
  have hq_int := integrable_energyDensity_comp M (gradH1 q.toH1) (memLp_gradH1 q.toH1)
  have hcomb_int := integrable_energyDensity_comp M
    (gradH1 (θ • p + (1 - θ) • q).toH1) (memLp_gradH1 _)
  have hdiff_int : Integrable (fun x : T3 ↦ ‖gradH1 (p - q).toH1 x‖ ^ 2) torusMeasure := by
    simpa only [real_inner_self_eq_norm_sq] using
      integrable_inner_gradH1 (p - q).toH1 (p - q).toH1
  have hsum_int := integrable_add_pt (hp_int.const_mul θ) (hq_int.const_mul (1 - θ))
  have hint_rhs :=
    integrable_sub_pt hsum_int (hdiff_int.const_mul (θ * (1 - θ) * ((1 / 2 : ℝ) / 2)))
  have hineq_ae : (fun x : T3 ↦ energyDensity (M x) (gradH1 (θ • p + (1 - θ) • q).toH1 x))
      ≤ᵐ[torusMeasure] fun x : T3 ↦
        θ * energyDensity (M x) (gradH1 p.toH1 x) +
          (1 - θ) * energyDensity (M x) (gradH1 q.toH1 x) -
          θ * (1 - θ) * ((1 / 2 : ℝ) / 2) * ‖gradH1 (p - q).toH1 x‖ ^ 2 := by
    filter_upwards [hcomb_ae, hsub_ae] with x hcx hsx
    rw [hcx, hsx]
    exact (strongConvexOn_univ_iff_ineq (1 / 2 : ℝ) (energyDensity (M x))).1
      (strongConvexOn_energyDensity (M x)) (gradH1 p.toH1 x) (gradH1 q.toH1 x) θ hθ
  have hint_mono := integral_mono_ae hcomb_int hint_rhs hineq_ae
  rw [integral_sub hsum_int (hdiff_int.const_mul _),
    integral_add (hp_int.const_mul θ) (hq_int.const_mul (1 - θ)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    ← ZeroMeanH1Dot.norm_sq_eq_integral (p - q)] at hint_mono
  have hpv : PV_e (θ • p + (1 - θ) • q) = θ * PV_e p + (1 - θ) * PV_e q := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [energy_eq_integral_add, energy_eq_integral_add, energy_eq_integral_add, hpv]
  linarith

private lemma energyDensity_add_half_sq_nonneg (m : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ energyDensity m u + (1 / 2 : ℝ) * m ^ 2 := by
  rw [energyDensity_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, min0_apply]
  by_cases h : m - u 2 < 0
  · rw [min_eq_left h.le]
    have hsq : (1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) - (1 / 4 : ℝ) * (m - u 2) ^ 2 +
        (1 / 2 : ℝ) * m ^ 2 =
        (1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) + (1 / 4 : ℝ) * (u 2 + m) ^ 2 := by ring
    rw [hsq]; positivity
  · rw [min_eq_right (not_lt.mp h), zero_pow (by norm_num), mul_zero, sub_zero]; positivity

/-- Weak lower semi-continuity of `energy M PV_e` on `ZeroMeanH1Dot`. -/
theorem energy_weak_lsc (M : L2Torus) (PV_e : HMinus1) (p : ℕ → ZeroMeanH1Dot)
    (pLim : ZeroMeanH1Dot)
    (hp : ∀ w : ZeroMeanH1Dot, Tendsto (fun n ↦ ⟪p n, w⟫_ℝ) atTop (𝓝 ⟪pLim, w⟫_ℝ)) :
    energy M PV_e pLim ≤ Filter.liminf (fun n ↦ energy M PV_e (p n)) atTop := by
  let f : T3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun x u ↦ energyDensity (M x) u
  have hlsc : ∫ x : T3, f x (gradH1 pLim.toH1 x) ∂torusMeasure ≤
      Filter.liminf (fun n ↦ ∫ x : T3, f x (gradH1 (p n).toH1 x) ∂torusMeasure) atTop :=
    cvx_en_implies_wk_lsc f
      (fun x ↦ (strongConvexOn_energyDensity (M x)).convexOn (fun _r ↦ by positivity))
      (fun x ↦ contDiff_energyDensity (M x)) (fun u hu ↦ integrable_energyDensity_comp M u hu)
      (fun u hu ↦ memLp_gradient_energyDensity_comp M u hu) p pLim hp
  have hpv : Tendsto (fun n ↦ PV_e (p n)) atTop (𝓝 (PV_e pLim)) :=
    (tendsto_inner_iff_tendsto_strongDual p pLim).1 hp PV_e
  have hnorm_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖p n‖ ≤ C := by
    let T : ℕ → StrongDual ℝ ZeroMeanH1Dot := fun n ↦ innerSL ℝ (p n)
    have hpt : ∀ w : ZeroMeanH1Dot, ∃ Cw : ℝ, ∀ n : ℕ, ‖T n w‖ ≤ Cw := fun w ↦ by
      have hconv_w : Tendsto (fun n ↦ T n w) atTop (𝓝 ⟪pLim, w⟫_ℝ) := by
        simpa [T, innerSL_apply_apply, real_inner_comm] using hp w
      obtain ⟨Cw, hCw⟩ := hconv_w.cauchySeq.isBounded_range.exists_norm_le
      exact ⟨Cw, fun n ↦ hCw (T n w) ⟨n, rfl⟩⟩
    obtain ⟨C, hC⟩ := banach_steinhaus hpt
    exact ⟨C, fun n ↦ by simpa [T, innerSL_apply_norm] using hC n⟩
  obtain ⟨C, hC⟩ := hnorm_bdd
  let C0 : ℝ := max C 0
  have ha_upper : ∀ n : ℕ,
      (∫ x : T3, f x (gradH1 (p n).toH1 x) ∂torusMeasure) ≤ (1 / 2 : ℝ) * C0 ^ 2 := fun n ↦ by
    have hint1 := integrable_energyDensity_comp M (gradH1 (p n).toH1) (memLp_gradH1 (p n).toH1)
    have hint2 : Integrable (fun x : T3 ↦ (1 / 2 : ℝ) * ‖gradH1 (p n).toH1 x‖ ^ 2)
        torusMeasure := by
      simpa only [real_inner_self_eq_norm_sq] using
        (integrable_inner_gradH1 (p n).toH1 (p n).toH1).const_mul (1 / 2 : ℝ)
    have hle : ∫ x : T3, f x (gradH1 (p n).toH1 x) ∂torusMeasure ≤
        ∫ x : T3, (1 / 2 : ℝ) * ‖gradH1 (p n).toH1 x‖ ^ 2 ∂torusMeasure := by
      refine integral_mono hint1 hint2 fun x ↦ ?_
      dsimp only [f]; rw [energyDensity_apply]
      linarith [sq_nonneg (min0 (M x - gradH1 (p n).toH1 x 2))]
    rw [integral_const_mul, integral_norm_sq_gradH1_eq,
      ← ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy] at hle
    have hpn : ‖p n‖ ^ 2 ≤ C0 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((hC n).trans (le_max_left C 0)) 2
    linarith
  have ha_lower : ∀ n : ℕ,
      -(1 / 2 : ℝ) * ‖M‖ ^ 2 ≤ ∫ x : T3, f x (gradH1 (p n).toH1 x) ∂torusMeasure := fun n ↦ by
    have hint_m : Integrable (fun x : T3 ↦ -(1 / 2 : ℝ) * (M x) ^ 2) torusMeasure :=
      ((integrable_mul_memLp (Lp.memLp M) (Lp.memLp M)).congr
        (Eventually.of_forall fun x ↦ by simp [sq])).const_mul (-(1 / 2 : ℝ))
    have hmono := integral_mono hint_m
      (integrable_energyDensity_comp M (gradH1 (p n).toH1) (memLp_gradH1 (p n).toH1))
      fun x ↦ by linarith [energyDensity_add_half_sq_nonneg (M x) (gradH1 (p n).toH1 x)]
    rw [integral_const_mul, integral_sq_L2] at hmono; linarith
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ energy M PV_e (p n)) := by
    refine (Filter.isBoundedUnder_of ⟨(1 / 2 : ℝ) * C0 ^ 2 + ‖PV_e‖ * C0, fun n ↦ ?_⟩)
      |>.isCoboundedUnder_ge
    have hpv_bd : PV_e (p n) ≤ ‖PV_e‖ * C0 := (le_abs_self _).trans
      ((PV_e.le_opNorm (p n)).trans (mul_le_mul_of_nonneg_left
        ((hC n).trans (le_max_left C 0)) (norm_nonneg _)))
    rw [energy_eq_integral_add]; exact add_le_add (ha_upper n) hpv_bd
  have ha_bdd : Filter.IsBoundedUnder (· ≥ ·) atTop
      (fun n ↦ ∫ x : T3, f x (gradH1 (p n).toH1 x) ∂torusMeasure) :=
    Filter.isBoundedUnder_of ⟨-(1 / 2 : ℝ) * ‖M‖ ^ 2, ha_lower⟩
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  let A : ℝ := ∫ x : T3, f x (gradH1 pLim.toH1 x) ∂torusMeasure
  let δ : ℝ := (A + PV_e pLim - y) / 2
  have hδ : 0 < δ := by rw [energy_eq_integral_add] at hy; dsimp only [δ]; linarith
  have hev_a := Filter.eventually_lt_of_lt_liminf
    (lt_of_lt_of_le (sub_lt_self A hδ) hlsc) ha_bdd
  have hev_pv := hpv.eventually (Ioi_mem_nhds (sub_lt_self (PV_e pLim) hδ))
  refine Filter.le_liminf_of_le hcobdd ?_
  filter_upwards [hev_a, hev_pv] with n hna hnpv
  rw [energy_eq_integral_add, show y = (A - δ) + (PV_e pLim - δ) by dsimp only [δ]; ring]
  exact (add_lt_add hna hnpv).le

/-- Heaviside phase decomposition of `energyDensity m u` matching the saturated and unsaturated
regions `m - u 2 ≥ 0` and `m - u 2 < 0`. -/
theorem energyDensity_eq_heaviside (m : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    energyDensity m u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 * heavisideSat (m - u 2) +
        ((1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) +
          ((1 / 4 : ℝ) * u 2 ^ 2 + (1 / 2 : ℝ) * m * u 2 - (1 / 4 : ℝ) * m ^ 2)) *
          heavisideUnsat (m - u 2) := by
  rw [energyDensity_apply, heavisideSat_apply, heavisideUnsat_apply, min0_apply,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  by_cases h : m - u 2 < 0
  · simp [h, not_le_of_gt h, min_eq_left h.le]; ring
  · simp [h, not_lt.mp h]

private lemma energyDensity_coercive_pt (m : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (1 / 8 : ℝ) * ‖u‖ ^ 2 - (3 / 4 : ℝ) * m ^ 2 ≤ energyDensity m u := by
  rw [energyDensity_eq_heaviside, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, heavisideSat_apply, heavisideUnsat_apply]
  by_cases h : m - u 2 < 0
  · simp only [not_le_of_gt h, ↓reduceIte, mul_zero, zero_add, h, mul_one]
    have hnn : 0 ≤ (3 / 8 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) + (1 / 8 : ℝ) * (u 2 + 2 * m) ^ 2 := by
      positivity
    linarith
  · simp only [not_lt.mp h, ↓reduceIte, mul_one, h, mul_zero, add_zero]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg m]

/-- Coercivity estimate for the quadratic part `E(p) - ⟨PV_e, p⟩` of the energy. -/
theorem energy_sub_dual_coercive (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    (1 / 8 : ℝ) * ‖p‖ ^ 2 - (3 / 4 : ℝ) * ‖M‖ ^ 2 ≤ energy M PV_e p - PV_e p := by
  have h1 : Integrable (fun x : T3 ↦ (1 / 8 : ℝ) * ‖gradH1 p.toH1 x‖ ^ 2) torusMeasure := by
    simpa only [real_inner_self_eq_norm_sq] using
      (integrable_inner_gradH1 p.toH1 p.toH1).const_mul (1 / 8 : ℝ)
  have h2 : Integrable (fun x : T3 ↦ (3 / 4 : ℝ) * (M x) ^ 2) torusMeasure :=
    ((integrable_mul_memLp (Lp.memLp M) (Lp.memLp M)).congr
      (Eventually.of_forall fun x ↦ by simp [sq])).const_mul (3 / 4 : ℝ)
  have hmono := integral_mono (integrable_sub_pt h1 h2)
    (integrable_energyDensity_comp M (gradH1 p.toH1) (memLp_gradH1 p.toH1))
    fun x ↦ energyDensity_coercive_pt (M x) (gradH1 p.toH1 x)
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
    integral_norm_sq_gradH1_eq, ← ZeroMeanH1Dot.norm_sq_eq_periodicGradEnergy,
    integral_sq_L2] at hmono
  rw [energy_eq_integral_add]; linarith

/-- Coercivity lower bound for the full variational energy `energy M PV_e`. -/
theorem energy_coercive (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    (1 / 16 : ℝ) * ‖p‖ ^ 2 - (3 / 4 : ℝ) * ‖M‖ ^ 2 - 4 * ‖PV_e‖ ^ 2 ≤ energy M PV_e p := by
  have hsub := energy_sub_dual_coercive M PV_e p
  have hpv : -(‖PV_e‖ * ‖p‖) ≤ PV_e p := (abs_le.mp (PV_e.le_opNorm p)).1
  have hcs : ‖PV_e‖ * ‖p‖ ≤ (1 / 16 : ℝ) * ‖p‖ ^ 2 + 4 * ‖PV_e‖ ^ 2 := by
    nlinarith [sq_nonneg ((1 / 4 : ℝ) * ‖p‖ - 2 * ‖PV_e‖)]
  linarith

/-- Non-negativity of the quadratic part `E - PV_e` after shifting by `(1 / 2) * ‖M‖ ^ 2`. -/
theorem energy_sub_dual_add_half_norm_sq_nonneg (M : L2Torus) (PV_e : HMinus1)
    (p : ZeroMeanH1Dot) :
    0 ≤ energy M PV_e p - PV_e p + (1 / 2 : ℝ) * ‖M‖ ^ 2 := by
  have hint_m : Integrable (fun x : T3 ↦ -(1 / 2 : ℝ) * (M x) ^ 2) torusMeasure :=
    ((integrable_mul_memLp (Lp.memLp M) (Lp.memLp M)).congr
      (Eventually.of_forall fun x ↦ by simp [sq])).const_mul (-(1 / 2 : ℝ))
  have hmono := integral_mono hint_m
    (integrable_energyDensity_comp M (gradH1 p.toH1) (memLp_gradH1 p.toH1))
    fun x ↦ by linarith [energyDensity_add_half_sq_nonneg (M x) (gradH1 p.toH1 x)]
  rw [integral_const_mul, integral_sq_L2] at hmono
  rw [energy_eq_integral_add]; linarith

/-- Non-negativity of `energy M 0 p + (1 / 2) * ‖M‖ ^ 2`. -/
theorem energy_zero_add_half_norm_sq_nonneg (M : L2Torus) (p : ZeroMeanH1Dot) :
    0 ≤ energy M 0 p + (1 / 2 : ℝ) * ‖M‖ ^ 2 := by
  simpa using energy_sub_dual_add_half_norm_sq_nonneg M 0 p

/-- Formula for `energy M 0 p` when `M = -∂₃p` and horizontal derivatives vanish (`∇_h p = 0`),
exhibiting the signed contribution `½ M² (H_s - H_u)` from both phases. -/
theorem energy_zero_eq_of_eq_neg_partialDeriv (M : L2Torus) (p : ZeroMeanH1Dot)
    (hM : M = -(partialDeriv 2 p.toH1).val)
    (h0 : partialDeriv 0 p.toH1 = 0) (h1 : partialDeriv 1 p.toH1 = 0) :
    energy M 0 p =
      ∫ x : T3, (1 / 2 : ℝ) * (M x) ^ 2 *
        (heavisideSat (M x - (partialDeriv 2 p.toH1).val x) -
          heavisideUnsat (M x - (partialDeriv 2 p.toH1).val x)) ∂torusMeasure := by
  have hM_ae : M =ᵐ[torusMeasure] fun x ↦ -(partialDeriv 2 p.toH1).val x := by
    rw [hM]; exact Lp.coeFn_neg (partialDeriv 2 p.toH1).val
  have h0_ae : (partialDeriv 0 p.toH1).val =ᵐ[torusMeasure] 0 := by
    rw [h0, PeriodicSobolev.val_zero]; exact Lp.coeFn_zero ℝ 2 torusMeasure
  have h1_ae : (partialDeriv 1 p.toH1).val =ᵐ[torusMeasure] 0 := by
    rw [h1, PeriodicSobolev.val_zero]; exact Lp.coeFn_zero ℝ 2 torusMeasure
  rw [energy_eq_integral_add, zero_apply, add_zero]
  refine integral_congr_ae ?_
  filter_upwards [hM_ae, h0_ae, h1_ae] with x hxM hx0 hx1
  rw [energyDensity_eq_heaviside, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, gradH1_apply]
  have hx0' : (partialDeriv 0 p.toH1).val x = 0 := hx0
  have hx1' : (partialDeriv 1 p.toH1).val x = 0 := hx1
  have hdp : (partialDeriv 2 p.toH1).val x = -M x := by linarith
  rw [hx0', hx1', hdp]; ring

/-- Counterexample showing `energy M 0 p` is not always non-negative without the
`(1 / 2) * ‖M‖ ^ 2` shift. -/
theorem exists_energy_zero_lt_zero :
    ∃ (M : L2Torus) (p : ZeroMeanH1Dot), energy M 0 p < 0 := by
  let M : L2Torus := (memLp_const (-1 : ℝ)).toLp (fun _x : T3 ↦ (-1 : ℝ))
  refine ⟨M, 0, ?_⟩
  have hM_ae : (M : T3 → ℝ) =ᵐ[torusMeasure] fun _x ↦ (-1 : ℝ) :=
    MemLp.coeFn_toLp (memLp_const (-1 : ℝ))
  have hg_ae : gradH1 (0 : ZeroMeanH1Dot).toH1 =ᵐ[torusMeasure]
      fun _x ↦ (0 : EuclideanSpace ℝ (Fin 3)) := by
    have hz : ∀ j : Fin 3, ∀ᵐ x ∂torusMeasure,
        (partialDeriv j (0 : ZeroMeanH1Dot).toH1).val x = 0 := fun j ↦ by
      rw [ZeroMeanH1Dot.toH1_zero, map_zero, PeriodicSobolev.val_zero]
      exact Lp.coeFn_zero ℝ 2 torusMeasure
    rw [← ae_all_iff] at hz
    filter_upwards [hz] with x hxz
    apply WithLp.ofLp_injective 2; funext j
    rw [gradH1_apply, WithLp.ofLp_zero, Pi.zero_apply]; exact hxz j
  have heq : energy M 0 0 = ∫ _x : T3, -(1 / 4 : ℝ) ∂torusMeasure := by
    rw [energy_eq_integral_add, zero_apply, add_zero]
    refine integral_congr_ae ?_
    filter_upwards [hM_ae, hg_ae] with x hxM hxg
    rw [hxM, hxg, energyDensity_apply, norm_zero, zero_pow (by norm_num), mul_zero, zero_sub]
    simp [min0_apply]
  rw [heq, integral_const, torusMeasure_real_univ, smul_eq_mul]
  have hpi : 0 < (2 * Real.pi) ^ 3 := pow_pos Real.two_pi_pos 3
  linarith

/-! ### 3. Gâteaux and Fréchet Differentiability of the Energy -/

private def partialDerivTwoCLM : ZeroMeanH1Dot →L[ℝ] L2Torus :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ PeriodicSobolev.toL2 (partialDeriv 2 φ.toH1)
      map_add' := fun φ₁ φ₂ ↦ by rw [ZeroMeanH1Dot.toH1_add, map_add, map_add]
      map_smul' := fun c φ ↦ by
        rw [ZeroMeanH1Dot.toH1_smul, map_smul, map_smul, RingHom.id_apply] }
    1 (fun φ ↦ by rw [one_mul]; exact norm_partialDeriv_toL2_le 2 φ)

private lemma partialDerivTwoCLM_apply (φ : ZeroMeanH1Dot) :
    partialDerivTwoCLM φ = PeriodicSobolev.toL2 (partialDeriv 2 φ.toH1) := by rfl

private def min0DiffL2 (M : L2Torus) (p : ZeroMeanH1Dot) : L2Torus :=
  (memLp_min0_sub_partialDeriv M p).toLp _

/-- Gâteaux / Fréchet derivative `DE(p) ∈ H⁻¹(𝕋³)` of the variational energy at
`p ∈ mathring{H}¹`. -/
def energyDeriv (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) : HMinus1 :=
  innerSL ℝ p + (1 / 2 : ℝ) • ((innerSL ℝ (min0DiffL2 M p)).comp partialDerivTwoCLM) + PV_e

/-- Evaluation of `energyDeriv M PV_e p` on a test function `φ ∈ mathring{H}¹`. -/
@[simp]
theorem energyDeriv_apply (M : L2Torus) (PV_e : HMinus1) (p φ : ZeroMeanH1Dot) :
    energyDeriv M PV_e p φ =
      (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) +
        (1 / 2 : ℝ) * ∫ x : T3, min0 (M x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 φ.toH1).val x ∂torusMeasure + PV_e φ := by
  rw [energyDeriv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, ZeroMeanH1Dot.inner_eq_integral, L2.inner_def]
  congr 3
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_min0_sub_partialDeriv M p)] with x hx
  have hdx : (partialDerivTwoCLM φ : T3 → ℝ) x = (partialDeriv 2 φ.toH1).val x := by
    rw [partialDerivTwoCLM_apply, PeriodicSobolev.toL2_apply]
  have hwx : (min0DiffL2 M p : T3 → ℝ) x = min0 (M x - (partialDeriv 2 p.toH1).val x) := hx
  rw [RCLike.inner_apply, conj_trivial, mul_comm, hwx, hdx]

/-- Gâteaux differentiability of `energy M PV_e` at `p` in any direction `φ ∈ mathring{H}¹`. -/
theorem hasDerivAt_energy (M : L2Torus) (PV_e : HMinus1) (p φ : ZeroMeanH1Dot) :
    HasDerivAt (fun t : ℝ ↦ energy M PV_e (p + t • φ)) (energyDeriv M PV_e p φ) 0 := by
  let eTilde : ℝ → T3 → ℝ := fun t x ↦
    energyDensity (M x) (gradH1 p.toH1 x + t • gradH1 φ.toH1 x)
  let eTilde' : ℝ → T3 → ℝ := fun t x ↦
    ⟪gradH1 p.toH1 x + t • gradH1 φ.toH1 x, gradH1 φ.toH1 x⟫_ℝ +
      (1 / 2 : ℝ) * min0 (M x - ((partialDeriv 2 p.toH1).val x +
        t * (partialDeriv 2 φ.toH1).val x)) * (partialDeriv 2 φ.toH1).val x
  let bound : T3 → ℝ := fun x ↦
    (‖gradH1 p.toH1 x‖ + ‖gradH1 φ.toH1 x‖) * ‖gradH1 φ.toH1 x‖ +
      (1 / 2 : ℝ) * (|M x| + |(partialDeriv 2 p.toH1).val x| + |(partialDeriv 2 φ.toH1).val x|) *
        |(partialDeriv 2 φ.toH1).val x|
  have heTilde_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (eTilde t) torusMeasure :=
    Eventually.of_forall fun t ↦
      (integrable_energyDensity_comp M _
        ((memLp_gradH1 p.toH1).add ((memLp_gradH1 φ.toH1).const_smul t))).aestronglyMeasurable
  have heTilde0_int : Integrable (eTilde 0) torusMeasure := by
    simpa [eTilde] using integrable_energyDensity_comp M (gradH1 p.toH1) (memLp_gradH1 p.toH1)
  have h0_2 : Integrable (fun x : T3 ↦ (1 / 2 : ℝ) *
      min0 (M x - (partialDeriv 2 p.toH1).val x) * (partialDeriv 2 φ.toH1).val x)
      torusMeasure :=
    ((integrable_mul_memLp (memLp_min0_sub_partialDeriv M p)
      (Lp.memLp (partialDeriv 2 φ.toH1).val)).const_mul (1 / 2 : ℝ)).congr
      (Eventually.of_forall fun x ↦ by simp [mul_assoc])
  have heTilde'0_meas : AEStronglyMeasurable (eTilde' 0) torusMeasure := by
    simpa only [eTilde', zero_smul, add_zero, zero_mul] using
      (integrable_add_pt (integrable_inner_gradH1 p.toH1 φ.toH1) h0_2).aestronglyMeasurable
  have hbound_int : Integrable bound torusMeasure := by
    have h1 := integrable_mul_memLp ((memLp_gradH1 p.toH1).norm.add (memLp_gradH1 φ.toH1).norm)
      (memLp_gradH1 φ.toH1).norm
    have hdp_n := memLp_abs_L2 (PeriodicSobolev.toL2 (partialDeriv 2 p.toH1))
    have hdφ_n := memLp_abs_L2 (PeriodicSobolev.toL2 (partialDeriv 2 φ.toH1))
    have h2 : Integrable (fun x : T3 ↦ (1 / 2 : ℝ) *
        (|M x| + |(partialDeriv 2 p.toH1).val x| + |(partialDeriv 2 φ.toH1).val x|) *
        |(partialDeriv 2 φ.toH1).val x|) torusMeasure :=
      ((integrable_mul_memLp (((memLp_abs_L2 M).add hdp_n).add hdφ_n) hdφ_n).const_mul
        (1 / 2 : ℝ)).congr (Eventually.of_forall fun x ↦ by simp [mul_assoc])
    exact integrable_add_pt h1 h2
  have hbound_ae : ∀ᵐ x ∂torusMeasure, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖eTilde' t x‖ ≤ bound x :=
    Eventually.of_forall fun x t ht ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      have ht1 : |t| ≤ 1 := ht.le
      rw [Real.norm_eq_abs]
      have ha : |⟪gradH1 p.toH1 x + t • gradH1 φ.toH1 x, gradH1 φ.toH1 x⟫_ℝ| ≤
          (‖gradH1 p.toH1 x‖ + ‖gradH1 φ.toH1 x‖) * ‖gradH1 φ.toH1 x‖ := by
        calc |⟪gradH1 p.toH1 x + t • gradH1 φ.toH1 x, gradH1 φ.toH1 x⟫_ℝ|
            ≤ ‖gradH1 p.toH1 x + t • gradH1 φ.toH1 x‖ * ‖gradH1 φ.toH1 x‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖gradH1 p.toH1 x‖ + |t| * ‖gradH1 φ.toH1 x‖) * ‖gradH1 φ.toH1 x‖ := by
              gcongr; exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
          _ ≤ (‖gradH1 p.toH1 x‖ + 1 * ‖gradH1 φ.toH1 x‖) * ‖gradH1 φ.toH1 x‖ := by gcongr
          _ = (‖gradH1 p.toH1 x‖ + ‖gradH1 φ.toH1 x‖) * ‖gradH1 φ.toH1 x‖ := by ring
      have hb : |(1 / 2 : ℝ) * min0 (M x - ((partialDeriv 2 p.toH1).val x +
          t * (partialDeriv 2 φ.toH1).val x)) * (partialDeriv 2 φ.toH1).val x| ≤
          (1 / 2 : ℝ) * (|M x| + |(partialDeriv 2 p.toH1).val x| +
            |(partialDeriv 2 φ.toH1).val x|) * |(partialDeriv 2 φ.toH1).val x| := by
        have hmin_le : |min0 (M x - ((partialDeriv 2 p.toH1).val x +
            t * (partialDeriv 2 φ.toH1).val x))| ≤
            |M x| + |(partialDeriv 2 p.toH1).val x| + |(partialDeriv 2 φ.toH1).val x| := by
          calc |min0 (M x - ((partialDeriv 2 p.toH1).val x + t * (partialDeriv 2 φ.toH1).val x))|
              ≤ |M x - ((partialDeriv 2 p.toH1).val x + t * (partialDeriv 2 φ.toH1).val x)| :=
                abs_min0_le _
            _ ≤ |M x| + (|(partialDeriv 2 p.toH1).val x| +
                  |t| * |(partialDeriv 2 φ.toH1).val x|) :=
                (abs_sub _ _).trans (by gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul]))
            _ ≤ |M x| + (|(partialDeriv 2 p.toH1).val x| +
                  1 * |(partialDeriv 2 φ.toH1).val x|) := by gcongr
            _ = |M x| + |(partialDeriv 2 p.toH1).val x| +
                  |(partialDeriv 2 φ.toH1).val x| := by ring
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmin_le (by norm_num)) (abs_nonneg _)
      exact (abs_add_le _ _).trans (add_le_add ha hb)
  have hderiv_ae : ∀ᵐ x ∂torusMeasure, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ eTilde s x) (eTilde' t x) t :=
    Eventually.of_forall fun x t _ ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ gradH1 p.toH1 x + s • gradH1 φ.toH1 x)
          (gradH1 φ.toH1 x) t := by
        simpa using ((hasDerivAt_id t).smul_const (gradH1 φ.toH1 x)).const_add (gradH1 p.toH1 x)
      have hcomp := (hasFDerivAt_energyDensity (M x)
        (gradH1 p.toH1 x + t • gradH1 φ.toH1 x)).comp_hasDerivAt t hline
      have hdeq : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
          ((gradH1 p.toH1 x + t • gradH1 φ.toH1 x) +
            ((1 / 2 : ℝ) * min0 (M x - (gradH1 p.toH1 x + t • gradH1 φ.toH1 x) 2)) •
              EuclideanSpace.single 2 (1 : ℝ))) (gradH1 φ.toH1 x) = eTilde' t x := by
        simp only [eTilde', InnerProductSpace.toDual_apply_apply, inner_add_left,
          inner_smul_left, starRingEnd_apply, star_trivial, EuclideanSpace.inner_single_left,
          one_mul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradH1_apply]
      rw [← hdeq]; exact hcomp
  have hdiff_int : HasDerivAt (fun t : ℝ ↦ ∫ x : T3, eTilde t x ∂torusMeasure)
      (∫ x : T3, eTilde' 0 x ∂torusMeasure) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 zero_lt_one)
      heTilde_meas heTilde0_int heTilde'0_meas hbound_ae hbound_int hderiv_ae).2
  have heTilde_eq : (fun t : ℝ ↦ ∫ x : T3, eTilde t x ∂torusMeasure) =
      fun t : ℝ ↦ ∫ x : T3, energyDensity (M x) (gradH1 (p + t • φ).toH1 x) ∂torusMeasure := by
    ext t; refine integral_congr_ae ?_
    have hgrad_ae : gradH1 (p + t • φ).toH1 =ᵐ[torusMeasure]
        fun x ↦ gradH1 p.toH1 x + t • gradH1 φ.toH1 x := by
      rw [ZeroMeanH1Dot.toH1_add, ZeroMeanH1Dot.toH1_smul]
      filter_upwards [gradH1_add_ae p.toH1 (t • φ.toH1), gradH1_smul_ae t φ.toH1] with x ha hs
      rw [ha, hs]
    filter_upwards [hgrad_ae] with x hx; simp only [eTilde, hx]
  have heTilde'_eq : ∫ x : T3, eTilde' 0 x ∂torusMeasure =
      (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) +
        (1 / 2 : ℝ) * ∫ x : T3, min0 (M x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 φ.toH1).val x ∂torusMeasure := by
    have he0 : eTilde' 0 = fun x : T3 ↦ ⟪gradH1 p.toH1 x, gradH1 φ.toH1 x⟫_ℝ +
        (1 / 2 : ℝ) * min0 (M x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 φ.toH1).val x := by ext x; simp [eTilde']
    rw [he0, integral_add (integrable_inner_gradH1 p.toH1 φ.toH1) h0_2]
    congr 1; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [heTilde_eq, heTilde'_eq] at hdiff_int
  have hpv : HasDerivAt (fun t : ℝ ↦ PV_e (p + t • φ)) (PV_e φ) 0 := by
    have heq : (fun t : ℝ ↦ PV_e (p + t • φ)) = fun t : ℝ ↦ PV_e p + t * PV_e φ := by
      ext t; rw [map_add, map_smul, smul_eq_mul]
    rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (PV_e φ)).const_add (PV_e p)
  have hfun_eq : (fun t : ℝ ↦ energy M PV_e (p + t • φ)) =
      (fun t : ℝ ↦ ∫ x : T3, energyDensity (M x) (gradH1 (p + t • φ).toH1 x) ∂torusMeasure) +
        fun t : ℝ ↦ PV_e (p + t • φ) := by
    ext t; rw [Pi.add_apply, energy_eq_integral_add]
  rw [hfun_eq, energyDeriv_apply]
  exact hdiff_int.add hpv

/-- Lipschitz bound on `energyDeriv M PV_e` with constant `3 / 2`. -/
theorem norm_energyDeriv_sub_le (M : L2Torus) (PV_e : HMinus1) (p₁ p₂ : ZeroMeanH1Dot) :
    ‖energyDeriv M PV_e p₁ - energyDeriv M PV_e p₂‖ ≤ (3 / 2 : ℝ) * ‖p₁ - p₂‖ := by
  have hdiff : energyDeriv M PV_e p₁ - energyDeriv M PV_e p₂ =
      innerSL ℝ (p₁ - p₂) +
        (1 / 2 : ℝ) • ((innerSL ℝ (min0DiffL2 M p₁ - min0DiffL2 M p₂)).comp
          partialDerivTwoCLM) := by
    rw [energyDeriv, energyDeriv]
    ext φ
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, inner_sub_left]
    ring
  have hw_le : ‖min0DiffL2 M p₁ - min0DiffL2 M p₂‖ ≤ ‖p₁ - p₂‖ := by
    have hnorm : ‖min0DiffL2 M p₁ - min0DiffL2 M p₂‖ ≤
        ‖PeriodicSobolev.toL2 (partialDeriv 2 (p₁ - p₂).toH1)‖ := by
      let w1 := min0DiffL2 M p₁
      let w2 := min0DiffL2 M p₂
      let d12 := PeriodicSobolev.toL2 (partialDeriv 2 (p₁ - p₂).toH1)
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← integral_sq_L2, ← integral_sq_L2]
      refine integral_mono_ae
        ((integrable_mul_memLp (Lp.memLp (w1 - w2)) (Lp.memLp (w1 - w2))).congr
          (Eventually.of_forall fun x ↦ by dsimp only [w1, w2]; simp only [sq]))
        ((integrable_mul_memLp (Lp.memLp d12) (Lp.memLp d12)).congr
          (Eventually.of_forall fun x ↦ by dsimp only [d12]; simp only [sq])) ?_
      have hd_ae : d12 =ᵐ[torusMeasure]
          fun x ↦ (partialDeriv 2 p₁.toH1).val x - (partialDeriv 2 p₂.toH1).val x := by
        dsimp only [d12]; rw [PeriodicSobolev.toL2_apply, ZeroMeanH1Dot.toH1_sub, map_sub]
        exact Lp.coeFn_sub (partialDeriv 2 p₁.toH1).val (partialDeriv 2 p₂.toH1).val
      filter_upwards [Lp.coeFn_sub w1 w2,
        MemLp.coeFn_toLp (memLp_min0_sub_partialDeriv M p₁),
        MemLp.coeFn_toLp (memLp_min0_sub_partialDeriv M p₂), hd_ae] with x hsub hw1 hw2 hd
      have h1 : w1 x = min0 (M x - (partialDeriv 2 p₁.toH1).val x) := hw1
      have h2 : w2 x = min0 (M x - (partialDeriv 2 p₂.toH1).val x) := hw2
      rw [hsub, Pi.sub_apply, h1, h2, hd, ← sq_abs, ← sq_abs (_ - _)]
      have hlip := lipschitzWith_min0.dist_le_mul (M x - (partialDeriv 2 p₁.toH1).val x)
        (M x - (partialDeriv 2 p₂.toH1).val x)
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip
      have heq : (M x - (partialDeriv 2 p₁.toH1).val x) -
          (M x - (partialDeriv 2 p₂.toH1).val x) =
          -((partialDeriv 2 p₁.toH1).val x - (partialDeriv 2 p₂.toH1).val x) := by ring
      rw [heq, abs_neg] at hlip
      exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
    exact hnorm.trans (norm_partialDeriv_toL2_le 2 (p₁ - p₂))
  have hclm_le : ‖partialDerivTwoCLM‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hterm2 : ‖(1 / 2 : ℝ) • ((innerSL ℝ (min0DiffL2 M p₁ - min0DiffL2 M p₂)).comp
      partialDerivTwoCLM)‖ ≤ (1 / 2 : ℝ) * ‖p₁ - p₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ‖(innerSL ℝ (min0DiffL2 M p₁ - min0DiffL2 M p₂)).comp partialDerivTwoCLM‖
        ≤ ‖innerSL ℝ (min0DiffL2 M p₁ - min0DiffL2 M p₂)‖ * ‖partialDerivTwoCLM‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖min0DiffL2 M p₁ - min0DiffL2 M p₂‖ * 1 := by
          rw [innerSL_apply_norm]
          exact mul_le_mul_of_nonneg_left hclm_le (norm_nonneg _)
      _ ≤ ‖p₁ - p₂‖ := by simpa only [mul_one] using hw_le
  rw [hdiff]
  calc ‖innerSL ℝ (p₁ - p₂) + (1 / 2 : ℝ) •
          ((innerSL ℝ (min0DiffL2 M p₁ - min0DiffL2 M p₂)).comp partialDerivTwoCLM)‖
      ≤ ‖innerSL ℝ (p₁ - p₂)‖ + ‖(1 / 2 : ℝ) •
          ((innerSL ℝ (min0DiffL2 M p₁ - min0DiffL2 M p₂)).comp partialDerivTwoCLM)‖ :=
        norm_add_le _ _
    _ ≤ ‖p₁ - p₂‖ + (1 / 2 : ℝ) * ‖p₁ - p₂‖ := by rw [innerSL_apply_norm]; gcongr
    _ = (3 / 2 : ℝ) * ‖p₁ - p₂‖ := by ring

private lemma hasDerivAt_energy_along (M : L2Torus) (PV_e : HMinus1) (p h : ZeroMeanH1Dot)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ energy M PV_e (p + s • h)) (energyDeriv M PV_e (p + t • h) h) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ energy M PV_e ((p + t • h) + s • h))
      (energyDeriv M PV_e (p + t • h) h) (t - t) := by
    simpa only [sub_self] using hasDerivAt_energy M PV_e (p + t • h) h
  have hshift : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hcomp := HasDerivAt.comp (h := fun s : ℝ ↦ s - t) t h0 hshift
  have hfun : (fun s : ℝ ↦ energy M PV_e ((p + t • h) + (s - t) • h)) =
      fun s : ℝ ↦ energy M PV_e (p + s • h) := by
    ext s; congr 1; module
  rw [← hfun]
  convert hcomp using 1
  · rfl
  · exact (mul_one (energyDeriv M PV_e (p + t • h) h)).symm

/-- Fréchet differentiability of `energy M PV_e` at every `p ∈ mathring{H}¹`, with Fréchet
derivative `energyDeriv M PV_e p`. -/
theorem hasFDerivAt_energy (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    HasFDerivAt (energy M PV_e) (energyDeriv M PV_e p) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hquad : ∀ h : ZeroMeanH1Dot,
      ‖energy M PV_e (p + h) - energy M PV_e p - energyDeriv M PV_e p h‖ ≤
        (3 / 2 : ℝ) * ‖h‖ ^ 2 := fun h ↦ by
    let g : ℝ → ℝ := fun t ↦ energy M PV_e (p + t • h) - t * energyDeriv M PV_e p h
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g (energyDeriv M PV_e (p + t • h) h - energyDeriv M PV_e p h)
          (Set.Icc (0 : ℝ) 1) t := fun t _ ↦ by
      have ht : HasDerivAt (fun s : ℝ ↦ s * energyDeriv M PV_e p h)
          (energyDeriv M PV_e p h) t := by
        simpa using (hasDerivAt_id t).mul_const (energyDeriv M PV_e p h)
      exact ((hasDerivAt_energy_along M PV_e p h t).sub ht).hasDerivWithinAt
    have hg_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖energyDeriv M PV_e (p + t • h) h - energyDeriv M PV_e p h‖ ≤
          (3 / 2 : ℝ) * ‖h‖ ^ 2 := fun t ht ↦ by
      rw [Real.norm_eq_abs, ← sub_apply]
      calc |(energyDeriv M PV_e (p + t • h) - energyDeriv M PV_e p) h|
          ≤ ‖energyDeriv M PV_e (p + t • h) - energyDeriv M PV_e p‖ * ‖h‖ :=
            (energyDeriv M PV_e (p + t • h) - energyDeriv M PV_e p).le_opNorm h
        _ ≤ ((3 / 2 : ℝ) * ‖(p + t • h) - p‖) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (norm_energyDeriv_sub_le M PV_e (p + t • h) p)
              (norm_nonneg _)
        _ = (3 / 2 : ℝ) * (|t| * ‖h‖) * ‖h‖ := by
            simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        _ ≤ (3 / 2 : ℝ) * (1 * ‖h‖) * ‖h‖ := by
            have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
            gcongr
        _ = (3 / 2 : ℝ) * ‖h‖ ^ 2 := by ring
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      hg_deriv hg_bd (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
    have hdiff_eq : g 1 - g 0 =
        energy M PV_e (p + h) - energy M PV_e p - energyDeriv M PV_e p h := by
      simp only [g, one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero]; ring
    simpa [hdiff_eq] using hmvt
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ZeroMeanH1Dot) (by positivity : 0 < (2 / 3 : ℝ) * c)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  refine (hquad h).trans ?_
  have h1 : (3 / 2 : ℝ) * ‖h‖ ≤ c := by linarith
  calc (3 / 2 : ℝ) * ‖h‖ ^ 2 = ((3 / 2 : ℝ) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Exact Fréchet derivative equality `fderiv ℝ (energy M PV_e) p = energyDeriv M PV_e p`. -/
theorem fderiv_energy (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    fderiv ℝ (energy M PV_e) p = energyDeriv M PV_e p :=
  (hasFDerivAt_energy M PV_e p).fderiv

/-- `energy M PV_e` is Fréchet differentiable everywhere on `mathring{H}¹`. -/
theorem differentiable_energy (M : L2Torus) (PV_e : HMinus1) :
    Differentiable ℝ (energy M PV_e) := fun p ↦
  (hasFDerivAt_energy M PV_e p).differentiableAt

/-! ### 4. Near-Minimizer Norm Bound and Variational Equivalence -/

/-- Near-minimizer norm estimate: at a global minimizer `pStar` of `energy M PV_e`,
`‖p - pStar‖ ^ 2 ≤ 4 * (energy M PV_e p - energy M PV_e pStar)` for all `p ∈ mathring{H}¹`. -/
theorem norm_sub_sq_le_four_mul_energy_sub (M : L2Torus) (PV_e : HMinus1) {pStar : ZeroMeanH1Dot}
    (hpStar : ∀ q : ZeroMeanH1Dot, energy M PV_e pStar ≤ energy M PV_e q) (p : ZeroMeanH1Dot) :
    ‖p - pStar‖ ^ 2 ≤ 4 * (energy M PV_e p - energy M PV_e pStar) := by
  have hmin : IsLocalMin (energy M PV_e) pStar :=
    Filter.Eventually.of_forall fun q ↦ hpStar q
  have hzero : fderiv ℝ (energy M PV_e) pStar = 0 := hmin.fderiv_eq_zero
  have hfo := (strongConvexOn_univ_iff_firstOrder (differentiable_energy M PV_e)).1
    (strongConvexOn_energy M PV_e) pStar p
  rw [hzero, zero_apply, add_zero, norm_sub_rev] at hfo
  linarith

/-- At a global minimizer `pStar`, `energy M PV_e pStar` equals
`sInf (Set.range (energy M PV_e))`. -/
theorem energy_min_eq_sInf (M : L2Torus) (PV_e : HMinus1) {pStar : ZeroMeanH1Dot}
    (hpStar : ∀ q : ZeroMeanH1Dot, energy M PV_e pStar ≤ energy M PV_e q) :
    energy M PV_e pStar = sInf (Set.range (energy M PV_e)) :=
  le_antisymm (le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr hpStar))
    (csInf_le ⟨energy M PV_e pStar, Set.forall_mem_range.mpr hpStar⟩ ⟨pStar, rfl⟩)

/-- Vanishing of the Fréchet derivative `energyDeriv M PV_e p = 0` is equivalent to the weak
solution condition `weakSolution M PV_e p`. -/
theorem energyDeriv_eq_zero_iff_weakSolution (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    energyDeriv M PV_e p = 0 ↔ weakSolution M PV_e p := by
  rw [ContinuousLinearMap.ext_iff, weakSolution_def]
  refine forall_congr' fun φ ↦ ?_
  rw [zero_apply, energyDeriv_apply]
  exact add_eq_zero_iff_eq_neg

/-- Variational equivalence: `p ∈ mathring{H}¹` is a global minimizer of `energy M PV_e` if and
only if it is an `mathring{H}¹`-weak solution of `PV_e`-and-`M` inversion. -/
theorem isGlobalMin_energy_iff_weakSolution (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    (∀ q : ZeroMeanH1Dot, energy M PV_e p ≤ energy M PV_e q) ↔ weakSolution M PV_e p := by
  rw [← energyDeriv_eq_zero_iff_weakSolution]
  constructor
  · intro hp
    have hmin : IsLocalMin (energy M PV_e) p := Filter.Eventually.of_forall hp
    rw [← fderiv_energy]
    exact hmin.fderiv_eq_zero
  · intro hzero q
    have hfo := (strongConvexOn_univ_iff_firstOrder (differentiable_energy M PV_e)).1
      (strongConvexOn_energy M PV_e) p q
    rw [fderiv_energy, hzero, zero_apply, add_zero] at hfo
    have hnn : (0 : ℝ) ≤ ((1 / 2 : ℝ) / 2) * ‖p - q‖ ^ 2 := by positivity
    linarith

end Papers.arxiv_2301_07611
