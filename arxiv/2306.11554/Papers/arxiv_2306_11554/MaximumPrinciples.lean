module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingwei Ma, Yahong Guo, Zhenqiu Zhang,
   "Radial symmetry and Liouville theorem for master equations", arXiv:2306.11554,
   https://arxiv.org/abs/2306.11554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11554.Definitions
public import Papers.arxiv_2306_11554.OperatorProperties
public import Papers.arxiv_2306_11554.KernelBounds
public import Papers.arxiv_2306_11554.ParabolicHolderBounds
public import Papers.arxiv_2306_11554.SlowIncreaseIntegrals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Maximum Principles for Antisymmetric Functions

This module formalizes Section 3 of Lingwei Ma, Yahong Guo, and Zhenqiu Zhang,
*Radial symmetry and Liouville theorem for master equations* (`arXiv:2306.11554`):

- `Papers.arxiv_2306_11554.narrowRegionPrinciple` (**Theorem 1.1, part 1**):
  narrow-region principle in bounded slabs $\{x \in \Sigma_{\nu,\lambda} \mid \lambda - l <
  \langle x, \nu \rangle < \lambda\}$ for sufficiently small $l > 0$.
- `Papers.arxiv_2306_11554.narrowRegionPrinciple_eq_zero_of_zero`
  (**Theorem 1.1, part 2**): strong zero propagation when $w \ge 0$ vanishes at
  an interior point $(x^0, t_0) \in \Omega \times \mathbb{R}$.
- `Papers.arxiv_2306_11554.narrowRegionPrinciple_eq_zero_counterexample`,
  `Papers.arxiv_2306_11554.narrowRegionPrinciple_not_pointwise_zero_everywhere`:
  counterexample showing that under the regularity assumptions of Theorem 1.1 alone (without
  continuity outside $\Omega$), $w$ need not vanish pointwise everywhere on
  $(\Sigma_{\nu,\lambda} \setminus \overline{\Omega}) \times (-\infty, t_0]$.
- `Papers.arxiv_2306_11554.maxPrincipleUnbounded` (**Theorem 1.3**):
  maximum principle for antisymmetric functions in unbounded half-spaces $\Sigma_{\nu,\lambda}
  \times \mathbb{R}$.
-/

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real Filter
open scoped Topology

public section

private lemma exists_norm_bound_of_hasCompactSupport'
    {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {f : E → F} (hcont : Continuous f) (hsupp : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖f x‖ ≤ B := by
  obtain ⟨M, hM⟩ := hsupp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact le_trans (hM x hx) (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right M 0

theorem integrableOn_marchaudLeftDeriv_of_contDiff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {η : ℝ → ℝ} (hη_diff : ContDiff ℝ (↑(⊤ : ℕ∞)) η) (hη_supp : HasCompactSupport η) (t : ℝ) :
    IntegrableOn (fun τ : ℝ ↦ (η t - η τ) / (t - τ) ^ (1 + s)) (Set.Iio t) := by
  obtain ⟨B₀, hB₀_nonneg, hB₀⟩ :=
    exists_norm_bound_of_hasCompactSupport' hη_diff.continuous hη_supp
  obtain ⟨B₁, hB₁_nonneg, hB₁⟩ :=
    exists_norm_bound_of_hasCompactSupport'
      (hη_diff.continuous_deriv (WithTop.coe_le_coe.mpr le_top)) hη_supp.deriv
  have hM₀' : ∀ τ : ℝ, |η τ| ≤ B₀ := fun τ ↦ by simpa [Real.norm_eq_abs] using hB₀ τ
  have hM₁' : ∀ τ : ℝ, |deriv η τ| ≤ B₁ := fun τ ↦ by simpa [Real.norm_eq_abs] using hB₁ τ
  have hmp_sub : MeasurePreserving (fun τ : ℝ ↦ t - τ) volume volume :=
    Measure.measurePreserving_sub_left volume t
  have hemb_sub : MeasurableEmbedding (fun τ : ℝ ↦ t - τ) :=
    (Homeomorph.subLeft t).measurableEmbedding
  have hmeas_int : AEStronglyMeasurable
      (fun τ : ℝ ↦ (η t - η τ) / (t - τ) ^ (1 + s)) volume :=
    ((measurable_const.sub hη_diff.continuous.measurable).div
      ((measurable_const.sub measurable_id).pow_const _)).aestronglyMeasurable
  have hint_near : IntegrableOn (fun τ : ℝ ↦ B₁ * (t - τ) ^ (-s)) (Set.Ioo (t - 1) t) := by
    have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (t - 1) t := by
      ext τ; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    rw [← hpre]
    exact (hmp_sub.integrableOn_comp_preimage hemb_sub).mpr
      (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul B₁)
  have hint_far : IntegrableOn (fun τ : ℝ ↦ 2 * B₀ * (t - τ) ^ (-1 - s)) (Set.Iic (t - 1)) := by
    have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (t - 1) := by
      ext τ; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    rw [← hpre]
    exact (hmp_sub.integrableOn_comp_preimage hemb_sub).mpr
      (((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).congr_set_ae
        Ioi_ae_eq_Ici.symm).const_mul (2 * B₀))
  have hdom_near : IntegrableOn (fun τ : ℝ ↦ (η t - η τ) / (t - τ) ^ (1 + s))
      (Set.Ioo (t - 1) t) := by
    refine hint_near.mono' hmeas_int.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hdt : 0 < t - τ := sub_pos.mpr hτ.2
    have hmvt : |η t - η τ| ≤ B₁ * |t - τ| := by
      simpa [Real.dist_eq] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ hη_diff.differentiable (by simp) z) (fun z _ ↦ hM₁' z) (convex_Icc τ t)
        (Set.left_mem_Icc.mpr hτ.2.le) (Set.right_mem_Icc.mpr hτ.2.le)
    rw [abs_of_pos hdt] at hmvt
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hdt _)]
    calc |η t - η τ| / (t - τ) ^ (1 + s)
        ≤ (B₁ * (t - τ)) / (t - τ) ^ (1 + s) :=
          div_le_div_of_nonneg_right hmvt (Real.rpow_pos_of_pos hdt _).le
      _ = B₁ * (t - τ) ^ (-s) := by
          have hpow : (t - τ) ^ (1 + s) = (t - τ) * (t - τ) ^ s := by
            rw [Real.rpow_add hdt, Real.rpow_one]
          rw [hpow, Real.rpow_neg hdt.le]
          field_simp
  have hdom_far : IntegrableOn (fun τ : ℝ ↦ (η t - η τ) / (t - τ) ^ (1 + s))
      (Set.Iic (t - 1)) := by
    refine hint_far.mono' hmeas_int.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with τ hτ
    simp only [Set.mem_Iic] at hτ
    have hdt : 0 < t - τ := by linarith
    have hnum : |η t - η τ| ≤ 2 * B₀ := by
      calc |η t - η τ| ≤ |η t| + |η τ| := abs_sub _ _
        _ ≤ B₀ + B₀ := add_le_add (hM₀' t) (hM₀' τ)
        _ = 2 * B₀ := by ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hdt _)]
    calc |η t - η τ| / (t - τ) ^ (1 + s)
        ≤ (2 * B₀) / (t - τ) ^ (1 + s) :=
          div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hdt _).le
      _ = 2 * B₀ * (t - τ) ^ (-1 - s) := by
          have hexp : (-1 - s : ℝ) = -(1 + s) := by ring
          rw [hexp, Real.rpow_neg hdt.le, div_eq_mul_inv]
  have hsplit : Set.Iio t = Set.Iic (t - 1) ∪ Set.Ioo (t - 1) t := by
    ext τ; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
    constructor
    · intro h
      by_cases h1 : τ ≤ t - 1
      · exact Or.inl h1
      · exact Or.inr ⟨by linarith, h⟩
    · rintro (h | ⟨_, h⟩) <;> linarith
  rw [hsplit]
  exact hdom_far.union hdom_near

/-- Space-time integrability of the nonlocal fractional heat integrand
$(\varphi(x,t) - \varphi(y,\tau)) K_{n,s}(x,t;y,\tau)$ for any compactly supported $C^2$
test function $\varphi$. -/
theorem integrableOn_fractionalHeatIntegrand_of_contDiff {n : ℕ} {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφ_diff : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (∀ τ ∈ Set.Iio t, Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ)) ∧
    IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
      (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ) (Set.Iio t) := by
  obtain ⟨B₀, hB₀_nonneg, hB₀⟩ :=
    exists_norm_bound_of_hasCompactSupport' hφ_diff.continuous hφ_supp
  obtain ⟨B₁, hB₁_nonneg, hB₁⟩ :=
    exists_norm_bound_of_hasCompactSupport'
      (hφ_diff.continuous_fderiv (by norm_num)) (hφ_supp.fderiv ℝ)
  obtain ⟨B₂, hB₂_nonneg, hB₂⟩ :=
    exists_norm_bound_of_hasCompactSupport'
      ((hφ_diff.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero)
      ((hφ_supp.fderiv ℝ).fderiv ℝ)
  have hslice : ∀ τ ∈ Set.Iio t, Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ) := by
    intro τ hτ
    have hdt : 0 < t - τ := sub_pos.mpr hτ
    have ha4 : 0 < 1 / (4 * (t - τ)) := by positivity
    have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (2 * B₀ / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2)) :=
      (integrable_gaussian_euclidean n ha4 x).const_mul _
    simp_rw [fractionalHeatKernel_def, div_eq_mul_inv]
    refine hdom.mono' (((aestronglyMeasurable_const.sub
      (hφ_diff.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).mul
      ((Real.measurable_exp.comp
        (((measurable_const.sub measurable_id).norm.pow_const 2).neg.mul
          (measurable_const (a := (4 * (t - τ))⁻¹)))).mul_const
        ((t - τ) ^ ((n : ℝ) / 2 + 1 + s))⁻¹).aestronglyMeasurable)) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr (Real.rpow_pos_of_pos hdt _)))]
    have hnum : |φ x t - φ y τ| ≤ 2 * B₀ := by
      calc |φ x t - φ y τ| ≤ |Function.uncurry φ (x, t)| + |Function.uncurry φ (y, τ)| :=
            abs_sub _ _
        _ ≤ B₀ + B₀ := add_le_add (hB₀ (x, t)) (hB₀ (y, τ))
        _ = 2 * B₀ := by ring
    calc |φ x t - φ y τ| * (Real.exp (-‖x - y‖ ^ 2 * (4 * (t - τ))⁻¹) *
            ((t - τ) ^ ((n : ℝ) / 2 + 1 + s))⁻¹)
        ≤ (2 * B₀) * (Real.exp (-‖x - y‖ ^ 2 * (4 * (t - τ))⁻¹) *
            ((t - τ) ^ ((n : ℝ) / 2 + 1 + s))⁻¹) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (2 * B₀ / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
            Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) := by
          simp only [div_eq_mul_inv]; ring_nf
  refine ⟨hslice, ?_⟩
  have hspatial_near : ∀ τ ∈ Set.Ioo (t - 1) t,
      |∫ y : EuclideanSpace ℝ (Fin n),
        (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ| ≤
      ((4 * Real.pi) ^ ((n : ℝ) / 2) * B₁ + 8 * (8 * Real.pi) ^ ((n : ℝ) / 2) * B₂) *
        (t - τ) ^ (-s) := by
    intro τ hτ
    have hdt : 0 < t - τ := sub_pos.mpr hτ.2
    have hdt_lt : t - τ < 1 := by linarith [hτ.1]
    rw [spatialIntegral_symm_shift s x t τ (hslice τ hτ.2)]
    have ha4 : 0 < 1 / (4 * (t - τ)) := by positivity
    have hgauss4 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        (|φ x t - φ x τ| / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (t - τ))) * ‖z‖ ^ 2)) := by
      simpa using (integrable_gaussian_euclidean n ha4 0).const_mul _
    have hgauss8 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        (8 * B₂ / (t - τ) ^ ((n : ℝ) / 2 + s)) *
          Real.exp (-(1 / (8 * (t - τ))) * ‖z‖ ^ 2)) := by
      simpa using
        (integrable_gaussian_euclidean n (by positivity : 0 < 1 / (8 * (t - τ))) 0).const_mul _
    have hmeas_z : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          ((φ x t - φ x τ) + (1 / 2 : ℝ) * (2 * φ x τ - φ (x - z) τ - φ (x + z) τ)) *
            (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))) volume := by
      have hc : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦
          ((φ x t - φ x τ) + (1 / 2 : ℝ) * (2 * φ x τ - φ (x - z) τ - φ (x + z) τ)) *
            (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))) := by
        have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ φ (x - z) τ) :=
          hφ_diff.continuous.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
        have h2 : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ φ (x + z) τ) :=
          hφ_diff.continuous.comp ((continuous_const.add continuous_id).prodMk continuous_const)
        fun_prop
      exact hc.aestronglyMeasurable
    have hpt_z : ∀ z : EuclideanSpace ℝ (Fin n),
        ‖((φ x t - φ x τ) + (1 / 2 : ℝ) * (2 * φ x τ - φ (x - z) τ - φ (x + z) τ)) *
          (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))‖ ≤
        (|φ x t - φ x τ| / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (t - τ))) * ‖z‖ ^ 2) +
        (8 * B₂ / (t - τ) ^ ((n : ℝ) / 2 + s)) *
          Real.exp (-(1 / (8 * (t - τ))) * ‖z‖ ^ 2) := by
      intro z
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hdt _))]
      have h2nd : |2 * φ x τ - φ (x - z) τ - φ (x + z) τ| ≤ 2 * B₂ * ‖z‖ ^ 2 := by
        let g : ℝ → ℝ := fun u ↦
          Function.uncurry φ (x + u • z, τ) + Function.uncurry φ (x - u • z, τ)
        have hg_diff : Differentiable ℝ g := by
          intro u
          have hd1 : DifferentiableAt ℝ (fun v : ℝ ↦ (x + v • z, τ)) u :=
            ((differentiableAt_const x).add (differentiableAt_id.smul_const z)).prodMk
              (differentiableAt_const τ)
          have hd2 : DifferentiableAt ℝ (fun v : ℝ ↦ (x - v • z, τ)) u :=
            ((differentiableAt_const x).sub (differentiableAt_id.smul_const z)).prodMk
              (differentiableAt_const τ)
          exact ((hφ_diff.differentiable (by norm_num) _).comp u hd1).add
            ((hφ_diff.differentiable (by norm_num) _).comp u hd2)
        have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖deriv g u‖ ≤ 2 * B₂ * ‖z‖ ^ 2 := by
          intro u hu
          have hd1 : HasDerivAt (fun v : ℝ ↦ (x + v • z, τ)) (z, (0 : ℝ)) u := by
            have h1 : HasDerivAt (fun v : ℝ ↦ x + v • z) z u := by
              simpa only [id_eq, one_smul] using ((hasDerivAt_id u).smul_const z).const_add x
            exact h1.prodMk (hasDerivAt_const u τ)
          have hd2 : HasDerivAt (fun v : ℝ ↦ (x - v • z, τ)) (-z, (0 : ℝ)) u := by
            have hsub : HasDerivAt (fun v : ℝ ↦ x - v • z) (-z) u := by
              simpa only [id_eq, one_smul] using ((hasDerivAt_id u).smul_const z).const_sub x
            exact hsub.prodMk (hasDerivAt_const u τ)
          have hφ1 := ((hφ_diff.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt u hd1
          have hφ2 := ((hφ_diff.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt u hd2
          have hg_u : deriv g u =
              (fderiv ℝ (Function.uncurry φ) (x + u • z, τ) -
                fderiv ℝ (Function.uncurry φ) (x - u • z, τ)) (z, (0 : ℝ)) := by
            have hg_eq : g = (Function.uncurry φ ∘ fun v ↦ (x + v • z, τ)) +
                (Function.uncurry φ ∘ fun v ↦ (x - v • z, τ)) := rfl
            have hneg_v : (-z, (0 : ℝ)) = -((z, (0 : ℝ)) : EuclideanSpace ℝ (Fin n) × ℝ) := by
              ext <;> simp
            rw [hg_eq, (hφ1.add hφ2).deriv, sub_apply, hneg_v, map_neg]
            ring
          rw [hg_u]
          have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
            (fun p _ ↦ (hφ_diff.fderiv_right (by norm_num)).differentiable one_ne_zero p)
            (fun p _ ↦ hB₂ p) convex_univ
            (Set.mem_univ (x - u • z, τ)) (Set.mem_univ (x + u • z, τ))
          have hdist_p : ‖(x + u • z, τ) - (x - u • z, τ)‖ ≤ 2 * ‖z‖ := by
            have heq : (x + u • z, τ) - (x - u • z, τ) = ((2 * u) • z, (0 : ℝ)) := by
              refine Prod.ext ?_ (sub_self τ)
              simp; module
            rw [heq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
              Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg hu.1]
            nlinarith [norm_nonneg z, hu.2]
          have hnorm_v : ‖(z, (0 : ℝ))‖ = ‖z‖ := by
            rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
          calc ‖(fderiv ℝ (Function.uncurry φ) (x + u • z, τ) -
                  fderiv ℝ (Function.uncurry φ) (x - u • z, τ)) (z, (0 : ℝ))‖
              ≤ ‖fderiv ℝ (Function.uncurry φ) (x + u • z, τ) -
                  fderiv ℝ (Function.uncurry φ) (x - u • z, τ)‖ * ‖(z, (0 : ℝ))‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (B₂ * ‖(x + u • z, τ) - (x - u • z, τ)‖) * ‖z‖ := by
                rw [hnorm_v]
                exact mul_le_mul_of_nonneg_right hlip (norm_nonneg z)
            _ ≤ (B₂ * (2 * ‖z‖)) * ‖z‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdist_p hB₂_nonneg) (norm_nonneg z)
            _ = 2 * B₂ * ‖z‖ ^ 2 := by ring
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
          (fun u _ ↦ hg_diff u) hg_deriv (convex_Icc 0 1)
          (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
        have hdiff_eq : g 1 - g 0 = -(2 * φ x τ - φ (x - z) τ - φ (x + z) τ) := by
          simp only [g, one_smul, zero_smul, add_zero, sub_zero, Function.uncurry_apply_pair]
          ring
        rw [hdiff_eq, Real.norm_eq_abs, abs_neg, Real.norm_eq_abs,
          show (1 - 0 : ℝ) = 1 by ring, abs_one, mul_one] at hmvt
        exact hmvt
      have hquad : (‖z‖ ^ 2 / (8 * (t - τ))) * Real.exp (-(‖z‖ ^ 2 / (8 * (t - τ)))) ≤ 1 := by
        set a : ℝ := ‖z‖ ^ 2 / (8 * (t - τ))
        have ha1 : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
        calc a * Real.exp (-a) ≤ Real.exp a * Real.exp (-a) :=
              mul_le_mul_of_nonneg_right ha1 (Real.exp_pos _).le
          _ = Real.exp (a + -a) := (Real.exp_add a (-a)).symm
          _ = 1 := by simp
      have hexp_split : Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) =
          Real.exp (-‖z‖ ^ 2 / (8 * (t - τ))) * Real.exp (-(1 / (8 * (t - τ))) * ‖z‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; field_simp [hdt.ne']; ring
      have hterm2 : (1 / 2 : ℝ) * |2 * φ x τ - φ (x - z) τ - φ (x + z) τ| *
          (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) ≤
          (8 * B₂ / (t - τ) ^ ((n : ℝ) / 2 + s)) *
            Real.exp (-(1 / (8 * (t - τ))) * ‖z‖ ^ 2) := by
        rw [hexp_split]
        have hpow_dt : (t - τ) ^ ((n : ℝ) / 2 + 1 + s) =
            (t - τ) * (t - τ) ^ ((n : ℝ) / 2 + s) := by
          rw [show (n : ℝ) / 2 + 1 + s = 1 + ((n : ℝ) / 2 + s) by ring,
            Real.rpow_add hdt, Real.rpow_one]
        rw [hpow_dt]
        have h1 : (1 / 2 : ℝ) * |2 * φ x τ - φ (x - z) τ - φ (x + z) τ| ≤
            8 * B₂ * (t - τ) * (‖z‖ ^ 2 / (8 * (t - τ))) := by
          have heq : 8 * B₂ * (t - τ) * (‖z‖ ^ 2 / (8 * (t - τ))) = B₂ * ‖z‖ ^ 2 := by
            field_simp [hdt.ne']
          linarith
        have h2 : (8 * B₂ * (t - τ) * (‖z‖ ^ 2 / (8 * (t - τ)))) *
            Real.exp (-‖z‖ ^ 2 / (8 * (t - τ))) ≤ 8 * B₂ * (t - τ) * 1 := by
          calc (8 * B₂ * (t - τ) * (‖z‖ ^ 2 / (8 * (t - τ)))) *
                Real.exp (-‖z‖ ^ 2 / (8 * (t - τ)))
              = (8 * B₂ * (t - τ)) *
                  ((‖z‖ ^ 2 / (8 * (t - τ))) * Real.exp (-(‖z‖ ^ 2 / (8 * (t - τ))))) := by
                rw [neg_div]; ring
            _ ≤ (8 * B₂ * (t - τ)) * 1 :=
                mul_le_mul_of_nonneg_left hquad (by positivity)
        have hne1 : t - τ ≠ 0 := hdt.ne'
        have hne2 : (t - τ) ^ ((n : ℝ) / 2 + s) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
        calc (1 / 2 : ℝ) * |2 * φ x τ - φ (x - z) τ - φ (x + z) τ| *
              (Real.exp (-‖z‖ ^ 2 / (8 * (t - τ))) *
                Real.exp (-(1 / (8 * (t - τ))) * ‖z‖ ^ 2) /
                ((t - τ) * (t - τ) ^ ((n : ℝ) / 2 + s)))
            ≤ (8 * B₂ * (t - τ) * (‖z‖ ^ 2 / (8 * (t - τ)))) *
              (Real.exp (-‖z‖ ^ 2 / (8 * (t - τ))) *
                Real.exp (-(1 / (8 * (t - τ))) * ‖z‖ ^ 2) /
                ((t - τ) * (t - τ) ^ ((n : ℝ) / 2 + s))) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ((8 * B₂ * (t - τ) * (‖z‖ ^ 2 / (8 * (t - τ)))) *
                Real.exp (-‖z‖ ^ 2 / (8 * (t - τ)))) *
                (Real.exp (-(1 / (8 * (t - τ))) * ‖z‖ ^ 2) /
                ((t - τ) * (t - τ) ^ ((n : ℝ) / 2 + s))) := by ring
          _ ≤ (8 * B₂ * (t - τ) * 1) *
                (Real.exp (-(1 / (8 * (t - τ))) * ‖z‖ ^ 2) /
                ((t - τ) * (t - τ) ^ ((n : ℝ) / 2 + s))) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (8 * B₂ / (t - τ) ^ ((n : ℝ) / 2 + s)) *
                Real.exp (-(1 / (8 * (t - τ))) * ‖z‖ ^ 2) := by
              field_simp
      have hexp4 : -‖z‖ ^ 2 / (4 * (t - τ)) = -(1 / (4 * (t - τ))) * ‖z‖ ^ 2 := by ring
      calc |(φ x t - φ x τ) + (1 / 2 : ℝ) * (2 * φ x τ - φ (x - z) τ - φ (x + z) τ)| *
            (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))
          ≤ (|φ x t - φ x τ| + (1 / 2 : ℝ) * |2 * φ x τ - φ (x - z) τ - φ (x + z) τ|) *
              (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc |(φ x t - φ x τ) + (1 / 2 : ℝ) * (2 * φ x τ - φ (x - z) τ - φ (x + z) τ)|
                ≤ |φ x t - φ x τ| +
                    |(1 / 2 : ℝ) * (2 * φ x τ - φ (x - z) τ - φ (x + z) τ)| := abs_add_le _ _
              _ = |φ x t - φ x τ| +
                    (1 / 2 : ℝ) * |2 * φ x τ - φ (x - z) τ - φ (x + z) τ| := by
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ = |φ x t - φ x τ| *
              (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) +
            (1 / 2 : ℝ) * |2 * φ x τ - φ (x - z) τ - φ (x + z) τ| *
              (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) := by ring
        _ ≤ (|φ x t - φ x τ| / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
              Real.exp (-(1 / (4 * (t - τ))) * ‖z‖ ^ 2) +
            (8 * B₂ / (t - τ) ^ ((n : ℝ) / 2 + s)) *
              Real.exp (-(1 / (8 * (t - τ))) * ‖z‖ ^ 2) := by
            refine add_le_add (le_of_eq (by rw [hexp4]; ring)) hterm2
    have hdom_z : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
        ((φ x t - φ x τ) + (1 / 2 : ℝ) * (2 * φ x τ - φ (x - z) τ - φ (x + z) τ)) *
          (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))) :=
      (hgauss4.add hgauss8).mono' hmeas_z (Filter.Eventually.of_forall hpt_z)
    have htime_lip : |φ x t - φ x τ| ≤ B₁ * (t - τ) := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun p _ ↦ hφ_diff.differentiable (by norm_num) p) (fun p _ ↦ hB₁ p)
        convex_univ (Set.mem_univ (x, τ)) (Set.mem_univ (x, t))
      have hdist_t : ‖(x, t) - (x, τ)‖ = t - τ := by
        have heq : (x, t) - (x, τ) = ((0 : EuclideanSpace ℝ (Fin n)), t - τ) := by
          ext <;> simp
        rw [heq, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos hdt,
          max_eq_right hdt.le]
      rw [Real.norm_eq_abs, hdist_t] at hmvt
      exact hmvt
    have hg4_val : (∫ z : EuclideanSpace ℝ (Fin n),
        (|φ x t - φ x τ| / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (t - τ))) * ‖z‖ ^ 2)) =
        (|φ x t - φ x τ| / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          ((4 * Real.pi) * (t - τ)) ^ ((n : ℝ) / 2) := by
      rw [integral_const_mul]
      have h0 := integral_gaussian_euclidean n ha4 (0 : EuclideanSpace ℝ (Fin n))
      simp only [zero_sub, norm_neg] at h0
      rw [h0]
      have hpi4 : Real.pi / (1 / (4 * (t - τ))) = (4 * Real.pi) * (t - τ) := by field_simp
      rw [hpi4]
    have hg8_val : (∫ z : EuclideanSpace ℝ (Fin n),
        (8 * B₂ / (t - τ) ^ ((n : ℝ) / 2 + s)) *
          Real.exp (-(1 / (8 * (t - τ))) * ‖z‖ ^ 2)) =
        (8 * B₂ / (t - τ) ^ ((n : ℝ) / 2 + s)) *
          ((8 * Real.pi) * (t - τ)) ^ ((n : ℝ) / 2) := by
      rw [integral_const_mul]
      have h0 := integral_gaussian_euclidean n
        (by positivity : 0 < 1 / (8 * (t - τ))) (0 : EuclideanSpace ℝ (Fin n))
      simp only [zero_sub, norm_neg] at h0
      rw [h0]
      have hpi8 : Real.pi / (1 / (8 * (t - τ))) = (8 * Real.pi) * (t - τ) := by field_simp
      rw [hpi8]
    calc |∫ z : EuclideanSpace ℝ (Fin n),
            ((φ x t - φ x τ) + (1 / 2 : ℝ) * (2 * φ x τ - φ (x - z) τ - φ (x + z) τ)) *
              (Real.exp (-‖z‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))|
        ≤ ∫ z : EuclideanSpace ℝ (Fin n),
            ((|φ x t - φ x τ| / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
                Real.exp (-(1 / (4 * (t - τ))) * ‖z‖ ^ 2) +
              (8 * B₂ / (t - τ) ^ ((n : ℝ) / 2 + s)) *
                Real.exp (-(1 / (8 * (t - τ))) * ‖z‖ ^ 2)) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (hgauss4.add hgauss8)
            (Filter.Eventually.of_forall hpt_z)
      _ = (|φ x t - φ x τ| / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
              ((4 * Real.pi) * (t - τ)) ^ ((n : ℝ) / 2) +
            (8 * B₂ / (t - τ) ^ ((n : ℝ) / 2 + s)) *
              ((8 * Real.pi) * (t - τ)) ^ ((n : ℝ) / 2) := by
          rw [integral_add hgauss4 hgauss8, hg4_val, hg8_val]
      _ ≤ ((4 * Real.pi) ^ ((n : ℝ) / 2) * B₁ + 8 * (8 * Real.pi) ^ ((n : ℝ) / 2) * B₂) *
            (t - τ) ^ (-s) := by
          rw [Real.mul_rpow (by positivity) hdt.le, Real.mul_rpow (by positivity) hdt.le]
          have hpow1 : (t - τ) ^ ((n : ℝ) / 2 + 1 + s) =
              (t - τ) ^ ((n : ℝ) / 2) * (t - τ) * (t - τ) ^ s := by
            rw [show (n : ℝ) / 2 + 1 + s = ((n : ℝ) / 2 + 1) + s by ring,
              Real.rpow_add hdt, Real.rpow_add hdt, Real.rpow_one]
          have hpow2 : (t - τ) ^ ((n : ℝ) / 2 + s) =
              (t - τ) ^ ((n : ℝ) / 2) * (t - τ) ^ s := by
            rw [Real.rpow_add hdt]
          rw [hpow1, hpow2, Real.rpow_neg hdt.le]
          have hne1 : (t - τ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
          have hne2 : (t - τ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
          have hne3 : t - τ ≠ 0 := hdt.ne'
          have ht1 : (|φ x t - φ x τ| / ((t - τ) ^ ((n : ℝ) / 2) * (t - τ) * (t - τ) ^ s)) *
                ((4 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ ((n : ℝ) / 2)) ≤
              (4 * Real.pi) ^ ((n : ℝ) / 2) * B₁ * ((t - τ) ^ s)⁻¹ := by
            have heq : (|φ x t - φ x τ| / ((t - τ) ^ ((n : ℝ) / 2) * (t - τ) * (t - τ) ^ s)) *
                  ((4 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ ((n : ℝ) / 2)) =
                (4 * Real.pi) ^ ((n : ℝ) / 2) * (|φ x t - φ x τ| / (t - τ)) * ((t - τ) ^ s)⁻¹ := by
              field_simp
            rw [heq]
            have hdiv : |φ x t - φ x τ| / (t - τ) ≤ B₁ := (div_le_iff₀ hdt).mpr htime_lip
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiv (by positivity)) (by positivity)
          have ht2 : (8 * B₂ / ((t - τ) ^ ((n : ℝ) / 2) * (t - τ) ^ s)) *
                ((8 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ ((n : ℝ) / 2)) =
              8 * (8 * Real.pi) ^ ((n : ℝ) / 2) * B₂ * ((t - τ) ^ s)⁻¹ := by
            field_simp
          linarith
  have hspatial_far : ∀ τ ∈ Set.Iic (t - 1),
      |∫ y : EuclideanSpace ℝ (Fin n),
        (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ| ≤
      (2 * (4 * Real.pi) ^ ((n : ℝ) / 2) * B₀) * (t - τ) ^ (-1 - s) := by
    intro τ hτ
    simp only [Set.mem_Iic] at hτ
    have hdt : 0 < t - τ := by linarith
    have ha4 : 0 < 1 / (4 * (t - τ)) := by positivity
    have hgauss_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (2 * B₀ / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2)) :=
      (integrable_gaussian_euclidean n ha4 x).const_mul _
    have habs_y : |∫ y : EuclideanSpace ℝ (Fin n),
        (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ| ≤
        ∫ y : EuclideanSpace ℝ (Fin n),
          (2 * B₀ / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
            Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hgauss_int ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (fractionalHeatKernel_pos n s x y (sub_pos.mp (by linarith)))]
      have hnum : |φ x t - φ y τ| ≤ 2 * B₀ := by
        calc |φ x t - φ y τ| ≤ |Function.uncurry φ (x, t)| + |Function.uncurry φ (y, τ)| :=
              abs_sub _ _
          _ ≤ B₀ + B₀ := add_le_add (hB₀ (x, t)) (hB₀ (y, τ))
          _ = 2 * B₀ := by ring
      simp only [fractionalHeatKernel_def]
      have hexp : -‖x - y‖ ^ 2 / (4 * (t - τ)) = -(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2 := by ring
      rw [hexp]
      calc |φ x t - φ y τ| * (Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) /
              (t - τ) ^ ((n : ℝ) / 2 + 1 + s))
          ≤ (2 * B₀) * (Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) /
              (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) :=
            mul_le_mul_of_nonneg_right hnum (div_nonneg (Real.exp_pos _).le
              (Real.rpow_pos_of_pos hdt _).le)
        _ = (2 * B₀ / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
              Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) := by ring
    rw [integral_const_mul, integral_gaussian_euclidean n ha4 x] at habs_y
    have hpi4 : Real.pi / (1 / (4 * (t - τ))) = (4 * Real.pi) * (t - τ) := by field_simp
    rw [hpi4, Real.mul_rpow (by positivity) hdt.le] at habs_y
    have hpow : (t - τ) ^ ((n : ℝ) / 2 + 1 + s) =
        (t - τ) ^ ((n : ℝ) / 2) * (t - τ) ^ (1 + s) := by
      rw [show (n : ℝ) / 2 + 1 + s = (n : ℝ) / 2 + (1 + s) by ring, Real.rpow_add hdt]
    rw [hpow] at habs_y
    rw [show (-1 - s : ℝ) = -(1 + s) by ring, Real.rpow_neg hdt.le]
    have hne1 : (t - τ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
    have hne2 : (t - τ) ^ (1 + s) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
    calc |∫ y, (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ|
        ≤ (2 * B₀ / ((t - τ) ^ ((n : ℝ) / 2) * (t - τ) ^ (1 + s))) *
            ((4 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ ((n : ℝ) / 2)) := habs_y
      _ = 2 * (4 * Real.pi) ^ ((n : ℝ) / 2) * B₀ * ((t - τ) ^ (1 + s))⁻¹ := by
          field_simp
  have hmp_sub : MeasurePreserving (fun τ : ℝ ↦ t - τ) volume volume :=
    Measure.measurePreserving_sub_left volume t
  have hemb_sub : MeasurableEmbedding (fun τ : ℝ ↦ t - τ) :=
    (Homeomorph.subLeft t).measurableEmbedding
  set K₁ : ℝ := (4 * Real.pi) ^ ((n : ℝ) / 2) * B₁ + 8 * (8 * Real.pi) ^ ((n : ℝ) / 2) * B₂
  set K₀ : ℝ := 2 * (4 * Real.pi) ^ ((n : ℝ) / 2) * B₀
  have hint_near : IntegrableOn (fun τ : ℝ ↦ K₁ * (t - τ) ^ (-s)) (Set.Ioo (t - 1) t) := by
    have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (t - 1) t := by
      ext τ; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    rw [← hpre]
    exact (hmp_sub.integrableOn_comp_preimage hemb_sub).mpr
      (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul K₁)
  have hint_far : IntegrableOn (fun τ : ℝ ↦ K₀ * (t - τ) ^ (-1 - s)) (Set.Iic (t - 1)) := by
    have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (t - 1) := by
      ext τ; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    rw [← hpre]
    exact (hmp_sub.integrableOn_comp_preimage hemb_sub).mpr
      (((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).congr_set_ae
        Ioi_ae_eq_Ici.symm).const_mul K₀)
  have hmeas_t : AEStronglyMeasurable
      (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ) volume := by
    refine StronglyMeasurable.aestronglyMeasurable
      (StronglyMeasurable.integral_prod_right'
        (f := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (φ x t - φ p.2 p.1) * fractionalHeatKernel n s x t p.2 p.1) ?_)
    refine Measurable.stronglyMeasurable ?_
    have hφ_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ φ p.2 p.1) :=
      hφ_diff.continuous.measurable.comp (measurable_snd.prodMk measurable_fst)
    have hkern_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        fractionalHeatKernel n s x t p.2 p.1) := by
      simp only [fractionalHeatKernel_def]
      refine Measurable.div ?_ ?_
      · exact Real.measurable_exp.comp
          ((((measurable_const.sub measurable_snd).norm.pow_const 2).neg).div
            (measurable_const.mul (measurable_const.sub measurable_fst)))
      · exact (measurable_const.sub measurable_fst).pow_const _
    exact (measurable_const.sub hφ_meas).mul hkern_meas
  have hdom_near : IntegrableOn
      (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ) (Set.Ioo (t - 1) t) := by
    refine hint_near.mono' hmeas_t.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    simpa [Real.norm_eq_abs] using hspatial_near τ hτ
  have hdom_far : IntegrableOn
      (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ) (Set.Iic (t - 1)) := by
    refine hint_far.mono' hmeas_t.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with τ hτ
    simpa [Real.norm_eq_abs] using hspatial_far τ hτ
  have hsplit : Set.Iio t = Set.Iic (t - 1) ∪ Set.Ioo (t - 1) t := by
    ext τ; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
    constructor
    · intro h
      by_cases h1 : τ ≤ t - 1
      · exact Or.inl h1
      · exact Or.inr ⟨by linarith, h⟩
    · rintro (h | ⟨_, h⟩) <;> linarith
  rw [hsplit]
  exact hdom_far.union hdom_near

/-- Lower bound on the singular integral $\int_{-\infty}^t \int_{\Sigma_{\nu,\lambda}}
K_{n,s}(x,t;y^{\nu,\lambda},\tau)\,dy\,d\tau$ when $x \in \Sigma_{\nu,\lambda}$ lies within
distance $d > 0$ of $T_{\nu,\lambda}$. -/
theorem fractionalHeatConst_mul_reflect_integral_ge {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ c_slab : ℝ, 0 < c_slab ∧
      ∀ {ν : EuclideanSpace ℝ (Fin n)}, ‖ν‖ = 1 → ∀ (lam : ℝ)
        {x : EuclideanSpace ℝ (Fin n)}, x ∈ leftHalfSpace ν lam →
        ∀ {d : ℝ}, 0 < d → lam - inner ℝ x ν ≤ d → ∀ (t : ℝ),
        c_slab / d ^ (2 * s) ≤
          fractionalHeatConst n s *
            ∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
              fractionalHeatKernel n s x t (reflectAcross ν lam y) τ := by
  obtain ⟨c_slab, hc_pos, h_slab⟩ := integral_leftHalfSpace_rpow_ge n hs0
  set c_ns : ℝ :=
    (4 ^ s * Real.Gamma ((n : ℝ) / 2 + s)) /
      (Real.pi ^ ((n : ℝ) / 2) * |Real.Gamma (-s)|)
  have hc_ns_pos : 0 < c_ns := by
    have h1 : 0 < Real.Gamma ((n : ℝ) / 2 + s) := Real.Gamma_pos_of_pos (by positivity)
    have h2 : 0 < |Real.Gamma (-s)| := abs_gamma_neg_pos hs0 hs1
    positivity
  refine ⟨c_ns * c_slab, mul_pos hc_ns_pos hc_pos, fun {ν} hν lam {x} hxH {d} hd0 hxd t ↦ ?_⟩
  have hH_meas : MeasurableSet (leftHalfSpace ν lam) :=
    (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hprod_int : IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        fractionalHeatKernel n s x t (reflectAcross ν lam p.1) p.2)
      (leftHalfSpace ν lam ×ˢ Set.Iio t) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integrable_prod_iff']
    · refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Iio] with τ hτ
        exact integrableOn_fractionalHeatKernel_reflect s hν lam hxH hτ
      · refine (integrableOn_fractionalHeatKernel_reflect_Iio n hs0 hν lam hxH t).congr_fun
          (fun τ hτ ↦ ?_) measurableSet_Iio
        dsimp only
        refine setIntegral_congr_fun hH_meas fun y _ ↦ ?_
        exact (Real.norm_of_nonneg
          (fractionalHeatKernel_pos n s x (reflectAcross ν lam y) hτ).le).symm
    · have hrefl_cont : Continuous (reflectAcross ν lam) :=
        (isometry_reflectAcross hν lam).continuous
      have hmeas_full : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            fractionalHeatKernel n s x t (reflectAcross ν lam p.1) p.2) volume := by
        simp_rw [fractionalHeatKernel_def, div_eq_mul_inv]
        exact ((Real.measurable_exp.comp
          ((((measurable_const.sub (hrefl_cont.measurable.comp measurable_fst)).norm.pow_const
            2).neg).div
            (measurable_const.mul (measurable_const.sub measurable_snd)))).mul
          (measurable_inv.comp
            (((measurable_const (a := t)).sub
              (measurable_snd (α := EuclideanSpace ℝ (Fin n)) (β := ℝ))).pow_const
              ((n : ℝ) / 2 + 1 + s)))).aestronglyMeasurable
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hmeas_full.mono_measure Measure.restrict_le_self
  have h_fubini : (∫ τ in Set.Iio t, ∫ y in leftHalfSpace ν lam,
        fractionalHeatKernel n s x t (reflectAcross ν lam y) τ) =
      ∫ y in leftHalfSpace ν lam, ∫ τ in Set.Iio t,
        fractionalHeatKernel n s x t (reflectAcross ν lam y) τ := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod_int
    exact (integral_integral_swap hprod_int).symm
  have h_gamma : (fractionalHeatConst n s *
        ∫ y in leftHalfSpace ν lam, ∫ τ in Set.Iio t,
          fractionalHeatKernel n s x t (reflectAcross ν lam y) τ) =
      c_ns * ∫ y in leftHalfSpace ν lam,
        ‖x - reflectAcross ν lam y‖ ^ (-((n : ℝ) + 2 * s)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun hH_meas fun y hy ↦ ?_
    have hne : x ≠ reflectAcross ν lam y := by
      intro heq
      have h1 : inner ℝ y ν < lam := hy
      have h2 := congrArg (fun z ↦ inner ℝ z ν) heq
      rw [inner_reflectAcross hν] at h2
      have hx_lt : inner ℝ x ν < lam := hxH
      linarith
    exact integral_Iio_fractionalHeatKernel n hs0 hs1 hne t
  rw [h_fubini, h_gamma, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h_slab hν lam hxH hd0 hxd) hc_ns_pos.le

/-- **Theorem 1.1, Part 1 (Narrow Region Principle)**:
Let $\Omega \subset \{x \in \Sigma_{\nu,\lambda} \mid \lambda - l < \langle x, \nu \rangle <
\lambda\}$ be a bounded open narrow domain, and let
$w \in C^{2s+\epsilon, s+\epsilon}_{x,t,\mathrm{loc}}(\Omega \times \mathbb{R}) \cap
\mathcal{L}(\mathbb{R}^n \times \mathbb{R})$ be lower semicontinuous up to $\partial\Omega$ and
bounded from below on $\Omega \times \mathbb{R}$. If
$(\partial_t - \Delta)^s w(x,t) = c(x,t) w(x,t)$ in $\Omega \times \mathbb{R}$ with $c \le C_0$,
$w \ge 0$ in $(\Sigma_{\nu,\lambda} \setminus \Omega) \times \mathbb{R}$, and
$w(x^{\nu,\lambda}, t) = -w(x, t)$, then $w \ge 0$ in $\Sigma_{\nu,\lambda} \times \mathbb{R}$
whenever $l > 0$ is sufficiently small. -/
theorem narrowRegionPrinciple {n : ℕ} {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam C₀ : ℝ) :
    ∃ l₀ : ℝ, 0 < l₀ ∧
      ∀ {l : ℝ}, 0 < l → l < l₀ →
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsOpen Ω → Bornology.IsBounded Ω →
        (∀ x ∈ Ω, x ∈ leftHalfSpace ν lam ∧ lam - l < inner ℝ x ν) →
      ∀ {w c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
        IsParabolicHolderLoc n (s + ε) Ω Set.univ w →
        IsSlowlyIncreasing n s w →
        AEStronglyMeasurable (Function.uncurry w) volume →
        LowerSemicontinuousOn (Function.uncurry w) (closure Ω ×ˢ Set.univ) →
        (∃ M : ℝ, ∀ x ∈ Ω, ∀ t : ℝ, M ≤ w x t) →
        (∀ x ∈ Ω, ∀ t : ℝ, c x t ≤ C₀) →
        (∀ x ∈ Ω, ∀ t : ℝ, fractionalHeatOp n s w x t = c x t * w x t) →
        (∀ x ∈ leftHalfSpace ν lam \ Ω, ∀ t : ℝ, 0 ≤ w x t) →
        (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), w (reflectAcross ν lam x) t = -w x t) →
        ∀ x ∈ leftHalfSpace ν lam, ∀ t : ℝ, 0 ≤ w x t := by
  obtain ⟨c_slab, hc_slab_pos, h_slab⟩ :=
    fractionalHeatConst_mul_reflect_integral_ge hs0 hs1
  obtain ⟨C_cut, hC_cut0, h_cut⟩ :=
    lemma_2_1_marchaud_cutoff_bound hs0 hs1
      (contDiff_timeCutoff.of_le (WithTop.coe_le_coe.mpr le_top))
      hasCompactSupport_timeCutoff
  set C₀' : ℝ := max C₀ 0 + 1
  have hC₀'_pos : 0 < C₀' := by positivity
  set l₀ : ℝ := (2 * c_slab / C₀') ^ (1 / (2 * s))
  refine ⟨l₀, Real.rpow_pos_of_pos (by positivity) _, ?_⟩
  intro l hl0 hl_lt Ω hΩ_open hΩ_bdd hΩ_slab w c hw_loc hw_slow hw_meas hw_lsc hw_bdd
    hc_ub hw_eq hw_ext hw_anti
  by_contra hnot
  push Not at hnot
  obtain ⟨x_neg, hx_neg_H, t_neg, hw_neg⟩ := hnot
  have hx_neg_Ω : x_neg ∈ Ω := by
    by_contra hx_not
    linarith [hw_ext x_neg ⟨hx_neg_H, hx_not⟩ t_neg]
  have hw_plane : ∀ x : EuclideanSpace ℝ (Fin n), inner ℝ x ν = lam → ∀ t : ℝ, w x t = 0 := by
    intro x hx t
    have hrefl_eq : reflectAcross ν lam x = x := by
      simp [reflectAcross_def, hx]
    have hanti := hw_anti x t
    rw [hrefl_eq] at hanti
    linarith
  have hw_cl_diff : ∀ x ∈ closure Ω \ Ω, ∀ t : ℝ, 0 ≤ w x t := by
    intro x hx t
    have hcl_sub : closure Ω ⊆ {z | inner ℝ z ν ≤ lam} := by
      refine (isClosed_le (continuous_id.inner continuous_const)
        continuous_const).closure_subset_iff.mpr ?_
      intro z hz
      exact (hΩ_slab z hz).1.le
    have hle : inner ℝ x ν ≤ lam := hcl_sub hx.1
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hw_ext x ⟨hlt, hx.2⟩ t
    · exact (hw_plane x heq t).ge
  obtain ⟨M_low, hM_low⟩ := hw_bdd
  let S : Set ℝ := {r | ∃ x ∈ Ω, ∃ t : ℝ, w x t = r}
  have hS_ne : S.Nonempty := ⟨w x_neg t_neg, x_neg, hx_neg_Ω, t_neg, rfl⟩
  have hS_bdd : BddBelow S := ⟨M_low, by rintro r ⟨x, hx, t, rfl⟩; exact hM_low x hx t⟩
  set infS : ℝ := sInf S
  have hinf_le : ∀ x ∈ Ω, ∀ t : ℝ, infS ≤ w x t := fun x hx t ↦
    csInf_le hS_bdd ⟨x, hx, t, rfl⟩
  have hinf_neg : infS < 0 := lt_of_le_of_lt (hinf_le x_neg hx_neg_Ω t_neg) hw_neg
  set m : ℝ := -infS
  have hm_pos : 0 < m := neg_pos.mpr hinf_neg
  have h_seq : ∀ k : ℕ, ∃ (xk : EuclideanSpace ℝ (Fin n)) (tk : ℝ),
      xk ∈ Ω ∧ w xk tk < -m + m / (2 * ((k : ℝ) + 1)) := by
    intro k
    have hlt : infS < infS + m / (2 * ((k : ℝ) + 1)) := by
      have : 0 < m / (2 * ((k : ℝ) + 1)) := by positivity
      linarith
    obtain ⟨r, ⟨xk, hxk, tk, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨xk, tk, hxk, by simpa [m] using hr⟩
  have h_contra_k : ∀ k : ℕ,
      2 * c_slab / l ^ (2 * s) ≤
        C₀' + (C_cut + 2 * c_slab / l ^ (2 * s)) / (2 * ((k : ℝ) + 1)) := by
    intro k
    obtain ⟨xk, tk, hxk_Ω, hwk_lt⟩ := h_seq k
    set εk : ℝ := m + w xk tk
    have hεk_nonneg : 0 ≤ εk := by
      have := hinf_le xk hxk_Ω tk
      linarith
    have hεk_lt : εk < m / (2 * ((k : ℝ) + 1)) := by linarith
    have hεk_half : εk < m / 2 := by
      have hden : (2 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : m / (2 * ((k : ℝ) + 1)) ≤ m / 2 :=
        div_le_div_of_nonneg_left hm_pos.le zero_lt_two hden
      linarith
    let ηk : ℝ → ℝ := fun t ↦ timeCutoff (t - tk)
    let vk : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦ w x t - εk * ηk t
    have hQ_comp : IsCompact (closure Ω ×ˢ Set.Icc (tk - 1) (tk + 1)) :=
      hΩ_bdd.isCompact_closure.prod isCompact_Icc
    have hQ_ne : (closure Ω ×ˢ Set.Icc (tk - 1) (tk + 1)).Nonempty :=
      ⟨(xk, tk), subset_closure hxk_Ω, ⟨by linarith, by linarith⟩⟩
    have hvk_lsc : LowerSemicontinuousOn (Function.uncurry vk)
        (closure Ω ×ˢ Set.Icc (tk - 1) (tk + 1)) := by
      have hw_sub := hw_lsc.mono (Set.prod_mono_right (Set.subset_univ (Set.Icc (tk - 1) (tk + 1))))
      have hη_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ -(εk * ηk p.2)) :=
        (continuous_const.mul (contDiff_timeCutoff.continuous.comp
          (continuous_snd.sub continuous_const))).neg
      have heq_fn : Function.uncurry vk =
          fun p ↦ Function.uncurry w p + -(εk * ηk p.2) := by
        ext ⟨x, t⟩; simp [vk, sub_eq_add_neg]
      rw [heq_fn]
      exact hw_sub.add (hη_cont.lowerSemicontinuous.lowerSemicontinuousOn _)
    obtain ⟨p_bar, hp_bar_mem, hp_bar_min⟩ := hvk_lsc.exists_isMinOn hQ_ne hQ_comp
    set x_bar : EuclideanSpace ℝ (Fin n) := p_bar.1
    set t_bar : ℝ := p_bar.2
    have hvk_xk : vk xk tk = -m := by
      have hη0 : ηk tk = 1 := timeCutoff_eq_one (by simp)
      simp [vk, hη0, εk]
    have hvk_bar_le : vk x_bar t_bar ≤ -m := by
      rw [← hvk_xk]
      exact hp_bar_min (a := (xk, tk)) ⟨subset_closure hxk_Ω, ⟨by linarith, by linarith⟩⟩
    have hx_bar_Ω : x_bar ∈ Ω := by
      by_contra hx_not
      have hw_ge0 := hw_cl_diff x_bar ⟨hp_bar_mem.1, hx_not⟩ t_bar
      have hη_le1 : ηk t_bar ≤ 1 := timeCutoff_le_one _
      have hvk_gt : -m < vk x_bar t_bar := by
        dsimp [vk]
        nlinarith
      linarith
    have hvk_global_min : ∀ y ∈ leftHalfSpace ν lam, ∀ τ : ℝ, vk x_bar t_bar ≤ vk y τ := by
      intro y hyH τ
      by_cases hyΩ : y ∈ Ω
      · by_cases hτ : τ ∈ Set.Icc (tk - 1) (tk + 1)
        · exact hp_bar_min (a := (y, τ)) ⟨subset_closure hyΩ, hτ⟩
        · simp only [Set.mem_Icc, not_and_or, not_le] at hτ
          have hη_zero : ηk τ = 0 := by
            refine timeCutoff_eq_zero ?_
            rw [abs_sub_comm, le_abs]
            rcases hτ with h1 | h2
            · left; linarith
            · right; linarith
          have hvy : vk y τ = w y τ := by simp [vk, hη_zero]
          linarith [hinf_le y hyΩ τ]
      · have hwy0 : 0 ≤ w y τ := hw_ext y ⟨hyH, hyΩ⟩ τ
        have hη_le1 : ηk τ ≤ 1 := timeCutoff_le_one _
        have hvy : -m < vk y τ := by
          dsimp [vk]
          nlinarith
        linarith
    have hw_bar_bounds : -m ≤ w x_bar t_bar ∧ w x_bar t_bar ≤ -m + εk := by
      have h1 := hinf_le x_bar hx_bar_Ω t_bar
      have hη_le1 : ηk t_bar ≤ 1 := timeCutoff_le_one _
      have h2 : w x_bar t_bar = vk x_bar t_bar + εk * ηk t_bar := by simp [vk]
      refine ⟨by linarith, ?_⟩
      nlinarith
    have hw_bar_neg : w x_bar t_bar < 0 := by linarith
    have hx_bar_H : x_bar ∈ leftHalfSpace ν lam := (hΩ_slab x_bar hx_bar_Ω).1
    have hx_bar_dist : lam - inner ℝ x_bar ν ≤ l := by
      have := (hΩ_slab x_bar hx_bar_Ω).2
      linarith
    obtain ⟨hint_w_y, hint_w_t⟩ :=
      integrable_fractionalHeatIntegrand_of_isSlowlyIncreasing hs0 hs1 hε hΩ_open hx_bar_Ω
        hw_loc hw_slow hw_meas t_bar
    have hsub : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ ↦ t - tk) := contDiff_id.sub contDiff_const
    have hη_diff : ContDiff ℝ (↑(⊤ : ℕ∞)) ηk := contDiff_timeCutoff.comp hsub
    have hη_supp : HasCompactSupport ηk :=
      hasCompactSupport_timeCutoff.comp_homeomorph (Homeomorph.subRight tk)
    have hint_η_t := integrableOn_marchaudLeftDeriv_of_contDiff hs0 hs1 hη_diff hη_supp t_bar
    have hcongr_ae : ∀ᵐ τ ∂(volume.restrict (Set.Iio t_bar)),
        (∫ y : EuclideanSpace ℝ (Fin n),
          (vk x_bar t_bar - vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
        (∫ y : EuclideanSpace ℝ (Fin n),
          (w x_bar t_bar - w y τ) * fractionalHeatKernel n s x_bar t_bar y τ) -
        (εk * (4 * Real.pi) ^ ((n : ℝ) / 2)) * ((ηk t_bar - ηk τ) / (t_bar - τ) ^ (1 + s)) := by
      filter_upwards [hint_w_y, ae_restrict_mem measurableSet_Iio] with τ hw_int hτ
      have hdt : 0 < t_bar - τ := sub_pos.mpr hτ
      have ha4 : 0 < 1 / (4 * (t_bar - τ)) := by positivity
      have heq_η : (fun y : EuclideanSpace ℝ (Fin n) ↦
          (εk * (ηk t_bar - ηk τ)) * fractionalHeatKernel n s x_bar t_bar y τ) =
          fun y ↦ ((εk * (ηk t_bar - ηk τ)) / (t_bar - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
            Real.exp (-(1 / (4 * (t_bar - τ))) * ‖x_bar - y‖ ^ 2) := by
        ext y; simp only [fractionalHeatKernel_def]
        have hexp : -‖x_bar - y‖ ^ 2 / (4 * (t_bar - τ)) =
            -(1 / (4 * (t_bar - τ))) * ‖x_bar - y‖ ^ 2 := by ring
        rw [hexp]; ring
      have hη_gauss : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          (εk * (ηk t_bar - ηk τ)) * fractionalHeatKernel n s x_bar t_bar y τ) := by
        rw [heq_η]
        exact (integrable_gaussian_euclidean n ha4 x_bar).const_mul _
      have hη_val : (∫ y : EuclideanSpace ℝ (Fin n),
          (εk * (ηk t_bar - ηk τ)) * fractionalHeatKernel n s x_bar t_bar y τ) =
          (εk * (4 * Real.pi) ^ ((n : ℝ) / 2)) *
            ((ηk t_bar - ηk τ) / (t_bar - τ) ^ (1 + s)) := by
        rw [heq_η, integral_const_mul, integral_gaussian_euclidean n ha4 x_bar]
        have hpi : Real.pi / (1 / (4 * (t_bar - τ))) = (4 * Real.pi) * (t_bar - τ) := by
          field_simp
        rw [hpi, Real.mul_rpow (by positivity) hdt.le]
        have hpow : (t_bar - τ) ^ ((n : ℝ) / 2 + 1 + s) =
            (t_bar - τ) ^ ((n : ℝ) / 2) * (t_bar - τ) ^ (1 + s) := by
          rw [← Real.rpow_add hdt]; ring_nf
        rw [hpow]
        have hne : (t_bar - τ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
        field_simp
      have hsub_y : (fun y : EuclideanSpace ℝ (Fin n) ↦
          (vk x_bar t_bar - vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
          fun y ↦ (w x_bar t_bar - w y τ) * fractionalHeatKernel n s x_bar t_bar y τ -
            (εk * (ηk t_bar - ηk τ)) * fractionalHeatKernel n s x_bar t_bar y τ := by
        ext y; simp only [vk]; ring
      rw [hsub_y, integral_sub hw_int hη_gauss, hη_val]
    have hop_upper : fractionalHeatOp n s vk x_bar t_bar ≤
        2 * (-m + εk) * (c_slab / l ^ (2 * s)) := by
      have hC_pos := fractionalHeatConst_pos n hs0 hs1
      have hH_open : IsOpen (leftHalfSpace ν lam) :=
        isOpen_lt (continuous_id.inner continuous_const) continuous_const
      have hH_meas : MeasurableSet (leftHalfSpace ν lam) := hH_open.measurableSet
      have hint_vk_t : IntegrableOn (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
          (vk x_bar t_bar - vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ)
          (Set.Iio t_bar) := by
        refine (hint_w_t.sub (hint_η_t.const_mul
          (εk * (4 * Real.pi) ^ ((n : ℝ) / 2)))).congr ?_
        filter_upwards [hcongr_ae] with τ hτ
        exact hτ.symm
      have hint_rhs := integrableOn_fractionalHeatKernel_reflect_Iio n hs0 hν lam hx_bar_H t_bar
      rw [fractionalHeatOp_def]
      have hstep : (∫ τ in Set.Iio t_bar, ∫ y : EuclideanSpace ℝ (Fin n),
            (vk x_bar t_bar - vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) ≤
          (2 * (-m + εk)) * ∫ τ in Set.Iio t_bar, ∫ y in leftHalfSpace ν lam,
            fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_ae_restrict hint_vk_t (hint_rhs.const_mul _) ?_
        filter_upwards [hint_w_y, ae_restrict_mem measurableSet_Iio] with τ hw_int hτ
        have hdt : 0 < t_bar - τ := sub_pos.mpr hτ
        have ha4 : 0 < 1 / (4 * (t_bar - τ)) := by positivity
        have heq_η : (fun y : EuclideanSpace ℝ (Fin n) ↦
            (εk * (ηk t_bar - ηk τ)) * fractionalHeatKernel n s x_bar t_bar y τ) =
            fun y ↦ ((εk * (ηk t_bar - ηk τ)) / (t_bar - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
              Real.exp (-(1 / (4 * (t_bar - τ))) * ‖x_bar - y‖ ^ 2) := by
          ext y; simp only [fractionalHeatKernel_def]
          have hexp : -‖x_bar - y‖ ^ 2 / (4 * (t_bar - τ)) =
              -(1 / (4 * (t_bar - τ))) * ‖x_bar - y‖ ^ 2 := by ring
          rw [hexp]; ring
        have hη_gauss : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
            (εk * (ηk t_bar - ηk τ)) * fractionalHeatKernel n s x_bar t_bar y τ) := by
          rw [heq_η]
          exact (integrable_gaussian_euclidean n ha4 x_bar).const_mul _
        have hvk_y_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
            (vk x_bar t_bar - vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) := by
          have hsub_y : (fun y : EuclideanSpace ℝ (Fin n) ↦
              (vk x_bar t_bar - vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
              fun y ↦ (w x_bar t_bar - w y τ) * fractionalHeatKernel n s x_bar t_bar y τ -
                (εk * (ηk t_bar - ηk τ)) * fractionalHeatKernel n s x_bar t_bar y τ := by
            ext y; simp only [vk]; ring
          rw [hsub_y]
          exact hw_int.sub hη_gauss
        have h_split_y : (∫ y : EuclideanSpace ℝ (Fin n),
              (vk x_bar t_bar - vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ) =
            ∫ y in leftHalfSpace ν lam,
              ((vk x_bar t_bar - vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ +
               (vk x_bar t_bar - vk (reflectAcross ν lam y) τ) *
                 fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ) := by
          have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) =
              leftHalfSpace ν lam ∪
                (hyperplane ν lam ∪ reflectAcross ν lam '' leftHalfSpace ν lam) := by
            ext y
            simp only [mem_univ, mem_union, leftHalfSpace_def, hyperplane_def, mem_image,
              mem_ofPred_eq, true_iff]
            rcases lt_trichotomy (inner ℝ y ν) lam with hlt | heq | hgt
            · exact Or.inl hlt
            · exact Or.inr (Or.inl heq)
            · refine Or.inr (Or.inr ⟨reflectAcross ν lam y, ?_, reflectAcross_involutive hν lam y⟩)
              rw [inner_reflectAcross hν]; linarith
          have hdisj1 : Disjoint (leftHalfSpace ν lam)
              (hyperplane ν lam ∪ reflectAcross ν lam '' leftHalfSpace ν lam) := by
            rw [Set.disjoint_left]
            rintro y hy1 (hy2 | ⟨z, hz, rfl⟩)
            · change inner ℝ y ν < lam at hy1
              change inner ℝ y ν = lam at hy2
              linarith
            · change inner ℝ (reflectAcross ν lam z) ν < lam at hy1
              change inner ℝ z ν < lam at hz
              rw [inner_reflectAcross hν] at hy1
              linarith
          have hdisj2 : Disjoint (hyperplane ν lam)
              (reflectAcross ν lam '' leftHalfSpace ν lam) := by
            rw [Set.disjoint_left]
            rintro _ hy1 ⟨z, hz, rfl⟩
            change inner ℝ (reflectAcross ν lam z) ν = lam at hy1
            change inner ℝ z ν < lam at hz
            rw [inner_reflectAcross hν] at hy1
            linarith
          have hT_meas : MeasurableSet (hyperplane ν lam) :=
            (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
          have hR_meas : MeasurableSet (reflectAcross ν lam '' leftHalfSpace ν lam) :=
            (measurableEmbedding_reflectAcross hν lam).measurableSet_image.mpr hH_meas
          rw [← setIntegral_univ, huniv,
            setIntegral_union hdisj1 (hT_meas.union hR_meas) hvk_y_int.integrableOn
              hvk_y_int.integrableOn,
            setIntegral_union hdisj2 hR_meas hvk_y_int.integrableOn hvk_y_int.integrableOn,
            setIntegral_measure_zero _ (volume_hyperplane_eq_zero hν lam), zero_add,
            (measurePreserving_reflectAcross hν lam).setIntegral_image_emb
              (measurableEmbedding_reflectAcross hν lam) _ _,
            ← integral_add
              (f := fun y ↦ (vk x_bar t_bar - vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ)
              (g := fun y ↦ (vk x_bar t_bar - vk (reflectAcross ν lam y) τ) *
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ)
              hvk_y_int.integrableOn
              (((measurePreserving_reflectAcross hν lam).integrable_comp_emb
                (measurableEmbedding_reflectAcross hν lam)).mpr hvk_y_int).integrableOn]
        rw [h_split_y, ← integral_const_mul]
        have hint_lhs_y : IntegrableOn
            (fun y : EuclideanSpace ℝ (Fin n) ↦
              (vk x_bar t_bar - vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ +
              (vk x_bar t_bar - vk (reflectAcross ν lam y) τ) *
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ)
            (leftHalfSpace ν lam) :=
          hvk_y_int.integrableOn.add
            (((measurePreserving_reflectAcross hν lam).integrable_comp_emb
              (measurableEmbedding_reflectAcross hν lam)).mpr hvk_y_int).integrableOn
        have hK_int := integrableOn_fractionalHeatKernel_reflect s hν lam hx_bar_H hτ
        refine setIntegral_mono_on hint_lhs_y (hK_int.const_mul _) hH_meas fun y hy ↦ ?_
        have hdiff_nonpos : vk x_bar t_bar - vk y τ ≤ 0 :=
          sub_nonpos.mpr (hvk_global_min y hy τ)
        have hK_le := (fractionalHeatKernel_reflectAcross_lt s hν hx_bar_H hy hτ).le
        have h1 : (vk x_bar t_bar - vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ ≤
            (vk x_bar t_bar - vk y τ) *
              fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ :=
          mul_le_mul_of_nonpos_left hK_le hdiff_nonpos
        have hsum_vk : (vk x_bar t_bar - vk y τ) +
            (vk x_bar t_bar - vk (reflectAcross ν lam y) τ) ≤ 2 * (-m + εk) := by
          have hanti_y := hw_anti y τ
          have hη_le1 : ηk τ ≤ 1 := timeCutoff_le_one _
          have heq_sum : (vk x_bar t_bar - vk y τ) +
              (vk x_bar t_bar - vk (reflectAcross ν lam y) τ) =
              2 * vk x_bar t_bar + 2 * εk * ηk τ := by
            simp only [vk, hanti_y]; ring
          rw [heq_sum]
          nlinarith
        have hK_pos := (fractionalHeatKernel_pos n s x_bar (reflectAcross ν lam y) hτ).le
        calc (vk x_bar t_bar - vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ +
              (vk x_bar t_bar - vk (reflectAcross ν lam y) τ) *
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ
            ≤ (vk x_bar t_bar - vk y τ) *
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ +
              (vk x_bar t_bar - vk (reflectAcross ν lam y) τ) *
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ :=
              add_le_add_left h1 _
          _ = ((vk x_bar t_bar - vk y τ) +
                (vk x_bar t_bar - vk (reflectAcross ν lam y) τ)) *
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ := by ring
          _ ≤ (2 * (-m + εk)) *
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ :=
              mul_le_mul_of_nonneg_right hsum_vk hK_pos
      have h_slab_bound := h_slab hν lam hx_bar_H hl0 hx_bar_dist t_bar
      have h_neg_coeff : 2 * (-m + εk) ≤ 0 := by linarith
      calc fractionalHeatConst n s *
            ∫ τ in Set.Iio t_bar, ∫ y : EuclideanSpace ℝ (Fin n),
              (vk x_bar t_bar - vk y τ) * fractionalHeatKernel n s x_bar t_bar y τ
          ≤ fractionalHeatConst n s *
              ((2 * (-m + εk)) * ∫ τ in Set.Iio t_bar, ∫ y in leftHalfSpace ν lam,
                fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ) :=
            mul_le_mul_of_nonneg_left hstep hC_pos.le
        _ = (2 * (-m + εk)) *
              (fractionalHeatConst n s *
                ∫ τ in Set.Iio t_bar, ∫ y in leftHalfSpace ν lam,
                  fractionalHeatKernel n s x_bar t_bar (reflectAcross ν lam y) τ) := by ring
        _ ≤ (2 * (-m + εk)) * (c_slab / l ^ (2 * s)) :=
            mul_le_mul_of_nonpos_left h_slab_bound h_neg_coeff
        _ = 2 * (-m + εk) * (c_slab / l ^ (2 * s)) := by ring
    have hop_lower : -C₀' * m - C_cut * εk ≤ fractionalHeatOp n s vk x_bar t_bar := by
      have h_sub_op : fractionalHeatOp n s vk x_bar t_bar =
          fractionalHeatOp n s w x_bar t_bar - εk * marchaudLeftDeriv s ηk t_bar := by
        rw [fractionalHeatOp_def, setIntegral_congr_ae measurableSet_Iio
          ((ae_restrict_iff' measurableSet_Iio).mp hcongr_ae),
          integral_sub hint_w_t (hint_η_t.const_mul _), integral_const_mul,
          fractionalHeatOp_def, marchaudLeftDeriv_def, fractionalHeatConst_def]
        have hpi_ne : (4 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 :=
          (Real.rpow_pos_of_pos (by positivity) _).ne'
        have hg_ne : |Real.Gamma (-s)| ≠ 0 := (abs_gamma_neg_pos hs0 hs1).ne'
        field_simp
      rw [h_sub_op, hw_eq x_bar hx_bar_Ω t_bar]
      have hc_le : c x_bar t_bar ≤ C₀' := by
        have := hc_ub x_bar hx_bar_Ω t_bar
        have : C₀ ≤ max C₀ 0 := le_max_left C₀ 0
        linarith
      have hcw : -C₀' * m ≤ c x_bar t_bar * w x_bar t_bar := by
        have h1 : C₀' * w x_bar t_bar ≤ c x_bar t_bar * w x_bar t_bar :=
          mul_le_mul_of_nonpos_right hc_le hw_bar_neg.le
        nlinarith [hw_bar_bounds.1]
      have hcut_k : |marchaudLeftDeriv s ηk t_bar| ≤ C_cut := by
        simpa [ηk] using h_cut tk 1 zero_lt_one t_bar
      have hcut_mul : εk * marchaudLeftDeriv s ηk t_bar ≤ C_cut * εk := by
        have := (abs_le.mp hcut_k).2
        nlinarith
      linarith
    have h_comb : 2 * c_slab / l ^ (2 * s) * m ≤
        C₀' * m + (C_cut + 2 * c_slab / l ^ (2 * s)) * εk := by
      have h_expand : 2 * (-m + εk) * (c_slab / l ^ (2 * s)) =
          -(2 * c_slab / l ^ (2 * s) * m) + (2 * c_slab / l ^ (2 * s)) * εk := by ring
      linarith
    have h_div_m : 2 * c_slab / l ^ (2 * s) ≤
        C₀' + (C_cut + 2 * c_slab / l ^ (2 * s)) * (εk / m) := by
      have hm_ne : m ≠ 0 := hm_pos.ne'
      have h1 : (2 * c_slab / l ^ (2 * s) * m) / m ≤
          (C₀' * m + (C_cut + 2 * c_slab / l ^ (2 * s)) * εk) / m :=
        div_le_div_of_nonneg_right h_comb hm_pos.le
      have heq1 : (2 * c_slab / l ^ (2 * s) * m) / m = 2 * c_slab / l ^ (2 * s) := by field_simp
      have heq2 : (C₀' * m + (C_cut + 2 * c_slab / l ^ (2 * s)) * εk) / m =
          C₀' + (C_cut + 2 * c_slab / l ^ (2 * s)) * (εk / m) := by field_simp
      linarith
    have hεk_div : εk / m ≤ 1 / (2 * ((k : ℝ) + 1)) := by
      rw [div_le_div_iff₀ hm_pos (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1))]
      have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1))).mp hεk_lt
      nlinarith
    have hcoeff_nonneg : 0 ≤ C_cut + 2 * c_slab / l ^ (2 * s) := by positivity
    have hprod_le : (C_cut + 2 * c_slab / l ^ (2 * s)) * (εk / m) ≤
        (C_cut + 2 * c_slab / l ^ (2 * s)) / (2 * ((k : ℝ) + 1)) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hεk_div) hcoeff_nonneg
    linarith
  have h_lim_le : 2 * c_slab / l ^ (2 * s) ≤ C₀' := by
    refine le_of_tendsto_of_tendsto (b := (atTop : Filter ℕ))
      tendsto_const_nhds ?_ (Filter.Eventually.of_forall h_contra_k)
    have hden_tendsto : Tendsto (fun k : ℕ ↦ 2 * ((k : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop zero_lt_two
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hzero : Tendsto (fun k : ℕ ↦
        (C_cut + 2 * c_slab / l ^ (2 * s)) / (2 * ((k : ℝ) + 1))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden_tendsto
    simpa using tendsto_const_nhds.add hzero
  have hl_pow_lt : l ^ (2 * s) < 2 * c_slab / C₀' := by
    calc l ^ (2 * s) < l₀ ^ (2 * s) :=
          Real.rpow_lt_rpow hl0.le hl_lt (by positivity)
      _ = 2 * c_slab / C₀' := by
          dsimp only [l₀]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one]
  have h_gt : C₀' < 2 * c_slab / l ^ (2 * s) := by
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos hl0 _)]
    have h1 := (lt_div_iff₀ hC₀'_pos).mp hl_pow_lt
    linarith
  linarith

private lemma eq_zero_on_open_Iic_of_ae {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_cont : ContinuousOn (Function.uncurry w) (U ×ˢ Set.univ))
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) volume)
    {t₀ : ℝ}
    (hae_all : ∀ᵐ τ ∂(volume.restrict (Set.Iic t₀)), ∀ᵐ y : EuclideanSpace ℝ (Fin n), w y τ = 0) :
    ∀ x ∈ U, ∀ t ≤ t₀, w x t = 0 := by
  intro x hx t ht
  by_contra hne
  have h_open_nbhd : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | p.1 ∈ U ∧ w p.1 p.2 ≠ 0} := by
    have hpre : {p : EuclideanSpace ℝ (Fin n) × ℝ | p.1 ∈ U ∧ w p.1 p.2 ≠ 0} =
        (U ×ˢ Set.univ) ∩ Function.uncurry w ⁻¹' {(0 : ℝ)}ᶜ := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage,
        mem_compl_iff, mem_singleton_iff]
      rfl
    rw [hpre]
    exact hw_cont.isOpen_inter_preimage (hU.prod isOpen_univ) isOpen_compl_singleton
  have h_int_open : IsOpen ({p : EuclideanSpace ℝ (Fin n) × ℝ | p.1 ∈ U ∧ w p.1 p.2 ≠ 0} ∩
      (Set.univ ×ˢ Set.Iio t₀)) :=
    h_open_nbhd.inter (isOpen_univ.prod isOpen_Iio)
  have h_int_ne : ({p : EuclideanSpace ℝ (Fin n) × ℝ | p.1 ∈ U ∧ w p.1 p.2 ≠ 0} ∩
      (Set.univ ×ˢ Set.Iio t₀)).Nonempty := by
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact ⟨(x, t), ⟨hx, hne⟩, trivial, hlt⟩
    · have hne₀ : w x t₀ ≠ 0 := by rwa [← heq]
      have h_nhds : {p : EuclideanSpace ℝ (Fin n) × ℝ | p.1 ∈ U ∧ w p.1 p.2 ≠ 0} ∈
          nhds (x, t₀) := h_open_nbhd.mem_nhds ⟨hx, hne₀⟩
      obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := mem_nhds_prod_iff.mp h_nhds
      obtain ⟨δ, hδ0, hδU₂⟩ := Metric.nhds_basis_ball.mem_iff.mp hU₂
      refine ⟨(x, t₀ - δ / 2), hsub ⟨mem_of_mem_nhds hU₁, hδU₂ ?_⟩, trivial,
        sub_lt_self t₀ (half_pos hδ0)⟩
      rw [Metric.mem_ball, Real.dist_eq, show t₀ - δ / 2 - t₀ = -(δ / 2) by ring,
        abs_neg, abs_of_pos (half_pos hδ0)]
      exact half_lt_self hδ0
  have h_pos_vol : 0 < volume ({p : EuclideanSpace ℝ (Fin n) × ℝ | p.1 ∈ U ∧ w p.1 p.2 ≠ 0} ∩
      (Set.univ ×ˢ Set.Iio t₀)) :=
    h_int_open.measure_pos volume h_int_ne
  let w₀ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := hw_meas.mk (Function.uncurry w)
  have hw₀_meas : Measurable w₀ := hw_meas.measurable_mk
  have hw₀_ae : Function.uncurry w =ᵐ[volume] w₀ := hw_meas.ae_eq_mk
  have hae_w₀_slices : ∀ᵐ τ ∂(volume.restrict (Set.Iio t₀)),
      ∀ᵐ y : EuclideanSpace ℝ (Fin n), w₀ (y, τ) = 0 := by
    have hswap_ae : (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ Function.uncurry w q.swap) =ᵐ[
        volume.prod volume] (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ w₀ q.swap) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hw₀_ae
    have hae_eq_slices : ∀ᵐ τ : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin n), w y τ = w₀ (y, τ) :=
      Measure.ae_ae_of_ae_prod hswap_ae
    have hae_eq_res : ∀ᵐ τ ∂(volume.restrict (Set.Iio t₀)),
        ∀ᵐ y : EuclideanSpace ℝ (Fin n), w y τ = w₀ (y, τ) :=
      ae_restrict_of_ae hae_eq_slices
    have hIic : (volume.restrict (Set.Iic t₀)) = (volume.restrict (Set.Iio t₀)) :=
      Measure.restrict_congr_set Iio_ae_eq_Iic.symm
    have hae_Iio : ∀ᵐ τ ∂(volume.restrict (Set.Iio t₀)),
        ∀ᵐ y : EuclideanSpace ℝ (Fin n), w y τ = 0 := by
      rwa [← hIic]
    filter_upwards [hae_Iio, hae_eq_res] with τ h1 h2
    filter_upwards [h1, h2] with y hy1 hy2
    rw [← hy2, hy1]
  have hae_w₀_swap : ∀ᵐ q : ℝ × EuclideanSpace ℝ (Fin n)
      ∂((volume.restrict (Set.Iio t₀)).prod volume), w₀ q.swap = 0 := by
    rw [Measure.ae_prod_iff_ae_ae]
    · exact hae_w₀_slices
    · exact (hw₀_meas.comp measurable_swap) (measurableSet_singleton 0)
  have hae_w₀_prod : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × ℝ
      ∂(volume.prod (volume.restrict (Set.Iio t₀))), w₀ p = 0 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hae_w₀_swap
  have hae_w_prod : ∀ᵐ p : EuclideanSpace ℝ (Fin n) × ℝ
      ∂(volume.restrict (Set.univ ×ˢ Set.Iio t₀)), w p.1 p.2 = 0 := by
    have hae_eq_res : Function.uncurry w =ᵐ[volume.restrict (Set.univ ×ˢ Set.Iio t₀)] w₀ :=
      ae_restrict_of_ae hw₀_ae
    rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict,
      ← Measure.volume_eq_prod] at hae_w₀_prod
    filter_upwards [hae_w₀_prod, hae_eq_res] with p hp1 hp2
    change Function.uncurry w p = 0
    rw [hp2, hp1]
  rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Iio)] at hae_w_prod
  have h_zero_vol : volume ({p : EuclideanSpace ℝ (Fin n) × ℝ | p.1 ∈ U ∧ w p.1 p.2 ≠ 0} ∩
      (Set.univ ×ˢ Set.Iio t₀)) = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) hae_w_prod
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_compl_iff] at hp ⊢
    exact fun h ↦ hp.1.2 (h hp.2)
  exact h_pos_vol.ne' h_zero_vol

/-- **Theorem 1.1, Part 2 (Strong Zero Propagation)**:
Under the hypotheses of Theorem 1.1, once $w \ge 0$ in $\Sigma_{\nu,\lambda} \times \mathbb{R}$,
if $w(x^0, t_0) = 0$ at an interior point $(x^0, t_0) \in \Omega \times \mathbb{R}$, then
$w(y, \tau) = 0$ for almost every $(y, \tau) \in \mathbb{R}^n \times (-\infty, t_0]$, and
pointwise everywhere on $(\Omega \cup \Omega^{\nu,\lambda}) \times (-\infty, t_0]$ (and on all of
$\mathbb{R}^n \times (-\infty, t_0]$ whenever $w$ is continuous on $\Sigma_{\nu,\lambda} \times
\mathbb{R}$). -/
theorem narrowRegionPrinciple_eq_zero_of_zero {n : ℕ} {s ε : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_sub : Ω ⊆ leftHalfSpace ν lam)
    {w c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_loc : IsParabolicHolderLoc n (s + ε) Ω Set.univ w)
    (hw_slow : IsSlowlyIncreasing n s w)
    (hw_meas : AEStronglyMeasurable (Function.uncurry w) volume)
    (hw_eq : ∀ x ∈ Ω, ∀ t : ℝ, fractionalHeatOp n s w x t = c x t * w x t)
    (hw_nonneg : ∀ y ∈ leftHalfSpace ν lam, ∀ τ : ℝ, 0 ≤ w y τ)
    (hw_anti : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), w (reflectAcross ν lam x) t = -w x t)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀Ω : x₀ ∈ Ω) (t₀ : ℝ)
    (hw_zero_pt : w x₀ t₀ = 0) :
    (∀ᵐ τ ∂(volume.restrict (Set.Iic t₀)), ∀ᵐ y : EuclideanSpace ℝ (Fin n), w y τ = 0) ∧
    (∀ x ∈ Ω, ∀ t ≤ t₀, w x t = 0) ∧
    (∀ x ∈ reflectAcross ν lam '' Ω, ∀ t ≤ t₀, w x t = 0) ∧
    (ContinuousOn (Function.uncurry w) (leftHalfSpace ν lam ×ˢ Set.univ) →
      ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ t ≤ t₀, w x t = 0) := by
  have hop_zero : fractionalHeatOp n s w x₀ t₀ = 0 := by
    rw [hw_eq x₀ hx₀Ω t₀, hw_zero_pt, mul_zero]
  have hae_half := fractionalHeatOp_strict_zero_of_antisymm_slow hs0 hs1 hε hν lam hΩ_open
    hw_loc hw_slow hw_meas hw_anti hx₀Ω (hΩ_sub hx₀Ω) t₀ hw_zero_pt
    (fun y hy τ _ ↦ hw_nonneg y hy τ) hop_zero
  have hH_open : IsOpen (leftHalfSpace ν lam) :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hH_meas : MeasurableSet (leftHalfSpace ν lam) := hH_open.measurableSet
  have hae_all : ∀ᵐ τ ∂(volume.restrict (Set.Iic t₀)),
      ∀ᵐ y : EuclideanSpace ℝ (Fin n), w y τ = 0 := by
    have hIic : (volume.restrict (Set.Iic t₀)) = (volume.restrict (Set.Iio t₀)) :=
      Measure.restrict_congr_set Iio_ae_eq_Iic.symm
    rw [hIic]
    filter_upwards [hae_half] with τ hτ_half
    have h_left : ∀ᵐ y : EuclideanSpace ℝ (Fin n), y ∈ leftHalfSpace ν lam → w y τ = 0 :=
      (ae_restrict_iff' hH_meas).mp hτ_half
    have h_right : ∀ᵐ y : EuclideanSpace ℝ (Fin n),
        y ∈ reflectAcross ν lam '' leftHalfSpace ν lam → w y τ = 0 := by
      have h_ind : Set.indicator (leftHalfSpace ν lam) (fun z ↦ w z τ) =ᶠ[ae volume] 0 := by
        filter_upwards [h_left] with y hy
        simp only [Pi.zero_apply]
        by_cases h : y ∈ leftHalfSpace ν lam
        · rw [Set.indicator_of_mem h]; exact hy h
        · rw [Set.indicator_of_notMem h]
      have h_push := (measurePreserving_reflectAcross hν lam).quasiMeasurePreserving.ae_eq_comp
        h_ind
      filter_upwards [h_push] with y hy
      rintro ⟨z, hz, rfl⟩
      have hrefl_z : reflectAcross ν lam (reflectAcross ν lam z) = z :=
        reflectAcross_involutive hν lam z
      simp only [Function.comp_apply, Pi.zero_apply] at hy
      rw [Set.indicator_of_mem (by rw [hrefl_z]; exact hz), hrefl_z] at hy
      rw [hw_anti z τ, hy, neg_zero]
    filter_upwards [h_left, h_right] with y hyl hyr
    rcases lt_trichotomy (inner ℝ y ν) lam with hlt | heq | hgt
    · exact hyl hlt
    · have hrefl_eq : reflectAcross ν lam y = y := by simp [reflectAcross_def, heq]
      have hanti := hw_anti y τ
      rw [hrefl_eq] at hanti
      linarith
    · refine hyr ⟨reflectAcross ν lam y, ?_, reflectAcross_involutive hν lam y⟩
      change inner ℝ (reflectAcross ν lam y) ν < lam
      rw [inner_reflectAcross hν]; linarith
  have hw_cont_Ω : ContinuousOn (Function.uncurry w) (Ω ×ˢ Set.univ) := by
    intro p hp
    obtain ⟨r, hr0, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ_open.mem_nhds hp.1)
    have h_cyl := continuousOn_closedBall_Icc_of_isParabolicHolder (Nat.floor (s + ε))
      (by positivity : 0 < s + ε) rfl hr0 (sq_pos_of_pos hr0)
      (hw_loc.1 (Metric.closedBall p.1 r) (isCompact_closedBall p.1 r) hrΩ
        (Set.Icc (p.2 - r ^ 2) (p.2 + r ^ 2)) isCompact_Icc (subset_univ _))
    have hnhds : Metric.closedBall p.1 r ×ˢ Set.Icc (p.2 - r ^ 2) (p.2 + r ^ 2) ∈ nhds p := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.closedBall_mem_nhds p.1 hr0)
        (Icc_mem_nhds (sub_lt_self p.2 (sq_pos_of_pos hr0))
          (lt_add_of_pos_right p.2 (sq_pos_of_pos hr0)))
    exact (h_cyl.continuousAt hnhds).continuousWithinAt
  have h_pt_Ω : ∀ x ∈ Ω, ∀ t ≤ t₀, w x t = 0 :=
    eq_zero_on_open_Iic_of_ae hΩ_open hw_cont_Ω hw_meas hae_all
  refine ⟨hae_all, h_pt_Ω, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ t ht
    rw [hw_anti x t, h_pt_Ω x hx t ht, neg_zero]
  · intro hw_cont_H x t ht
    have h_half_zero : ∀ y ∈ leftHalfSpace ν lam, ∀ τ ≤ t₀, w y τ = 0 :=
      eq_zero_on_open_Iic_of_ae hH_open hw_cont_H hw_meas hae_all
    rcases lt_trichotomy (inner ℝ x ν) lam with hlt | heq | hgt
    · exact h_half_zero x hlt t ht
    · have hrefl_eq : reflectAcross ν lam x = x := by simp [reflectAcross_def, heq]
      have hanti := hw_anti x t
      rw [hrefl_eq] at hanti
      linarith
    · rw [← reflectAcross_involutive hν lam x, hw_anti]
      have hrefl_mem : reflectAcross ν lam x ∈ leftHalfSpace ν lam := by
        change inner ℝ (reflectAcross ν lam x) ν < lam
        rw [inner_reflectAcross hν]; linarith
      rw [h_half_zero _ hrefl_mem t ht, neg_zero]

/-- Constructive counterexample to literal pointwise-everywhere vanishing in Theorem 1.1 Part 2
(`\eqref{NRP3-1}`, `arXiv:2306.11554`): for every unit normal $\nu$, level $\lambda \in \mathbb{R}$,
slab width $l > 0$, upper bound $C_0 \in \mathbb{R}$, and time $t_0 \in \mathbb{R}$, there exist a
bounded open narrow domain $\Omega \subset \{x \in \Sigma_{\nu,\lambda} \mid \lambda - l <
\langle x, \nu \rangle < \lambda\}$, an interior point $x^0 \in \Omega$, an exterior point
$x_* \in \Sigma_{\nu,\lambda} \setminus \overline{\Omega}$, and functions $w, c$ satisfying all
hypotheses of Theorem 1.1 with $w(x^0, t_0) = 0$, while $w(x_*, t_0 - 1) = w(x_*, t_0) = 1 \ne 0$.
-/
theorem narrowRegionPrinciple_eq_zero_counterexample {n : ℕ} (s ε : ℝ)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam C₀ : ℝ)
    {l : ℝ} (hl : 0 < l) (t₀ : ℝ) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (x₀ x_star : EuclideanSpace ℝ (Fin n))
      (w c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧
      (∀ x ∈ Ω, x ∈ leftHalfSpace ν lam ∧ lam - l < inner ℝ x ν) ∧
      x₀ ∈ Ω ∧
      IsParabolicHolderLoc n (s + ε) Ω Set.univ w ∧
      IsSlowlyIncreasing n s w ∧
      AEStronglyMeasurable (Function.uncurry w) volume ∧
      LowerSemicontinuousOn (Function.uncurry w) (closure Ω ×ˢ Set.univ) ∧
      (∃ M : ℝ, ∀ x ∈ Ω, ∀ t : ℝ, M ≤ w x t) ∧
      (∀ x ∈ Ω, ∀ t : ℝ, c x t ≤ C₀) ∧
      (∀ x ∈ Ω, ∀ t : ℝ, fractionalHeatOp n s w x t = c x t * w x t) ∧
      (∀ x ∈ leftHalfSpace ν lam, ∀ t : ℝ, 0 ≤ w x t) ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), w (reflectAcross ν lam x) t = -w x t) ∧
      w x₀ t₀ = 0 ∧
      x_star ∈ leftHalfSpace ν lam \ closure Ω ∧
      w x_star (t₀ - 1) = 1 ∧
      w x_star t₀ = 1 ∧
      ¬ ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ t ≤ t₀, w x t = 0 := by
  classical
  let δ : ℝ := min (l / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hl) (by positivity)
  have hδ_l : δ ≤ l / 2 := min_le_left _ _
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  let x₀ : EuclideanSpace ℝ (Fin n) := (lam - δ) • ν
  have hx₀_inner : inner ℝ x₀ ν = lam - δ := by
    simp [x₀, inner_smul_left, hν]
  let Ω : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x₀ (δ / 2)
  have hcl_bounds : ∀ x ∈ closure Ω,
      lam - (3 / 2) * δ ≤ inner ℝ x ν ∧ inner ℝ x ν ≤ lam - δ / 2 := by
    intro x hx
    have hx_cb : x ∈ Metric.closedBall x₀ (δ / 2) := closure_ball_subset_closedBall hx
    have hnorm : ‖x - x₀‖ ≤ δ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_cb
    have hcs : |inner ℝ (x - x₀) ν| ≤ δ / 2 := by
      calc |inner ℝ (x - x₀) ν| ≤ ‖x - x₀‖ * ‖ν‖ := abs_real_inner_le_norm (x - x₀) ν
        _ ≤ (δ / 2) * 1 := by rw [hν]; exact mul_le_mul_of_nonneg_right hnorm zero_le_one
        _ = δ / 2 := mul_one _
    have hdecomp : inner ℝ x ν = (lam - δ) + inner ℝ (x - x₀) ν := by
      rw [← hx₀_inner, ← inner_add_left, add_sub_cancel]
    exact ⟨by linarith [(abs_le.mp hcs).1], by linarith [(abs_le.mp hcs).2]⟩
  let x_star : EuclideanSpace ℝ (Fin n) := (lam - 2) • ν
  have hx_star_inner : inner ℝ x_star ν = lam - 2 := by
    simp [x_star, inner_smul_left, hν]
  have hrefl_inner : inner ℝ (reflectAcross ν lam x_star) ν = lam + 2 := by
    rw [inner_reflectAcross hν, hx_star_inner]; ring
  have hx_star_ne_refl : x_star ≠ reflectAcross ν lam x_star := fun h ↦ by
    have := congrArg (fun z ↦ inner ℝ z ν) h
    linarith
  let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t ↦
    if (t = t₀ - 1 ∨ t = t₀) ∧ x = x_star then 1
    else if (t = t₀ - 1 ∨ t = t₀) ∧ x = reflectAcross ν lam x_star then -1
    else 0
  let c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun _ _ ↦ min C₀ 0
  have hw_cl : ∀ x ∈ closure Ω, ∀ t : ℝ, w x t = 0 := by
    intro x hx t
    have hb := hcl_bounds x hx
    have hne1 : x ≠ x_star := fun h ↦ by rw [h] at hb; linarith
    have hne2 : x ≠ reflectAcross ν lam x_star := fun h ↦ by rw [h] at hb; linarith
    simp [w, hne1, hne2]
  have hw_Ω : ∀ x ∈ Ω, ∀ t : ℝ, w x t = 0 := fun x hx t ↦ hw_cl x (subset_closure hx) t
  have hSt_null : volume ({t₀ - 1, t₀} : Set ℝ) = 0 := by
    have hpt : ∀ a : ℝ, volume ({a} : Set ℝ) = 0 := fun a ↦ by
      rw [← Set.Icc_self a, Real.volume_Icc, sub_self, ENNReal.ofReal_zero]
    rw [Set.insert_eq]
    exact measure_union_null (hpt (t₀ - 1)) (hpt t₀)
  have hw_ae : Function.uncurry w =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) := by
    have hprod_null :
        volume ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ ({t₀ - 1, t₀} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hSt_null, mul_zero]
    refine ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_) hprod_null)
    refine ⟨trivial, ?_⟩
    by_contra ht_not
    have ht' : ¬ (p.2 = t₀ - 1 ∨ p.2 = t₀) := by simpa using ht_not
    exact hp (by simp [Function.uncurry, w, ht'])
  refine ⟨Ω, x₀, x_star, w, c, Metric.isOpen_ball, Metric.isBounded_ball, ?_,
    Metric.mem_ball_self (half_pos hδ0),
    isParabolicHolderLoc_of_eq_zero_open Metric.isOpen_ball hw_Ω, ?_,
    aestronglyMeasurable_zero.congr hw_ae.symm,
    ((continuousOn_const (s := closure Ω ×ˢ Set.univ) (c := (0 : ℝ))).congr
      (fun p hp ↦ hw_cl p.1 hp.1 p.2)).lowerSemicontinuousOn,
    ⟨0, fun x hx t ↦ (hw_Ω x hx t).ge⟩,
    fun _ _ _ ↦ min_le_left C₀ 0, ?_, ?_, ?_,
    hw_Ω x₀ (Metric.mem_ball_self (half_pos hδ0)) t₀, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hb := hcl_bounds x (subset_closure hx)
    exact ⟨by change inner ℝ x ν < lam; linarith, by linarith⟩
  · refine ⟨fun K _ ↦ (integrableOn_zero (s := K)).congr_fun_ae (ae_restrict_of_ae hw_ae.symm),
      fun t ↦ (integrableOn_zero (s := Set.univ ×ˢ Set.Iio t)).congr_fun_ae ?_⟩
    filter_upwards [ae_restrict_of_ae hw_ae] with p hp
    change 0 = |Function.uncurry w p| * Real.exp (-‖p.1‖ ^ 2 / (4 * (t - p.2))) /
      (1 + (t - p.2) ^ ((n : ℝ) / 2 + 1 + s))
    rw [hp, Pi.zero_apply, abs_zero, zero_mul, zero_div]
  · intro x hx t
    rw [fractionalHeatOp_def, hw_Ω x hx t, mul_zero]
    have hae_τ : (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (0 - w y τ) * fractionalHeatKernel n s x t y τ) =ᵐ[volume] 0 := by
      refine ae_iff.mpr (measure_mono_null (fun τ hne ↦ ?_) hSt_null)
      by_contra hnot
      have ht' : ¬ (τ = t₀ - 1 ∨ τ = t₀) := by simpa using hnot
      exact hne (by simp [w, ht'])
    rw [integral_eq_zero_of_ae (ae_restrict_of_ae hae_τ), mul_zero]
  · intro x hx t
    have hne2 : x ≠ reflectAcross ν lam x_star := fun h ↦ by
      change inner ℝ x ν < lam at hx
      rw [h] at hx; linarith
    simp only [w, hne2, and_false, ite_false]
    split_ifs <;> norm_num
  · intro x t
    by_cases ht : t = t₀ - 1 ∨ t = t₀
    · by_cases hx1 : x = x_star
      · subst hx1
        simp [w, ht, hx_star_ne_refl.symm]
      · by_cases hx2 : x = reflectAcross ν lam x_star
        · subst hx2
          simp [w, ht, reflectAcross_involutive hν, hx1]
        · have hr1 : reflectAcross ν lam x ≠ x_star := fun h ↦ hx2 (by
            rw [← h, reflectAcross_involutive hν])
          have hr2 : reflectAcross ν lam x ≠ reflectAcross ν lam x_star := fun h ↦ hx1 (by
            have := congrArg (reflectAcross ν lam) h
            simpa [reflectAcross_involutive hν] using this)
          simp [w, ht, hx1, hx2, hr1, hr2]
    · simp [w, ht]
  · refine ⟨by change inner ℝ x_star ν < lam; linarith, fun hcl ↦ ?_⟩
    have hb := (hcl_bounds x_star hcl).1
    linarith
  · simp [w]
  · simp [w]
  · intro hall
    have h0 := hall x_star (t₀ - 1) (by linarith)
    have h1 : w x_star (t₀ - 1) = 1 := by simp [w]
    linarith

/-- Disproof of the unquantified pointwise-everywhere conclusion of Theorem 1.1 Part 2
(`\eqref{NRP3-1}`, `main.tex:216-219` in `arXiv:2306.11554`): without an exterior continuity
assumption on $(\Sigma_{\nu,\lambda} \setminus \Omega) \times \mathbb{R}$, no slab threshold
$l_0 > 0$ forces $w(x, t) = 0$ for every $(x, t) \in \mathbb{R}^n \times (-\infty, t_0]$. -/
theorem narrowRegionPrinciple_not_pointwise_zero_everywhere :
    ¬ ∀ {n : ℕ} {s ε : ℝ}, 0 < s → s < 1 → 0 < ε →
      ∀ {ν : EuclideanSpace ℝ (Fin n)}, ‖ν‖ = 1 → ∀ (lam C₀ : ℝ),
      ∃ l₀ : ℝ, 0 < l₀ ∧
        ∀ {l : ℝ}, 0 < l → l < l₀ →
        ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}, IsOpen Ω → Bornology.IsBounded Ω →
          (∀ x ∈ Ω, x ∈ leftHalfSpace ν lam ∧ lam - l < inner ℝ x ν) →
        ∀ {w c : EuclideanSpace ℝ (Fin n) → ℝ → ℝ},
          IsParabolicHolderLoc n (s + ε) Ω Set.univ w →
          IsSlowlyIncreasing n s w →
          AEStronglyMeasurable (Function.uncurry w) volume →
          LowerSemicontinuousOn (Function.uncurry w) (closure Ω ×ˢ Set.univ) →
          (∃ M : ℝ, ∀ x ∈ Ω, ∀ t : ℝ, M ≤ w x t) →
          (∀ x ∈ Ω, ∀ t : ℝ, c x t ≤ C₀) →
          (∀ x ∈ Ω, ∀ t : ℝ, fractionalHeatOp n s w x t = c x t * w x t) →
          (∀ x ∈ leftHalfSpace ν lam \ Ω, ∀ t : ℝ, 0 ≤ w x t) →
          (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), w (reflectAcross ν lam x) t = -w x t) →
          ∀ {x₀ : EuclideanSpace ℝ (Fin n)}, x₀ ∈ Ω → ∀ (t₀ : ℝ), w x₀ t₀ = 0 →
          ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ t ≤ t₀, w x t = 0 := by
  intro hall
  have hν1 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
  obtain ⟨l₀, hl₀_pos, hl₀⟩ := hall (n := 1) (s := 1 / 2) (ε := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) hν1 0 0
  obtain ⟨Ω, x₀, _, w, c, hΩ_open, hΩ_bdd, hΩ_slab, hx₀_mem, hw_loc, hw_slow, hw_meas,
    hw_lsc, hw_bdd, hc_ub, hw_eq, hw_nonneg, hw_anti, hw_zero, _, _, _, hnot_all⟩ :=
    narrowRegionPrinciple_eq_zero_counterexample (1 / 2) (1 / 4) hν1 0 0 (half_pos hl₀_pos) 0
  exact hnot_all (hl₀ (half_pos hl₀_pos) (half_lt_self hl₀_pos) hΩ_open hΩ_bdd hΩ_slab
    hw_loc hw_slow hw_meas hw_lsc hw_bdd hc_ub hw_eq (fun x hx t ↦ hw_nonneg x hx.1 t)
    hw_anti hx₀_mem 0 hw_zero)

end

end Papers.arxiv_2306_11554

end
