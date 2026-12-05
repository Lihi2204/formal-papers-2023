module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import PaperLib.Probability.Moments.Isserlis
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-!
# Multivariate Gaussian Method of Moments

This module proves multivariate convergence in distribution to a centered multivariate Gaussian
`multivariateGaussian 0 S` on `EuclideanSpace ℝ ι` from convergence of all finite mixed monomial
moments, combining Cramér-Wold (`TendstoInDistribution.of_tendsto_charFun`) with the univariate
characteristic-function method of moments (`ProbabilityMeasure.tendsto_charFun_of_moments`).

## Main declarations

- `tendstoInDistribution_multivariateGaussian_of_moments`
- `tendstoInDistribution_multivariateGaussian_of_moments_of_bdd`

## Source correspondence

- `main.tex` (`arXiv:2312.15774v1`):
  - Section 1.1 (`\label{thm:main}`, lines 214–226) and Section 2 (`\label{lem:general}`,
    lines 371–389).

## Formalization notes

None.
-/

public section

open Finset Filter MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators Complex ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory

/-! ### 4. Multivariate Gaussian Method of Moments -/

private lemma inner_pow_mem_monomial_span {ι : Type*} [Fintype ι] (t : EuclideanSpace ℝ ι)
    (k : ℕ) :
    (fun y : EuclideanSpace ℝ ι ↦ ⟪y, t⟫ ^ k) ∈
      Submodule.span ℝ (Set.range fun m : ι → ℕ ↦ fun y : EuclideanSpace ℝ ι ↦ ∏ i, y i ^ m i) := by
  let M : Set (EuclideanSpace ℝ ι → ℝ) :=
    Set.range fun m : ι → ℕ ↦ fun y : EuclideanSpace ℝ ι ↦ ∏ i, y i ^ m i
  let S : Submodule ℝ (EuclideanSpace ℝ ι → ℝ) := Submodule.span ℝ M
  have hmul_coord : ∀ (i : ι) (f : EuclideanSpace ℝ ι → ℝ),
      f ∈ S → (fun y ↦ y i * f y) ∈ S := by
    intro i f hf
    refine Submodule.span_induction (p := fun g _ ↦ (fun y ↦ y i * g y) ∈ S)
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨m, rfl⟩
      classical
      refine Submodule.subset_span ⟨fun j ↦ if j = i then m i + 1 else m j, ?_⟩
      ext y
      have heq : ∀ j : ι,
          y j ^ (if j = i then m i + 1 else m j) =
            (if j = i then y i else 1) * y j ^ m j := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [pow_succ']
        · simp [hj]
      simp_rw [heq, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp
    · have hz : (fun y : EuclideanSpace ℝ ι ↦ y i * (0 : EuclideanSpace ℝ ι → ℝ) y) = 0 := by
        ext y; simp
      rw [hz]
      exact S.zero_mem
    · intro g₁ g₂ _ _ hg₁ hg₂
      have heq : (fun y ↦ y i * (g₁ + g₂) y) =
          (fun y ↦ y i * g₁ y) + fun y ↦ y i * g₂ y := by
        ext y; simp [mul_add]
      rw [heq]
      exact S.add_mem hg₁ hg₂
    · intro c g _ hg
      have heq : (fun y ↦ y i * (c • g) y) = c • (fun y ↦ y i * g y) := by
        ext y; simp [smul_eq_mul]; ring
      rw [heq]
      exact S.smul_mem c hg
  have hmul_inner : ∀ f : EuclideanSpace ℝ ι → ℝ,
      f ∈ S → (fun y ↦ ⟪y, t⟫ * f y) ∈ S := fun f hf ↦ by
    have heq : (fun y : EuclideanSpace ℝ ι ↦ ⟪y, t⟫ * f y) =
        ∑ i : ι, (t i) • (fun y ↦ y i * f y) := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [heq]
    exact S.sum_mem fun i _ ↦ S.smul_mem (t i) (hmul_coord i f hf)
  induction k with
  | zero =>
    refine Submodule.subset_span ⟨fun _ ↦ 0, ?_⟩
    ext y; simp
  | succ k ih =>
    have heq : (fun y : EuclideanSpace ℝ ι ↦ ⟪y, t⟫ ^ (k + 1)) =
        fun y ↦ ⟪y, t⟫ * ⟪y, t⟫ ^ k := by
      ext y; ring
    rw [heq]
    exact hmul_inner _ ih

private lemma integrable_and_tendsto_of_mem_monomial_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)}
    {X : ∀ N, Ω N → EuclideanSpace ℝ ι}
    (hX_int : ∀ N (m : ι → ℕ), Integrable (fun ω ↦ ∏ i, X N ω i ^ m i) (P N))
    (hmom : ∀ m : ι → ℕ, Tendsto (fun N ↦ ∫ ω, (∏ i : ι, X N ω i ^ m i) ∂(P N)) atTop
      (𝓝 (∫ z : EuclideanSpace ℝ ι, (∏ i : ι, z i ^ m i) ∂(multivariateGaussian 0 S))))
    {f : EuclideanSpace ℝ ι → ℝ}
    (hf : f ∈ Submodule.span ℝ
      (Set.range fun m : ι → ℕ ↦ fun y : EuclideanSpace ℝ ι ↦ ∏ i, y i ^ m i)) :
    (∀ N, Integrable (fun ω ↦ f (X N ω)) (P N)) ∧
      Integrable f (multivariateGaussian 0 S) ∧
      Tendsto (fun N ↦ ∫ ω, f (X N ω) ∂(P N)) atTop
        (𝓝 (∫ z : EuclideanSpace ℝ ι, f z ∂(multivariateGaussian 0 S))) := by
  refine Submodule.span_induction
    (p := fun g _ ↦
      (∀ N, Integrable (fun ω ↦ g (X N ω)) (P N)) ∧
        Integrable g (multivariateGaussian 0 S) ∧
        Tendsto (fun N ↦ ∫ ω, g (X N ω) ∂(P N)) atTop
          (𝓝 (∫ z : EuclideanSpace ℝ ι, g z ∂(multivariateGaussian 0 S))))
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨m, rfl⟩
    refine ⟨fun N ↦ hX_int N m, ?_, hmom m⟩
    have hpow : (fun z : EuclideanSpace ℝ ι ↦ ∏ i : ι, z i ^ m i) =
        fun z ↦ ∏ u ∈ (Finset.univ : Finset ι).sigma (fun i ↦ Finset.range (m i)), z u.1 := by
      ext z
      rw [Finset.prod_sigma]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    change Integrable (fun z : EuclideanSpace ℝ ι ↦ ∏ i : ι, z i ^ m i) (multivariateGaussian 0 S)
    rw [hpow]
    exact integrable_prod_eval_multivariateGaussian_zero S _ _
  · exact ⟨fun _ ↦ integrable_zero _ _ _, integrable_zero _ _ _, by simp⟩
  · rintro g₁ g₂ _ _ ⟨hg₁_X, hg₁_Z, hg₁_lim⟩ ⟨hg₂_X, hg₂_Z, hg₂_lim⟩
    refine ⟨fun N ↦ (hg₁_X N).add (hg₂_X N), hg₁_Z.add hg₂_Z, ?_⟩
    have hX_eq : ∀ N, (∫ ω, (g₁ + g₂) (X N ω) ∂(P N)) =
        (∫ ω, g₁ (X N ω) ∂(P N)) + ∫ ω, g₂ (X N ω) ∂(P N) := fun N ↦
      integral_add (hg₁_X N) (hg₂_X N)
    have hZ_eq : (∫ z : EuclideanSpace ℝ ι, (g₁ + g₂) z ∂(multivariateGaussian 0 S)) =
        (∫ z, g₁ z ∂(multivariateGaussian 0 S)) + ∫ z, g₂ z ∂(multivariateGaussian 0 S) :=
      integral_add hg₁_Z hg₂_Z
    simp_rw [hX_eq, hZ_eq]
    exact hg₁_lim.add hg₂_lim
  · rintro c g _ ⟨hg_X, hg_Z, hg_lim⟩
    refine ⟨fun N ↦ (hg_X N).const_mul c, hg_Z.const_mul c, ?_⟩
    have hX_eq : ∀ N, (∫ ω, (c • g) (X N ω) ∂(P N)) = c * ∫ ω, g (X N ω) ∂(P N) := fun N ↦
      integral_const_mul c _
    have hZ_eq : (∫ z : EuclideanSpace ℝ ι, (c • g) z ∂(multivariateGaussian 0 S)) =
        c * ∫ z, g z ∂(multivariateGaussian 0 S) :=
      integral_const_mul c _
    simp_rw [hX_eq, hZ_eq]
    exact hg_lim.const_mul c

private lemma map_inner_multivariateGaussian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (fun z : EuclideanSpace ℝ ι ↦ ⟪z, t⟫) =
      gaussianReal 0 ⟨t.ofLp ⬝ᵥ S.mulVec t.ofLp, hS.dotProduct_mulVec_nonneg t.ofLp⟩ := by
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) :=
    ((InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ ι)).toContinuousLinearMap) t
  have hL : (fun z : EuclideanSpace ℝ ι ↦ ⟪z, t⟫) = L := by
    ext z
    simp [L, real_inner_comm]
  rw [hL, IsGaussian.map_eq_gaussianReal]
  congr 1
  · rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian,
      map_zero]
  · apply NNReal.coe_injective
    have hvar : Var[L; multivariateGaussian 0 S] =
        covarianceBilin (multivariateGaussian 0 S) t t := by
      have hcomm : (L : EuclideanSpace ℝ ι → ℝ) = fun z ↦ ⟪t, z⟫ := by
        ext z; simp [L]
      rw [hcomm, ← covarianceBilin_self (μ := multivariateGaussian 0 S) IsGaussian.memLp_two_id t]
    rw [hvar, covarianceBilin_multivariateGaussian hS]
    change (t.ofLp ⬝ᵥ S *ᵥ t.ofLp).toNNReal.1 = t.ofLp ⬝ᵥ S *ᵥ t.ofLp
    exact Real.coe_toNNReal _ (hS.dotProduct_mulVec_nonneg t.ofLp)

/-- **Multivariate Gaussian method of moments (`Integrable` moments form)**:
if `X N : Ω N → EuclideanSpace ℝ ι` has all finite mixed moments integrable for every `N` and
converging as `N → ∞` to the corresponding mixed moments of `multivariateGaussian 0 Σ`, where
`Σ.PosSemidef`, then `X N` converges in distribution to `id` under `multivariateGaussian 0 Σ`. -/
theorem tendstoInDistribution_multivariateGaussian_of_moments
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {X : ∀ N, Ω N → EuclideanSpace ℝ ι}
    (hX_meas : ∀ N, AEMeasurable (X N) (P N))
    (hX_int : ∀ N (m : ι → ℕ), Integrable (fun ω ↦ ∏ i, X N ω i ^ m i) (P N))
    (hmom : ∀ m : ι → ℕ, Tendsto (fun N ↦ ∫ ω, (∏ i : ι, X N ω i ^ m i) ∂(P N)) atTop
      (𝓝 (∫ z : EuclideanSpace ℝ ι, (∏ i : ι, z i ^ m i) ∂(multivariateGaussian 0 S)))) :
    TendstoInDistribution X atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P
      (multivariateGaussian 0 S) := by
  refine TendstoInDistribution.of_tendsto_charFun hX_meas aemeasurable_id fun t ↦ ?_
  let proj : EuclideanSpace ℝ ι → ℝ := fun z ↦ ⟪z, t⟫
  have hproj_cont : Continuous proj := continuous_id.inner continuous_const
  let v : ℝ≥0 := ⟨t.ofLp ⬝ᵥ S.mulVec t.ofLp, hS.dotProduct_mulVec_nonneg t.ofLp⟩
  have hZ_map : (multivariateGaussian 0 S).map proj = gaussianReal 0 v :=
    map_inner_multivariateGaussian_zero t hS
  have hcf_1d : ∀ k : ℕ,
      (∀ N, Integrable (fun ω ↦ proj (X N ω) ^ k) (P N)) ∧
        Integrable (fun z ↦ proj z ^ k) (multivariateGaussian 0 S) ∧
        Tendsto (fun N ↦ ∫ ω, proj (X N ω) ^ k ∂(P N)) atTop
          (𝓝 (∫ z, proj z ^ k ∂(multivariateGaussian 0 S))) := fun k ↦
    integrable_and_tendsto_of_mem_monomial_span hX_int hmom
      (inner_pow_mem_monomial_span t k)
  let μs : ℕ → ProbabilityMeasure ℝ := fun N ↦
    ⟨(P N).map (fun ω ↦ proj (X N ω)),
      (Measure.isProbabilityMeasure_map_iff (hproj_cont.measurable.comp_aemeasurable
        (hX_meas N))).mpr inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v, inferInstance⟩
  have h1d : Tendsto (fun N ↦ charFun (μs N : Measure ℝ) 1) atTop
      (𝓝 (charFun (ν : Measure ℝ) 1)) := by
    refine ProbabilityMeasure.tendsto_charFun_of_moments
      (μs := μs) (ν := ν) ?_ ?_ ?_ ?_ 1
    · intro k
      change Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 v)
      rw [← hZ_map]
      exact (integrable_map_measure (measurable_id.pow_const k).aestronglyMeasurable
        hproj_cont.measurable.aemeasurable).mpr (hcf_1d k).2.1
    · intro k
      refine Eventually.of_forall fun N ↦ ?_
      change Integrable (fun x : ℝ ↦ x ^ k) ((P N).map (fun ω ↦ proj (X N ω)))
      exact (integrable_map_measure (g := fun x : ℝ ↦ x ^ k) (f := fun ω ↦ proj (X N ω))
        (measurable_id.pow_const k).aestronglyMeasurable
        (hproj_cont.measurable.comp_aemeasurable (hX_meas N))).mpr ((hcf_1d k).1 N)
    · intro k
      change Tendsto (fun N ↦ ∫ x : ℝ, x ^ k ∂((P N).map (fun ω ↦ proj (X N ω)))) atTop
        (𝓝 (∫ x : ℝ, x ^ k ∂gaussianReal 0 v))
      rw [← hZ_map, integral_map (f := fun x : ℝ ↦ x ^ k)
        hproj_cont.measurable.aemeasurable
        (measurable_id.pow_const k).aestronglyMeasurable]
      exact ((hcf_1d k).2.2).congr fun N ↦ (integral_map (f := fun x : ℝ ↦ x ^ k)
        (hproj_cont.measurable.comp_aemeasurable (hX_meas N))
        (measurable_id.pow_const k).aestronglyMeasurable).symm
    · intro u
      change Tendsto (fun m ↦ u ^ (2 * m) / ((2 * m).factorial : ℝ) *
          ∫ x : ℝ, x ^ (2 * m) ∂gaussianReal 0 v) atTop (𝓝 0)
      exact tendsto_even_moment_div_factorial_gaussianReal 0 v u
  have hL : ∀ N, charFun ((P N).map (X N)) t = charFun (μs N : Measure ℝ) 1 := fun N ↦ by
    change charFun ((P N).map (X N)) t = charFun ((P N).map (fun ω ↦ proj (X N ω))) 1
    rw [charFun_apply, charFun_apply_real, integral_map (hX_meas N) (by fun_prop),
      integral_map (φ := fun ω ↦ proj (X N ω))
        (hproj_cont.measurable.comp_aemeasurable (hX_meas N)) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [proj]
    rw [Complex.ofReal_one, one_mul, mul_comm (⟪X N ω, t⟫ : ℂ)]
  have hR : charFun ((multivariateGaussian 0 S).map id) t = charFun (ν : Measure ℝ) 1 := by
    change charFun ((multivariateGaussian 0 S).map id) t = charFun (gaussianReal 0 v) 1
    rw [Measure.map_id, ← hZ_map, charFun_apply, charFun_apply_real,
      integral_map hproj_cont.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [proj]
    rw [Complex.ofReal_one, one_mul, mul_comm (⟪z, t⟫ : ℂ)]
  exact (h1d.congr' (Eventually.of_forall fun N ↦ (hL N).symm)).trans (by rw [hR])

/-- Bounded-moment specialization of `tendstoInDistribution_multivariateGaussian_of_moments`:
if each `X N` is uniformly bounded in norm (e.g. finite spin-glass configurations and Talagrand
basis variables) and all mixed moments converge to those of `multivariateGaussian 0 Σ`, then
`X N` converges in distribution to `id` under `multivariateGaussian 0 Σ`. -/
theorem tendstoInDistribution_multivariateGaussian_of_moments_of_bdd
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {X : ∀ N, Ω N → EuclideanSpace ℝ ι}
    (hX_meas : ∀ N, AEMeasurable (X N) (P N))
    (hX_bdd : ∀ N, ∃ B : ℝ, ∀ ω, ‖X N ω‖ ≤ B)
    (hmom : ∀ m : ι → ℕ, Tendsto (fun N ↦ ∫ ω, (∏ i : ι, X N ω i ^ m i) ∂(P N)) atTop
      (𝓝 (∫ z : EuclideanSpace ℝ ι, (∏ i : ι, z i ^ m i) ∂(multivariateGaussian 0 S)))) :
    TendstoInDistribution X atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P
      (multivariateGaussian 0 S) := by
  refine tendstoInDistribution_multivariateGaussian_of_moments hS hX_meas ?_ hmom
  intro N m
  obtain ⟨B, hB⟩ := hX_bdd N
  let B' : ℝ := max B 0
  have hB' : ∀ ω, ‖X N ω‖ ≤ B' := fun ω ↦ (hB ω).trans (le_max_left B 0)
  refine Integrable.of_bound ?_ (∏ i : ι, B' ^ m i) (ae_of_all _ fun ω ↦ ?_)
  · exact (continuous_finsetProd _ fun i _ ↦
      ((EuclideanSpace.proj i).continuous.pow (m i))).aestronglyMeasurable.comp_aemeasurable
      (hX_meas N)
  · rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((PiLp.norm_apply_le (X N ω) i).trans (hB' ω)) (m i)

end Papers.arxiv_2312_15774
