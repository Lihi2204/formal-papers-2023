module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengle Zhang, Jiazu Zhou, "An affine
   isoperimetric inequality for log-concave functions", arXiv:2310.12413,
   https://arxiv.org/abs/2310.12413, DOI: https://doi.org/10.1016/j.aam.2025.102956. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12413.TransportLemma

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Equality Rigidity and Counterexample for Mass-Transport Lemma 5.3

This module completes the formalization of Lemma 5.3 (`\label{Le.key}`, `L728--786`) of Zengle
Zhang and Jiazu Zhou, *An affine isoperimetric inequality for log-concave functions*
(`arXiv:2310.12413`):

- **Discrete orthonormal sphere rigidity (`lemma_5_3_sphere_rigidity`)**: for any measurable
  isotropic embedding $h : \mathbb{R}^n \to S^n$ with $h_i > 0$ on $\mathrm{supp}(\nu)$ and
  $h_i^{-1} \in L^1(\nu)$, equality holds in Lemma 5.3 if and only if the pushforward measure
  $\sigma = h_\# \nu$ on $S^n$ is $\sum_{j=1}^{n+1} \delta_{u_j}$ for an orthonormal basis
  $u_1, \dots, u_{n+1}$ of $\mathbb{R}^{n+1}$ with $(u_j)_i = (n + 1)^{-1/2}$.
- **Paper's equality `iff` (`lemma_5_3_eq_iff`, `L733--738`)**: for continuous $h$, equality holds
  if and only if $h_i$ is constant on $\mathrm{supp}(\nu)$ and $\prod_{j=1}^{n+1}
  \tau'(\langle y, h(x_j) \rangle)$ is constant across linearly independent tuples.
- **Signed-coordinate counterexample (`lemma_5_3_counterexample_signed`)**: explicit $n = 1$
  continuous isotropic embedding with $h_2 \ne 0$ on $\mathrm{supp}(\nu)$ violating `(5.4)` when
  $h_2$ changes sign (`README.md#formalization-notes` Discrepancy 1).

## Main declarations

- `Papers.arxiv_2310_12413.lemma_5_3_sphere_rigidity`
- `Papers.arxiv_2310_12413.lemma_5_3_eq_iff`
- `Papers.arxiv_2310_12413.lemma_5_3_counterexample_signed`

## Source correspondence

Corresponds to `Functional-LYZ-Inequality.tex` (`arXiv:2310.12413`), Section 5, `L733--786`.

## Formalization Notes

Documents and witnesses Discrepancy 1 of `README.md#formalization-notes` via
`lemma_5_3_counterexample_signed` (`h_i > 0` on $\mathrm{supp}(\nu)$ is indispensable).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_12413

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Matrix Pointwise RealInnerProductSpace Topology

/-- Any point of an open measure-zero set lies outside `μ.support`. -/
lemma notMem_support_of_isOpen_measure_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {U : Set X} (hU : IsOpen U) (hμU : μ U = 0)
    {x : X} (hxU : x ∈ U) : x ∉ μ.support := by
  intro hx
  rw [Measure.mem_support_iff] at hx
  have hev : ∀ᶠ s in (𝓝 x).smallSets, s ⊆ U :=
    Filter.eventually_smallSets_subset.mpr (hU.mem_nhds hxU)
  obtain ⟨s, hs_pos, hs_sub⟩ := (hx.and_eventually hev).exists
  exact hs_pos.ne' (measure_mono_null hs_sub hμU)

/-- Evaluation of a finite sum of measures on a set. -/
lemma measure_finset_sum_apply {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (μ : ι → Measure X) (A : Set X) :
    (∑ j ∈ s, μ j) A = ∑ j ∈ s, μ j A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Integrability and Bochner integral against a finite sum of Dirac measures. -/
lemma integrable_and_integral_finset_sum_dirac {X ι E : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (u : ι → X) {f : X → E} (hf : StronglyMeasurable f) :
    Integrable f (∑ j ∈ s, Measure.dirac (u j)) ∧
      ∫ x, f x ∂(∑ j ∈ s, Measure.dirac (u j)) = ∑ j ∈ s, f (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hda : Integrable f (Measure.dirac (u a)) := integrable_dirac (by simp)
    exact ⟨integrable_add_measure.mpr ⟨hda, ih.1⟩,
      by rw [integral_add_measure hda ih.1, integral_dirac' f (u a) hf, ih.2]⟩

/-- Continuity of `y ↦ (transportDerivCLM ν h i y).det` for dominated convergence in the equality
case of Lemma 5.3. -/
private lemma continuous_det_transportDerivCLM {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh_meas : Measurable h) {i : Fin (n + 1)}
    (hi_inv_int : Integrable (fun x ↦ ((h x).1 i)⁻¹) ν) :
    Continuous (fun y ↦ (transportDerivCLM ν h i y).det) := by
  have hfun : (fun y ↦ (transportDerivCLM ν h i y).det) =
      fun y ↦ (weightedMomentMatrix ν (fun x ↦ (h x).1)
        (fun x ↦ deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i)).det :=
    funext fun y ↦ det_transportDerivCLM ν h i y
  rw [hfun]
  refine Continuous.matrix_det (continuous_matrix fun j k ↦ ?_)
  rw [continuous_iff_continuousAt]
  intro y₀
  have hH_meas : Measurable (fun x ↦ (h x).1) := continuous_subtype_val.measurable.comp hh_meas
  set R : ℝ := ‖y₀‖ + 1
  refine Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) continuous_transportTau_and_derivs.2.2.continuousOn
  set C₂ : ℝ := max M₂ 0
  set K_int : ℝ := ∫ x, ‖((h x).1 i)⁻¹‖ ∂ν
  have hK_nn : 0 ≤ K_int := integral_nonneg fun _ ↦ norm_nonneg _
  have hC₂_nn : 0 ≤ C₂ := le_max_right _ _
  set δ : ℝ := min 1 (ε / (C₂ * K_int + 1))
  refine ⟨δ, lt_min zero_lt_one (div_pos hε (by positivity)), fun y hy ↦ ?_⟩
  have hy_lt : ‖y - y₀‖ < δ := by simpa [dist_eq_norm] using hy
  have hy_le1 : ‖y - y₀‖ ≤ 1 := hy_lt.le.trans (min_le_left _ _)
  dsimp only
  rw [weightedMomentMatrix_apply, weightedMomentMatrix_apply, Real.dist_eq]
  have hint_y : Integrable
      (fun x ↦ (deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) * ((h x).1 j * (h x).1 k)) ν := by
    simpa [EuclideanSpace.inner_single_left] using
      integrable_mul_inner_of_unit hH_meas
        (fun x ↦ mem_sphere_zero_iff_norm.mp (h x).2)
        (integrable_deriv_div_coord hh_meas hi_inv_int y)
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
  have hint_y0 : Integrable
      (fun x ↦ (deriv transportTau ⟪y₀, (h x).1⟫ / (h x).1 i) * ((h x).1 j * (h x).1 k)) ν := by
    simpa [EuclideanSpace.inner_single_left] using
      integrable_mul_inner_of_unit hH_meas
        (fun x ↦ mem_sphere_zero_iff_norm.mp (h x).2)
        (integrable_deriv_div_coord hh_meas hi_inv_int y₀)
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
  rw [← integral_sub hint_y hint_y0, ← Real.norm_eq_abs]
  have hle_int : ‖∫ x, ((deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) * ((h x).1 j * (h x).1 k) -
      (deriv transportTau ⟪y₀, (h x).1⟫ / (h x).1 i) * ((h x).1 j * (h x).1 k)) ∂ν‖ ≤
      C₂ * K_int * ‖y - y₀‖ := by
    calc ‖∫ x, ((deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) * ((h x).1 j * (h x).1 k) -
            (deriv transportTau ⟪y₀, (h x).1⟫ / (h x).1 i) * ((h x).1 j * (h x).1 k)) ∂ν‖
        ≤ ∫ x, ‖(deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) * ((h x).1 j * (h x).1 k) -
            (deriv transportTau ⟪y₀, (h x).1⟫ / (h x).1 i) * ((h x).1 j * (h x).1 k)‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, (C₂ * ‖y - y₀‖) * ‖((h x).1 i)⁻¹‖ ∂ν := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hi_inv_int.norm.const_mul _) (ae_of_all _ fun x ↦ ?_)
          have hnorm1 : ‖(h x).1‖ = 1 := mem_sphere_zero_iff_norm.mp (h x).2
          have hj1 : |(h x).1 j| ≤ 1 := by
            simpa [Real.norm_eq_abs, hnorm1] using PiLp.norm_apply_le (h x).1 j
          have hk1 : |(h x).1 k| ≤ 1 := by
            simpa [Real.norm_eq_abs, hnorm1] using PiLp.norm_apply_le (h x).1 k
          have hjk1 : |(h x).1 j * (h x).1 k| ≤ 1 := by
            rw [abs_mul]
            simpa using mul_le_mul hj1 hk1 (abs_nonneg _) zero_le_one
          have hrew : (deriv transportTau ⟪y, (h x).1⟫ / (h x).1 i) * ((h x).1 j * (h x).1 k) -
              (deriv transportTau ⟪y₀, (h x).1⟫ / (h x).1 i) * ((h x).1 j * (h x).1 k) =
              (deriv transportTau ⟪y, (h x).1⟫ - deriv transportTau ⟪y₀, (h x).1⟫) *
                ((h x).1 j * (h x).1 k) * ((h x).1 i)⁻¹ := by ring
          dsimp only
          rw [hrew, Real.norm_eq_abs, abs_mul, abs_mul, ← Real.norm_eq_abs (((h x).1 i)⁻¹)]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have ha_mem : ⟪y₀, (h x).1⟫ ∈ Icc (-R) R := by
            have h1 := abs_real_inner_le_norm y₀ (h x).1
            rw [hnorm1, mul_one, abs_le] at h1
            exact ⟨by dsimp [R]; linarith, by dsimp [R]; linarith⟩
          have hb_mem : ⟪y, (h x).1⟫ ∈ Icc (-R) R := by
            have h1 := abs_real_inner_le_norm y (h x).1
            have h2 : ‖y‖ ≤ R := by
              calc ‖y‖ = ‖y₀ + (y - y₀)‖ := by abel_nf
                _ ≤ ‖y₀‖ + ‖y - y₀‖ := norm_add_le _ _
                _ ≤ R := by dsimp [R]; linarith
            rw [hnorm1, mul_one, abs_le] at h1
            exact ⟨by linarith, by linarith⟩
          have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (C := C₂)
            (fun t _ ↦ (hasDerivAt_deriv_transportTau t).differentiableAt)
            (fun t ht ↦ (hM₂ t ht).trans (le_max_left M₂ (0 : ℝ)))
            (convex_Icc (-R) R) ha_mem hb_mem
          rw [Real.norm_eq_abs, Real.norm_eq_abs, ← inner_sub_left] at hlip
          have hcs : |⟪y - y₀, (h x).1⟫| ≤ ‖y - y₀‖ := by
            simpa [hnorm1] using abs_real_inner_le_norm (y - y₀) (h x).1
          have hd_le : |deriv transportTau ⟪y, (h x).1⟫ - deriv transportTau ⟪y₀, (h x).1⟫| ≤
              C₂ * ‖y - y₀‖ := hlip.trans (mul_le_mul_of_nonneg_left hcs hC₂_nn)
          exact (mul_le_of_le_one_right (abs_nonneg _) hjk1).trans hd_le
      _ = C₂ * K_int * ‖y - y₀‖ := by rw [integral_const_mul]; dsimp [K_int]; ring
  have hy_bound : ‖y - y₀‖ < ε / (C₂ * K_int + 1) :=
    lt_of_lt_of_le hy_lt (min_le_right _ _)
  have hden_pos : 0 < C₂ * K_int + 1 := by positivity
  have h1 : ‖y - y₀‖ * (C₂ * K_int + 1) < ε := (lt_div_iff₀ hden_pos).mp hy_bound
  nlinarith [norm_nonneg (y - y₀)]

/-- **Pushforward equality characterization on $S^n$ for Lemma 5.3**: for any measurable isotropic
embedding $h : \mathbb{R}^n \to S^n$ with $h_i > 0$ on $\mathrm{supp}(\nu)$,
$h_i^{-1} \in L^1(\nu)$, and $e^{-z_i}$ integrable on $T(\mathbb{R}^{n+1})$, equality
$$\int_{T(\mathbb{R}^{n+1})} e^{-z_i} \, \mathrm{d}z = (n + 1)^{(n+1)/2}$$
holds if and only if there exists an orthonormal basis $u_1, \dots, u_{n+1} \in S^n$ of
$\mathbb{R}^{n+1}$ with $(u_j)_i = (n + 1)^{-1/2}$ for every $j$ such that the pushforward measure
$\sigma = h_\# \nu$ on $S^n$ is the sum of Dirac masses
$$\sigma = \sum_{j=1}^{n+1} \delta_{u_j}.$$ -/
theorem lemma_5_3_sphere_rigidity {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh : IsMeasurableIsotropicEmbedding ν h) {i : Fin (n + 1)}
    (hi_pos : ∀ x ∈ ν.support, 0 < (h x).1 i)
    (hi_inv_int : Integrable (fun x ↦ ((h x).1 i)⁻¹) ν)
    (hint_range : IntegrableOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.exp (-z i))
      (Set.range (transportMap ν h i)) volume) :
    (∫ z in Set.range (transportMap ν h i), Real.exp (-z i)) =
        ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) ↔
      ∃ u : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        Orthonormal ℝ (fun j ↦ (u j).1) ∧
          (∀ j : Fin (n + 1), (u j).1 i = (Real.sqrt ((n : ℝ) + 1))⁻¹) ∧
          ν.map h = ∑ j : Fin (n + 1), Measure.dirac (u j) := by
  have : IsFiniteMeasure ν := hh.measure_univ.1
  have hfderiv : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      HasFDerivWithinAt (transportMap ν h i) (transportDerivCLM ν h i y) Set.univ y :=
    fun y _ ↦ (hasFDerivAt_transportMap hh.1 hi_inv_int y).hasFDerivWithinAt
  have hinj : InjOn (transportMap ν h i) Set.univ :=
    (injective_transportMap hh hi_pos hi_inv_int).injOn
  have hint_cov : Integrable (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      |(transportDerivCLM ν h i y).det| * Real.exp (-(transportMap ν h i y) i)) volume := by
    have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
      hfderiv hinj (fun z ↦ Real.exp (-z i))
    rw [image_univ] at hiff
    simpa [IntegrableOn, Measure.restrict_univ, smul_eq_mul] using hiff.mp hint_range
  have hcov_eq : (∫ z in Set.range (transportMap ν h i), Real.exp (-z i)) =
      ∫ y : EuclideanSpace ℝ (Fin (n + 1)),
        (transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i) := by
    rw [← image_univ, integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      hfderiv hinj, Measure.restrict_univ]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, abs_of_pos (pointwise_jacobian_bound hh hi_pos hi_inv_int y).1]
  have hint_rhs : Integrable (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i)) volume :=
    hint_cov.congr (ae_of_all _ fun y ↦ by
      dsimp only
      rw [abs_of_pos (pointwise_jacobian_bound hh hi_pos hi_inv_int y).1])
  have hgauss := totalMass_exp_neg_posDef (Matrix.PosDef.one :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).PosDef)
  have hquad1 : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
      Real.exp (-dotProduct y.ofLp ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ y.ofLp))) =
      fun y ↦ Real.exp (-‖y‖ ^ 2) := by
    ext y
    rw [Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
  rw [hquad1, Matrix.det_one, Real.sqrt_one, div_one, Nat.cast_add, Nat.cast_one] at hgauss
  set c_fac : ℝ := (Real.pi / ((n : ℝ) + 1)) ^ (((n : ℝ) + 1) / 2)
  have hc_pos : 0 < c_fac := Real.rpow_pos_of_pos (div_pos Real.pi_pos (by positivity)) _
  have hprod_id : ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) * c_fac =
      Real.pi ^ (((n : ℝ) + 1) / 2) := by
    dsimp [c_fac]
    rw [← Real.mul_rpow (by positivity) (div_nonneg Real.pi_pos.le (by positivity)),
      mul_div_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)]
  have hT_cont : Continuous (transportMap ν h i) :=
    (show Differentiable ℝ (transportMap ν h i) from
      fun y ↦ (hasFDerivAt_transportMap hh.1 hi_inv_int y).differentiableAt).continuous
  have hdet_cont : Continuous (fun y ↦ (transportDerivCLM ν h i y).det) :=
    continuous_det_transportDerivCLM hh.1 hi_inv_int
  set σ := ν.map h
  have hσ_iso : IsIsotropicSphereMeasure σ := hh.isIsotropicSphereMeasure_map
  have : IsFiniteMeasure σ := hσ_iso.measure_univ.1
  constructor
  · intro hint_eq
    have hdiff_zero : ∫ y : EuclideanSpace ℝ (Fin (n + 1)),
        (c_fac * ((transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i)) -
          Real.exp (-‖y‖ ^ 2)) = 0 := by
      rw [integral_sub (hint_rhs.const_mul c_fac) hgauss.1, integral_const_mul,
        ← hcov_eq, hint_eq, ← totalMass_def, hgauss.2, mul_comm c_fac, hprod_id, sub_self]
    have hdiff_nn : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
        0 ≤ c_fac * ((transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i)) -
          Real.exp (-‖y‖ ^ 2) := fun y ↦ by
      have hle := (pointwise_jacobian_bound hh hi_pos hi_inv_int y).2.1
      dsimp [c_fac]; linarith
    have hdiff_cont : Continuous (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        c_fac * ((transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i)) -
          Real.exp (-‖y‖ ^ 2)) :=
      (continuous_const.mul
        (hdet_cont.mul (Real.continuous_exp.comp
          (((EuclideanSpace.proj i).continuous.comp hT_cont).neg)))).sub
        (Real.continuous_exp.comp ((continuous_norm.pow 2).neg))
    have hae_pt := (integral_eq_zero_iff_of_nonneg hdiff_nn
      ((hint_rhs.const_mul c_fac).sub hgauss.1)).mp hdiff_zero
    have hforall_pt : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
        Real.exp (-‖y‖ ^ 2) =
          c_fac * (transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i) := by
      intro y
      by_contra hne_y
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin (n + 1)) |
          c_fac * ((transportDerivCLM ν h i z).det * Real.exp (-(transportMap ν h i z) i)) -
            Real.exp (-‖z‖ ^ 2) ≠ 0} :=
        isOpen_ne_fun hdiff_cont continuous_const
      have hy_in : y ∈ {z : EuclideanSpace ℝ (Fin (n + 1)) |
          c_fac * ((transportDerivCLM ν h i z).det * Real.exp (-(transportMap ν h i z) i)) -
            Real.exp (-‖z‖ ^ 2) ≠ 0} := by
        change _ ≠ 0
        intro h0; apply hne_y; linarith
      exact (hopen.measure_pos volume ⟨y, hy_in⟩).ne' (ae_iff.mp hae_pt)
    have hae_hi : ∀ᵐ x ∂ν, (h x).1 i = (Real.sqrt ((n : ℝ) + 1))⁻¹ :=
      ((pointwise_jacobian_bound hh hi_pos hi_inv_int 0).2.2.mp (hforall_pt 0)).1
    have hσ_hi_ae : ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∂σ,
        u.1 i = (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
      have hm_set : MeasurableSet
          {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
            u.1 i ≠ (Real.sqrt ((n : ℝ) + 1))⁻¹} :=
        (isOpen_ne_fun ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)
          continuous_const).measurableSet
      rw [ae_iff]
      change (ν.map h) {u | u.1 i ≠ (Real.sqrt ((n : ℝ) + 1))⁻¹} = 0
      rw [Measure.map_apply hh.1 hm_set]
      exact ae_iff.mp hae_hi
    have hσ_hi_supp : ∀ u ∈ σ.support, u.1 i = (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
      intro u hu
      by_contra hne_u
      have hopen : IsOpen
          {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
            v.1 i ≠ (Real.sqrt ((n : ℝ) + 1))⁻¹} :=
        isOpen_ne_fun ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)
          continuous_const
      exact notMem_support_of_isOpen_measure_zero hopen (ae_iff.mp hσ_hi_ae) hne_u hu
    have hprod_const : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
        ∃ C : ℝ, ∀ u : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          (∀ j, u j ∈ σ.support) → LinearIndependent ℝ (fun j ↦ (u j).1) →
            ∏ j : Fin (n + 1),
              (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (u j).1⟫) = C := by
      intro y
      have hdet_y := ((pointwise_jacobian_bound hh hi_pos hi_inv_int y).2.2.mp (hforall_pt y)).2
      have hl_cont : Continuous
          (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
            Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫) :=
        continuous_const.mul
          (continuous_transportTau_and_derivs.2.1.comp
            (continuous_const.inner continuous_subtype_val))
      have hl_pos : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          0 < Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫ :=
        fun _ ↦ mul_pos (Real.sqrt_pos.mpr (by positivity)) (deriv_transportTau_eq_and_pos _).2
      exact (ball_barthe_sphere_eq_iff hσ_iso hl_cont hl_pos).mp hdet_y
    have hspan_top : Submodule.span ℝ (Subtype.val '' σ.support) = ⊤ := by
      by_contra hne_top
      have horth_ne : (Submodule.span ℝ (Subtype.val '' σ.support))ᗮ ≠ ⊥ :=
        fun hbot ↦ hne_top (Submodule.orthogonal_eq_bot_iff.mp hbot)
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let w : EuclideanSpace ℝ (Fin (n + 1)) := ‖v‖⁻¹ • v
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have hw_mem : w ∈ (Submodule.span ℝ (Subtype.val '' σ.support))ᗮ :=
        Submodule.smul_mem _ _ hv_mem
      have hiso_w : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          |⟪w, u.1⟫| ^ 2 ∂σ = 1 := by
        rw [← (dotProduct_mulVec_sphereMomentMatrix σ w).1, hσ_iso, Matrix.one_mulVec]
        have h1 : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
        rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
      have hae0 : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          |⟪w, u.1⟫| ^ 2) =ᵐ[σ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [σ.support_mem_ae] with u hu
        have h0 : ⟪w, u.1⟫ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal _ w).mp hw_mem u.1 (Submodule.subset_span ⟨u, hu, rfl⟩)
        simp [h0]
      rw [integral_congr_ae hae0, integral_const, smul_zero] at hiso_w
      norm_num at hiso_w
    obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent ℝ (Subtype.val '' σ.support)
    rw [hspan_top] at hspan_s
    have hfin_s : s.Finite := hli_s.finite
    let _ : Fintype s := hfin_s.fintype
    let B_s : Module.Basis s ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
      Module.Basis.mk hli_s (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hspan_s])
    have hcard_s : Fintype.card s = n + 1 := by
      have hfr := Module.finrank_eq_card_basis B_s
      rwa [finrank_euclideanSpace_fin, eq_comm] at hfr
    let eqv : Fin (n + 1) ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
    have hex_u : ∀ j : Fin (n + 1),
        ∃ z ∈ σ.support, z.1 = (eqv j : EuclideanSpace ℝ (Fin (n + 1))) :=
      fun j ↦ hs_sub (eqv j).2
    choose u hu_supp hu_eq using hex_u
    have hu_li : LinearIndependent ℝ (fun j : Fin (n + 1) ↦ (u j).1) := by
      have hcomp := hli_s.comp eqv eqv.injective
      simpa [Function.comp_def, hu_eq] using hcomp
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun j r ↦ (u j).1 r
    have hP_det_ne : P.det ≠ 0 := by
      intro hdet0
      rw [← Matrix.exists_vecMul_eq_zero_iff] at hdet0
      obtain ⟨c, hc_ne, hc0⟩ := hdet0
      have hcomb0 : ∑ j : Fin (n + 1), c j • (u j).1 = 0 := by
        ext r
        have hcr := congrFun hc0 r
        simp only [Matrix.vecMul, dotProduct, P, Matrix.of_apply, Pi.zero_apply] at hcr
        simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hcr
      exact hc_ne (Fintype.linearIndependent_iff.mp hu_li c hcomb0 |> fun h ↦ funext h)
    have hPt_det_ne : Pᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hsupp_eq_range : σ.support = Set.range u := by
      refine Subset.antisymm (fun z hz_supp ↦ ?_) (by rintro _ ⟨j, rfl⟩; exact hu_supp j)
      let c : Fin (n + 1) → ℝ := (Pᵀ)⁻¹ *ᵥ z.1.ofLp
      have hPt_c : Pᵀ *ᵥ c = z.1.ofLp := by
        dsimp [c]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Pᵀ (isUnit_iff_ne_zero.mpr hPt_det_ne),
          Matrix.one_mulVec]
      have hz_sum : z.1.ofLp = ∑ k : Fin (n + 1), c k • P k := by
        ext r; rw [← congrFun hPt_c r]; simp [Matrix.mulVec, dotProduct, P, mul_comm]
      have hc_ne0 : ∃ j : Fin (n + 1), c j ≠ 0 := by
        by_contra hall0
        push Not at hall0
        have hz0 : z.1.ofLp = 0 := by simp [hz_sum, hall0]
        have hnorm1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
        have hnorm0 : ‖z.1‖ = 0 := by
          have : z.1 = 0 := WithLp.ofLp_injective 2 hz0
          simp [this]
        linarith
      obtain ⟨j, hcj⟩ := hc_ne0
      have hupd_det : (P.updateRow j z.1.ofLp).det ≠ 0 := by
        rw [hz_sum, Matrix.det_updateRow_sum, smul_eq_mul]
        exact mul_ne_zero hcj hP_det_ne
      have hupd_rows_li := Matrix.linearIndependent_rows_of_det_ne_zero hupd_det
      let u_upd : Fin (n + 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
        Function.update u j z
      have hu_upd_supp : ∀ k : Fin (n + 1), u_upd k ∈ σ.support := fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simp [u_upd, hz_supp]
        · simp [u_upd, hkj, hu_supp k]
      have hu_upd_li : LinearIndependent ℝ (fun k : Fin (n + 1) ↦ (u_upd k).1) := by
        rw [Fintype.linearIndependent_iff] at hupd_rows_li ⊢
        intro g hg0 k
        refine hupd_rows_li g ?_ k
        ext r
        have hgr := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v r) hg0
        rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] at hgr
        simp only [Finset.sum_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hgr ⊢
        rw [← hgr]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        by_cases hk' : k' = j
        · subst hk'; simp [u_upd]
        · simp [u_upd, hk', P]
      refine ⟨j, Subtype.ext ?_⟩
      apply ext_inner_left ℝ
      intro y
      obtain ⟨C_y, hCy⟩ := hprod_const y
      have h1 := hCy u hu_supp hu_li
      have h2 := hCy u_upd hu_upd_supp hu_upd_li
      rw [← h1] at h2
      have hsN_ne : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have herase_ne : ∏ k ∈ Finset.univ.erase j,
          (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (u k).1⟫) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦
          mul_ne_zero hsN_ne (deriv_transportTau_eq_and_pos _).2.ne'
      have hp_upd : ∏ k : Fin (n + 1),
          (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (u_upd k).1⟫) =
          (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, z.1⟫) *
            ∏ k ∈ Finset.univ.erase j,
              (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (u k).1⟫) := by
        rw [← Finset.mul_prod_erase Finset.univ
          (fun k ↦ Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (u_upd k).1⟫)
          (Finset.mem_univ j)]
        simp only [u_upd, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      have hp_orig : ∏ k : Fin (n + 1),
          (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (u k).1⟫) =
          (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (u j).1⟫) *
            ∏ k ∈ Finset.univ.erase j,
              (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (u k).1⟫) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      rw [hp_upd, hp_orig] at h2
      have h_eq_tau' := mul_left_cancel₀ hsN_ne (mul_right_cancel₀ herase_ne h2)
      exact strictMono_deriv_transportTau.injective h_eq_tau'.symm
    have hu_inj : Function.Injective u := fun j k hjk ↦
      hu_li.injective (congrArg Subtype.val hjk)
    have hcompl0 : σ (Set.range u)ᶜ = 0 := by
      rw [← hsupp_eq_range]
      exact ae_iff.mp σ.support_mem_ae
    let w : Fin (n + 1) → ℝ := fun j ↦ σ.real {u j}
    have hint_σ_sum : ∀ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ,
        Integrable f σ → ∫ z, f z ∂σ = ∑ j : Fin (n + 1), w j * f (u j) := by
      intro f _
      have hae_ind : f =ᵐ[σ] fun z ↦
          ∑ j : Fin (n + 1), ({u j} : Set _).indicator (fun _ ↦ f (u j)) z := by
        filter_upwards [ae_iff.mpr hcompl0] with z hz
        obtain ⟨k, rfl⟩ := hz
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          exact Set.indicator_of_notMem
            (fun hmem ↦ hjk (hu_inj (mem_singleton_iff.mp hmem).symm)) _
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [integral_congr_ae hae_ind, integral_finsetSum Finset.univ fun j _ ↦
        (integrable_const (f (u j))).indicator (measurableSet_singleton (u j))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_indicator_const _ (measurableSet_singleton (u j)), smul_eq_mul]
    have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have hiso_quad : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
        ∫ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, |⟪v, z.1⟫| ^ 2 ∂σ =
          ‖v‖ ^ 2 := fun v ↦ by
      rw [← (dotProduct_mulVec_sphereMomentMatrix σ v).1, hσ_iso, Matrix.one_mulVec,
        ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hiso_rs : ∀ r s : Fin (n + 1),
        ∫ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, z.1 r * z.1 s ∂σ =
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) r s := by
      intro r s
      have hc_diag : ∀ q : Fin (n + 1),
          Integrable (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
            z.1 q * z.1 q) σ := fun q ↦
        ((((EuclideanSpace.proj q).continuous.comp continuous_subtype_val).mul
          ((EuclideanSpace.proj q).continuous.comp continuous_subtype_val))
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      have hd_val : ∀ q : Fin (n + 1),
          ∫ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, z.1 q * z.1 q ∂σ = 1 :=
          fun q ↦ by
        have hq := hiso_quad (EuclideanSpace.single q 1)
        rw [PiLp.norm_single, norm_one, one_pow] at hq
        simpa [EuclideanSpace.inner_single_left, sq_abs, sq] using hq
      by_cases hrs : r = s
      · subst hrs; simp [hd_val r]
      · have hsum := hiso_quad (EuclideanSpace.single r 1 + EuclideanSpace.single s 1)
        have hnorm2 : ‖(EuclideanSpace.single r (1 : ℝ) +
            EuclideanSpace.single s (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
          simp [EuclideanSpace.inner_single_left, hrs, Ne.symm hrs]
          norm_num
        rw [hnorm2] at hsum
        have hc_cross : Integrable
            (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ z.1 r * z.1 s) σ :=
          ((((EuclideanSpace.proj r).continuous.comp continuous_subtype_val).mul
            ((EuclideanSpace.proj s).continuous.comp continuous_subtype_val))
            |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        have hexpand : (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
            |⟪EuclideanSpace.single r (1 : ℝ) + EuclideanSpace.single s (1 : ℝ), z.1⟫| ^ 2) =
            fun z ↦ (z.1 r * z.1 r + z.1 s * z.1 s) + 2 * (z.1 r * z.1 s) := by
          ext z
          rw [sq_abs, inner_add_left, EuclideanSpace.inner_single_left,
            EuclideanSpace.inner_single_left, conj_trivial, one_mul, one_mul]
          ring
        have hdiag_rs : Integrable
            (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
              z.1 r * z.1 r + z.1 s * z.1 s) σ := (hc_diag r).add (hc_diag s)
        rw [hexpand, integral_add hdiag_rs (hc_cross.const_mul 2),
          integral_add (hc_diag r) (hc_diag s), integral_const_mul, hd_val r, hd_val s] at hsum
        simp only [Matrix.one_apply, hrs, ↓reduceIte]
        linarith
    have hPtDP_one : Pᵀ * Matrix.diagonal w * P = 1 := by
      ext r s
      rw [← hiso_rs r s]
      have hcont_rs : Continuous
          (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ z.1 r * z.1 s) :=
        ((EuclideanSpace.proj r).continuous.comp continuous_subtype_val).mul
          ((EuclideanSpace.proj s).continuous.comp continuous_subtype_val)
      rw [hint_σ_sum _ (hcont_rs.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, P,
        Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hw_eq1 : ∀ j : Fin (n + 1), w j = 1 := by
      have hcomm1 : (Matrix.diagonal w * P) * Pᵀ = 1 :=
        mul_eq_one_comm.mp (by rwa [Matrix.mul_assoc] at hPtDP_one)
      rw [Matrix.mul_assoc] at hcomm1
      intro j
      have hjj := congr_fun (congr_fun hcomm1 j) j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, P, Matrix.of_apply,
        Matrix.one_apply_eq] at hjj
      have hnorm_sq : ∑ x : Fin (n + 1), (u j).1 x * (u j).1 x = 1 := by
        have hn := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp (u j).2)
        rw [EuclideanSpace.norm_sq_eq, one_pow] at hn
        simpa [Real.norm_eq_abs, sq_abs, sq] using hn
      rw [hnorm_sq, mul_one] at hjj
      exact hjj
    have hPPt_one : P * Pᵀ = 1 := by
      have hcomm1 : (Matrix.diagonal w * P) * Pᵀ = 1 :=
        mul_eq_one_comm.mp (by rwa [Matrix.mul_assoc] at hPtDP_one)
      have hdiag1 : Matrix.diagonal w = 1 := by
        ext j k; simp [Matrix.diagonal_apply, Matrix.one_apply, hw_eq1]
      rwa [hdiag1, Matrix.one_mul] at hcomm1
    have hu_orth : Orthonormal ℝ (fun j : Fin (n + 1) ↦ (u j).1) := by
      rw [orthonormal_iff_ite]
      intro j k
      have hjk := congr_fun (congr_fun hPPt_one j) k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply,
        Matrix.one_apply] at hjk
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      simpa [mul_comm] using hjk
    have hσ_eq_sum : σ = ∑ j : Fin (n + 1), Measure.dirac (u j) := by
      ext A hA
      classical
      rw [measure_finset_sum_apply]
      have hA_split : σ A = σ (A ∩ Set.range u) := by
        have hunion : A = (A ∩ Set.range u) ∪ (A \ Set.range u) :=
          (inter_union_sdiff A (Set.range u)).symm
        conv_lhs => rw [hunion]
        have hsub_compl : A \ Set.range u ⊆ (Set.range u)ᶜ := fun _ hx ↦ hx.2
        rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
          (hA.diff (Set.finite_range u).measurableSet),
          measure_mono_null hsub_compl hcompl0, add_zero]
      have hA_biUnion : A ∩ Set.range u =
          ⋃ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ u j ∈ A), ({u j} : Set _) := by
        ext z
        simp only [mem_inter_iff, mem_range, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, mem_singleton_iff]
        exact ⟨fun ⟨hzA, j, hju⟩ ↦ ⟨j, hju ▸ hzA, hju.symm⟩,
          fun ⟨j, huj, hzj⟩ ↦ ⟨hzj ▸ huj, j, hzj.symm⟩⟩
      have hdisj : Set.PairwiseDisjoint
          (↑(Finset.univ.filter fun j : Fin (n + 1) ↦ u j ∈ A))
          (fun j : Fin (n + 1) ↦ ({u j} : Set _)) := by
        intro j _ k _ hjk
        exact Set.disjoint_singleton.mpr (hu_inj.ne hjk)
      rw [hA_split, hA_biUnion,
        measure_biUnion_finset hdisj fun j _ ↦ measurableSet_singleton (u j)]
      have hm_one : ∀ j : Fin (n + 1), σ {u j} = 1 := fun j ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top σ {u j}), ← measureReal_def]
        change ENNReal.ofReal (w j) = 1
        rw [hw_eq1 j, ENNReal.ofReal_one]
      simp_rw [hm_one, Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply]
      rw [Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ⟨u, hu_orth, fun j ↦ hσ_hi_supp (u j) (hu_supp j), hσ_eq_sum⟩
  · rintro ⟨u, _, hu_hi, hσ_sum⟩
    have hforall_pt : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
        Real.exp (-‖y‖ ^ 2) =
          c_fac * (transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i) := by
      intro y
      refine (pointwise_jacobian_bound hh hi_pos hi_inv_int y).2.2.mpr ⟨?_, ?_⟩
      · have hm_set : MeasurableSet
            {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
              z.1 i ≠ (Real.sqrt ((n : ℝ) + 1))⁻¹} :=
          (isOpen_ne_fun ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)
            continuous_const).measurableSet
        rw [ae_iff]
        have hmap_eq : ν {x | (h x).1 i ≠ (Real.sqrt ((n : ℝ) + 1))⁻¹} =
            σ {z | z.1 i ≠ (Real.sqrt ((n : ℝ) + 1))⁻¹} :=
          (Measure.map_apply hh.1 hm_set).symm
        rw [hmap_eq, hσ_sum, measure_finset_sum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Measure.dirac_apply' _ hm_set, Set.indicator_of_notMem]
        intro hmem; exact hmem (hu_hi j)
      · have hl_cont : Continuous
            (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
              Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, z.1⟫) :=
          continuous_const.mul
            (continuous_transportTau_and_derivs.2.1.comp
              (continuous_const.inner continuous_subtype_val))
        have hl_pos : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            0 < Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, z.1⟫ :=
          fun _ ↦ mul_pos (Real.sqrt_pos.mpr (by positivity)) (deriv_transportTau_eq_and_pos _).2
        refine (ball_barthe_sphere_eq_iff hσ_iso hl_cont hl_pos).mpr ?_
        refine ⟨∏ j : Fin (n + 1),
          (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (u j).1⟫),
          fun v hv_supp hv_li ↦ ?_⟩
        have hsupp_sub : σ.support ⊆ Set.range u := by
          intro z hz
          by_contra hnot
          have hopen : IsOpen (Set.range u)ᶜ := (Set.finite_range u).isClosed.isOpen_compl
          have hzero : σ (Set.range u)ᶜ = 0 := by
            rw [hσ_sum, measure_finset_sum_apply]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [Measure.dirac_apply' _ hopen.measurableSet, Set.indicator_of_notMem]
            intro hmem; exact hmem ⟨j, rfl⟩
          exact notMem_support_of_isOpen_measure_zero hopen hzero hnot hz
        have hex_idx : ∀ k : Fin (n + 1), ∃ j : Fin (n + 1), v k = u j := fun k ↦ by
          obtain ⟨j, hj⟩ := hsupp_sub (hv_supp k)
          exact ⟨j, hj.symm⟩
        choose idx hidx using hex_idx
        have hidx_inj : Function.Injective idx := by
          intro k₁ k₂ hk
          have hv_eq : (v k₁).1 = (v k₂).1 := by rw [hidx k₁, hidx k₂, hk]
          exact hv_li.injective hv_eq
        let perm : Fin (n + 1) ≃ Fin (n + 1) :=
          Equiv.ofBijective idx (Finite.injective_iff_bijective.mp hidx_inj)
        calc ∏ k : Fin (n + 1), (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (v k).1⟫)
            = ∏ k : Fin (n + 1),
                (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (u (perm k)).1⟫) :=
              Finset.prod_congr rfl fun k _ ↦ by
                have hp : perm k = idx k := rfl
                rw [hp, ← hidx k]
          _ = ∏ j : Fin (n + 1),
                (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (u j).1⟫) :=
              Equiv.prod_comp perm
                (fun j ↦ Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (u j).1⟫)
    have hint_scale : c_fac * ∫ z in Set.range (transportMap ν h i), Real.exp (-z i) =
        Real.pi ^ (((n : ℝ) + 1) / 2) := by
      rw [hcov_eq, ← integral_const_mul]
      have hcongr : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
          c_fac * ((transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i))) =
          fun y ↦ Real.exp (-‖y‖ ^ 2) := by
        ext y; rw [← mul_assoc, ← hforall_pt y]
      rw [hcongr, ← totalMass_def, hgauss.2]
    exact mul_left_cancel₀ hc_pos.ne' (by rw [hint_scale, ← hprod_id, mul_comm])

/-- **Lemma 5.3 (`\label{Le.key}`, equality characterization)**: for any continuous isotropic
embedding $h : \mathbb{R}^n \to S^n$ with $h_i(x) > 0$ on $\mathrm{supp}(\nu)$,
$h_i^{-1} \in L^1(\nu)$, and $e^{-z_i}$ integrable on $T(\mathbb{R}^{n+1})$, equality
$$\int_{T(\mathbb{R}^{n+1})} e^{-z_i} \, \mathrm{d}z = (n + 1)^{(n+1)/2}$$
holds if and only if $h_i$ is constant on $\mathrm{supp}(\nu)$ (necessarily equal to
$(n + 1)^{-1/2}$) and for every $y \in \mathbb{R}^{n+1}$ there exists $C > 0$ such that
$$\prod_{j=1}^{n+1} \tau'\!\left(\langle y, h(x_j) \rangle\right) = C$$
for all $x_1, \dots, x_{n+1} \in \mathrm{supp}(\nu)$ with $h(x_1), \dots, h(x_{n+1})$ linearly
independent. -/
theorem lemma_5_3_eq_iff {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hh : IsIsotropicEmbedding ν h) {i : Fin (n + 1)}
    (hi_pos : ∀ x ∈ ν.support, 0 < (h x).1 i)
    (hi_inv_int : Integrable (fun x ↦ ((h x).1 i)⁻¹) ν)
    (hint_range : IntegrableOn (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.exp (-z i))
      (Set.range (transportMap ν h i)) volume) :
    (∫ z in Set.range (transportMap ν h i), Real.exp (-z i)) =
        ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) ↔
      (∃ c₀ : ℝ, ∀ x ∈ ν.support, (h x).1 i = c₀) ∧
        ∀ y : EuclideanSpace ℝ (Fin (n + 1)), ∃ C > 0,
          ∀ x : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
            (∀ j, x j ∈ ν.support) → LinearIndependent ℝ (fun j ↦ (h (x j)).1) →
              ∏ j : Fin (n + 1), deriv transportTau ⟪y, (h (x j)).1⟫ = C := by
  have : IsFiniteMeasure ν := hh.measure_univ.1
  have himg_supp : ∀ x ∈ ν.support, h x ∈ (ν.map h).support := by
    intro x hx
    by_contra hnot
    rw [Measure.mem_support_iff, Filter.not_frequently, Filter.eventually_smallSets] at hnot
    obtain ⟨V, hV_nhds, hV_le⟩ := hnot
    have hopen : IsOpen (h ⁻¹' interior V) := isOpen_interior.preimage hh.1
    have hxU : x ∈ h ⁻¹' interior V := mem_interior_iff_mem_nhds.mpr hV_nhds
    have hzero : ν (h ⁻¹' interior V) = 0 := by
      rw [← Measure.map_apply hh.1.measurable isOpen_interior.measurableSet]
      exact nonpos_iff_eq_zero.mp (not_lt.mp (hV_le (interior V) interior_subset))
    exact notMem_support_of_isOpen_measure_zero hopen hzero hxU hx
  constructor
  · intro heq
    obtain ⟨u, _, hu_hi, hσ_sum⟩ :=
      (lemma_5_3_sphere_rigidity hh.toMeasurable hi_pos hi_inv_int hint_range).mp heq
    have hsupp_sub : (ν.map h).support ⊆ Set.range u := by
      intro z hz
      by_contra hnot
      have hopen : IsOpen (Set.range u)ᶜ := (Set.finite_range u).isClosed.isOpen_compl
      have hzero : (ν.map h) (Set.range u)ᶜ = 0 := by
        rw [hσ_sum, measure_finset_sum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Measure.dirac_apply' _ hopen.measurableSet, Set.indicator_of_notMem]
        intro hmem; exact hmem ⟨j, rfl⟩
      exact notMem_support_of_isOpen_measure_zero hopen hzero hnot hz
    refine ⟨⟨(Real.sqrt ((n : ℝ) + 1))⁻¹, fun x hx ↦ ?_⟩, fun y ↦ ?_⟩
    · obtain ⟨j, hj⟩ := hsupp_sub (himg_supp x hx)
      rw [← hj, hu_hi j]
    · refine ⟨∏ j : Fin (n + 1), deriv transportTau ⟪y, (u j).1⟫,
        Finset.prod_pos fun j _ ↦ (deriv_transportTau_eq_and_pos _).2,
        fun x hx_supp hx_li ↦ ?_⟩
      have hex_idx : ∀ k : Fin (n + 1), ∃ j : Fin (n + 1), h (x k) = u j := fun k ↦ by
        obtain ⟨j, hj⟩ := hsupp_sub (himg_supp (x k) (hx_supp k))
        exact ⟨j, hj.symm⟩
      choose idx hidx using hex_idx
      have hidx_inj : Function.Injective idx := fun k₁ k₂ hk ↦
        hx_li.injective (by rw [hidx k₁, hidx k₂, hk])
      let perm : Fin (n + 1) ≃ Fin (n + 1) :=
        Equiv.ofBijective idx (Finite.injective_iff_bijective.mp hidx_inj)
      calc ∏ k : Fin (n + 1), deriv transportTau ⟪y, (h (x k)).1⟫
          = ∏ k : Fin (n + 1), deriv transportTau ⟪y, (u (perm k)).1⟫ :=
            Finset.prod_congr rfl fun k _ ↦ by
              have hp : perm k = idx k := rfl
              rw [hp, ← hidx k]
        _ = ∏ j : Fin (n + 1), deriv transportTau ⟪y, (u j).1⟫ :=
            Equiv.prod_comp perm (fun j ↦ deriv transportTau ⟪y, (u j).1⟫)
  · rintro ⟨⟨c₀, hc₀⟩, hprod_y⟩
    obtain ⟨_, hmass⟩ := hh.measure_univ
    have hmass_real : ν.real Set.univ = (n : ℝ) + 1 := by
      rw [measureReal_def, hmass, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]
    have hsq1 : ∫ x, ((h x).1 i) ^ 2 ∂ν = 1 := by
      have hd := hh.2 ⟨EuclideanSpace.single i 1,
        by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
      simpa [EuclideanSpace.inner_single_left, sq_abs] using hd
    have hae_c0 : (fun x ↦ ((h x).1 i) ^ 2) =ᵐ[ν] fun _ ↦ c₀ ^ 2 := by
      filter_upwards [ν.support_mem_ae] with x hx
      rw [hc₀ x hx]
    rw [integral_congr_ae hae_c0, integral_const, smul_eq_mul, hmass_real] at hsq1
    have hsupp_ne : ν.support.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hν0 : ν = 0 := by
        have h1 : ∀ᵐ x ∂ν, x ∈ (∅ : Set _) := hempty ▸ ν.support_mem_ae
        simpa using h1
      have h0_real : (0 : ℝ) = (n : ℝ) + 1 := by simpa [hν0] using hmass_real
      linarith
    obtain ⟨x₀, hx₀⟩ := hsupp_ne
    have hc₀_pos : 0 < c₀ := hc₀ x₀ hx₀ ▸ hi_pos x₀ hx₀
    have hc₀_eq : c₀ = (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
      have hsq_eq : c₀ ^ 2 = ((Real.sqrt ((n : ℝ) + 1))⁻¹) ^ 2 := by
        rw [inv_pow, Real.sq_sqrt (by positivity)]
        exact (inv_eq_of_mul_eq_one_right hsq1).symm
      exact (sq_eq_sq₀ hc₀_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp hsq_eq
    have hfderiv : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        HasFDerivWithinAt (transportMap ν h i) (transportDerivCLM ν h i y) Set.univ y :=
      fun y _ ↦ (hasFDerivAt_transportMap hh.1.measurable hi_inv_int y).hasFDerivWithinAt
    have hinj : InjOn (transportMap ν h i) Set.univ :=
      (injective_transportMap hh.toMeasurable hi_pos hi_inv_int).injOn
    have hcov_eq : (∫ z in Set.range (transportMap ν h i), Real.exp (-z i)) =
        ∫ y : EuclideanSpace ℝ (Fin (n + 1)),
          (transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i) := by
      rw [← image_univ, integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
        hfderiv hinj, Measure.restrict_univ]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [smul_eq_mul, abs_of_pos (pointwise_jacobian_bound hh.toMeasurable hi_pos hi_inv_int y).1]
    set c_fac : ℝ := (Real.pi / ((n : ℝ) + 1)) ^ (((n : ℝ) + 1) / 2)
    have hc_pos : 0 < c_fac := Real.rpow_pos_of_pos (div_pos Real.pi_pos (by positivity)) _
    have hprod_id : ((n : ℝ) + 1) ^ (((n : ℝ) + 1) / 2) * c_fac =
        Real.pi ^ (((n : ℝ) + 1) / 2) := by
      dsimp [c_fac]
      rw [← Real.mul_rpow (by positivity) (div_nonneg Real.pi_pos.le (by positivity)),
        mul_div_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)]
    have hgauss := totalMass_exp_neg_posDef (Matrix.PosDef.one :
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).PosDef)
    have hquad1 : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        Real.exp (-dotProduct y.ofLp ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ y.ofLp))) =
        fun y ↦ Real.exp (-‖y‖ ^ 2) := by
      ext y
      rw [Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
    rw [hquad1, Matrix.det_one, Real.sqrt_one, div_one, Nat.cast_add, Nat.cast_one] at hgauss
    have hforall_pt : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
        Real.exp (-‖y‖ ^ 2) =
          c_fac * (transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i) := by
      intro y
      refine (pointwise_jacobian_bound hh.toMeasurable hi_pos hi_inv_int y).2.2.mpr ⟨?_, ?_⟩
      · filter_upwards [ν.support_mem_ae] with x hx
        rw [hc₀ x hx, hc₀_eq]
      · let l_y : EuclideanSpace ℝ (Fin n) → ℝ :=
          fun x ↦ Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, (h x).1⟫
        have hl_cont : Continuous l_y :=
          continuous_const.mul
            (continuous_transportTau_and_derivs.2.1.comp
              (continuous_const.inner (continuous_subtype_val.comp hh.1)))
        have hl_pos : ∀ x, 0 < l_y x :=
          fun _ ↦ mul_pos (Real.sqrt_pos.mpr (by positivity)) (deriv_transportTau_eq_and_pos _).2
        have hl_int : Integrable l_y ν := by
          refine (integrable_const (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ‖y‖)).mono'
            hl_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
          have hnorm1 : ‖(h x).1‖ = 1 := mem_sphere_zero_iff_norm.mp (h x).2
          have hcs : ⟪y, (h x).1⟫ ≤ ‖y‖ :=
            le_of_abs_le (by simpa [hnorm1] using abs_real_inner_le_norm y (h x).1)
          rw [Real.norm_eq_abs, abs_of_pos (hl_pos x)]
          exact mul_le_mul_of_nonneg_left (strictMono_deriv_transportTau.monotone hcs)
            (Real.sqrt_nonneg _)
        have hlog_int : Integrable (fun x ↦ Real.log (l_y x)) ν := by
          set R := ‖y‖
          obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
            ((continuous_const.mul continuous_transportTau_and_derivs.2.1).log fun t ↦
              (mul_pos (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos))
                (deriv_transportTau_eq_and_pos t).2).ne').continuousOn
          refine (integrable_const (max B 0)).mono'
            (hl_cont.log fun x ↦ (hl_pos x).ne').aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
          have hnorm1 : ‖(h x).1‖ = 1 := mem_sphere_zero_iff_norm.mp (h x).2
          have hcs := abs_real_inner_le_norm y (h x).1
          rw [hnorm1, mul_one, abs_le] at hcs
          exact (hB _ hcs).trans (le_max_left _ _)
        obtain ⟨C, _, hC⟩ := hprod_y y
        have hdet_eq := (ball_barthe_isotropic_embedding_eq_iff hh hl_cont hl_pos hl_int
          hlog_int).mpr ⟨(Real.sqrt ((n : ℝ) + 1)) ^ (n + 1) * C, fun x hx_supp hx_li ↦ by
            dsimp [l_y]
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              hC x hx_supp hx_li]⟩
        have hmat_map : weightedMomentMatrix (ν.map h) Subtype.val
            (fun u ↦ Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫) =
            weightedMomentMatrix ν (fun x ↦ (h x).1) l_y := by
          ext j k
          rw [weightedMomentMatrix_apply, weightedMomentMatrix_apply]
          have hcont_jk : Continuous
              (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
                (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫) * (u.1 j * u.1 k)) :=
            (continuous_const.mul
              (continuous_transportTau_and_derivs.2.1.comp
                (continuous_const.inner continuous_subtype_val))).mul
              (((EuclideanSpace.proj j).continuous.comp continuous_subtype_val).mul
                ((EuclideanSpace.proj k).continuous.comp continuous_subtype_val))
          exact integral_map hh.1.measurable.aemeasurable hcont_jk.aestronglyMeasurable
        have hlog_map : ∫ u, Real.log (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫)
            ∂(ν.map h) = ∫ x, Real.log (l_y x) ∂ν := by
          have hcont_log : Continuous
              (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
                Real.log (Real.sqrt ((n : ℝ) + 1) * deriv transportTau ⟪y, u.1⟫)) :=
            (continuous_const.mul
              (continuous_transportTau_and_derivs.2.1.comp
                (continuous_const.inner continuous_subtype_val))).log
              fun u ↦ (mul_pos (Real.sqrt_pos.mpr (by positivity))
                (deriv_transportTau_eq_and_pos _).2).ne'
          exact integral_map hh.1.measurable.aemeasurable hcont_log.aestronglyMeasurable
        rw [hmat_map, hlog_map, hdet_eq]
    have hint_scale : c_fac * ∫ z in Set.range (transportMap ν h i), Real.exp (-z i) =
        Real.pi ^ (((n : ℝ) + 1) / 2) := by
      rw [hcov_eq, ← integral_const_mul]
      have hcongr : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
          c_fac * ((transportDerivCLM ν h i y).det * Real.exp (-(transportMap ν h i y) i))) =
          fun y ↦ Real.exp (-‖y‖ ^ 2) := by
        ext y; rw [← mul_assoc, ← hforall_pt y]
      rw [hcongr, ← totalMass_def, hgauss.2]
    exact mul_left_cancel₀ hc_pos.ne' (by rw [hint_scale, ← hprod_id, mul_comm])

/-- **Counterexample to Lemma 5.3 without positivity $h_i > 0$ on $\mathrm{supp}(\nu)$**: at $n = 1$
and coordinate $i = 1$ (`x_2`), there exist a finite Borel measure $\nu$ on $\mathbb{R}^1$ and a
continuous isotropic embedding $h : \mathbb{R}^1 \to S^1$ with $h_1(x) \ne 0$ for all
$x \in \mathrm{supp}(\nu)$ and $h_1^{-1} \in L^1(\nu)$ such that $e^{-z_1}$ is integrable on
$T(\mathbb{R}^2)$ and
$$\int_{T(\mathbb{R}^2)} e^{-z_1} \, \mathrm{d}z < (1 + 1)^{(1+1)/2} = 2.$$ -/
theorem lemma_5_3_counterexample_signed :
    ∃ (ν : Measure (EuclideanSpace ℝ (Fin 1)))
      (h : EuclideanSpace ℝ (Fin 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      IsIsotropicEmbedding ν h ∧
        (∀ x ∈ ν.support, (h x).1 1 ≠ 0) ∧
        Integrable (fun x ↦ ((h x).1 1)⁻¹) ν ∧
        IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-z 1))
          (Set.range (transportMap ν h 1)) volume ∧
        (∫ z in Set.range (transportMap ν h 1), Real.exp (-z 1)) <
          ((1 : ℝ) + 1) ^ (((1 : ℝ) + 1) / 2) := by
  let p : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ EuclideanSpace.single 0 (k.1 : ℝ)
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (2⁻¹ : ℝ≥0∞) • ∑ k : Fin 4, Measure.dirac (p k)
  let θ : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun x ↦ Real.pi / 4 + (Real.pi / 2) * x 0
  let h : EuclideanSpace ℝ (Fin 1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun x ↦ ⟨WithLp.toLp 2 ![Real.cos (θ x), Real.sin (θ x)], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.cos_sq_add_sin_sq]⟩
  have hh_cont : Continuous h := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
    fin_cases j
    · exact Real.continuous_cos.comp
        (continuous_const.add (continuous_const.mul (EuclideanSpace.proj 0).continuous))
    · exact Real.continuous_sin.comp
        (continuous_const.add (continuous_const.mul (EuclideanSpace.proj 0).continuous))
  have hp_eval :
      (h (p 0)).1 = WithLp.toLp 2 ![Real.sqrt 2 / 2, Real.sqrt 2 / 2] ∧
      (h (p 1)).1 = WithLp.toLp 2 ![-Real.sqrt 2 / 2, Real.sqrt 2 / 2] ∧
      (h (p 2)).1 = WithLp.toLp 2 ![-Real.sqrt 2 / 2, -Real.sqrt 2 / 2] ∧
      (h (p 3)).1 = WithLp.toLp 2 ![Real.sqrt 2 / 2, -Real.sqrt 2 / 2] := by
    have hθ0 : θ (p 0) = Real.pi / 4 := by simp [θ, p]
    have hθ1 : θ (p 1) = Real.pi / 4 + Real.pi / 2 := by simp [θ, p]
    have hθ2 : θ (p 2) = Real.pi / 4 + Real.pi := by simp [θ, p]
    have hθ3 : θ (p 3) = Real.pi / 4 + Real.pi + Real.pi / 2 := by simp [θ, p]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext j; fin_cases j <;> simp [h, hθ0, Real.cos_pi_div_four, Real.sin_pi_div_four]
    · ext j; fin_cases j <;>
        simp [h, hθ1, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
          Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
    · ext j; fin_cases j <;>
        simp [h, hθ2, Real.cos_add_pi, Real.sin_add_pi,
          Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring
    · ext j; fin_cases j <;>
        simp [h, hθ3, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
          Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have hint_ν : ∀ g : EuclideanSpace ℝ (Fin 1) → ℝ, Measurable g →
      Integrable g ν ∧ ∫ x, g x ∂ν = 2⁻¹ * ∑ k : Fin 4, g (p k) := by
    intro g hg
    obtain ⟨hsum_int, hsum_val⟩ :=
      integrable_and_integral_finset_sum_dirac Finset.univ p hg.stronglyMeasurable
    refine ⟨hsum_int.smul_measure (by simp), ?_⟩
    dsimp [ν]
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, hsum_val]
  have hh_iso : IsIsotropicEmbedding ν h := by
    refine ⟨hh_cont, fun u ↦ ?_⟩
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ |⟪u.1, (h x).1⟫| ^ 2) :=
      ((continuous_abs.comp (continuous_const.inner (continuous_subtype_val.comp hh_cont))).pow
        2).measurable
    rw [(hint_ν _ hm).2, Fin.sum_univ_four, hp_eval.1, hp_eval.2.1, hp_eval.2.2.1,
      hp_eval.2.2.2]
    have hu_sq : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
      have hn := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp u.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hinner2 : ∀ a b : ℝ, ⟪u.1, WithLp.toLp 2 ![a, b]⟫ = a * u.1 0 + b * u.1 1 :=
      fun a b ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
        rfl
    simp only [sq_abs, hinner2]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt two_pos.le
    calc 2⁻¹ * (((Real.sqrt 2 / 2 * u.1 0 + Real.sqrt 2 / 2 * u.1 1) ^ 2 +
            (-Real.sqrt 2 / 2 * u.1 0 + Real.sqrt 2 / 2 * u.1 1) ^ 2) +
          (-Real.sqrt 2 / 2 * u.1 0 + -Real.sqrt 2 / 2 * u.1 1) ^ 2 +
          (Real.sqrt 2 / 2 * u.1 0 + -Real.sqrt 2 / 2 * u.1 1) ^ 2)
        = (Real.sqrt 2) ^ 2 / 2 * (u.1 0 ^ 2 + u.1 1 ^ 2) := by ring
      _ = 1 := by rw [hsq2, hu_sq]; ring
  have hsupp_sub : ν.support ⊆ Set.range p := by
    intro x hx
    by_contra hnot
    have hopen : IsOpen (Set.range p)ᶜ := (Set.finite_range p).isClosed.isOpen_compl
    have h0 : ν (Set.range p)ᶜ = 0 := by
      dsimp [ν]
      rw [smul_apply, measure_finset_sum_apply]
      simp only [smul_eq_mul, mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Measure.dirac_apply' _ hopen.measurableSet, Set.indicator_of_notMem]
      intro hmem; exact hmem ⟨k, rfl⟩
    exact notMem_support_of_isOpen_measure_zero hopen h0 hnot hx
  have hi_ne0 : ∀ x ∈ ν.support, (h x).1 1 ≠ 0 := by
    intro x hx
    obtain ⟨k, rfl⟩ := hsupp_sub hx
    have hs2 : Real.sqrt 2 / 2 ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr two_pos).ne' two_ne_zero
    rcases k with ⟨_ | _ | _ | _ | k, hk⟩
    · change (h (p 0)).1 1 ≠ 0; rw [hp_eval.1]; simp
    · change (h (p 1)).1 1 ≠ 0; rw [hp_eval.2.1]; simp
    · change (h (p 2)).1 1 ≠ 0; rw [hp_eval.2.2.1]; simp
    · change (h (p 3)).1 1 ≠ 0; rw [hp_eval.2.2.2]; simp
    · omega
  have hi_inv_int : Integrable (fun x ↦ ((h x).1 1)⁻¹) ν :=
    (hint_ν _ (((EuclideanSpace.proj 1).continuous.comp
      (continuous_subtype_val.comp hh_cont)).measurable.inv)).1
  have htau0 : transportTau 0 = Real.log 2 := by
    have hint : Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq one_pos
    have htot : ∫ s : ℝ, Real.exp (-s ^ 2) = Real.sqrt Real.pi := by
      simpa using integral_gaussian 1
    have h0 : ∫ s in Ioi (0 : ℝ), Real.exp (-s ^ 2) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi 1
    have hsplit : (∫ s in Iic (0 : ℝ), Real.exp (-s ^ 2)) +
        (∫ s in Ioi (0 : ℝ), Real.exp (-s ^ 2)) = Real.sqrt Real.pi := by
      have hc : (Iic (0 : ℝ))ᶜ = Ioi 0 := compl_Iic
      rw [← hc, integral_add_compl measurableSet_Iic hint, htot]
    have hIic0 : ∫ s in Iic (0 : ℝ), Real.exp (-s ^ 2) = Real.sqrt Real.pi / 2 := by linarith
    have hb0 := (gaussianTailProb_bounds 0).2.2
    rw [hIic0, inv_mul_eq_div, div_right_comm,
      div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'] at hb0
    have hQ0 : gaussianTailProb 0 = 1 / 2 := by linarith
    rw [transportTau_def, hQ0, one_div, Real.log_inv, neg_neg]
  have htau_even_lb_nonneg : ∀ t : ℝ, 0 ≤ t →
      2 * transportTau 0 ≤ transportTau t + transportTau (-t) := by
    intro t ht
    have hftc1 : (∫ s in (0 : ℝ)..t, deriv transportTau s) =
        transportTau t - transportTau 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hasDerivAt_transportTau s).differentiableAt.hasDerivAt)
        (continuous_transportTau_and_derivs.2.1.intervalIntegrable 0 t)
    have hftc2 : (∫ s in (0 : ℝ)..t, deriv transportTau (-s)) =
        transportTau 0 - transportTau (-t) := by
      let g_neg : ℝ → ℝ := fun u ↦ -transportTau (-u)
      have hd_neg : ∀ s : ℝ, HasDerivAt g_neg (deriv transportTau (-s)) s := fun s ↦ by
        have h1 := HasDerivAt.comp s
          ((hasDerivAt_transportTau (-s)).differentiableAt.hasDerivAt) (hasDerivAt_neg s)
        exact (h1.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by ring)
      have hraw := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd_neg s)
        ((continuous_transportTau_and_derivs.2.1.comp continuous_neg).intervalIntegrable 0 t)
      dsimp [g_neg] at hraw
      rw [neg_zero] at hraw
      linarith
    rw [intervalIntegral.integral_of_le ht] at hftc1 hftc2
    have hle_int : (∫ s in Ioc 0 t, deriv transportTau (-s)) ≤
        ∫ s in Ioc 0 t, deriv transportTau s :=
      setIntegral_mono_on
        ((continuous_transportTau_and_derivs.2.1.comp continuous_neg).integrableOn_Ioc)
        (continuous_transportTau_and_derivs.2.1.integrableOn_Ioc)
        measurableSet_Ioc fun s hs ↦ strictMono_deriv_transportTau.monotone (by linarith [hs.1])
    linarith
  have htau_even_lb : ∀ t : ℝ, 2 * Real.log 2 ≤ transportTau t + transportTau (-t) := by
    intro t
    rw [← htau0]
    rcases le_total 0 t with ht | ht
    · exact htau_even_lb_nonneg t ht
    · simpa [neg_neg, add_comm] using htau_even_lb_nonneg (-t) (neg_nonneg.mpr ht)
  let W : Set (EuclideanSpace ℝ (Fin 2)) := {z | |z 0| ≤ z 1 - 2 * Real.log 2}
  have hW_meas : MeasurableSet W :=
    (isClosed_le (continuous_abs.comp (EuclideanSpace.proj 0).continuous)
      ((EuclideanSpace.proj 1).continuous.sub continuous_const)).measurableSet
  have hrange_sub : Set.range (transportMap ν h 1) ⊆ W := by
    rintro _ ⟨y, rfl⟩
    have hint_T := integrable_transportMap_integrand hh_cont.measurable hi_inv_int y
    have hcoord : ∀ j : Fin 2, (transportMap ν h 1 y) j =
        2⁻¹ * ∑ k : Fin 4,
          (transportTau ⟪y, (h (p k)).1⟫ / (h (p k)).1 1) * (h (p k)).1 j := fun j ↦ by
      have hproj := ((EuclideanSpace.proj j :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integral_comp_comm hint_T).symm
      rw [transportMap_def]
      change (EuclideanSpace.proj j)
          (∫ x, (transportTau ⟪y, (h x).1⟫ / (h x).1 1) • (h x).1 ∂ν) = _
      rw [hproj]
      have hm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
          (transportTau ⟪y, (h x).1⟫ / (h x).1 1) * (h x).1 j) :=
        ((continuous_transportTau_and_derivs.1.comp
          (continuous_const.inner (continuous_subtype_val.comp hh_cont))).measurable.div
          (((EuclideanSpace.proj 1).continuous.comp
            (continuous_subtype_val.comp hh_cont)).measurable)).mul
          (((EuclideanSpace.proj j).continuous.comp
            (continuous_subtype_val.comp hh_cont)).measurable)
      simpa using (hint_ν _ hm).2
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2 / 2, Real.sqrt 2 / 2]
    let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sqrt 2 / 2, Real.sqrt 2 / 2]
    have hp2_neg : WithLp.toLp 2 ![-Real.sqrt 2 / 2, -Real.sqrt 2 / 2] = -u₀ := by
      ext j; fin_cases j <;> simp [u₀] <;> ring
    have hp3_neg : WithLp.toLp 2 ![Real.sqrt 2 / 2, -Real.sqrt 2 / 2] = -u₁ := by
      ext j; fin_cases j <;> simp [u₁] <;> ring
    set a := ⟪y, u₀⟫
    set b := ⟪y, u₁⟫
    have hs2 : Real.sqrt 2 / 2 ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr two_pos).ne' two_ne_zero
    have hc0 : (transportMap ν h 1 y) 0 =
        ((transportTau a + transportTau (-a)) - (transportTau b + transportTau (-b))) / 2 := by
      rw [hcoord 0, Fin.sum_univ_four, hp_eval.1, hp_eval.2.1, hp_eval.2.2.1, hp_eval.2.2.2,
        hp2_neg, hp3_neg, inner_neg_right, inner_neg_right]
      change 2⁻¹ * (((transportTau a / u₀ 1 * u₀ 0 + transportTau b / u₁ 1 * u₁ 0) +
          transportTau (-a) / (-u₀) 1 * (-u₀) 0) + transportTau (-b) / (-u₁) 1 * (-u₁) 0) = _
      have hu00 : u₀ 0 = Real.sqrt 2 / 2 := rfl
      have hu01 : u₀ 1 = Real.sqrt 2 / 2 := rfl
      have hu10 : u₁ 0 = -Real.sqrt 2 / 2 := rfl
      have hu11 : u₁ 1 = Real.sqrt 2 / 2 := rfl
      simp only [PiLp.neg_apply, hu00, hu01, hu10, hu11]
      field_simp [hs2]
      ring
    have hc1 : (transportMap ν h 1 y) 1 =
        ((transportTau a + transportTau (-a)) + (transportTau b + transportTau (-b))) / 2 := by
      rw [hcoord 1, Fin.sum_univ_four, hp_eval.1, hp_eval.2.1, hp_eval.2.2.1, hp_eval.2.2.2,
        hp2_neg, hp3_neg, inner_neg_right, inner_neg_right]
      change 2⁻¹ * (((transportTau a / u₀ 1 * u₀ 1 + transportTau b / u₁ 1 * u₁ 1) +
          transportTau (-a) / (-u₀) 1 * (-u₀) 1) + transportTau (-b) / (-u₁) 1 * (-u₁) 1) = _
      have hu01 : u₀ 1 = Real.sqrt 2 / 2 := rfl
      have hu11 : u₁ 1 = Real.sqrt 2 / 2 := rfl
      simp only [PiLp.neg_apply, hu01, hu11]
      field_simp [hs2]
      ring
    change |(transportMap ν h 1 y) 0| ≤ (transportMap ν h 1 y) 1 - 2 * Real.log 2
    rw [hc0, hc1, abs_le]
    have ha_lb := htau_even_lb a
    have hb_lb := htau_even_lb b
    exact ⟨by linarith, by linarith⟩
  set c₀ : ℝ := 2 * Real.log 2
  have hexp_c0 : Real.exp (-c₀) = 1 / 4 := by
    dsimp [c₀]
    rw [show -(2 * Real.log 2) = -Real.log ((2 : ℝ) ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hW_lint : (∫⁻ z in W, ENNReal.ofReal (Real.exp (-z 1))) ≤
      ENNReal.ofReal (2 * Real.exp (-1)) := by
    let iso2 : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
      (MeasurableEquiv.finTwoArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
    have hmp2 : MeasurePreserving iso2 (volume.prod volume) volume :=
      (PiLp.volume_preserving_toLp (Fin 2)).comp
        ((volume_preserving_finTwoArrow ℝ).symm)
    have hmeas_ind : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
        W.indicator (fun z ↦ ENNReal.ofReal (Real.exp (-z 1))) z) :=
      ((Real.continuous_exp.comp
        ((EuclideanSpace.proj 1).continuous.neg)).measurable.ennreal_ofReal).indicator hW_meas
    rw [← lintegral_indicator hW_meas, ← hmp2.lintegral_comp hmeas_ind]
    have hf_prod_meas : Measurable (fun p : ℝ × ℝ ↦
        W.indicator (fun z ↦ ENNReal.ofReal (Real.exp (-z 1))) (iso2 p)) :=
      hmeas_ind.comp iso2.measurable
    rw [lintegral_prod_symm _ hf_prod_meas.aemeasurable]
    have hslice : ∀ v : ℝ,
        (∫⁻ u : ℝ, W.indicator (fun z ↦ ENNReal.ofReal (Real.exp (-z 1))) (iso2 (u, v))) ≤
          (Ioi c₀).indicator
            (fun v ↦ ENNReal.ofReal
              (4 * Real.exp (-1) * Real.exp (-c₀ / 2) * Real.exp (-(1 / 2 : ℝ) * v))) v := by
      intro v
      have hiso_apply : ∀ u : ℝ, (iso2 (u, v)) 0 = u ∧ (iso2 (u, v)) 1 = v := fun u ↦ ⟨rfl, rfl⟩
      by_cases hv : c₀ < v
      · rw [Set.indicator_of_mem hv]
        have hind_eq : (fun u : ℝ ↦
            W.indicator (fun z ↦ ENNReal.ofReal (Real.exp (-z 1))) (iso2 (u, v))) =
            (Icc (-(v - c₀)) (v - c₀)).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-v))) := by
          ext u
          by_cases hu : |u| ≤ v - c₀
          · have hm1 : iso2 (u, v) ∈ W := by simpa [W, c₀, (hiso_apply u).1, (hiso_apply u).2]
            have hm2 : u ∈ Icc (-(v - c₀)) (v - c₀) := abs_le.mp hu
            rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, (hiso_apply u).2]
          · have hm1 : iso2 (u, v) ∉ W := fun h ↦
              hu (by simpa [W, c₀, (hiso_apply u).1, (hiso_apply u).2] using h)
            have hm2 : u ∉ Icc (-(v - c₀)) (v - c₀) := fun h ↦ hu (abs_le.mpr h)
            rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
        rw [hind_eq, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
          show v - c₀ - -(v - c₀) = 2 * (v - c₀) by ring,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hw_le : (v - c₀) / 2 ≤ Real.exp ((v - c₀) / 2 - 1) := by
          linarith [Real.add_one_le_exp ((v - c₀) / 2 - 1)]
        have h2w : 2 * (v - c₀) ≤ 4 * Real.exp (-1) * Real.exp ((v - c₀) / 2) := by
          have hexp_split : Real.exp ((v - c₀) / 2 - 1) =
              Real.exp (-1) * Real.exp ((v - c₀) / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_split] at hw_le
          linarith
        calc Real.exp (-v) * (2 * (v - c₀))
            ≤ Real.exp (-v) * (4 * Real.exp (-1) * Real.exp ((v - c₀) / 2)) :=
              mul_le_mul_of_nonneg_left h2w (Real.exp_pos _).le
          _ = 4 * Real.exp (-1) * Real.exp (-c₀ / 2) * Real.exp (-(1 / 2 : ℝ) * v) := by
              have hexp_v : Real.exp (-v) * Real.exp ((v - c₀) / 2) =
                  Real.exp (-c₀ / 2) * Real.exp (-(1 / 2 : ℝ) * v) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              calc Real.exp (-v) * (4 * Real.exp (-1) * Real.exp ((v - c₀) / 2))
                  = 4 * Real.exp (-1) * (Real.exp (-v) * Real.exp ((v - c₀) / 2)) := by ring
                _ = 4 * Real.exp (-1) * Real.exp (-c₀ / 2) * Real.exp (-(1 / 2 : ℝ) * v) := by
                    rw [hexp_v]; ring
      · have hv_le : v ≤ c₀ := not_lt.mp hv
        rw [Set.indicator_of_notMem hv]
        rcases lt_or_eq_of_le hv_le with hlt | hvc
        · have hempty : (fun u : ℝ ↦
              W.indicator (fun z ↦ ENNReal.ofReal (Real.exp (-z 1))) (iso2 (u, v))) = 0 := by
            ext u
            rw [Pi.zero_apply, Set.indicator_of_notMem]
            intro hm
            have habs : |u| ≤ v - c₀ := by
              simpa [W, c₀, (hiso_apply u).1, (hiso_apply u).2] using hm
            linarith [abs_nonneg u]
          rw [hempty]
          exact lintegral_zero.le
        · have hsing : (fun u : ℝ ↦
              W.indicator (fun z ↦ ENNReal.ofReal (Real.exp (-z 1))) (iso2 (u, v))) =
              ({0} : Set ℝ).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-v))) := by
            ext u
            by_cases hu0 : u = 0
            · subst hu0
              have hm : iso2 (0, v) ∈ W := by
                change |(iso2 (0, v)) 0| ≤ (iso2 (0, v)) 1 - c₀
                rw [(hiso_apply 0).1, (hiso_apply 0).2, hvc, sub_self, abs_zero]
              rw [Set.indicator_of_mem hm, Set.indicator_of_mem (mem_singleton 0),
                (hiso_apply 0).2]
            · have hm : iso2 (u, v) ∉ W := by
                intro h
                have habs : |u| ≤ 0 := by
                  change |(iso2 (u, v)) 0| ≤ (iso2 (u, v)) 1 - c₀ at h
                  rwa [(hiso_apply u).1, (hiso_apply u).2, hvc, sub_self] at h
                exact hu0 (abs_eq_zero.mp (le_antisymm habs (abs_nonneg u)))
              rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hu0]
          rw [hsing, lintegral_indicator (measurableSet_singleton 0), setLIntegral_const,
            Real.volume_singleton, mul_zero]
    refine (lintegral_mono hslice).trans ?_
    rw [lintegral_indicator measurableSet_Ioi]
    have hint_half : IntegrableOn
        (fun v : ℝ ↦ 4 * Real.exp (-1) * Real.exp (-c₀ / 2) * Real.exp (-(1 / 2 : ℝ) * v))
        (Ioi c₀) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) c₀).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_half
      (ae_of_all _ fun _ ↦ by positivity),
      integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) c₀]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hexp_eval : 4 * Real.exp (-1) * Real.exp (-c₀ / 2) *
        (-Real.exp (-(1 / 2 : ℝ) * c₀) / -(1 / 2 : ℝ)) =
        8 * Real.exp (-1) * Real.exp (-c₀) := by
      have h1 : -Real.exp (-(1 / 2 : ℝ) * c₀) / -(1 / 2 : ℝ) =
          2 * Real.exp (-(1 / 2 : ℝ) * c₀) := by ring
      rw [h1]
      calc 4 * Real.exp (-1) * Real.exp (-c₀ / 2) * (2 * Real.exp (-(1 / 2 : ℝ) * c₀))
          = 8 * Real.exp (-1) * (Real.exp (-c₀ / 2) * Real.exp (-(1 / 2 : ℝ) * c₀)) := by ring
        _ = 8 * Real.exp (-1) * Real.exp (-c₀) := by
            rw [← Real.exp_add]; congr 2; ring
    rw [hexp_eval, hexp_c0]
    ring
  have hrange_lint :
      (∫⁻ z in Set.range (transportMap ν h 1), ENNReal.ofReal (Real.exp (-z 1))) ≤
        ENNReal.ofReal (2 * Real.exp (-1)) :=
    (lintegral_mono_set hrange_sub).trans hW_lint
  have hint_on_range : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-z 1))
      (Set.range (transportMap ν h 1)) volume :=
    ⟨(Real.continuous_exp.comp
        ((EuclideanSpace.proj 1).continuous.neg)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mpr
        (hrange_lint.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨ν, h, hh_iso, hi_ne0, hi_inv_int, hint_on_range, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on_range
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at hrange_lint
  have hreal_le : (∫ z in Set.range (transportMap ν h 1), Real.exp (-z 1)) ≤
      2 * Real.exp (-1) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hrange_lint
  have hrhs_eq : ((1 : ℝ) + 1) ^ (((1 : ℝ) + 1) / 2) = 2 := by norm_num
  have hexp_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end Papers.arxiv_2310_12413
