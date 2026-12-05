module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Xuan-Truong Vu, "Almost
   sure behavior of the zeros of iterated derivatives of random polynomials", arXiv:2307.06788,
   https://arxiv.org/abs/2307.06788v1, DOI: https://doi.org/10.1214/24-ecp596. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06788.ClusterInequality

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Main Convergence Theorem

This module completes the formalization of Michelen and Vu (`arXiv:2307.06788`):

- `tendsto_derivRootEmpiricalSphereMeasure_of_hasFiniteSupport`: almost-sure weak convergence for
  finitely supported distributions $\mu$ via SLLN and root-multiplicity preservation.
- `tendsto_derivRootEmpiricalSphereMeasure_zero`: almost-sure weak convergence for $k = 0$ via
  separability of $C(S^2, \mathbb{R})$ and SLLN.
- `main_theorem_sphere` and `main_theorem` (`Theorem 1.1`, `\label{thm:main}`): for every fixed
  $k \in \mathbb{N}$, almost surely $\nu_n^{(k)} \to \mu$ weakly as $n \to \infty$.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Topology
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Polynomial Real

namespace Papers.arxiv_2307_06788

/-! ### 1. Sphere Compactness, Subsequence Convergence, and $\mathbb{C}$ Lift -/

private noncomputable def sphere_homeomorph_onePoint :
    OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])

private lemma exists_weakLimit_subseq_onePoint
    {m0 : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    (μs : ℕ → ProbabilityMeasure (OnePoint ℂ)) :
    ∃ (μ : ProbabilityMeasure (OnePoint ℂ)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (μs ∘ φ) atTop (𝓝 μ) := by
  let e := sphere_homeomorph_onePoint
  let νs : ℕ → ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    fun n ↦ (μs n).map e
  obtain ⟨ν, -, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (x := νs) (fun _ ↦ Set.mem_univ _)
  refine ⟨ν.map e.symm, φ, hφ, ?_⟩
  have hlim' :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (νs ∘ φ) ν hlim e.symm.continuous
  have heq : (fun i ↦ (νs (φ i)).map e.symm) = μs ∘ φ := by
    ext i s hs
    simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map, νs]
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    have hid : (e.symm : _ → OnePoint ℂ) ∘ e = id := funext fun x ↦ e.symm_apply_apply x
    rw [hid, Measure.map_id]
  change Tendsto (fun i ↦ (νs (φ i)).map e.symm) atTop (𝓝 (ν.map e.symm)) at hlim'
  rwa [heq] at hlim'

private lemma tendsto_of_subseq_tendsto_onePoint
    {m0 : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    {μs : ℕ → ProbabilityMeasure (OnePoint ℂ)} {μ : ProbabilityMeasure (OnePoint ℂ)}
    (hsub : ∀ (φ : ℕ → ℕ) (ν : ProbabilityMeasure (OnePoint ℂ)),
      StrictMono φ → Tendsto (μs ∘ φ) atTop (𝓝 ν) → ν = μ) :
    Tendsto μs atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n in atTop,
      ε ≤ dist (∫ z, f z ∂(μs n : Measure (OnePoint ℂ)))
        (∫ z, f z ∂(μ : Measure (OnePoint ℂ))) :=
    Filter.frequently_atTop.mpr hfreq
  obtain ⟨φ, hφ_mono, hφ_dist⟩ := Filter.extraction_of_frequently_atTop hfreq'
  obtain ⟨ν, ψ, hψ_mono, hlim⟩ := exists_weakLimit_subseq_onePoint (μs ∘ φ)
  have hν_eq : ν = μ := hsub (φ ∘ ψ) ν (hφ_mono.comp hψ_mono) hlim
  subst hν_eq
  have hconv :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) f
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hconv ε hε
  exact (hφ_dist (ψ m)).not_gt (hm m le_rfl)

private lemma integral_toSphereProbMeasure
    {m0 : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    (ν : ProbabilityMeasure ℂ) (g : OnePoint ℂ →ᵇ ℝ) :
    ∫ z : OnePoint ℂ, g z ∂(toSphereProbMeasure ν : Measure (OnePoint ℂ)) =
      ∫ z : ℂ, g (z : OnePoint ℂ) ∂(ν : Measure ℂ) := by
  change ∫ z : OnePoint ℂ, g z ∂((ν.map ((↑) : ℂ → OnePoint ℂ)) : Measure (OnePoint ℂ)) = _
  rw [ProbabilityMeasure.toMeasure_map]
  exact integral_map OnePoint.continuous_coe.measurable.aemeasurable
    g.continuous.aestronglyMeasurable

private lemma tendsto_of_tendsto_toSphereProbMeasure
    {m0 : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    {νs : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (h : Tendsto (fun n ↦ toSphereProbMeasure (νs n)) atTop (𝓝 (toSphereProbMeasure μ))) :
    Tendsto νs atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := max ‖f‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_le : ∀ z : ℂ, |f z| ≤ M := fun z ↦
    (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm z).trans (le_max_left _ _)
  have hcov : (⋃ R : ℕ, Metric.closedBall (0 : ℂ) (R : ℝ)) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
    exact exists_nat_ge ‖z‖
  have hmono : Monotone fun R : ℕ ↦ Metric.closedBall (0 : ℂ) (R : ℝ) := fun m n hmn ↦
    Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)
  have hlim_ball :
      Tendsto (fun R : ℕ ↦ (μ : Measure ℂ) (Metric.closedBall (0 : ℂ) (R : ℝ)))
        atTop (𝓝 ((μ : Measure ℂ) Set.univ)) := by
    rw [← hcov]
    exact MeasureTheory.tendsto_measure_iUnion_atTop hmono
  have hlim_compl :
      Tendsto (fun R : ℕ ↦ (μ : Measure ℂ).real (Metric.closedBall (0 : ℂ) (R : ℝ))ᶜ)
        atTop (𝓝 0) := by
    have h1 : ∀ R : ℕ, (μ : Measure ℂ).real (Metric.closedBall (0 : ℂ) (R : ℝ))ᶜ =
        1 - ((μ : Measure ℂ) (Metric.closedBall (0 : ℂ) (R : ℝ))).toReal := by
      intro R
      rw [measureReal_compl measurableSet_closedBall, Measure.real, Measure.real,
        measure_univ, ENNReal.toReal_one]
    simp_rw [h1]
    rw [measure_univ] at hlim_ball
    have hr : Tendsto (fun R : ℕ ↦ ((μ : Measure ℂ) (Metric.closedBall (0 : ℂ) (R : ℝ))).toReal)
        atTop (𝓝 (1 : ℝ)) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim_ball
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
    rw [sub_self] at hsub
    exact hsub
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlim_compl (ε / (5 * M)) (by positivity)
  have hR_lt : (μ : Measure ℂ).real (Metric.closedBall (0 : ℂ) (R : ℝ))ᶜ < ε / (5 * M) := by
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hR R le_rfl
  let χ : ℂ → ℝ := fun z ↦ max 0 (min 1 ((R : ℝ) + 1 - ‖z‖))
  have hχ_cont : Continuous χ := by fun_prop
  have hχ_nonneg : ∀ z, 0 ≤ χ z := fun z ↦ le_max_left _ _
  have hχ_le_one : ∀ z, χ z ≤ 1 := fun z ↦ max_le zero_le_one (min_le_left _ _)
  have hχ_zero : ∀ z ∈ (Metric.closedBall (0 : ℂ) ((R : ℝ) + 1))ᶜ, χ z = 0 := by
    intro z hz
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
    have hneg : (R : ℝ) + 1 - ‖z‖ ≤ 0 := by linarith
    simp [χ, min_eq_right (hneg.trans zero_le_one), hneg]
  have hχ_one : ∀ z ∈ Metric.closedBall (0 : ℂ) (R : ℝ), χ z = 1 := by
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    have hge : 1 ≤ (R : ℝ) + 1 - ‖z‖ := by linarith
    simp [χ, min_eq_left hge]
  have hχ_tendsto : Tendsto χ (coclosedCompact ℂ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards
      [(isCompact_closedBall (0 : ℂ) ((R : ℝ) + 1)).compl_mem_coclosedCompact_of_isClosed
        isClosed_closedBall] with z hz
    exact (hχ_zero z hz).symm
  have hχf_tendsto : Tendsto (fun z ↦ χ z * f z) (coclosedCompact ℂ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards
      [(isCompact_closedBall (0 : ℂ) ((R : ℝ) + 1)).compl_mem_coclosedCompact_of_isClosed
        isClosed_closedBall] with z hz
    simp [hχ_zero z hz]
  let chiHatC : C(OnePoint ℂ, ℝ) := OnePoint.continuousMapMk ⟨χ, hχ_cont⟩ 0 hχ_tendsto
  let chiHat : OnePoint ℂ →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact chiHatC
  let gHatC : C(OnePoint ℂ, ℝ) :=
    OnePoint.continuousMapMk ⟨fun z ↦ χ z * f z, hχ_cont.mul f.continuous⟩ 0 hχf_tendsto
  let gHat : OnePoint ℂ →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact gHatC
  have hchiHat_coe : ∀ z : ℂ, chiHat (z : OnePoint ℂ) = χ z := fun z ↦ rfl
  have hgHat_coe : ∀ z : ℂ, gHat (z : OnePoint ℂ) = χ z * f z := fun z ↦ rfl
  have hconv_χ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) chiHat
  have hconv_g := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) gHat
  simp_rw [integral_toSphereProbMeasure, hchiHat_coe] at hconv_χ
  simp_rw [integral_toSphereProbMeasure, hgHat_coe] at hconv_g
  have htail_μ : ∫ z : ℂ, (1 - χ z) ∂(μ : Measure ℂ) < ε / (5 * M) := by
    have hint1 : Integrable (fun z : ℂ ↦ (1 : ℝ) - χ z) (μ : Measure ℂ) := by
      refine Integrable.of_bound
        ((continuous_const.sub hχ_cont).aestronglyMeasurable) 1 ?_
      refine Filter.Eventually.of_forall fun z ↦ ?_
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hχ_le_one z))]
      linarith [hχ_nonneg z]
    have hint2 : Integrable ((Metric.closedBall (0 : ℂ) (R : ℝ))ᶜ.indicator (fun _ : ℂ ↦ (1 : ℝ)))
        (μ : Measure ℂ) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_closedBall.compl
    have hle_pt : ∀ z : ℂ,
        1 - χ z ≤ (Metric.closedBall (0 : ℂ) (R : ℝ))ᶜ.indicator (fun _ : ℂ ↦ (1 : ℝ)) z := by
      intro z
      by_cases hz : z ∈ Metric.closedBall (0 : ℂ) (R : ℝ)
      · simp [hχ_one z hz, hz]
      · simp [hz, hχ_nonneg z]
    have hle_int := integral_mono hint1 hint2 hle_pt
    rw [integral_indicator measurableSet_closedBall.compl, setIntegral_const, smul_eq_mul,
      mul_one] at hle_int
    exact hle_int.trans_lt hR_lt
  have hconv_1mχ :
      Tendsto (fun n ↦ ∫ z : ℂ, (1 - χ z) ∂(νs n : Measure ℂ))
        atTop (𝓝 (∫ z : ℂ, (1 - χ z) ∂(μ : Measure ℂ))) := by
    have hint_const : ∀ (ρ : ProbabilityMeasure ℂ),
        ∫ z : ℂ, (1 - χ z) ∂(ρ : Measure ℂ) = 1 - ∫ z : ℂ, χ z ∂(ρ : Measure ℂ) := by
      intro ρ
      have hi1 : Integrable (fun _ : ℂ ↦ (1 : ℝ)) (ρ : Measure ℂ) := integrable_const 1
      have hi2 : Integrable χ (ρ : Measure ℂ) :=
        Integrable.of_bound hχ_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (hχ_nonneg z)]; exact hχ_le_one z)
      rw [integral_sub hi1 hi2]
      simp
    simp_rw [hint_const]
    exact tendsto_const_nhds.sub hconv_χ
  have h1 : ∀ᶠ n in atTop,
      |∫ z : ℂ, (1 - χ z) ∂(νs n : Measure ℂ) -
          ∫ z : ℂ, (1 - χ z) ∂(μ : Measure ℂ)| < ε / (5 * M) := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hconv_1mχ (ε / (5 * M)) (by positivity)
  have h2 : ∀ᶠ n in atTop,
      |∫ z : ℂ, χ z * f z ∂(νs n : Measure ℂ) -
          ∫ z : ℂ, χ z * f z ∂(μ : Measure ℂ)| < ε / 5 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hconv_g (ε / 5) (by positivity)
  have hevt := h1.and h2
  rw [Filter.eventually_atTop] at hevt
  obtain ⟨N, hN⟩ := hevt
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hn2⟩ := hN n hn
  have htail_n : ∫ z : ℂ, (1 - χ z) ∂(νs n : Measure ℂ) < 2 * (ε / (5 * M)) := by
    have hsub := abs_lt.mp hn1
    linarith [hsub.2, htail_μ]
  have hdiff_bd : ∀ (ρ : ProbabilityMeasure ℂ),
      |∫ z : ℂ, f z ∂(ρ : Measure ℂ) - ∫ z : ℂ, χ z * f z ∂(ρ : Measure ℂ)| ≤
        M * ∫ z : ℂ, (1 - χ z) ∂(ρ : Measure ℂ) := by
    intro ρ
    have hif : Integrable f (ρ : Measure ℂ) := f.integrable _
    have hiχf : Integrable (fun z ↦ χ z * f z) (ρ : Measure ℂ) :=
      Integrable.of_bound (hχ_cont.mul f.continuous).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_nonneg z)]
          calc
            χ z * |f z| ≤ 1 * |f z| := mul_le_mul_of_nonneg_right (hχ_le_one z) (abs_nonneg _)
            _ = |f z| := one_mul _
            _ ≤ M := hf_le z)
    have hi_tail : Integrable (fun z : ℂ ↦ M * (1 - χ z)) (ρ : Measure ℂ) := by
      refine Integrable.const_mul (Integrable.of_bound
        ((continuous_const.sub hχ_cont).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun z ↦ ?_)) M
      dsimp only [Pi.sub_apply]
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hχ_le_one z))]
      linarith [hχ_nonneg z]
    rw [← integral_sub hif hiχf]
    refine (abs_integral_le_integral_abs).trans ?_
    calc
      ∫ z : ℂ, |f z - χ z * f z| ∂(ρ : Measure ℂ)
          ≤ ∫ z : ℂ, M * (1 - χ z) ∂(ρ : Measure ℂ) := by
        refine integral_mono (hif.sub hiχf).abs hi_tail fun z ↦ ?_
        have hfac : f z - χ z * f z = (1 - χ z) * f z := by ring
        rw [hfac, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_le_one z))]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hf_le z) (sub_nonneg.mpr (hχ_le_one z))
      _ = M * ∫ z : ℂ, (1 - χ z) ∂(ρ : Measure ℂ) := integral_const_mul _ _
  have hdn := hdiff_bd (νs n)
  have hdm := hdiff_bd μ
  have htri :
      dist (∫ z : ℂ, f z ∂(νs n : Measure ℂ)) (∫ z : ℂ, f z ∂(μ : Measure ℂ)) ≤
        |∫ z : ℂ, f z ∂(νs n : Measure ℂ) - ∫ z : ℂ, χ z * f z ∂(νs n : Measure ℂ)| +
        |∫ z : ℂ, χ z * f z ∂(νs n : Measure ℂ) - ∫ z : ℂ, χ z * f z ∂(μ : Measure ℂ)| +
        |∫ z : ℂ, f z ∂(μ : Measure ℂ) - ∫ z : ℂ, χ z * f z ∂(μ : Measure ℂ)| := by
    rw [Real.dist_eq]
    have hsplit :
        ∫ z : ℂ, f z ∂(νs n : Measure ℂ) - ∫ z : ℂ, f z ∂(μ : Measure ℂ) =
          (∫ z : ℂ, f z ∂(νs n : Measure ℂ) - ∫ z : ℂ, χ z * f z ∂(νs n : Measure ℂ)) +
          (∫ z : ℂ, χ z * f z ∂(νs n : Measure ℂ) - ∫ z : ℂ, χ z * f z ∂(μ : Measure ℂ)) -
          (∫ z : ℂ, f z ∂(μ : Measure ℂ) - ∫ z : ℂ, χ z * f z ∂(μ : Measure ℂ)) := by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
  have hm1 : M * ∫ z : ℂ, (1 - χ z) ∂(νs n : Measure ℂ) < 2 * (ε / 5) := by
    calc
      M * ∫ z : ℂ, (1 - χ z) ∂(νs n : Measure ℂ) < M * (2 * (ε / (5 * M))) :=
        mul_lt_mul_of_pos_left htail_n hM_pos
      _ = 2 * (ε / 5) := by field_simp [hM_pos.ne']
  have hm2 : M * ∫ z : ℂ, (1 - χ z) ∂(μ : Measure ℂ) < ε / 5 := by
    calc
      M * ∫ z : ℂ, (1 - χ z) ∂(μ : Measure ℂ) < M * (ε / (5 * M)) :=
        mul_lt_mul_of_pos_left htail_μ hM_pos
      _ = ε / 5 := by field_simp [hM_pos.ne']
  linarith

/-! ### 2. Finite-Support Case via Root-Multiplicity Preservation and SLLN -/

private lemma count_roots_iteratedDerivPoly_ge {Ω : Type*} (Z : ℕ → Ω → ℂ) {k n : ℕ}
    (hk : k < n) (ω : Ω) (c : ℂ) :
    ((Finset.range n).filter fun j ↦ Z j ω = c).card - k ≤
      (iteratedDerivPoly Z k n ω).roots.count c := by
  let M : Finset ℕ := (Finset.range n).filter fun j ↦ Z j ω = c
  by_cases hmk : M.card ≤ k
  · have h0 : M.card - k = 0 := Nat.sub_eq_zero_of_le hmk
    rw [h0]
    exact Nat.zero_le _
  · have hdvd : (Polynomial.X - Polynomial.C c) ^ (M.card - k) ∣ iteratedDerivPoly Z k n ω := by
      rw [iteratedDerivPoly_eq_factorial_mul_sum]
      refine dvd_mul_of_dvd_right (Finset.dvd_sum fun t ht ↦ ?_) _
      rw [Finset.mem_powersetCard] at ht
      let R : Finset ℕ := M \ t
      have hR_sub : R ⊆ (Finset.range n) \ t := by
        intro j hj
        rw [Finset.mem_sdiff] at hj ⊢
        exact ⟨(Finset.mem_filter.mp hj.1).1, hj.2⟩
      have hM_sub : M ⊆ R ∪ t := fun j hj ↦ by
        by_cases hjt : j ∈ t
        · exact Finset.mem_union_right _ hjt
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hjt⟩)
      have hcard_le : M.card - k ≤ R.card := by
        have h1 : M.card ≤ (R ∪ t).card := Finset.card_le_card hM_sub
        have h2 : (R ∪ t).card ≤ R.card + t.card := Finset.card_union_le R t
        rw [ht.2] at h2
        omega
      rw [← Finset.prod_sdiff hR_sub]
      refine dvd_mul_of_dvd_right ?_ _
      have hprod_R : (∏ j ∈ R, (Polynomial.X - Polynomial.C (Z j ω))) =
          (Polynomial.X - Polynomial.C c) ^ R.card := by
        have hterm : ∀ j ∈ R, (Polynomial.X - Polynomial.C (Z j ω)) =
            Polynomial.X - Polynomial.C c := by
          intro j hj
          have hjM : j ∈ M := (Finset.mem_sdiff.mp hj).1
          rw [(Finset.mem_filter.mp hjM).2]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const]
      rw [hprod_R]
      exact pow_dvd_pow _ hcard_le
    rw [Polynomial.count_roots]
    exact (Polynomial.le_rootMultiplicity_iff (iteratedDerivPoly_ne_zero Z hk.le ω)).mpr hdvd

private lemma multiset_map_ofReal_sum {α : Type*} (m : Multiset α) (h : α → ℝ)
    (hh : ∀ x ∈ m, 0 ≤ h x) :
    (m.map fun x ↦ ENNReal.ofReal (h x)).sum = ENNReal.ofReal (m.map h).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : 0 ≤ h a := hh a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, 0 ≤ h x := fun x hx ↦ hh x (Multiset.mem_cons_of_mem hx)
    have hsum_nonneg : 0 ≤ (s.map h).sum := Multiset.sum_nonneg fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      exact hs x hx
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih hs,
      ENNReal.ofReal_add ha hsum_nonneg]

private lemma integral_derivRootEmpiricalSphereMeasure
    {m0 : MeasurableSpace (OnePoint ℂ)} [BorelSpace (OnePoint ℂ)]
    {Ω : Type*} (Z : ℕ → Ω → ℂ) {k n : ℕ} (hk : k < n) (ω : Ω)
    (f : OnePoint ℂ →ᵇ ℝ) :
    ∫ z : OnePoint ℂ, f z
        ∂(derivRootEmpiricalSphereMeasure Z k n ω : Measure (OnePoint ℂ)) =
      ((n - k : ℕ) : ℝ)⁻¹ *
        ((iteratedDerivPoly Z k n ω).roots.map fun ρ : ℂ ↦ f (ρ : OnePoint ℂ)).sum := by
  let C : ℝ := ‖f‖ + 1
  have hC_pos : ∀ z : OnePoint ℂ, 0 ≤ f z + C := fun z ↦ by
    have hz : |f z| ≤ ‖f‖ := Real.norm_eq_abs _ ▸ f.norm_coe_le_norm z
    linarith [neg_le_abs (f z)]
  let ρ : ProbabilityMeasure (OnePoint ℂ) := derivRootEmpiricalSphereMeasure Z k n ω
  have h_add :
      ∫ z : OnePoint ℂ, (f z + C) ∂(ρ : Measure (OnePoint ℂ)) =
        (∫ z : OnePoint ℂ, f z ∂(ρ : Measure (OnePoint ℂ))) + C := by
    rw [integral_add (f.integrable _) (integrable_const C), integral_const, smul_eq_mul,
      MeasureTheory.probReal_univ, one_mul]
  have h_lint :
      ∫ z : OnePoint ℂ, (f z + C) ∂(ρ : Measure (OnePoint ℂ)) =
        (∫⁻ z : OnePoint ℂ, ENNReal.ofReal (f z + C) ∂(ρ : Measure (OnePoint ℂ))).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hC_pos)
      (f.continuous.add continuous_const).aestronglyMeasurable
  have hg_meas : Measurable (fun z : OnePoint ℂ ↦ ENNReal.ofReal (f z + C)) :=
    ENNReal.continuous_ofReal.measurable.comp (f.continuous.measurable.add measurable_const)
  have h_eval :
      (∫⁻ z : OnePoint ℂ, ENNReal.ofReal (f z + C) ∂(ρ : Measure (OnePoint ℂ))).toReal =
        ((n - k : ℕ) : ℝ)⁻¹ *
          ((iteratedDerivPoly Z k n ω).roots.map fun r : ℂ ↦ f (r : OnePoint ℂ) + C).sum := by
    rw [lintegral_derivRootEmpiricalSphereMeasure m0 Z hk ω hg_meas,
      multiset_map_ofReal_sum (iteratedDerivPoly Z k n ω).roots
        (fun r : ℂ ↦ f (r : OnePoint ℂ) + C) (fun r _ ↦ hC_pos (r : OnePoint ℂ)),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hsum_nonneg : 0 ≤
        ((iteratedDerivPoly Z k n ω).roots.map fun r : ℂ ↦ f (r : OnePoint ℂ) + C).sum :=
      Multiset.sum_nonneg fun y hy ↦ by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hy
        exact hC_pos (r : OnePoint ℂ)
    rw [ENNReal.toReal_ofReal hsum_nonneg]
  have h_roots_sum :
      ((iteratedDerivPoly Z k n ω).roots.map fun r : ℂ ↦ f (r : OnePoint ℂ) + C).sum =
        ((iteratedDerivPoly Z k n ω).roots.map fun r : ℂ ↦ f (r : OnePoint ℂ)).sum +
          ((n - k : ℕ) : ℝ) * C := by
    have hmap : ∀ m : Multiset ℂ,
        (m.map fun r : ℂ ↦ f (r : OnePoint ℂ) + C).sum =
          (m.map fun r : ℂ ↦ f (r : OnePoint ℂ)).sum + (m.card : ℝ) * C := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one]
        rw [ih]
        ring
    rw [hmap, card_roots_iteratedDerivPoly Z hk.le ω]
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [h_lint, h_eval, h_roots_sum, mul_add, ← mul_assoc, inv_mul_cancel₀ hnk_ne, one_mul] at h_add
  linarith

private lemma setIntegral_finset_eq_sum (μ : Measure ℂ)
    (S : Finset ℂ) (g : ℂ → ℝ) (hg : Integrable g μ) :
    ∫ z in (S : Set ℂ), g z ∂μ = ∑ c ∈ S, μ.real {c} * g c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      MeasureTheory.setIntegral_union (Set.disjoint_singleton_left.mpr ha) s.measurableSet
        hg.integrableOn hg.integrableOn,
      ih, Finset.sum_insert ha, MeasureTheory.integral_singleton g a, smul_eq_mul]

private lemma tendsto_sub_nat_cast_div_sub (m : ℕ → ℕ) (k : ℕ) (p : ℝ)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun n : ℕ ↦ ((m n - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) atTop (𝓝 p) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((m n - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 p) := by
    have hlow : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) - (k : ℝ) / (n : ℝ)) atTop (𝓝 p) := by
      have hk0 : Tendsto (fun n : ℕ ↦ (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [sub_zero] using hm.sub hk0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hm ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      by_cases hk_le : k ≤ m n
      · rw [Nat.cast_sub hk_le]
      · have hzero : m n - k = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hk_le)
        rw [hzero, Nat.cast_zero]
        have hlt : (m n : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (lt_of_not_ge hk_le)
        linarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hn_pos.le
  have hden : Tendsto (fun n : ℕ ↦ (((n - k : ℕ) : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    have h_evt :
        (fun n : ℕ ↦ ((n - k : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
          fun n : ℕ ↦ 1 - (k : ℝ) / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (max k 1)] with n hn
      have hkn : k ≤ n := le_trans (le_max_left k 1) hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hkn, sub_div, div_self hn0]
    have hlim : Tendsto (fun n : ℕ ↦ ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      rw [Filter.tendsto_congr' h_evt]
      have hk0 : Tendsto (fun n : ℕ ↦ (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [sub_zero] using tendsto_const_nhds.sub hk0
    simpa only [inv_one] using hlim.inv₀ one_ne_zero
  have hprod : Tendsto
      (fun n : ℕ ↦ (((m n - k : ℕ) : ℝ) / (n : ℝ)) * ((((n - k : ℕ) : ℝ) / (n : ℝ))⁻¹))
      atTop (𝓝 p) := by
    simpa only [mul_one] using h1.mul hden
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop k] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne, hnk_ne]

/-- Almost-sure weak convergence of `derivRootEmpiricalSphereMeasure` to `sphereLaw μ` when
`μ = P.map (Z 0)` has finite support. -/
theorem tendsto_derivRootEmpiricalSphereMeasure_of_hasFiniteSupport
    (m0 : MeasurableSpace (OnePoint ℂ)) [BorelSpace (OnePoint ℂ)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    (hfin : HasFiniteSupport (P.map (Z 0))) (k : ℕ) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ derivRootEmpiricalSphereMeasure (m0 := m0) Z k n ω)
        atTop (𝓝 (sphereLaw (P.map (Z 0)))) := by
  classical
  obtain ⟨S, hS⟩ := hfin
  let μ : Measure ℂ := P.map (Z 0)
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (hZ_meas 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hae_in_S : ∀ᵐ ω ∂P, ∀ j : ℕ, Z j ω ∈ S := by
    rw [ae_all_iff]
    intro j
    refine ae_iff.mpr ?_
    have hpre : {ω : Ω | Z j ω ∉ S} = Z j ⁻¹' (S : Set ℂ)ᶜ := rfl
    rw [hpre, ← Measure.map_apply (hZ_meas j) S.measurableSet.compl, (hZ_ident j).map_eq]
    exact hS
  have hae_slln : ∀ c ∈ S, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ (((Finset.range n).filter fun j ↦ Z j ω = c).card : ℝ) / (n : ℝ))
        atTop (𝓝 (μ.real {c})) := by
    intro c _
    let X_ind : ℕ → Ω → ℝ := fun j ω ↦ if Z j ω = c then 1 else 0
    have hX_meas : ∀ j, Measurable (X_ind j) := fun j ↦
      Measurable.ite ((measurableSet_singleton c).preimage (hZ_meas j))
        measurable_const measurable_const
    have hX_int : Integrable (X_ind 0) P := by
      refine Integrable.of_bound (hX_meas 0).aestronglyMeasurable 1 (Filter.Eventually.of_forall
        fun ω ↦ ?_)
      by_cases h : Z 0 ω = c <;> simp [X_ind, h]
    have hX_indep : Pairwise fun i j ↦ X_ind i ⟂ᵢ[P] X_ind j := fun i j hij ↦ by
      let φ : ℂ → ℝ := fun z ↦ if z = c then 1 else 0
      have hφ : Measurable φ :=
        Measurable.ite (measurableSet_singleton c) measurable_const measurable_const
      exact (hZ_indep.indepFun hij).comp hφ hφ
    have hX_ident : ∀ j, IdentDistrib (X_ind j) (X_ind 0) P P := fun j ↦ by
      let φ : ℂ → ℝ := fun z ↦ if z = c then 1 else 0
      have hφ : Measurable φ :=
        Measurable.ite (measurableSet_singleton c) measurable_const measurable_const
      exact (hZ_ident j).comp hφ
    have hmean : ∫ ω', X_ind 0 ω' ∂P = μ.real {c} := by
      have hind : X_ind 0 = (Z 0 ⁻¹' {c}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases h : Z 0 ω = c <;> simp [X_ind, h]
      rw [hind, integral_indicator ((measurableSet_singleton c).preimage (hZ_meas 0)),
        setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
        ← Measure.map_apply (hZ_meas 0) (measurableSet_singleton c)]
      rfl
    have hslln := ProbabilityTheory.strong_law_ae X_ind hX_int hX_indep hX_ident
    filter_upwards [hslln] with ω hω
    rw [hmean] at hω
    refine hω.congr fun n ↦ ?_
    have hsum : (∑ j ∈ Finset.range n, X_ind j ω) =
        (((Finset.range n).filter fun j ↦ Z j ω = c).card : ℝ) := by
      dsimp only [X_ind]
      convert Finset.sum_boole (fun j ↦ Z j ω = c) (Finset.range n)
    rw [smul_eq_mul, inv_mul_eq_div, hsum]
  have hae_all_slln : ∀ᵐ ω ∂P, ∀ c ∈ S,
      Tendsto (fun n ↦ (((Finset.range n).filter fun j ↦ Z j ω = c).card : ℝ) / (n : ℝ))
        atTop (𝓝 (μ.real {c})) :=
    (ae_ball_iff S.countable_toSet).mpr hae_slln
  filter_upwards [hae_in_S, hae_all_slln] with ω hω_S hω_lim
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hlim_rhs : ∫ z : OnePoint ℂ, f z ∂(sphereLaw μ : Measure (OnePoint ℂ)) =
      ∑ c ∈ S, μ.real {c} * f (c : OnePoint ℂ) := by
    have h1 : ∫ z : OnePoint ℂ, f z ∂(sphereLaw μ : Measure (OnePoint ℂ)) =
        ∫ z : ℂ, f (z : OnePoint ℂ) ∂μ := by
      let ν : ProbabilityMeasure ℂ := ⟨μ, hμ_prob⟩
      exact integral_toSphereProbMeasure ν f
    rw [h1]
    have hg_int : Integrable (fun z : ℂ ↦ f (z : OnePoint ℂ)) μ := by
      refine Integrable.of_bound
        (f.continuous.comp OnePoint.continuous_coe).aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun z ↦ f.norm_coe_le_norm (z : OnePoint ℂ))
    have hsplit := MeasureTheory.integral_add_compl S.measurableSet hg_int
    have hzero : ∫ z in (S : Set ℂ)ᶜ, f (z : OnePoint ℂ) ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.mpr hS, integral_zero_measure]
    rw [hzero, add_zero] at hsplit
    rw [← hsplit]
    exact setIntegral_finset_eq_sum μ S (fun z ↦ f (z : OnePoint ℂ)) hg_int
  rw [hlim_rhs]
  let A_fn : ℕ → ℝ := fun n ↦
    ∑ c ∈ S,
      ((((Finset.range n).filter fun j ↦ Z j ω = c).card - k : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) *
        f (c : OnePoint ℂ)
  have hA_lim : Tendsto A_fn atTop (𝓝 (∑ c ∈ S, μ.real {c} * f (c : OnePoint ℂ))) := by
    have hfin_sum : ∀ (T : Finset ℂ) (g : ℂ → ℕ → ℝ) (L : ℂ → ℝ),
        (∀ c ∈ T, Tendsto (g c) atTop (𝓝 (L c))) →
        Tendsto (fun n ↦ ∑ c ∈ T, g c n) atTop (𝓝 (∑ c ∈ T, L c)) := by
      intro T g L hg
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun c hc ↦ hg c (Finset.mem_insert_of_mem hc))
    refine hfin_sum S _ _ fun c hc ↦ ?_
    exact (tendsto_sub_nat_cast_div_sub
      (fun n ↦ ((Finset.range n).filter fun j ↦ Z j ω = c).card) k (μ.real {c})
      (hω_lim c hc)).mul tendsto_const_nhds
  let R_fn : ℕ → ℝ := fun n ↦
    ∫ z : OnePoint ℂ, f z ∂(derivRootEmpiricalSphereMeasure Z k n ω : Measure (OnePoint ℂ)) -
      A_fn n
  have hR_lim : Tendsto R_fn atTop (𝓝 0) := by
    have hbound : ∀ᶠ n in atTop,
        |R_fn n| ≤ ((S.card * k : ℕ) : ℝ) * ‖f‖ / ((n - k : ℕ) : ℝ) := by
      filter_upwards [Filter.eventually_gt_atTop k] with n hn
      rw [show R_fn n =
          ∫ z : OnePoint ℂ, f z ∂(derivRootEmpiricalSphereMeasure Z k n ω : Measure (OnePoint ℂ)) -
            A_fn n from rfl]
      rw [integral_derivRootEmpiricalSphereMeasure Z hn ω f]
      let m : ℂ → ℕ := fun c ↦ ((Finset.range n).filter fun j ↦ Z j ω = c).card
      let A : Multiset ℂ := ∑ c ∈ S, Multiset.replicate (m c - k) c
      let Q : Multiset ℂ := (iteratedDerivPoly Z k n ω).roots
      have hAQ : A ≤ Q := by
        rw [Multiset.le_iff_count]
        intro x
        have hcount_A : A.count x = if x ∈ S then m x - k else 0 := by
          simp only [A, Multiset.count_sum', Multiset.count_replicate]
          by_cases hx : x ∈ S
          · rw [ite_eq_left hx, Finset.sum_eq_single x]
            · simp
            · intro c _ hcx
              split_ifs with h
              · exfalso; subst h; exact hcx rfl
              · rfl
            · intro hnot; exact absurd hx hnot
          · rw [ite_eq_right hx]
            refine Finset.sum_eq_zero fun c hc ↦ ?_
            split_ifs with h
            · exfalso; subst h; exact hx hc
            · rfl
        rw [hcount_A]
        by_cases hx : x ∈ S
        · rw [ite_eq_left hx]
          exact count_roots_iteratedDerivPoly_ge Z hn ω x
        · rw [ite_eq_right hx]
          exact Nat.zero_le _
      let B : Multiset ℂ := Q - A
      have hQ_eq : Q = A + B := (add_tsub_cancel_of_le hAQ).symm
      have hsum_m : ∑ c ∈ S, m c = n := by
        have hmaps : Set.MapsTo (fun j ↦ Z j ω) (Finset.range n : Set ℕ) (S : Set ℂ) :=
          fun j _ ↦ hω_S j
        simpa [m, Finset.card_range] using (Finset.card_eq_sum_card_fiberwise hmaps).symm
      have hA_card : A.card = ∑ c ∈ S, (m c - k) := by
        simp [A]
      have hB_card : B.card ≤ S.card * k := by
        have hQ_card : Q.card = n - k := card_roots_iteratedDerivPoly Z hn.le ω
        have hle_sum : n ≤ A.card + S.card * k := by
          calc
            n = ∑ c ∈ S, m c := hsum_m.symm
            _ ≤ ∑ c ∈ S, ((m c - k) + k) := Finset.sum_le_sum fun c _ ↦ by omega
            _ = (∑ c ∈ S, (m c - k)) + ∑ _ ∈ S, k := Finset.sum_add_distrib
            _ = A.card + S.card * k := by simp [hA_card, Finset.sum_const]
        have hB_eq : B.card = Q.card - A.card := Multiset.card_sub hAQ
        omega
      have hmap_A : (A.map fun ρ : ℂ ↦ f (ρ : OnePoint ℂ)).sum =
          ∑ c ∈ S, ((m c - k : ℕ) : ℝ) * f (c : OnePoint ℂ) := by
        have hsum_multiset : ∀ T : Finset ℂ,
            ((∑ c ∈ T, Multiset.replicate (m c - k) c).map fun ρ : ℂ ↦ f (ρ : OnePoint ℂ)).sum =
              ∑ c ∈ T, ((m c - k : ℕ) : ℝ) * f (c : OnePoint ℂ) := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih,
              Finset.sum_insert ha, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
        exact hsum_multiset S
      have hR_eq :
          ((n - k : ℕ) : ℝ)⁻¹ * (Q.map fun ρ : ℂ ↦ f (ρ : OnePoint ℂ)).sum - A_fn n =
            ((n - k : ℕ) : ℝ)⁻¹ * (B.map fun ρ : ℂ ↦ f (ρ : OnePoint ℂ)).sum := by
        rw [hQ_eq, Multiset.map_add, Multiset.sum_add, hmap_A, mul_add]
        have hA_eq :
            ((n - k : ℕ) : ℝ)⁻¹ * ∑ c ∈ S, ((m c - k : ℕ) : ℝ) * f (c : OnePoint ℂ) = A_fn n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          dsimp only [m]
          ring
        rw [hA_eq]
        ring
      rw [hR_eq, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg (n - k))]
      have hB_sum_le : |(B.map fun ρ : ℂ ↦ f (ρ : OnePoint ℂ)).sum| ≤ (B.card : ℝ) * ‖f‖ := by
        have hle : |(B.map fun ρ : ℂ ↦ f (ρ : OnePoint ℂ)).sum| ≤
            (B.map fun ρ : ℂ ↦ |f (ρ : OnePoint ℂ)|).sum := by
          induction B using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
        refine hle.trans ?_
        have hconst : (B.map fun ρ : ℂ ↦ |f (ρ : OnePoint ℂ)|).sum ≤
            (B.map fun _ : ℂ ↦ ‖f‖).sum := by
          clear hle hR_eq hAQ hB_card
          induction B using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            exact add_le_add (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm (a : OnePoint ℂ)) ih
        refine hconst.trans_eq ?_
        simp [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
      have hcard_real : (B.card : ℝ) * ‖f‖ ≤ ((S.card * k : ℕ) : ℝ) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB_card) (norm_nonneg f)
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hB_sum_le.trans hcard_real)
        (inv_nonneg.mpr (Nat.cast_nonneg (n - k)))
    have htop_lim : Tendsto (fun n : ℕ ↦ ((S.card * k : ℕ) : ℝ) * ‖f‖ / ((n - k : ℕ) : ℝ))
        atTop (𝓝 0) := by
      have hnk_atTop : Tendsto (fun n : ℕ ↦ ((n - k : ℕ) : ℝ)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := exists_nat_ge b
        refine ⟨N + k, fun n hn ↦ ?_⟩
        exact le_trans hN (Nat.cast_le.mpr (by omega))
      exact tendsto_const_nhds.div_atTop hnk_atTop
    have h0_lim : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have habs_lim : Tendsto (fun n ↦ |R_fn n|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' h0_lim htop_lim
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hbound
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_lim)
  have hsum_lim : Tendsto (fun n ↦ A_fn n + R_fn n) atTop
      (𝓝 (∑ c ∈ S, μ.real {c} * f (c : OnePoint ℂ) + 0)) := hA_lim.add hR_lim
  rw [add_zero] at hsum_lim
  refine hsum_lim.congr fun n ↦ ?_
  dsimp only [R_fn]
  ring

/-! ### 3. Zero-Derivative Case ($k = 0$) via Separability of $C(S^2, \mathbb{R})$ -/

/-- Almost-sure weak convergence of `derivRootEmpiricalSphereMeasure Z 0 n ω` to `sphereLaw μ`
for every probability distribution $\mu$. -/
theorem tendsto_derivRootEmpiricalSphereMeasure_zero
    (m0 : MeasurableSpace (OnePoint ℂ)) [BorelSpace (OnePoint ℂ)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ derivRootEmpiricalSphereMeasure (m0 := m0) Z 0 n ω)
        atTop (𝓝 (sphereLaw (P.map (Z 0)))) := by
  let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let e : OnePoint ℂ ≃ₜ S2 := sphere_homeomorph_onePoint
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(S2, ℝ)
  let μ : Measure ℂ := P.map (Z 0)
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (hZ_meas 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let toBCF : C(S2, ℝ) → (OnePoint ℂ →ᵇ ℝ) := fun g ↦
    BoundedContinuousFunction.mkOfCompact (g.comp ⟨e, e.continuous⟩)
  have hae_dense : ∀ g ∈ D, ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ ∫ z : OnePoint ℂ, toBCF g z
          ∂(derivRootEmpiricalSphereMeasure Z 0 n ω : Measure (OnePoint ℂ)))
        atTop (𝓝 (∫ z : OnePoint ℂ, toBCF g z ∂(sphereLaw μ : Measure (OnePoint ℂ)))) := by
    intro g _
    let f : OnePoint ℂ →ᵇ ℝ := toBCF g
    let X : ℕ → Ω → ℝ := fun j ω ↦ f (Z j ω : OnePoint ℂ)
    have hX_meas : ∀ j, Measurable (X j) := fun j ↦
      f.continuous.measurable.comp (OnePoint.continuous_coe.measurable.comp (hZ_meas j))
    have hX_int : Integrable (X 0) P :=
      Integrable.of_bound (hX_meas 0).aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall fun ω ↦ f.norm_coe_le_norm (Z 0 ω : OnePoint ℂ))
    have hX_indep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j := fun i j hij ↦ by
      let φ : ℂ → ℝ := fun z ↦ f (z : OnePoint ℂ)
      have hφ : Measurable φ := f.continuous.measurable.comp OnePoint.continuous_coe.measurable
      exact (hZ_indep.indepFun hij).comp hφ hφ
    have hX_ident : ∀ j, IdentDistrib (X j) (X 0) P P := fun j ↦ by
      let φ : ℂ → ℝ := fun z ↦ f (z : OnePoint ℂ)
      have hφ : Measurable φ := f.continuous.measurable.comp OnePoint.continuous_coe.measurable
      exact (hZ_ident j).comp hφ
    have hmean : ∫ ω', X 0 ω' ∂P =
        ∫ z : OnePoint ℂ, f z ∂(sphereLaw μ : Measure (OnePoint ℂ)) := by
      let ν : ProbabilityMeasure ℂ := ⟨μ, hμ_prob⟩
      have h1 : ∫ z : OnePoint ℂ, f z ∂(sphereLaw μ : Measure (OnePoint ℂ)) =
          ∫ z : ℂ, f (z : OnePoint ℂ) ∂μ :=
        integral_toSphereProbMeasure ν f
      rw [h1]
      exact (MeasureTheory.integral_map (hZ_meas 0).aemeasurable
        (f.continuous.comp OnePoint.continuous_coe).aestronglyMeasurable).symm
    have hslln := ProbabilityTheory.strong_law_ae X hX_int hX_indep hX_ident
    filter_upwards [hslln] with ω hω
    rw [hmean] at hω
    refine hω.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [derivRootEmpiricalSphereMeasure_zero_eq Z hn ω]
    have h1 : ∫ z : OnePoint ℂ, f z
          ∂(rootEmpiricalSphereMeasure Z n ω : Measure (OnePoint ℂ)) =
        ∫ z : ℂ, f (z : OnePoint ℂ) ∂(rootEmpiricalMeasure Z n ω : Measure ℂ) :=
      integral_toSphereProbMeasure (rootEmpiricalMeasure Z n ω) f
    rw [h1]
    have hC_pos : ∀ z : ℂ, 0 ≤ f (z : OnePoint ℂ) + (‖f‖ + 1) := fun z ↦ by
      have hz : |f (z : OnePoint ℂ)| ≤ ‖f‖ :=
        Real.norm_eq_abs _ ▸ f.norm_coe_le_norm (z : OnePoint ℂ)
      linarith [neg_le_abs (f (z : OnePoint ℂ))]
    have h_add :
        ∫ z : ℂ, (f (z : OnePoint ℂ) + (‖f‖ + 1)) ∂(rootEmpiricalMeasure Z n ω : Measure ℂ) =
          (∫ z : ℂ, f (z : OnePoint ℂ) ∂(rootEmpiricalMeasure Z n ω : Measure ℂ)) + (‖f‖ + 1) := by
      have hif : Integrable (fun z : ℂ ↦ f (z : OnePoint ℂ))
          (rootEmpiricalMeasure Z n ω : Measure ℂ) :=
        Integrable.of_bound
          (f.continuous.comp OnePoint.continuous_coe).aestronglyMeasurable ‖f‖
          (Filter.Eventually.of_forall fun z ↦ f.norm_coe_le_norm (z : OnePoint ℂ))
      rw [integral_add hif (integrable_const _), integral_const, smul_eq_mul,
        MeasureTheory.probReal_univ, one_mul]
    have h_lint :
        ∫ z : ℂ, (f (z : OnePoint ℂ) + (‖f‖ + 1)) ∂(rootEmpiricalMeasure Z n ω : Measure ℂ) =
          (∫⁻ z : ℂ, ENNReal.ofReal (f (z : OnePoint ℂ) + (‖f‖ + 1))
            ∂(rootEmpiricalMeasure Z n ω : Measure ℂ)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hC_pos)
        ((f.continuous.comp OnePoint.continuous_coe).add continuous_const).aestronglyMeasurable
    have hg_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (f (z : OnePoint ℂ) + (‖f‖ + 1))) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((f.continuous.measurable.comp OnePoint.continuous_coe.measurable).add measurable_const)
    rw [lintegral_rootEmpiricalMeasure Z hn ω hg_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast] at h_lint
    have hsum_ofReal :
        (∑ j ∈ Finset.range n, ENNReal.ofReal (f (Z j ω : OnePoint ℂ) + (‖f‖ + 1))).toReal =
          ∑ j ∈ Finset.range n, (f (Z j ω : OnePoint ℂ) + (‖f‖ + 1)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hC_pos (Z j ω),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ hC_pos (Z j ω))]
    rw [hsum_ofReal, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_add, ← mul_assoc] at h_lint
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [inv_mul_cancel₀ hn_ne, one_mul] at h_lint
    rw [h_lint] at h_add
    have heq_f : (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω =
        (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f (Z j ω : OnePoint ℂ) := rfl
    rw [heq_f]
    linarith
  have hae_all : ∀ᵐ ω ∂P, ∀ g ∈ D,
      Tendsto (fun n ↦ ∫ z : OnePoint ℂ, toBCF g z
          ∂(derivRootEmpiricalSphereMeasure Z 0 n ω : Measure (OnePoint ℂ)))
        atTop (𝓝 (∫ z : OnePoint ℂ, toBCF g z ∂(sphereLaw μ : Measure (OnePoint ℂ)))) :=
    (ae_ball_iff hD_count).mpr hae_dense
  filter_upwards [hae_all] with ω hω
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  let fS2 : C(S2, ℝ) := f.toContinuousMap.comp ⟨e.symm, e.symm.continuous⟩
  obtain ⟨g, hgD, hg_dist⟩ := Metric.mem_closure_iff.mp (hD_dense fS2) (ε / 3) (by positivity)
  have hdist_symm : dist g fS2 < ε / 3 := by rwa [dist_comm]
  have hpt_bd : ∀ z : OnePoint ℂ, |f z - toBCF g z| ≤ dist g fS2 := by
    intro z
    have h1 : f z = fS2 (e z) := by simp [fS2]
    have h2 : toBCF g z = g (e z) := rfl
    rw [h1, h2, abs_sub_comm, ← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist (e z)
  have hint_diff : ∀ ρ : ProbabilityMeasure (OnePoint ℂ),
      |∫ z : OnePoint ℂ, f z ∂(ρ : Measure (OnePoint ℂ)) -
        ∫ z : OnePoint ℂ, toBCF g z ∂(ρ : Measure (OnePoint ℂ))| ≤ dist g fS2 := by
    intro ρ
    rw [← integral_sub (f.integrable _) ((toBCF g).integrable _)]
    refine abs_integral_le_integral_abs.trans ?_
    calc
      ∫ z : OnePoint ℂ, |f z - toBCF g z| ∂(ρ : Measure (OnePoint ℂ))
          ≤ ∫ _ : OnePoint ℂ, dist g fS2 ∂(ρ : Measure (OnePoint ℂ)) :=
        integral_mono ((f.integrable _).sub ((toBCF g).integrable _)).abs (integrable_const _)
          hpt_bd
      _ = dist g fS2 := by
        rw [integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hω g hgD) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_dist := hN n hn
  have hd1 := hint_diff (derivRootEmpiricalSphereMeasure Z 0 n ω)
  have hd2 := hint_diff (sphereLaw μ)
  rw [Real.dist_eq] at hn_dist ⊢
  have hsplit :
      ∫ z : OnePoint ℂ, f z ∂(derivRootEmpiricalSphereMeasure Z 0 n ω : Measure (OnePoint ℂ)) -
        ∫ z : OnePoint ℂ, f z ∂(sphereLaw μ : Measure (OnePoint ℂ)) =
        (∫ z : OnePoint ℂ, f z ∂(derivRootEmpiricalSphereMeasure Z 0 n ω : Measure (OnePoint ℂ)) -
          ∫ z : OnePoint ℂ, toBCF g z
            ∂(derivRootEmpiricalSphereMeasure Z 0 n ω : Measure (OnePoint ℂ))) +
        (∫ z : OnePoint ℂ, toBCF g z
            ∂(derivRootEmpiricalSphereMeasure Z 0 n ω : Measure (OnePoint ℂ)) -
          ∫ z : OnePoint ℂ, toBCF g z ∂(sphereLaw μ : Measure (OnePoint ℂ))) -
        (∫ z : OnePoint ℂ, f z ∂(sphereLaw μ : Measure (OnePoint ℂ)) -
          ∫ z : OnePoint ℂ, toBCF g z ∂(sphereLaw μ : Measure (OnePoint ℂ))) := by ring
  calc
    |∫ z : OnePoint ℂ, f z ∂(derivRootEmpiricalSphereMeasure Z 0 n ω : Measure (OnePoint ℂ)) -
        ∫ z : OnePoint ℂ, f z ∂(sphereLaw μ : Measure (OnePoint ℂ))|
        = |(∫ z : OnePoint ℂ, f z
              ∂(derivRootEmpiricalSphereMeasure Z 0 n ω : Measure (OnePoint ℂ)) -
            ∫ z : OnePoint ℂ, toBCF g z
              ∂(derivRootEmpiricalSphereMeasure Z 0 n ω : Measure (OnePoint ℂ))) +
          (∫ z : OnePoint ℂ, toBCF g z
              ∂(derivRootEmpiricalSphereMeasure Z 0 n ω : Measure (OnePoint ℂ)) -
            ∫ z : OnePoint ℂ, toBCF g z ∂(sphereLaw μ : Measure (OnePoint ℂ))) -
          (∫ z : OnePoint ℂ, f z ∂(sphereLaw μ : Measure (OnePoint ℂ)) -
            ∫ z : OnePoint ℂ, toBCF g z ∂(sphereLaw μ : Measure (OnePoint ℂ)))| := by
      rw [hsplit]
    _ ≤ |∫ z : OnePoint ℂ, f z
            ∂(derivRootEmpiricalSphereMeasure Z 0 n ω : Measure (OnePoint ℂ)) -
          ∫ z : OnePoint ℂ, toBCF g z
            ∂(derivRootEmpiricalSphereMeasure Z 0 n ω : Measure (OnePoint ℂ))| +
        |∫ z : OnePoint ℂ, toBCF g z
            ∂(derivRootEmpiricalSphereMeasure Z 0 n ω : Measure (OnePoint ℂ)) -
          ∫ z : OnePoint ℂ, toBCF g z ∂(sphereLaw μ : Measure (OnePoint ℂ))| +
        |∫ z : OnePoint ℂ, f z ∂(sphereLaw μ : Measure (OnePoint ℂ)) -
          ∫ z : OnePoint ℂ, toBCF g z ∂(sphereLaw μ : Measure (OnePoint ℂ))| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

/-! ### 4. Theorem 1.1: Almost-Sure Weak Convergence on $\widehat{\mathbb{C}}$ and $\mathbb{C}$ -/

/-- **Theorem 1.1 (Riemann sphere version)** (`\label{thm:main}`): almost surely with respect to
$\mathbb{P}$, for every $k \in \mathbb{N}$ the empirical zero measures $\nu_n^{(k)}$ pushed
forward to $\widehat{\mathbb{C}} = \mathrm{OnePoint}\;\mathbb{C}$ converge weakly to
`sphereLaw (P.map (Z 0))`. -/
theorem main_theorem_sphere
    (m0 : MeasurableSpace (OnePoint ℂ)) [BorelSpace (OnePoint ℂ)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P) :
    ∀ᵐ ω ∂P, ∀ k : ℕ,
      Tendsto (fun n ↦ derivRootEmpiricalSphereMeasure (m0 := m0) Z k n ω)
        atTop (𝓝 (sphereLaw (P.map (Z 0)))) := by
  rw [ae_all_iff]
  intro k
  by_cases hfin : HasFiniteSupport (P.map (Z 0))
  · exact tendsto_derivRootEmpiricalSphereMeasure_of_hasFiniteSupport m0
      hZ_meas hZ_indep hZ_ident hfin k
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact tendsto_derivRootEmpiricalSphereMeasure_zero m0 hZ_meas hZ_indep hZ_ident
    · filter_upwards [cluster_point_eq_sphereLaw m0 hZ_meas hZ_indep hZ_ident hfin hk] with ω hω
      exact tendsto_of_subseq_tendsto_onePoint hω

/-- **Theorem 1.1** (`\label{thm:main}`, Michelen–Vu 2024): almost surely with respect to
$\mathbb{P}$, for every $k \in \mathbb{N}$ the empirical measure $\nu_n^{(k)}$ of the zeros of
the $k$-th derivative $P_n^{(k)}$ converges weakly on $\mathbb{C}$ to the root law
$\mu = P \circ Z_0^{-1}$ as $n \to \infty$. -/
theorem main_theorem
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℂ} (hZ_meas : ∀ j, Measurable (Z j))
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P) :
    ∀ᵐ ω ∂P, ∀ k : ℕ,
      Tendsto (fun n ↦ derivRootEmpiricalMeasure Z k n ω)
        atTop (𝓝 ⟨P.map (Z 0), ⟨by
          rw [Measure.map_apply (hZ_meas 0) MeasurableSet.univ,
            Set.preimage_univ, measure_univ]⟩⟩) := by
  let hm0 := borel (OnePoint ℂ)
  have hb0 : @BorelSpace (OnePoint ℂ) _ hm0 := ⟨rfl⟩
  have hsphere := @main_theorem_sphere hm0 hb0 Ω _ P _ Z hZ_meas hZ_indep hZ_ident
  filter_upwards [hsphere] with ω hω k
  exact @tendsto_of_tendsto_toSphereProbMeasure hm0 hb0
    (fun n ↦ derivRootEmpiricalMeasure Z k n ω)
    ⟨P.map (Z 0), ⟨by
      rw [Measure.map_apply (hZ_meas 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
    (hω k)

end Papers.arxiv_2307_06788

