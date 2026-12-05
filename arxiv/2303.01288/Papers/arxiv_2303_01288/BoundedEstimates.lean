module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Leparoux, Riccardo Bonalli, Bruno
   Hérissé, Frédéric Jean, "Statistical Linearization for Robust Motion Planning",
   arXiv:2303.01288 (v1), https://arxiv.org/abs/2303.01288. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01288.ApproxBounds

import PaperLib.Probability.HypoellipticDiffusion.CrossOrthogonality
import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

/-!
# Bounded-Control Estimates, Approximation Constraint Sets, and Theorem 2 Erratum

This module formalizes under standard Lean axioms the bounded-control well-posedness theorem,
approximation constraint set, Corollary 3, and the Theorem 2 upper-limit erratum counterexample
from Sections 3.1–3.2 (`\label{se:justification}`) of `arXiv:2303.01288v1`:

1. **Trajectory uniqueness under Assumption 1**:
   `IsStatLinTrajectory.eqOn_of_uniformDerivativeBounded` proves that both the mean `m` and
   covariance `Plin` are uniquely determined on `[0, tf]` under `IsUniformDerivativeBounded`.
2. **Theorem 2 (`\label{theo:estimate}`, repaired `\label{eq:trueBoundFinal}`)**:
   `exists_const_bound_statLin_error_of_bounded` constructs a constant `C > 0` depending only on
   `(n, φ, U, tf)` such that for every admissible control `u` taking values in bounded `U`,
   `sup_{t ∈ [0, tf]} ‖bm m(t) - m(t)‖^2 + sup_{t ∈ [0, tf]} ‖bm P(t) - P(t)‖ ≤
   C ∫_0^{tf} ‖P(s)‖ ds`.
3. **Approximation constraint set (`\label{eq:approx_constraint}`) & Corollary 3**:
   `approxAdmissibleSet` (`\mathbb{U}(ε, m₀, P₀)`) and
   `statLin_error_le_of_mem_approxAdmissibleSet`.
4. **Source erratum witness for literal equation (137)**:
   `not_literal_theo_estimate_at_zero` shows on a 1D filtered product Wiener space with
   bounded-slope
   drift `f(x, u) = sin(π x)`, `g = 0`, `U = {0}`, `tf = 1`, and `x₀ = ±1` with probability `1/2`
   each that the literal upper integration limit `∫_0^t ‖P(s)‖ ds` printed in equation (137)
   cannot hold at `t = 0` for any `C > 0`.

## Main declarations

* `Papers.«arxiv-2303.01288».IsStatLinTrajectory.eqOn_of_uniformDerivativeBounded`
* `Papers.«arxiv-2303.01288».exists_const_bound_statLin_error_of_bounded`
* `Papers.«arxiv-2303.01288».approxAdmissibleSet`,
  `Papers.«arxiv-2303.01288».approxAdmissibleSet_def`,
  `Papers.«arxiv-2303.01288».mem_approxAdmissibleSet_iff`,
  `Papers.«arxiv-2303.01288».statLin_error_le_of_mem_approxAdmissibleSet`
* `Papers.«arxiv-2303.01288».not_literal_theo_estimate_at_zero`

## Source correspondence

`arXiv:2303.01288v1`, Sections 3.1–3.2 (`Justification.tex`):
* Theorem 2 (`\label{theo:estimate}`, repaired `\label{eq:trueBoundFinal}`):
  `exists_const_bound_statLin_error_of_bounded`.
* Equation (168) (`\label{eq:approx_constraint}`) & Corollary 3:
  `approxAdmissibleSet`, `statLin_error_le_of_mem_approxAdmissibleSet`.

## Formalization notes

* `arXiv:2303.01288v1`, Theorem 2 (`\label{theo:estimate}`, Eq. `\label{eq:trueBoundFinal}` in
  `Justification.tex` line 137): the printed upper integration limit `t` (`C ∫_0^t ‖P(s)‖ ds`) is a
  typo for `t_f` (`C ∫_0^{t_f} ‖P(s)‖ ds`). Evaluating the printed bound at `t = 0` gives `0` on
  the right-hand side whereas the supremum error on `[0, t_f]` is `exp(2π) - 1 > 0` in the
  counterexample `not_literal_theo_estimate_at_zero`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2303_01288

/-! ### 1. Trajectory Uniqueness under Assumption 1 -/

/-- Under `IsUniformDerivativeBounded` and `IntegrableOn (fun s ↦ φ ‖u s‖) (Set.Icc 0 tf) volume`,
any two statistical linearization trajectories `(m₁, P₁)` and `(m₂, P₂)` starting from the same
`(m₀, P₀)` coincide on `[0, tf]`. -/
theorem IsStatLinTrajectory.eqOn_of_uniformDerivativeBounded {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {φ : ℝ → ℝ} {G : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    (h_assu : IsUniformDerivativeBounded f g U φ G)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    (hu : IsAdmissibleControl U tf u)
    (hφ_int : IntegrableOn (fun s ↦ φ ‖u s‖) (Set.Icc 0 tf) volume)
    {m₀ : EuclideanSpace ℝ (Fin n)} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    {m₁ m₂ : ℝ → EuclideanSpace ℝ (Fin n)} {P₁ P₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsStatLinTrajectory f g u tf m₀ P₀ m₁ P₁)
    (h₂ : IsStatLinTrajectory f g u tf m₀ P₀ m₂ P₂) :
    Set.EqOn m₁ m₂ (Set.Icc 0 tf) ∧ Set.EqOn P₁ P₂ (Set.Icc 0 tf) := by
  rcases h_assu with ⟨_, hφ_nn, hf_diff, hf_jac, hg⟩
  have hm_eq : Set.EqOn m₁ m₂ (Set.Icc 0 tf) := by
    refine h₁.eqOn_mean_of_ae_lipschitz hu.tf_nonneg h₂ hφ_int ?_
    filter_upwards [hu.ae_mem] with s hs_mem
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hf_diff z (u s) hs_mem)
      (fun z _ ↦ by rw [← norm_spatialJacobian f z (u s)]; exact hf_jac z (u s) hs_mem)
      trivial trivial
  refine ⟨hm_eq, ?_⟩
  let e (t : ℝ) : ℝ := ‖P₁ t - P₂ t‖
  have he_cont : ContinuousOn e (Set.Icc 0 tf) := (h₁.2.1.sub h₂.2.1).norm
  let k_fn (s : ℝ) : ℝ := 2 * φ ‖u s‖
  have hk_nn : ∀ s ∈ Set.Icc 0 tf, 0 ≤ k_fn s := fun s _ ↦
    mul_nonneg (by norm_num) (hφ_nn _ (norm_nonneg _))
  have hk_int : IntegrableOn k_fn (Set.Icc 0 tf) volume := hφ_int.const_mul 2
  have hbound : ∀ t ∈ Set.Icc 0 tf, e t ≤ 0 + ∫ s in (0 : ℝ)..t, k_fn s * e s := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 tf := Set.Icc_subset_Icc_right ht.2
    have hP1 := h₁.cov_eq ht
    have hP2 := h₂.cov_eq ht
    have hi1 : IntervalIntegrable (fun s ↦ statLinCovDrift f g (m₁ s) (P₁ s) (u s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (h₁.2.2.1.mono_set hsub)
    have hi2 : IntervalIntegrable (fun s ↦ statLinCovDrift f g (m₂ s) (P₂ s) (u s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (h₂.2.2.1.mono_set hsub)
    have hdiff_eq : P₁ t - P₂ t = ∫ s in (0 : ℝ)..t,
        (statLinCovDrift f g (m₁ s) (P₁ s) (u s) -
          statLinCovDrift f g (m₂ s) (P₂ s) (u s)) := by
      rw [hP1, hP2, add_sub_add_left_eq_sub, intervalIntegral.integral_sub hi1 hi2]
    have hi_lhs : IntervalIntegrable (fun s ↦ statLinCovDrift f g (m₁ s) (P₁ s) (u s) -
        statLinCovDrift f g (m₂ s) (P₂ s) (u s)) volume 0 t := hi1.sub hi2
    have hi_rhs : IntervalIntegrable (fun s ↦ k_fn s * e s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hk_int.mono_set hsub).mul_continuousOn (he_cont.mono hsub) isCompact_Icc)
    have hu_Ioc : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 tf), u s ∈ U := by
      have h := hu.ae_mem
      rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
    have hu_Ioc_t : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), u s ∈ U :=
      ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl) hu_Ioc
    have hae_pt : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
        ‖statLinCovDrift f g (m₁ s) (P₁ s) (u s) -
          statLinCovDrift f g (m₂ s) (P₂ s) (u s)‖ ≤ k_fn s * e s := by
      filter_upwards [hu_Ioc_t, ae_restrict_mem measurableSet_Ioc] with s hs_mem hs_Ioc
      have hs_Icc : s ∈ Set.Icc 0 tf := hsub ⟨hs_Ioc.1.le, hs_Ioc.2⟩
      have hm_s : m₁ s = m₂ s := hm_eq hs_Icc
      rw [statLinCovDrift_apply, statLinCovDrift_apply, hm_s,
        hg (m₂ s) (u s) hs_mem]
      have hrew : (spatialJacobian f (m₂ s) (u s) * P₁ s +
            P₁ s * (spatialJacobian f (m₂ s) (u s))ᵀ + G (u s) * (G (u s))ᵀ) -
          (spatialJacobian f (m₂ s) (u s) * P₂ s +
            P₂ s * (spatialJacobian f (m₂ s) (u s))ᵀ + G (u s) * (G (u s))ᵀ) =
          spatialJacobian f (m₂ s) (u s) * (P₁ s - P₂ s) +
            (P₁ s - P₂ s) * (spatialJacobian f (m₂ s) (u s))ᵀ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul]
        abel
      rw [hrew]
      have hJ : ‖spatialJacobian f (m₂ s) (u s)‖ ≤ φ ‖u s‖ := hf_jac (m₂ s) (u s) hs_mem
      have hJT : ‖(spatialJacobian f (m₂ s) (u s))ᵀ‖ ≤ φ ‖u s‖ := by
        change ‖(spatialJacobian f (m₂ s) (u s))ᴴ‖ ≤ _
        rw [Matrix.l2_opNorm_conjTranspose]
        exact hJ
      calc ‖spatialJacobian f (m₂ s) (u s) * (P₁ s - P₂ s) +
              (P₁ s - P₂ s) * (spatialJacobian f (m₂ s) (u s))ᵀ‖
          ≤ ‖spatialJacobian f (m₂ s) (u s) * (P₁ s - P₂ s)‖ +
              ‖(P₁ s - P₂ s) * (spatialJacobian f (m₂ s) (u s))ᵀ‖ := norm_add_le _ _
        _ ≤ ‖spatialJacobian f (m₂ s) (u s)‖ * e s +
              e s * ‖(spatialJacobian f (m₂ s) (u s))ᵀ‖ :=
            add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
        _ ≤ φ ‖u s‖ * e s + e s * φ ‖u s‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hJT (norm_nonneg _))
        _ = k_fn s * e s := by dsimp only [k_fn]; ring
    have hnorm : e t ≤ ∫ s in (0 : ℝ)..t,
        ‖statLinCovDrift f g (m₁ s) (P₁ s) (u s) -
          statLinCovDrift f g (m₂ s) (P₂ s) (u s)‖ := by
      dsimp only [e]; rw [hdiff_eq]
      exact intervalIntegral.norm_integral_le_integral_norm ht.1
    have hmono : ∫ s in (0 : ℝ)..t,
        ‖statLinCovDrift f g (m₁ s) (P₁ s) (u s) -
          statLinCovDrift f g (m₂ s) (P₂ s) (u s)‖ ≤
        ∫ s in (0 : ℝ)..t, k_fn s * e s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_mono_ae_restrict hi_lhs.norm.1 hi_rhs.1 hae_pt
    linarith
  have hgron := weighted_gronwall_le he_cont hk_nn hk_int hbound
  intro t ht
  have hle : e t ≤ 0 := by simpa only [zero_mul] using hgron t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-! ### 2. Theorem 2 (`\label{theo:estimate}`), Approximation Constraint Set, and Corollary 3 -/

/-- **Theorem 2 (`\label{theo:estimate}`, repaired `\label{eq:trueBoundFinal}`)**:
when Assumption 1 (`IsUniformDerivativeBounded`) holds, the control set `U` is bounded, and
`0 < tf`, there exists a constant `C > 0` depending only on `(n, φ, U, tf)` such that for every
admissible control `u`, initial state `x₀`, controlled SDE solution `X`, and statistical
linearization `(m, Plin)`,
$$\sup_{t \in [0, t_f]} \|\bm{m}(t) - m(t)\|^2 +
  \sup_{t \in [0, t_f]} \|\bm{P}(t) - P(t)\|
  \le C \int_0^{t_f} \|P(s)\|\,ds.$$
*(See `not_literal_theo_estimate_at_zero` for a counterexample to the literal upper limit `t`
printed
in equation (137) of `arXiv:2303.01288v1`.)* -/
theorem exists_const_bound_statLin_error_of_bounded (n k d : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {φ : ℝ → ℝ} {G : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    (h_assu : IsUniformDerivativeBounded f g U φ G)
    (hU_bdd : Bornology.IsBounded U) {tf : ℝ} (htf : 0 < tf) :
    ∃ C > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹_›}
        {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
        {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
        (_ : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
        (_ : IsCrossOrthogonalBrownian ℱ W P hW)
        {u : ℝ → EuclideanSpace ℝ (Fin k)}
        (_ : IsAdmissibleControl U tf u)
        {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
        (_ : IsControlledSDESolution ℱ W P hW f g u tf x₀ X)
        {m : ℝ → EuclideanSpace ℝ (Fin n)} {Plin : ℝ → Matrix (Fin n) (Fin n) ℝ}
        (_ : IsStatLinTrajectory f g u tf (meanVec P x₀) (covMat P x₀) m Plin),
        sSup ((fun t ↦ ‖trueMean P X t - m t‖ ^ 2) '' Set.Icc 0 tf) +
            sSup ((fun t ↦ ‖trueCov P X t - Plin t‖) '' Set.Icc 0 tf) ≤
          C * ∫ s in (0 : ℝ)..tf, ‖Plin s‖ := by
  rcases h_assu with ⟨hφ_cont, hφ_nn, hf_diff, hf_jac, hg⟩
  have h_assu' : IsUniformDerivativeBounded f g U φ G :=
    ⟨hφ_cont, hφ_nn, hf_diff, hf_jac, hg⟩
  obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin k))
  let R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  have hR_sub : U ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R')).image_of_continuousOn
    hφ_cont.continuousOn |>.bddAbove
  let M_φ : ℝ := max M₀ 1
  have hM_φ_pos : 0 < M_φ := by positivity
  have hφ_bound : ∀ u₀ ∈ U, φ ‖u₀‖ ≤ M_φ := fun u₀ hu₀ ↦ by
    have hnorm : ‖u₀‖ ∈ Set.Icc 0 R' := ⟨norm_nonneg _, by simpa using hR_sub hu₀⟩
    exact (hM₀ ⟨‖u₀‖, hnorm, rfl⟩).trans (le_max_left _ _)
  let C : ℝ := statLinErrorMultiplier n (M_φ * tf) * M_φ
  have hC_pos : 0 < C := mul_pos (statLinErrorMultiplier_pos n (M_φ * tf)) hM_φ_pos
  refine ⟨C, hC_pos, fun {Ω} _ {ℱ} {W} {P} _ {hW} hW_cont hW_orth u hu x₀ X hX m Plin hmP ↦ ?_⟩
  have hφ_int : IntegrableOn (fun s ↦ φ ‖u s‖) (Set.Icc 0 tf) volume := by
    have hmeas : AEStronglyMeasurable (fun s ↦ φ ‖u s‖) (volume.restrict (Set.Icc 0 tf)) :=
      hφ_cont.comp_aestronglyMeasurable hu.memLp.aestronglyMeasurable.norm
    refine Integrable.of_bound hmeas M_φ ?_
    filter_upwards [hu.ae_mem] with s hs_mem
    rw [Real.norm_of_nonneg (hφ_nn _ (norm_nonneg _))]
    exact hφ_bound (u s) hs_mem
  have h_prop := statLinError_le_statLinErrorMultiplier_mul
    hW_cont hW_orth h_assu' hu hφ_int hX hmP
  have hIφ_le : ∫ s in (0 : ℝ)..tf, φ ‖u s‖ ≤ M_φ * tf := by
    have hu_Ioc : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 tf), u s ∈ U := by
      have h := hu.ae_mem
      rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
    have hi1 : IntervalIntegrable (fun s ↦ φ ‖u s‖) volume 0 tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr hφ_int
    have hi2 : IntervalIntegrable (fun _ : ℝ ↦ M_φ) volume 0 tf := intervalIntegrable_const
    have hae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 tf), φ ‖u s‖ ≤ M_φ := by
      filter_upwards [hu_Ioc] with s hs
      exact hφ_bound (u s) hs
    have hmono : ∫ s in (0 : ℝ)..tf, φ ‖u s‖ ≤ ∫ _ in (0 : ℝ)..tf, M_φ := by
      rw [intervalIntegral.integral_of_le htf.le, intervalIntegral.integral_of_le htf.le]
      exact setIntegral_mono_ae_restrict hi1.1 hi2.1 hae
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm tf M_φ] using hmono
  have hIP_le : ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin s‖ ≤
      M_φ * ∫ s in (0 : ℝ)..tf, ‖Plin s‖ := by
    have hu_Ioc : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 tf), u s ∈ U := by
      have h := hu.ae_mem
      rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
    have hi1 : IntervalIntegrable (fun s ↦ φ ‖u s‖ * ‖Plin s‖) volume 0 tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr
        (hφ_int.mul_continuousOn hmP.continuousOn_cov.norm isCompact_Icc)
    have hi2 : IntervalIntegrable (fun s ↦ M_φ * ‖Plin s‖) volume 0 tf :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htf.le).mpr
        (hmP.continuousOn_cov.norm.integrableOn_Icc)).const_mul M_φ
    have hae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 tf), φ ‖u s‖ * ‖Plin s‖ ≤ M_φ * ‖Plin s‖ := by
      filter_upwards [hu_Ioc] with s hs
      exact mul_le_mul_of_nonneg_right (hφ_bound (u s) hs) (norm_nonneg _)
    have hmono : ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin s‖ ≤
        ∫ s in (0 : ℝ)..tf, M_φ * ‖Plin s‖ := by
      rw [intervalIntegral.integral_of_le htf.le, intervalIntegral.integral_of_le htf.le]
      exact setIntegral_mono_ae_restrict hi1.1 hi2.1 hae
    simpa only [intervalIntegral.integral_const_mul] using hmono
  have hα_mono : statLinErrorMultiplier n (∫ s in (0 : ℝ)..tf, φ ‖u s‖) ≤
      statLinErrorMultiplier n (M_φ * tf) :=
    monotone_statLinErrorMultiplier n hIφ_le
  have hIP_nn : 0 ≤ ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin s‖ :=
    intervalIntegral.integral_nonneg htf.le fun s _ ↦
      mul_nonneg (hφ_nn _ (norm_nonneg _)) (norm_nonneg _)
  calc sSup ((fun t ↦ ‖trueMean P X t - m t‖ ^ 2) '' Set.Icc 0 tf) +
        sSup ((fun t ↦ ‖trueCov P X t - Plin t‖) '' Set.Icc 0 tf)
      ≤ statLinErrorMultiplier n (∫ s in (0 : ℝ)..tf, φ ‖u s‖) *
          ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin s‖ := h_prop
    _ ≤ statLinErrorMultiplier n (M_φ * tf) * (M_φ * ∫ s in (0 : ℝ)..tf, ‖Plin s‖) :=
        mul_le_mul hα_mono hIP_le hIP_nn (statLinErrorMultiplier_pos n _).le
    _ = C * ∫ s in (0 : ℝ)..tf, ‖Plin s‖ := by dsimp only [C]; ring

/-- **Equation (`\label{eq:approx_constraint}`)**: the approximation-admissible control set
$\mathbb{U}(\varepsilon, m^0, P^0)$ consisting of controls $u \in L^2([0, t_f], \mathcal{U})$
with $\varphi(\|u\|) \in L^1([0, t_f])$ whose statistical linearization trajectory $(m_u, P_u)$
starting from $(m_0, P_0)$ satisfies
$$\alpha\!\left(\int_0^{t_f} \varphi(\|u(s)\|)\,ds\right)
  \int_0^{t_f} \varphi(\|u(s)\|)\,\|P_u(s)\|\,ds \le \varepsilon.$$ -/
def approxAdmissibleSet {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (φ : ℝ → ℝ) (tf : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin n)) (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ → ℝ) (ε : ℝ) : Set (ℝ → EuclideanSpace ℝ (Fin k)) :=
  {u | IsAdmissibleControl U tf u ∧
    IntegrableOn (fun s ↦ φ ‖u s‖) (Set.Icc 0 tf) volume ∧
    ∃ m Plin, IsStatLinTrajectory f g u tf m₀ P₀ m Plin ∧
      α (∫ s in (0 : ℝ)..tf, φ ‖u s‖) * ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin s‖ ≤ ε}

/-- Definitional unfolding of `approxAdmissibleSet`. -/
theorem approxAdmissibleSet_def {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k))) (φ : ℝ → ℝ) (tf : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin n)) (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (α : ℝ → ℝ) (ε : ℝ) :
    approxAdmissibleSet f g U φ tf m₀ P₀ α ε =
      {u | IsAdmissibleControl U tf u ∧
        IntegrableOn (fun s ↦ φ ‖u s‖) (Set.Icc 0 tf) volume ∧
        ∃ m Plin, IsStatLinTrajectory f g u tf m₀ P₀ m Plin ∧
          α (∫ s in (0 : ℝ)..tf, φ ‖u s‖) * ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin s‖ ≤ ε} := rfl

/-- Membership characterization of `approxAdmissibleSet`. -/
@[simp, grind =]
theorem mem_approxAdmissibleSet_iff {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))} {φ : ℝ → ℝ} {tf : ℝ}
    {m₀ : EuclideanSpace ℝ (Fin n)} {P₀ : Matrix (Fin n) (Fin n) ℝ}
    {α : ℝ → ℝ} {ε : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin k)} :
    u ∈ approxAdmissibleSet f g U φ tf m₀ P₀ α ε ↔
      IsAdmissibleControl U tf u ∧
        IntegrableOn (fun s ↦ φ ‖u s‖) (Set.Icc 0 tf) volume ∧
        ∃ m Plin, IsStatLinTrajectory f g u tf m₀ P₀ m Plin ∧
          α (∫ s in (0 : ℝ)..tf, φ ‖u s‖) * ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin s‖ ≤ ε := Iff.rfl

/-- **Corollary 3**: for any control
`u ∈ approxAdmissibleSet f g U φ tf m₀ P₀ (statLinErrorMultiplier n) ε`,
any controlled SDE solution `X` initialized at `x₀` with `(meanVec P x₀, covMat P x₀) = (m₀, P₀)`
and any statistical linearization trajectory `(m, Plin)` from `(m₀, P₀)` satisfy
$$\sup_{t \in [0, t_f]} \|\bm{m}_u(t) - m_u(t)\|^2 +
  \sup_{t \in [0, t_f]} \|\bm{P}_u(t) - P_u(t)\| \le \varepsilon.$$ -/
theorem statLin_error_le_of_mem_approxAdmissibleSet
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {φ : ℝ → ℝ} {G : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    (h_assu : IsUniformDerivativeBounded f g U φ G)
    {tf ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu : u ∈ approxAdmissibleSet f g U φ tf (meanVec P x₀) (covMat P x₀)
      (statLinErrorMultiplier n) ε)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X)
    {m : ℝ → EuclideanSpace ℝ (Fin n)} {Plin : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hmP : IsStatLinTrajectory f g u tf (meanVec P x₀) (covMat P x₀) m Plin) :
    sSup ((fun t ↦ ‖trueMean P X t - m t‖ ^ 2) '' Set.Icc 0 tf) +
        sSup ((fun t ↦ ‖trueCov P X t - Plin t‖) '' Set.Icc 0 tf) ≤ ε := by
  rcases mem_approxAdmissibleSet_iff.mp hu with ⟨hu_adm, hφ_int, m', Plin', hmP', hle⟩
  have heq := hmP.eqOn_of_uniformDerivativeBounded h_assu hu_adm hφ_int hmP'
  have hP_int : ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin s‖ =
      ∫ s in (0 : ℝ)..tf, φ ‖u s‖ * ‖Plin' s‖ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hu_adm.tf_nonneg] at hs
    rw [heq.2 hs]
  have h_prop := statLinError_le_statLinErrorMultiplier_mul
    hW_cont hW_orth h_assu hu_adm hφ_int hX hmP
  rw [hP_int] at h_prop
  exact h_prop.trans hle


/-! ### 3. Counterexample to the Literal Upper Integration Limit in Equation (137) -/

private lemma abs_ofLp_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : (x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun j : Fin n ↦ (x.ofLp j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma abs_apply_le_l2_opNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    |M i j| ≤ ‖M‖ := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hej : ‖ej‖ ≤ 1 := by
    rw [PiLp.norm_single]; norm_num
  have hmul : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)‖ ≤ ‖M‖ * ‖ej‖ :=
    M.l2_opNorm_mulVec ej
  have hcoord : |M i j| ≤ ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)‖ := by
    have h1 := abs_ofLp_le_norm ((EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)) i
    simpa [ej, PiLp.ofLp_single, Matrix.mulVec_single_one] using h1
  exact hcoord.trans (hmul.trans (mul_le_of_le_one_right (norm_nonneg M) hej))

/-- Uniform symmetric Bernoulli probability measure on `Bool` assigning probability `1/2` to
`true` and `1/2` to `false`. -/
private def bernoulliHalfMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliHalfMeasure :
    IsProbabilityMeasure bernoulliHalfMeasure := by
  refine ⟨?_⟩
  simp only [bernoulliHalfMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  exact ENNReal.add_halves 1

/-- Product filtration on `Bool × MultiWienerSpace (Fin 1)` exposing the initial coin flip at
time `0` while tracking the Brownian filtration afterwards. -/
private def productCoinWienerFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Bool × MultiWienerSpace (Fin 1))) where
  seq t := MeasurableSpace.prod (inferInstance : MeasurableSpace Bool)
    (multiWienerFiltration (Fin 1) t)
  mono' s t hst := by
    intro A hA
    change MeasurableSet[MeasurableSpace.prod ⊤ (multiWienerFiltration (Fin 1) t)] A
    exact @MeasurableSpace.prod_mono Bool (MultiWienerSpace (Fin 1)) ⊤ ⊤
      (multiWienerFiltration (Fin 1) s) (multiWienerFiltration (Fin 1) t)
      le_rfl ((multiWienerFiltration (Fin 1)).mono hst) A hA
  le' t := by
    intro A hA
    change MeasurableSet[MeasurableSpace.prod ⊤ inferInstance] A
    exact @MeasurableSpace.prod_mono Bool (MultiWienerSpace (Fin 1)) ⊤ ⊤
      (multiWienerFiltration (Fin 1) t) inferInstance
      le_rfl ((multiWienerFiltration (Fin 1)).le t) A hA

private lemma isFilteredPreBrownianReal_productCoinWiener :
    IsFilteredPreBrownianReal productCoinWienerFiltration
      (fun t ω ↦ multiWienerCoord (κ := Fin 1) 0 t ω.2)
      (bernoulliHalfMeasure.prod (multiWienerMeasure (Fin 1))) := by
  have : IsProbabilityMeasure bernoulliHalfMeasure := isProbabilityMeasure_bernoulliHalfMeasure
  let μ := bernoulliHalfMeasure
  let ν := multiWienerMeasure (Fin 1)
  let P := μ.prod ν
  let ℱ := productCoinWienerFiltration
  let B : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ := multiWienerCoord (κ := Fin 1) 0
  let W : ℝ≥0 → Bool × MultiWienerSpace (Fin 1) → ℝ := fun t ω ↦ B t ω.2
  have hB : IsFilteredPreBrownianReal (multiWienerFiltration (Fin 1)) B ν :=
    isFilteredPreBrownianReal_multiWienerCoord 0
  have hW_adapt : Adapted ℱ W := by
    intro t
    have hm1 : Measurable[multiWienerFiltration (Fin 1) t] (B t) := hB.adapted t
    have hm2 : @Measurable (Bool × MultiWienerSpace (Fin 1)) (MultiWienerSpace (Fin 1))
        (ℱ t) (multiWienerFiltration (Fin 1) t) Prod.snd :=
      @measurable_snd Bool (MultiWienerSpace (Fin 1))
        (inferInstance : MeasurableSpace Bool) (multiWienerFiltration (Fin 1) t)
    exact hm1.comp hm2
  have hW_zero : ∀ᵐ ω ∂P, W 0 ω = 0 :=
    (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hB.eval_zero_ae_eq_zero
  have hW_law : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → HasLaw (W t - W s) (gaussianReal 0 (t - s)) P := by
    intro s t hst
    have hB_law : HasLaw (B t - B s) (gaussianReal 0 (t - s)) ν := hB.hasLaw_sub_of_le hst
    have heq : W t - W s = (B t - B s) ∘ Prod.snd := rfl
    rw [heq]
    exact hB_law.comp (measurePreserving_snd (μ := μ) (ν := ν)).hasLaw
  have hW_indep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (W t - W s) inferInstance) (ℱ s) P := by
    intro s t hst
    have hB_ind := hB.indep_sub hst
    let p1 : Set (Set (Bool × MultiWienerSpace (Fin 1))) :=
      {S | MeasurableSet[.comap (W t - W s) inferInstance] S}
    let p2 : Set (Set (Bool × MultiWienerSpace (Fin 1))) :=
      Set.image2 (· ×ˢ ·) {A : Set Bool | MeasurableSet A}
        {C : Set (MultiWienerSpace (Fin 1)) | MeasurableSet[multiWienerFiltration (Fin 1) s] C}
    have hp1_le : ∀ S ∈ p1, MeasurableSet S := fun S hS ↦ by
      have hm_diff : Measurable (W t - W s) :=
        ((hW_adapt t).mono (ℱ.le t) le_rfl).sub ((hW_adapt s).mono (ℱ.le s) le_rfl)
      exact hm_diff.comap_le S hS
    have hp2_le : ∀ T ∈ p2, MeasurableSet T := by
      rintro _ ⟨A, _, C, hC, rfl⟩
      exact MeasurableSet.prod MeasurableSet.of_discrete
        ((multiWienerFiltration (Fin 1)).le s C hC)
    have hp1_pi : IsPiSystem p1 := @MeasurableSpace.isPiSystem_measurableSet _
      (.comap (W t - W s) inferInstance)
    have hp2_pi : IsPiSystem p2 := by
      refine @isPiSystem_prod Bool (MultiWienerSpace (Fin 1))
        (inferInstance : MeasurableSpace Bool) (multiWienerFiltration (Fin 1) s)
    have hgen1 : MeasurableSpace.comap (W t - W s) inferInstance =
        MeasurableSpace.generateFrom p1 :=
      (@MeasurableSpace.generateFrom_measurableSet _ (.comap (W t - W s) inferInstance)).symm
    have hgen2 : ℱ s = MeasurableSpace.generateFrom p2 := by
      change MeasurableSpace.prod (inferInstance : MeasurableSpace Bool)
        (multiWienerFiltration (Fin 1) s) = MeasurableSpace.generateFrom p2
      exact (@generateFrom_prod Bool (MultiWienerSpace (Fin 1))
        (inferInstance : MeasurableSpace Bool) (multiWienerFiltration (Fin 1) s)).symm
    rw [hgen1, hgen2]
    refine IndepSets.indep' hp1_le hp2_le hp1_pi hp2_pi ?_
    rw [IndepSets_iff]
    rintro S T hS ⟨A, _, C, hC, rfl⟩
    change MeasurableSet[.comap (W t - W s) inferInstance] S at hS
    rw [MeasurableSpace.measurableSet_comap] at hS
    rcases hS with ⟨E, hE, rfl⟩
    have hpre : (W t - W s) ⁻¹' E = Set.univ ×ˢ ((B t - B s) ⁻¹' E) := by
      ext ω; simp [W, B]
    rw [hpre, Set.prod_inter_prod, Set.univ_inter]
    simp only [P, Measure.prod_prod]
    have hE_B : MeasurableSet[.comap (B t - B s) inferInstance] ((B t - B s) ⁻¹' E) :=
      ⟨E, hE, rfl⟩
    have h_ind_val : ν (((B t - B s) ⁻¹' E) ∩ C) = ν ((B t - B s) ⁻¹' E) * ν C := by
      have h_ae := hB_ind ((B t - B s) ⁻¹' E) C hE_B hC
      rw [ae_dirac_iff MeasurableSet.of_discrete] at h_ae
      simpa using h_ae
    have hμ_univ : μ Set.univ = 1 := measure_univ
    rw [h_ind_val, hμ_univ, one_mul]
    ring
  exact hW_adapt.isFilteredPreBrownianReal hW_zero hW_law hW_indep

/-- **Erratum counterexample for literal equation (137) of `arXiv:2303.01288v1` Theorem 2
(`\label{theo:estimate}`)**:
taking `n = k = d = 1`, `f(x, u) = sin(π x)`, `g = 0`, `U = {0}`, `tf = 1`, and the 1D
product-Wiener probability space with `x₀(ω) = ±1` with probability `1/2` each, every hypothesis
of Assumption 1, bounded control set `U`, `0 < tf`, `IsControlledSDESolution`, and
`IsStatLinTrajectory` holds, with `sup_{t ∈ [0, 1]} ‖bm P(t) - P(t)‖ ≥ exp(2π) - 1 > 0`, whereas
evaluating the printed upper limit `t = 0` in `C ∫_0^t ‖P(s)‖ ds` yields `0`. -/
theorem not_literal_theo_estimate_at_zero :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 1 → ℝ≥0 → Ω → ℝ) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (hW : ∀ j : Fin 1, IsFilteredPreBrownianReal ℱ (W j) P)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 1)))
      (φ : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (u : ℝ → EuclideanSpace ℝ (Fin 1)) (tf : ℝ)
      (x₀ : Ω → EuclideanSpace ℝ (Fin 1)) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
      (m : ℝ → EuclideanSpace ℝ (Fin 1)) (Plin : ℝ → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
      IsCrossOrthogonalBrownian ℱ W P hW ∧
      IsUniformDerivativeBounded f g U φ G ∧
      Bornology.IsBounded U ∧
      0 < tf ∧
      IsAdmissibleControl U tf u ∧
      IsControlledSDESolution ℱ W P hW f g u tf x₀ X ∧
      IsStatLinTrajectory f g u tf (meanVec P x₀) (covMat P x₀) m Plin ∧
      ∀ C : ℝ, 0 < C →
        ¬ (sSup ((fun t ↦ ‖trueMean P X t - m t‖ ^ 2) '' Set.Icc 0 tf) +
            sSup ((fun t ↦ ‖trueCov P X t - Plin t‖) '' Set.Icc 0 tf) ≤
          C * ∫ s in (0 : ℝ)..0, ‖Plin s‖) := by
  have : IsProbabilityMeasure bernoulliHalfMeasure := isProbabilityMeasure_bernoulliHalfMeasure
  let Ω := Bool × MultiWienerSpace (Fin 1)
  let mΩ : MeasurableSpace Ω := inferInstance
  let ℱ := productCoinWienerFiltration
  let P : Measure Ω := bernoulliHalfMeasure.prod (multiWienerMeasure (Fin 1))
  let W : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ t ω ↦ multiWienerCoord (κ := Fin 1) 0 t ω.2
  let hW : ∀ j : Fin 1, IsFilteredPreBrownianReal ℱ (W j) P :=
    fun _ ↦ isFilteredPreBrownianReal_productCoinWiener
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x _ ↦ WithLp.toLp 2 (fun _ ↦ Real.sin (Real.pi * x.ofLp 0))
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ ↦ 0
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let φ : ℝ → ℝ := fun _ ↦ Real.pi
  let G : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let tf : ℝ := 1
  let x₀ : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦
    WithLp.toLp 2 (fun _ ↦ if ω.1 then (1 : ℝ) else -1)
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun _ ω ↦ x₀ ω
  let m : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let Plin : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Real.exp (2 * Real.pi * t) • 1
  have hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) := fun _ ↦
    .of_forall fun ω ↦ continuous_multiWienerCoord 0 ω.2
  have h_assu : IsUniformDerivativeBounded f g U φ G := by
    refine ⟨continuous_const, fun _ _ ↦ Real.pi_pos.le, ?_, ?_, fun _ _ _ ↦ rfl⟩
    · intro x _ _
      have hcoord : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) x :=
        ((ContinuousLinearMap.proj (0 : Fin 1)).comp
          (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
          ).differentiableAt
      have hsin : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦
          Real.sin (Real.pi * y.ofLp 0)) x :=
        ((hcoord.const_mul Real.pi).sin)
      exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.differentiableAt.comp x
        (differentiableAt_pi.mpr fun _ ↦ hsin)
    · intro x _ _
      rw [← Matrix.l2_opNorm_toEuclideanCLM, toEuclideanCLM_spatialJacobian]
      refine ContinuousLinearMap.opNorm_le_bound _ Real.pi_pos.le fun v ↦ ?_
      have hderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ f y 0)
          ((Real.pi * Real.cos (Real.pi * x.ofLp 0)) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
        have h1 : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * r))
            (Real.cos (Real.pi * x.ofLp 0) * Real.pi) (x.ofLp 0) := by
          simpa using (HasDerivAt.sin ((hasDerivAt_id (x.ofLp 0)).const_mul Real.pi))
        have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0)
            ((ContinuousLinearMap.proj (0 : Fin 1)).comp
              (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.toContinuousLinearMap) x :=
          ((ContinuousLinearMap.proj (0 : Fin 1)).comp
            (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
            ).hasFDerivAt
        have h2 := h1.comp_hasFDerivAt x hc
        have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
            WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sin (Real.pi * y.ofLp 0))) _ x :=
          (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp x
            (hasFDerivAt_pi.mpr fun _ ↦ h2)
        convert h3 using 1
        ext w i
        fin_cases i
        simp [mul_comm]
      rw [hderiv.fderiv, smul_apply, ContinuousLinearMap.id_apply,
        norm_smul, Real.norm_eq_abs]
      calc |Real.pi * Real.cos (Real.pi * x.ofLp 0)| * ‖v‖
          ≤ (Real.pi * 1) * ‖v‖ := by
            gcongr
            rw [abs_mul, abs_of_pos Real.pi_pos]
            exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) Real.pi_pos.le
        _ = φ ‖(0 : EuclideanSpace ℝ (Fin 1))‖ * ‖v‖ := by simp [φ]
  have hx₀_meas : Measurable x₀ := by
    have hset : {ω : Ω | ω.1 = true} = Prod.fst ⁻¹' ({true} : Set Bool) := rfl
    have hm1 : Measurable (fun ω : Ω ↦ if ω.1 then (1 : ℝ) else -1) :=
      Measurable.ite (hset ▸ (measurableSet_singleton true).preimage measurable_fst)
        measurable_const measurable_const
    exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ hm1)
  have hx₀_lp : MemLp x₀ 2 P :=
    MemLp.of_bound hx₀_meas.aestronglyMeasurable 1 (.of_forall fun ω ↦ by
      rw [EuclideanSpace.norm_eq]
      by_cases h1 : ω.1 <;> simp [x₀, h1])
  have h_mean_x₀ : meanVec P x₀ = 0 := by
    ext i
    fin_cases i
    rw [ofLp_meanVec, PiLp.zero_apply]
    have h_int_bool : ∫ ω : Ω, (x₀ ω).ofLp 0 ∂P =
        ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂bernoulliHalfMeasure := by
      have h_int_p : Integrable (fun ω : Ω ↦ (x₀ ω).ofLp 0) P :=
        ((ProbabilityTheory.memLp_two_euclidean_iff.mp hx₀_lp) 0).integrable one_le_two
      have hf_eq : (fun ω : Ω ↦ (x₀ ω).ofLp 0) =
          fun ω ↦ if ω.1 then (1 : ℝ) else -1 := rfl
      rw [hf_eq]
      change ∫ ω : Bool × MultiWienerSpace (Fin 1), (if ω.1 then (1 : ℝ) else -1)
        ∂(bernoulliHalfMeasure.prod (multiWienerMeasure (Fin 1))) = _
      rw [integral_prod _ (by simpa [hf_eq] using h_int_p)]
      refine integral_congr_ae (.of_forall fun b ↦ ?_)
      change ∫ _ : MultiWienerSpace (Fin 1), (if b = true then (1 : ℝ) else -1)
        ∂multiWienerMeasure (Fin 1) = if b = true then (1 : ℝ) else -1
      rw [MeasureTheory.integral_const, smul_eq_mul, Measure.real, measure_univ,
        ENNReal.toReal_one, one_mul]
    rw [h_int_bool]
    have h_sum : ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂bernoulliHalfMeasure =
        (bernoulliHalfMeasure.real {true}) * 1 + (bernoulliHalfMeasure.real {false}) * (-1) := by
      rw [integral_fintype Integrable.of_finite]
      simp
    have ht_real : bernoulliHalfMeasure.real {true} = 1 / 2 := by
      simp [bernoulliHalfMeasure, Measure.real]
    have hf_real : bernoulliHalfMeasure.real {false} = 1 / 2 := by
      simp [bernoulliHalfMeasure, Measure.real]
    rw [h_sum, ht_real, hf_real]
    norm_num
  have h_cov_x₀ : covMat P x₀ = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rw [covMat_apply, h_mean_x₀]
    simp only [sub_zero, Matrix.one_apply_eq]
    have hf_eq : (fun ω : Ω ↦ (x₀ ω).ofLp 0 * (x₀ ω).ofLp 0) = fun _ ↦ (1 : ℝ) := by
      ext ω; by_cases h1 : ω.1 <;> simp [x₀, h1]
    rw [hf_eq, integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
      one_mul]
  have hSDE : IsControlledSDESolution ℱ W P hW f g u tf x₀ X := by
    have hx₀_pred (i : Fin 1) : StronglyMeasurable[ℱ 0] (fun ω ↦ (x₀ ω).ofLp i) := by
      have hset : {ω : Ω | ω.1 = true} = ({true} : Set Bool) ×ˢ (Set.univ : Set _) := by
        ext ⟨b, w⟩
        exact ⟨fun hb ↦ ⟨hb, trivial⟩, fun h ↦ h.1⟩
      have hm1 : Measurable[ℱ 0] (fun ω : Ω ↦ if ω.1 then (1 : ℝ) else -1) :=
        Measurable.ite (hset ▸ @MeasurableSet.prod Bool (MultiWienerSpace (Fin 1))
          (inferInstance : MeasurableSpace Bool) (multiWienerFiltration (Fin 1) 0)
          {true} Set.univ MeasurableSet.of_discrete MeasurableSet.univ)
          measurable_const measurable_const
      exact (by simpa [x₀] using hm1 : Measurable[ℱ 0] (fun ω ↦ (x₀ ω).ofLp i)).stronglyMeasurable
    have hdrift_zero : ∀ s ω, clampedDrift f u tf X s ω = 0 := fun s ω ↦ by
      by_cases hst : (s : ℝ) ≤ tf
      · ext i
        rw [clampedDrift_apply_of_le f u X hst ω]
        by_cases hb : ω.1
        · simp [f, X, x₀, hb]
        · simp [f, X, x₀, hb]
      · exact clampedDrift_apply_of_gt f u X (not_le.mp hst) ω
    have hdisp_zero : ∀ j s ω, clampedDispersion g u tf X j s ω = 0 := fun j s ω ↦ by
      by_cases hst : (s : ℝ) ≤ tf
      · ext i; simp [clampedDispersion_apply_of_le g u X j hst ω i, g]
      · exact clampedDispersion_apply_of_gt g u X j (not_le.mp hst) ω
    refine ⟨zero_le_one, fun i ↦ ?_⟩
    rw [isMultiItoProcess_iff]
    have hbi0 : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
      ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩
    refine ⟨hx₀_pred i,
      (ProbabilityTheory.memLp_two_euclidean_iff.mp hx₀_lp) i,
      ?_, .of_forall fun _ ↦ continuous_const,
      fun _ ↦ (ProbabilityTheory.memLp_two_euclidean_iff.mp hx₀_lp) i,
      ?_, ?_, fun s ↦ ?_⟩
    · have hadapt : StronglyAdapted ℱ (fun _ ω ↦ (x₀ ω).ofLp i) := fun s ↦
        (hx₀_pred i).mono (ℱ.mono (zero_le : 0 ≤ s))
      exact hadapt.isStronglyPredictable_of_continuous fun _ ↦ continuous_const
    · simpa only [hdrift_zero, PiLp.zero_apply] using hbi0
    · intro j
      simpa only [hdisp_zero, PiLp.zero_apply] using hbi0
    · have h0 := ((hW 0).itoIntegral_zero_indist (hW_cont 0)).ae_eq_eval s
      filter_upwards [h0] with ω hω
      have h_disp_fun : (fun v ω' ↦ (clampedDispersion g u tf X 0 v ω').ofLp i) = 0 := by
        ext v ω'; simp [hdisp_zero]
      have h_drift_fun : (fun v ↦ (clampedDrift f u tf X v ω).ofLp i) = 0 := by
        ext v; simp [hdrift_zero]
      rw [Fin.sum_univ_one, h_disp_fun, h_drift_fun, hω]
      simp [X]
  have hStat : IsStatLinTrajectory f g u tf (meanVec P x₀) (covMat P x₀) m Plin := by
    have hf0 : ∀ s, f (m s) (u s) = 0 := fun s ↦ by
      ext i; simp [f, m]
    have hdet : IsDetTrajectory f u tf (meanVec P x₀) m := by
      refine ⟨continuousOn_const, ?_, fun t _ ↦ ?_⟩
      · simp_rw [hf0]; exact integrableOn_zero
      · simp_rw [hf0, h_mean_x₀, intervalIntegral.integral_zero, add_zero, m]
    have hJ0 : ∀ s, spatialJacobian f (m s) (u s) = Real.pi • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      intro s
      apply (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ)).injective
      change Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (spatialJacobian f (m s) (u s)) =
        Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) (Real.pi • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      rw [toEuclideanCLM_spatialJacobian]
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * r))
          (Real.cos (Real.pi * (m s).ofLp 0) * Real.pi) ((m s).ofLp 0) := by
        simpa using (HasDerivAt.sin ((hasDerivAt_id ((m s).ofLp 0)).const_mul Real.pi))
      have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0)
          ((ContinuousLinearMap.proj (0 : Fin 1)).comp
            (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.toContinuousLinearMap)
          (m s) :=
        ((ContinuousLinearMap.proj (0 : Fin 1)).comp
          (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
          ).hasFDerivAt
      have h2 := h1.comp_hasFDerivAt (m s) hc
      have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ f y (u s)) _ (m s) :=
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp
          (m s) (hasFDerivAt_pi.mpr fun _ ↦ h2)
      rw [h3.fderiv]
      ext w i
      fin_cases i
      simp [m, mul_comm]
    have hdrift_eq : ∀ s, statLinCovDrift f g (m s) (Plin s) (u s) =
        ((2 * Real.pi) * Real.exp (2 * Real.pi * s)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      intro s
      rw [statLinCovDrift_apply, hJ0 s]
      ext i j
      fin_cases i; fin_cases j
      simp [g, Plin]
      ring
    have hPlin_cont : Continuous Plin := by
      dsimp only [Plin]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
    have hdrift_cont : Continuous (fun s ↦ statLinCovDrift f g (m s) (Plin s) (u s)) := by
      simp_rw [hdrift_eq]
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).smul continuous_const
    refine ⟨hdet, hPlin_cont.continuousOn, hdrift_cont.continuousOn.integrableOn_Icc, ?_⟩
    intro t _
    simp_rw [hdrift_eq, intervalIntegral.integral_smul_const, h_cov_x₀]
    have hftc : ∫ s in (0 : ℝ)..t, (2 * Real.pi) * Real.exp (2 * Real.pi * s) =
        Real.exp (2 * Real.pi * t) - 1 := by
      have hd : ∀ s ∈ Set.uIcc 0 t,
          HasDerivAt (fun r : ℝ ↦ Real.exp (2 * Real.pi * r))
            ((2 * Real.pi) * Real.exp (2 * Real.pi * s)) s := fun s _ ↦ by
        simpa [mul_comm] using (HasDerivAt.exp ((hasDerivAt_id s).const_mul (2 * Real.pi)))
      have hi : IntervalIntegrable (fun s ↦ (2 * Real.pi) * Real.exp (2 * Real.pi * s))
          volume 0 t :=
        (by fun_prop : Continuous fun s ↦ (2 * Real.pi) * Real.exp (2 * Real.pi * s)
          ).intervalIntegrable 0 t
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    rw [hftc]
    ext i j
    fin_cases i; fin_cases j
    simp [Plin]
  have hcov_cont : Continuous (trueCov P X) :=
    hSDE.continuous_trueCov hW_cont isCrossOrthogonalBrownian_of_subsingleton
  refine ⟨Ω, mΩ, ℱ, W, P, inferInstance, hW, f, g, U, φ, G, u, tf, x₀, X, m, Plin,
    hW_cont, isCrossOrthogonalBrownian_of_subsingleton, h_assu, Bornology.isBounded_singleton,
    zero_lt_one, ⟨zero_le_one, memLp_const _, .of_forall fun _ ↦ Set.mem_singleton _⟩,
    hSDE, hStat, fun C hC hle ↦ ?_⟩
  have hrhs0 : C * ∫ s in (0 : ℝ)..0, ‖Plin s‖ = 0 := by simp
  have hlhs_m : 0 ≤ sSup ((fun t ↦ ‖trueMean P X t - m t‖ ^ 2) '' Set.Icc 0 tf) := by
    have hbdd : BddAbove ((fun t ↦ ‖trueMean P X t - m t‖ ^ 2) '' Set.Icc 0 tf) :=
      (isCompact_Icc.image_of_continuousOn
        (((hSDE.continuous_trueMean hW_cont).continuousOn.sub hStat.isDetTrajectory.continuousOn
          ).norm.pow 2)).bddAbove
    have h0 : 0 ≤ ‖trueMean P X 0 - m 0‖ ^ 2 := sq_nonneg _
    exact h0.trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  have hlhs_P : Real.exp (2 * Real.pi) - 1 ≤
      sSup ((fun t ↦ ‖trueCov P X t - Plin t‖) '' Set.Icc 0 tf) := by
    have hbdd : BddAbove ((fun t ↦ ‖trueCov P X t - Plin t‖) '' Set.Icc 0 tf) :=
      (isCompact_Icc.image_of_continuousOn
        ((hcov_cont.continuousOn.sub hStat.2.1).norm)).bddAbove
    have h1_cov : trueCov P X 1 = 1 := by
      rw [trueCov_def]
      exact h_cov_x₀
    have hnorm1 : Real.exp (2 * Real.pi) - 1 ≤ ‖trueCov P X 1 - Plin 1‖ := by
      rw [h1_cov]
      have habs : |((1 : Matrix (Fin 1) (Fin 1) ℝ) - Plin 1) 0 0| ≤
          ‖(1 : Matrix (Fin 1) (Fin 1) ℝ) - Plin 1‖ :=
        abs_apply_le_l2_opNorm _ 0 0
      have hval : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - Plin 1) 0 0 =
          1 - Real.exp (2 * Real.pi) := by
        simp [Plin]
      rw [hval] at habs
      have hexp1 : 1 < Real.exp (2 * Real.pi) := Real.one_lt_exp_iff.mpr (by positivity)
      rw [abs_of_nonpos (by linarith)] at habs
      linarith
    exact hnorm1.trans (le_csSup hbdd ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  have hexp_pos : 0 < Real.exp (2 * Real.pi) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  linarith

end arxiv_2303_01288

end Papers
