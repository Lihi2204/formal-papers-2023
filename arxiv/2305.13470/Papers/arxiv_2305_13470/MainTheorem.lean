module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Coeurjolly, Ismaïla Ba, and
   Achmad Choiruddin, "Regularization techniques for inhomogeneous (spatial) point processes
   intensity and conditional intensity estimation", arXiv:2305.13470 (v1, 2023-05-22),
   https://arxiv.org/abs/2305.13470v1. Original paper copyright (c) 2023 Jean-François Coeurjolly,
   Ismaïla Ba, and Achmad Choiruddin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2305_13470.LowDimInference
public import Papers.arxiv_2305_13470.PenalizedObjectives
public import Papers.arxiv_2305_13470.RegularizedCalculus
public import Papers.arxiv_2305_13470.SpatialPointProcesses

import Papers.arxiv_2305_13470.VariationalOracle

/-!
# Main Asymptotic Theorem: Consistency and Oracle Sparsity

This module formalizes Theorem `\ref{thm}` (lines 410–417) and Appendix A
of Coeurjolly, Ba, and Choiruddin (2023) for both the penalized Poisson log-likelihood
(`penalizedPoissonObj`) and the penalized log-pseudolikelihood (`penalizedPseudoObj`):

1. **Theorem `\ref{thm}` for `\rho` (`penalizedPoissonObj`)**:
   - Part (i) Consistency (`penalizedPoissonObj_consistency_event`,
     `penalizedPoissonObj_consistency`): global maximizer existence and `\sqrt{p_n / \mu_n}`
     rate under Conditions `(\mathcal{C}.2)`–`(\mathcal{C}.5)`, repaired `(\mathcal{C}.6)`
     (`cubicIntSup`), and the first part of `(\mathcal{C}.7)` (`maxActiveWeight`), covering
     standard lasso and unregularized MLE as special cases (line 419).
   - Part (ii) Sparsity (`penalizedPoissonObj_sparsity_event`, `penalizedPoissonObj_sparsity`):
     exact zero recovery on inactive coordinates with probability tending to `1` under repaired
     `(\mathcal{C}.6)` (`crossIntSup`) and the second part of `(\mathcal{C}.7)`
     (`minInactiveWeight`).
   - Combined oracle property (`penalizedPoissonObj_oracle_consistency_and_sparsity`).
2. **Theorem `\ref{thm}` for `\lambda` (`penalizedPseudoObj`)**:
   - Part (i) Consistency (`penalizedPseudoObj_consistency_event`,
     `penalizedPseudoObj_consistency`) under repaired `(\mathcal{C}.4)` (`symmQuadSup`) and
     repaired `(\mathcal{C}.6)`.
   - Part (ii) Sparsity (`penalizedPseudoObj_sparsity_event`, `penalizedPseudoObj_sparsity`).
   - Combined oracle property (`penalizedPseudoObj_oracle_consistency_and_sparsity`).
   Well-posedness of exponential conditional-intensity models via `\eqref{eq:lsfr}`
   (`(\mathcal{C}.1)`) is established separately in `SpatialPointProcesses.lean` and verified on
   concrete models in `Witnesses.lean`.

## Main declarations

* `Papers.arxiv_2305_13470.penalizedPoissonObj_consistency_event`,
  `Papers.arxiv_2305_13470.penalizedPoissonObj_consistency`,
  `Papers.arxiv_2305_13470.penalizedPoissonObj_sparsity_event`,
  `Papers.arxiv_2305_13470.penalizedPoissonObj_sparsity`,
  `Papers.arxiv_2305_13470.penalizedPoissonObj_oracle_consistency_and_sparsity`
* `Papers.arxiv_2305_13470.penalizedPseudoObj_consistency_event`,
  `Papers.arxiv_2305_13470.penalizedPseudoObj_consistency`,
  `Papers.arxiv_2305_13470.penalizedPseudoObj_sparsity_event`,
  `Papers.arxiv_2305_13470.penalizedPseudoObj_sparsity`,
  `Papers.arxiv_2305_13470.penalizedPseudoObj_oracle_consistency_and_sparsity`

## Source correspondence

Formalizes Theorem 2 (`\label{thm}`, lines 410–417) and Appendix A (`\label{sec:proof}`,
lines 465–603) of `main.tex` (`arXiv:2305.13470v1`).

## Formalization Notes

Theorem `\ref{thm}` uses the repaired uniform closed-ball formulation of Condition `(\mathcal{C}.6)`
(`cubicIntSup` and `crossIntSup`) and the symmetric quadratic supremum formulation of Condition
`(\mathcal{C}.4)` (`symmQuadSup`). See `README.md#formalization-notes` and
`Papers/arxiv_2305_13470/Counterexamples.lean`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2305_13470

open ProbabilityTheory

/-! ### 1. Theorem `\ref{thm}` for Inhomogeneous Intensity (`penalizedPoissonObj`) -/

section PoissonMainTheorem

variable {d : ℕ}

private lemma penalizedPoissonObj_consistency_event_compl
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    (hDb : ∀ᶠ n in atTop, IsBounded (D n))
    (hDm : ∀ᶠ n in atTop, MeasurableSet (D n))
    (hz_meas : ∀ᶠ n in atTop, Measurable (z n))
    (hz_bdd : ∀ᶠ n in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D n, ‖z n u‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hμ : Tendsto μ atTop atTop)
    (hC3 : IsBigOInProb P (fun n ω ↦ poissonScore (D n) (z n) (β₀ n) (X n ω))
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC4 : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
      ∀ ϕ : EuclideanSpace ℝ (Fin (p n)), ‖ϕ‖ = 1 →
        α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (poissonHessian (D n) (z n) (β₀ n)).mulVec ϕ.ofLp))
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      cubicIntSup (D n) (z n) (β₀ n) (K * Real.sqrt (p n / μ n)) ≤
        C * (p n : ℝ) * Real.sqrt (p n) * μ n)
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      (P n).real {ω | ¬ ((∃ β_hat : EuclideanSpace ℝ (Fin (p n)),
          IsMaxOn (fun β ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω))
            univ β_hat) ∧
        ∀ β_hat : EuclideanSpace ℝ (Fin (p n)),
          IsMaxOn (fun β ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω))
            univ β_hat →
          ‖β_hat - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n))} ≤ ε := by
  have hQ_eq : ∀ᶠ n in atTop, ∀ ω x,
      penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) x (X n ω) =
        (μ n)⁻¹ * (⟪x, ∑' u : ↑((X n ω).pts ∩ D n), z n u.1⟫_ℝ -
          intExp (volume.restrict (D n)) (z n) x) - weightedL1Penalty (τ n ω) x := by
    filter_upwards [hDb] with n hDbn ω x
    rw [penalizedPoissonObj_apply, poissonLogLik_apply]
    have := ((X n ω).finite_inter hDbn).fintype
    rw [tsum_fintype, tsum_fintype, inner_sum]
  have hQ_cont : ∀ᶠ n in atTop, ∀ ω,
      Continuous (fun x ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) x (X n ω)) := by
    filter_upwards [hDb, hDm, hz_meas, hz_bdd] with n hDbn hDmn hz_mn hz_bn ω
    exact continuous_penalizedPoissonObj hDbn hDmn hz_mn hz_bn (μ n) (τ n ω) (X n ω)
  have hQ_conc : ∀ᶠ n in atTop, ∀ ω,
      ConcaveOn ℝ univ (fun x ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) x (X n ω)) := by
    have hμ_nonneg : ∀ᶠ n in atTop, 0 ≤ μ n := (hμ.eventually_gt_atTop 0).mono fun _ h ↦ h.le
    filter_upwards [hDb, hDm, hz_meas, hz_bdd, hμ_nonneg, hτ_nonneg] with
      n hDbn hDmn hz_mn hz_bn hμn hτn ω
    exact concaveOn_penalizedPoissonObj hDbn hDmn hz_mn hz_bn hμn (hτn ω) (X n ω)
  have hscore : IsBigOInProb P (fun n ω ↦ (∑' u : ↑((X n ω).pts ∩ D n), z n u.1) -
      ∫ u in D n, Real.exp ⟪β₀ n, z n u⟫_ℝ • z n u) (fun n ↦ Real.sqrt (p n * μ n)) := by
    simpa only [poissonScore_apply] using hC3
  have hquad : ∃ α : ℝ, 0 < α ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (P n).real {ω | ¬ ∀ v : EuclideanSpace ℝ (Fin (p n)),
        (3 * α / 4) * μ n * ‖v‖ ^ 2 ≤
          ∫ u in D n, ⟪v, z n u⟫_ℝ ^ 2 * expIntensity (z n) (β₀ n) u} ≤ ε := by
    obtain ⟨α, hα, hC4_ev⟩ := hC4
    refine ⟨α, hα, fun ε hε ↦ ?_⟩
    have hμ_pos : ∀ᶠ n in atTop, 0 < μ n := hμ.eventually_gt_atTop 0
    filter_upwards [hDb, hDm, hz_meas, hz_bdd, hμ_pos, hC4_ev] with
      n hDbn hDmn hz_mn hz_bn hμn hC4n
    have hemp : {ω : Ω n | ¬ ∀ v : EuclideanSpace ℝ (Fin (p n)),
        (3 * α / 4) * μ n * ‖v‖ ^ 2 ≤
          ∫ u in D n, ⟪v, z n u⟫_ℝ ^ 2 * expIntensity (z n) (β₀ n) u} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      intro v
      rw [← quadForm_poissonHessian_eq hDbn hDmn hz_mn hz_bn (β₀ n) v]
      by_cases hv : v = 0
      · subst hv; simp
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : EuclideanSpace ℝ (Fin (p n)) := ‖v‖⁻¹ • v
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
        have h1 : α * μ n ≤ u.ofLp ⬝ᵥ (poissonHessian (D n) (z n) (β₀ n)).mulVec u.ofLp := by
          have hmul := mul_le_mul_of_nonneg_left (hC4n u hu) hμn.le
          rw [← mul_assoc, mul_inv_cancel₀ hμn.ne', one_mul, mul_comm] at hmul
          exact hmul
        rw [quadForm_eq_norm_sq_mul_unit (poissonHessian (D n) (z n) (β₀ n)) hv]
        dsimp only [u] at h1
        calc
          (3 * α / 4) * μ n * ‖v‖ ^ 2 ≤ α * μ n * ‖v‖ ^ 2 := by
            have hcoef : (3 * α / 4) * μ n ≤ α * μ n :=
              mul_le_mul_of_nonneg_right (by linarith) hμn.le
            exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖v‖)
          _ = ‖v‖ ^ 2 * (α * μ n) := by ring
          _ ≤ ‖v‖ ^ 2 * ((‖v‖⁻¹ • v).ofLp ⬝ᵥ
              (poissonHessian (D n) (z n) (β₀ n)).mulVec (‖v‖⁻¹ • v).ofLp) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖)
    rw [hemp, measureReal_empty]
    exact hε.le
  have hC6' : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ cubicIntSup (D n) (z n) (β₀ n) (K * Real.sqrt (p n / μ n)))
      (fun n ↦ (p n : ℝ) * Real.sqrt (p n) * μ n) := by
    intro K hK
    obtain ⟨C, hC, hC6_ev⟩ := hC6_cubic K hK
    refine isBigOInProb_of_deterministic P ⟨C + 1, by positivity, ?_⟩
    have hμ_pos : ∀ᶠ n in atTop, 0 < μ n := hμ.eventually_gt_atTop 0
    filter_upwards [hDb, hDm, hz_bdd, hμ_pos, hC6_ev] with n hDbn hDmn hz_bn hμn hC6n
    have hr_nonneg : 0 ≤ K * Real.sqrt ((p n : ℝ) / μ n) :=
      mul_nonneg hK.le (Real.sqrt_nonneg _)
    rw [abs_of_nonneg (cubicIntSup_nonneg hDbn hDmn hz_bn (β₀ n) hr_nonneg)]
    have hnonneg : 0 ≤ (p n : ℝ) * Real.sqrt (p n) * μ n := by positivity
    exact hC6n.trans (by nlinarith)
  exact consistency_event_compl_linear_intExp hDb hDm
    (hz_meas.mono fun _ h _ ↦ h) (hz_bdd.mono fun _ h _ ↦ h)
    hs_le hzero hτ_nonneg hQ_eq hQ_cont hQ_conc hμ hscore hquad hC5 hC6' hC7_1

/-- Consistency of the penalized Poisson log-likelihood estimator (`\ref{thm}`(i) for `\rho`):
under Conditions `(\mathcal{C}.2)`–`(\mathcal{C}.5)`, repaired `(\mathcal{C}.6)` (`cubicIntSup`),
and the first part of `(\mathcal{C}.7)`, global maximizers of `penalizedPoissonObj` exist and
remain within distance `K * √(p_n / \mu_n)` of `β₀ n` with arbitrarily high probability. -/
theorem penalizedPoissonObj_consistency_event
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    (hDb : ∀ᶠ n in atTop, IsBounded (D n))
    (hDm : ∀ᶠ n in atTop, MeasurableSet (D n))
    (hz_meas : ∀ᶠ n in atTop, Measurable (z n))
    (hz_bdd : ∀ᶠ n in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D n, ‖z n u‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hμ : Tendsto μ atTop atTop)
    (hC3 : IsBigOInProb P (fun n ω ↦ poissonScore (D n) (z n) (β₀ n) (X n ω))
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC4 : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
      ∀ ϕ : EuclideanSpace ℝ (Fin (p n)), ‖ϕ‖ = 1 →
        α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (poissonHessian (D n) (z n) (β₀ n)).mulVec ϕ.ofLp))
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      cubicIntSup (D n) (z n) (β₀ n) (K * Real.sqrt (p n / μ n)) ≤
        C * (p n : ℝ) * Real.sqrt (p n) * μ n)
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      1 - ε ≤ (P n).real {ω |
        (∃ β_hat : EuclideanSpace ℝ (Fin (p n)),
          IsMaxOn (fun β ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω))
            univ β_hat) ∧
        ∀ β_hat : EuclideanSpace ℝ (Fin (p n)),
          IsMaxOn (fun β ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω))
            univ β_hat →
          ‖β_hat - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n)} := by
  intro ε hε
  obtain ⟨K, hK, hcompl⟩ := penalizedPoissonObj_consistency_event_compl hDb hDm hz_meas hz_bdd
    hs_le hzero hτ_nonneg hμ hC3 hC4 hC5 hC6_cubic hC7_1 ε hε
  refine ⟨K, hK, hcompl.mono fun n hn ↦ ?_⟩
  let A : Set (Ω n) := {ω |
    (∃ β_hat : EuclideanSpace ℝ (Fin (p n)),
      IsMaxOn (fun β ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω)) univ β_hat) ∧
    ∀ β_hat : EuclideanSpace ℝ (Fin (p n)),
      IsMaxOn (fun β ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω)) univ β_hat →
      ‖β_hat - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n)}
  have huniv : (1 : ℝ) ≤ (P n).real A + (P n).real Aᶜ := by
    rw [← probReal_univ (μ := P n), ← compl_union_self A, measureReal_def, measureReal_def,
      measureReal_def]
    have hle := measure_union_le (μ := P n) Aᶜ A
    have hfin := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top (P n) Aᶜ, measure_ne_top (P n) A⟩) hle
    rw [ENNReal.toReal_add (measure_ne_top (P n) Aᶜ) (measure_ne_top (P n) A)] at hfin
    linarith
  have hAc : (P n).real Aᶜ ≤ ε := hn
  linarith

/-- Consistency (`\ref{thm}`(i) for `\rho`): any sequence of estimators `β_hat` maximizing
`penalizedPoissonObj` with probability tending to `1` satisfies
`β_hat - β₀ = O_P(\sqrt{p_n / \mu_n})`. -/
theorem penalizedPoissonObj_consistency
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    {β_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    (hDb : ∀ᶠ n in atTop, IsBounded (D n))
    (hDm : ∀ᶠ n in atTop, MeasurableSet (D n))
    (hz_meas : ∀ᶠ n in atTop, Measurable (z n))
    (hz_bdd : ∀ᶠ n in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D n, ‖z n u‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hμ : Tendsto μ atTop atTop)
    (hC3 : IsBigOInProb P (fun n ω ↦ poissonScore (D n) (z n) (β₀ n) (X n ω))
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC4 : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
      ∀ ϕ : EuclideanSpace ℝ (Fin (p n)), ‖ϕ‖ = 1 →
        α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (poissonHessian (D n) (z n) (β₀ n)).mulVec ϕ.ofLp))
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      cubicIntSup (D n) (z n) (β₀ n) (K * Real.sqrt (p n / μ n)) ≤
        C * (p n : ℝ) * Real.sqrt (p n) * μ n)
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1))
    (hmax : Tendsto (fun n ↦ (P n).real {ω | ¬
      IsMaxOn (fun β ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω))
        univ (β_hat n ω)}) atTop (𝓝 0)) :
    IsBigOInProb P (fun n ω ↦ β_hat n ω - β₀ n) (fun n ↦ Real.sqrt ((p n : ℝ) / μ n)) :=
  isBigOInProb_of_consistency_event
    (penalizedPoissonObj_consistency_event_compl hDb hDm hz_meas hz_bdd hs_le hzero hτ_nonneg hμ
      hC3 hC4 hC5 hC6_cubic hC7_1)
    hmax

private lemma crossIntSup_isBigOInProb
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n))
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))} {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p n))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))} {μ : ℕ → ℝ}
    (hDb : ∀ᶠ n in atTop, IsBounded (D n))
    (hDm : ∀ᶠ n in atTop, MeasurableSet (D n))
    (hz_bdd : ∀ᶠ n in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D n, ‖z n u‖ ≤ B)
    (hμ : Tendsto μ atTop atTop)
    (hC6_cross : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      crossIntSup (D n) (z n) (β₀ n) (K * Real.sqrt (p n / μ n)) (s n) ≤
        C * Real.sqrt (p n) * μ n) :
    ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n _ ↦ crossIntSup (D n) (z n) (β₀ n) (K * Real.sqrt (p n / μ n)) (s n))
      (fun n ↦ Real.sqrt (p n) * μ n) := by
  intro K hK
  obtain ⟨C, hC, hC6_ev⟩ := hC6_cross K hK
  refine isBigOInProb_of_deterministic P ⟨C + 1, by positivity, ?_⟩
  have hμ_pos : ∀ᶠ n in atTop, 0 < μ n := hμ.eventually_gt_atTop 0
  filter_upwards [hDb, hDm, hz_bdd, hμ_pos, hC6_ev] with n hDbn hDmn hz_bn hμn hC6n
  have hr_nonneg : 0 ≤ K * Real.sqrt ((p n : ℝ) / μ n) :=
    mul_nonneg hK.le (Real.sqrt_nonneg _)
  rw [abs_of_nonneg (crossIntSup_nonneg hDbn hDmn hz_bn (β₀ n) hr_nonneg (s n))]
  have hnonneg : 0 ≤ Real.sqrt (p n) * μ n := by positivity
  exact hC6n.trans (by nlinarith)

private lemma penalizedPoissonObj_sparsity_event_compl
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    (hDb : ∀ᶠ n in atTop, IsBounded (D n))
    (hDm : ∀ᶠ n in atTop, MeasurableSet (D n))
    (hz_meas : ∀ᶠ n in atTop, Measurable (z n))
    (hz_bdd : ∀ᶠ n in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D n, ‖z n u‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hμ : Tendsto μ atTop atTop)
    (hC3 : IsBigOInProb P (fun n ω ↦ poissonScore (D n) (z n) (β₀ n) (X n ω))
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC4 : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
      ∀ ϕ : EuclideanSpace ℝ (Fin (p n)), ‖ϕ‖ = 1 →
        α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (poissonHessian (D n) (z n) (β₀ n)).mulVec ϕ.ofLp))
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      cubicIntSup (D n) (z n) (β₀ n) (K * Real.sqrt (p n / μ n)) ≤
        C * (p n : ℝ) * Real.sqrt (p n) * μ n)
    (hC6_cross : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      crossIntSup (D n) (z n) (β₀ n) (K * Real.sqrt (p n / μ n)) (s n) ≤
        C * Real.sqrt (p n) * μ n)
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1))
    (hC7_2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        ε * minInactiveWeight (p n) (s n) (τ n ω)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω | ¬
      ((∃ β_hat : EuclideanSpace ℝ (Fin (p n)),
        IsMaxOn (fun β ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω)) univ β_hat) ∧
      ∀ β_hat : EuclideanSpace ℝ (Fin (p n)),
        IsMaxOn (fun β ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω)) univ β_hat →
        ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0)}) atTop (𝓝 0) := by
  have hcons := penalizedPoissonObj_consistency_event_compl hDb hDm hz_meas hz_bdd hs_le hzero
    hτ_nonneg hμ hC3 hC4 hC5 hC6_cubic hC7_1
  have hQ_ℓ : ∀ᶠ n in atTop, ∀ ω β,
      penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω) =
        (μ n)⁻¹ * poissonLogLik (D n) (z n) β (X n ω) - weightedL1Penalty (τ n ω) β :=
    Eventually.of_forall fun n ω β ↦
      penalizedPoissonObj_apply (D n) (z n) (μ n) (τ n ω) β (X n ω)
  have hderiv : ∀ᶠ n in atTop, ∀ ω β (j : Fin (p n)),
      HasDerivAt (fun t ↦ poissonLogLik (D n) (z n) (coordUpdate β j t) (X n ω))
        (((∑' u : ↑((X n ω).pts ∩ D n), z n u.1) -
          ∫ u in D n, Real.exp ⟪β, z n u⟫_ℝ • z n u) j) (β j) := by
    filter_upwards [hDb, hDm, hz_meas, hz_bdd] with n hDbn hDmn hz_mn hz_bn ω β j
    simpa [poissonScore_apply] using
      hasDerivAt_poissonLogLik_coordUpdate hDbn hDmn hz_mn hz_bn (X n ω) β j
  have hscore : IsBigOInProb P (fun n ω ↦ (∑' u : ↑((X n ω).pts ∩ D n), z n u.1) -
      ∫ u in D n, Real.exp ⟪β₀ n, z n u⟫_ℝ • z n u) (fun n ↦ Real.sqrt (p n * μ n)) := by
    simpa only [poissonScore_apply] using hC3
  exact sparsity_event_compl_linear_intExp hDb hDm
    (hz_meas.mono fun _ h _ ↦ h) (hz_bdd.mono fun _ h _ ↦ h)
    hQ_ℓ hderiv hμ hcons hscore (crossIntSup_isBigOInProb P hDb hDm hz_bdd hμ hC6_cross) hC7_2

/-- Sparsity of the penalized Poisson log-likelihood estimator (`\ref{thm}`(ii) for `\rho`):
under Conditions `(\mathcal{C}.2)`–`(\mathcal{C}.7)`, global maximizers exist and vanish on all
inactive coordinates `j < p_n - s_n` with probability tending to `1`. -/
theorem penalizedPoissonObj_sparsity_event
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    (hDb : ∀ᶠ n in atTop, IsBounded (D n))
    (hDm : ∀ᶠ n in atTop, MeasurableSet (D n))
    (hz_meas : ∀ᶠ n in atTop, Measurable (z n))
    (hz_bdd : ∀ᶠ n in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D n, ‖z n u‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hμ : Tendsto μ atTop atTop)
    (hC3 : IsBigOInProb P (fun n ω ↦ poissonScore (D n) (z n) (β₀ n) (X n ω))
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC4 : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
      ∀ ϕ : EuclideanSpace ℝ (Fin (p n)), ‖ϕ‖ = 1 →
        α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (poissonHessian (D n) (z n) (β₀ n)).mulVec ϕ.ofLp))
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      cubicIntSup (D n) (z n) (β₀ n) (K * Real.sqrt (p n / μ n)) ≤
        C * (p n : ℝ) * Real.sqrt (p n) * μ n)
    (hC6_cross : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      crossIntSup (D n) (z n) (β₀ n) (K * Real.sqrt (p n / μ n)) (s n) ≤
        C * Real.sqrt (p n) * μ n)
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1))
    (hC7_2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        ε * minInactiveWeight (p n) (s n) (τ n ω)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω |
      (∃ β_hat : EuclideanSpace ℝ (Fin (p n)),
        IsMaxOn (fun β ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω)) univ β_hat) ∧
      ∀ β_hat : EuclideanSpace ℝ (Fin (p n)),
        IsMaxOn (fun β ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω)) univ β_hat →
        ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0}) atTop (𝓝 1) := by
  have hcons := penalizedPoissonObj_consistency_event_compl hDb hDm hz_meas hz_bdd hs_le hzero
    hτ_nonneg hμ hC3 hC4 hC5 hC6_cubic hC7_1
  have hQ_ℓ : ∀ᶠ n in atTop, ∀ ω β,
      penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω) =
        (μ n)⁻¹ * poissonLogLik (D n) (z n) β (X n ω) - weightedL1Penalty (τ n ω) β :=
    Eventually.of_forall fun n ω β ↦
      penalizedPoissonObj_apply (D n) (z n) (μ n) (τ n ω) β (X n ω)
  have hderiv : ∀ᶠ n in atTop, ∀ ω β (j : Fin (p n)),
      HasDerivAt (fun t ↦ poissonLogLik (D n) (z n) (coordUpdate β j t) (X n ω))
        (((∑' u : ↑((X n ω).pts ∩ D n), z n u.1) -
          ∫ u in D n, Real.exp ⟪β, z n u⟫_ℝ • z n u) j) (β j) := by
    filter_upwards [hDb, hDm, hz_meas, hz_bdd] with n hDbn hDmn hz_mn hz_bn ω β j
    simpa [poissonScore_apply] using
      hasDerivAt_poissonLogLik_coordUpdate hDbn hDmn hz_mn hz_bn (X n ω) β j
  have hscore : IsBigOInProb P (fun n ω ↦ (∑' u : ↑((X n ω).pts ∩ D n), z n u.1) -
      ∫ u in D n, Real.exp ⟪β₀ n, z n u⟫_ℝ • z n u) (fun n ↦ Real.sqrt (p n * μ n)) := by
    simpa only [poissonScore_apply] using hC3
  exact sparsity_event_linear_intExp hDb hDm
    (hz_meas.mono fun _ h _ ↦ h) (hz_bdd.mono fun _ h _ ↦ h)
    hQ_ℓ hderiv hμ hcons hscore (crossIntSup_isBigOInProb P hDb hDm hz_bdd hμ hC6_cross) hC7_2

/-- Sparsity (`\ref{thm}`(ii) for `\rho`): any sequence of estimators `β_hat` maximizing
`penalizedPoissonObj` with probability tending to `1` recovers all inactive zeros with
probability tending to `1`. -/
theorem penalizedPoissonObj_sparsity
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    {β_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    (hDb : ∀ᶠ n in atTop, IsBounded (D n))
    (hDm : ∀ᶠ n in atTop, MeasurableSet (D n))
    (hz_meas : ∀ᶠ n in atTop, Measurable (z n))
    (hz_bdd : ∀ᶠ n in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D n, ‖z n u‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hμ : Tendsto μ atTop atTop)
    (hC3 : IsBigOInProb P (fun n ω ↦ poissonScore (D n) (z n) (β₀ n) (X n ω))
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC4 : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
      ∀ ϕ : EuclideanSpace ℝ (Fin (p n)), ‖ϕ‖ = 1 →
        α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (poissonHessian (D n) (z n) (β₀ n)).mulVec ϕ.ofLp))
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      cubicIntSup (D n) (z n) (β₀ n) (K * Real.sqrt (p n / μ n)) ≤
        C * (p n : ℝ) * Real.sqrt (p n) * μ n)
    (hC6_cross : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      crossIntSup (D n) (z n) (β₀ n) (K * Real.sqrt (p n / μ n)) (s n) ≤
        C * Real.sqrt (p n) * μ n)
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1))
    (hC7_2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        ε * minInactiveWeight (p n) (s n) (τ n ω)}) atTop (𝓝 0))
    (hmax : Tendsto (fun n ↦ (P n).real {ω | ¬
      IsMaxOn (fun β ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω))
        univ (β_hat n ω)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω |
      ∀ j : Fin (p n), j.1 < p n - s n → β_hat n ω j = 0}) atTop (𝓝 1) :=
  tendsto_prob_one_of_sparsity_event
    (penalizedPoissonObj_sparsity_event_compl hDb hDm hz_meas hz_bdd hs_le hzero hτ_nonneg hμ hC3
      hC4 hC5 hC6_cubic hC6_cross hC7_1 hC7_2)
    hmax

/-- Combined Theorem `\ref{thm}` for `penalizedPoissonObj`: consistency (i) and sparsity (ii). -/
theorem penalizedPoissonObj_oracle_consistency_and_sparsity
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    {β_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    (hDb : ∀ᶠ n in atTop, IsBounded (D n))
    (hDm : ∀ᶠ n in atTop, MeasurableSet (D n))
    (hz_meas : ∀ᶠ n in atTop, Measurable (z n))
    (hz_bdd : ∀ᶠ n in atTop, ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ D n, ‖z n u‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hμ : Tendsto μ atTop atTop)
    (hC3 : IsBigOInProb P (fun n ω ↦ poissonScore (D n) (z n) (β₀ n) (X n ω))
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC4 : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
      ∀ ϕ : EuclideanSpace ℝ (Fin (p n)), ‖ϕ‖ = 1 →
        α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (poissonHessian (D n) (z n) (β₀ n)).mulVec ϕ.ofLp))
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      cubicIntSup (D n) (z n) (β₀ n) (K * Real.sqrt (p n / μ n)) ≤
        C * (p n : ℝ) * Real.sqrt (p n) * μ n)
    (hC6_cross : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      crossIntSup (D n) (z n) (β₀ n) (K * Real.sqrt (p n / μ n)) (s n) ≤
        C * Real.sqrt (p n) * μ n)
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1))
    (hC7_2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        ε * minInactiveWeight (p n) (s n) (τ n ω)}) atTop (𝓝 0))
    (hmax : Tendsto (fun n ↦ (P n).real {ω | ¬
      IsMaxOn (fun β ↦ penalizedPoissonObj (D n) (z n) (μ n) (τ n ω) β (X n ω))
        univ (β_hat n ω)}) atTop (𝓝 0)) :
    IsBigOInProb P (fun n ω ↦ β_hat n ω - β₀ n) (fun n ↦ Real.sqrt ((p n : ℝ) / μ n)) ∧
      Tendsto (fun n ↦ (P n).real {ω |
        ∀ j : Fin (p n), j.1 < p n - s n → β_hat n ω j = 0}) atTop (𝓝 1) :=
  ⟨penalizedPoissonObj_consistency hDb hDm hz_meas hz_bdd hs_le hzero hτ_nonneg hμ hC3 hC4 hC5
      hC6_cubic hC7_1 hmax,
    penalizedPoissonObj_sparsity hDb hDm hz_meas hz_bdd hs_le hzero hτ_nonneg hμ hC3 hC4 hC5
      hC6_cubic hC6_cross hC7_1 hC7_2 hmax⟩

end PoissonMainTheorem

/-! ### 2. Theorem `\ref{thm}` for Conditional Intensity (`penalizedPseudoObj`) -/

section PseudoMainTheorem

variable {d : ℕ}

private lemma penalizedPseudoObj_consistency_event_compl
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))} {R : ℕ → ℝ}
    {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {Hmean : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    (hWb : ∀ᶠ n in atTop, IsBounded (erodedDomain (D n) (R n)))
    (hWm : ∀ᶠ n in atTop, MeasurableSet (erodedDomain (D n) (R n)))
    (hz_meas : ∀ᶠ n in atTop, ∀ ω, Measurable fun u ↦ z n u (X n ω))
    (hz_bdd : ∀ᶠ n in atTop, ∀ ω, ∃ B : ℝ, 0 ≤ B ∧
      ∀ u ∈ erodedDomain (D n) (R n), ‖z n u (X n ω)‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hμ : Tendsto μ atTop atTop)
    (hC3 : IsBigOInProb P (fun n ω ↦ pseudoScore (D n) (R n) (z n) (β₀ n) (X n ω))
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC4_coercive : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
      ∀ ϕ : EuclideanSpace ℝ (Fin (p n)), ‖ϕ‖ = 1 →
        α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (Hmean n).mulVec ϕ.ofLp))
    (hC4_fluct : IsLittleOInProb P
      (fun n ω ↦ symmQuadSup (pseudoHessianSample (D n) (R n) (z n) (β₀ n) (X n ω) - Hmean n))
      μ)
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ cubicIntSup (erodedDomain (D n) (R n)) (fun u ↦ z n u (X n ω)) (β₀ n)
        (K * Real.sqrt (p n / μ n)))
      (fun n ↦ (p n : ℝ) * Real.sqrt (p n) * μ n))
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      (P n).real {ω | ¬ ((∃ β_hat : EuclideanSpace ℝ (Fin (p n)),
          IsMaxOn (fun β ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) β (X n ω))
            univ β_hat) ∧
        ∀ β_hat : EuclideanSpace ℝ (Fin (p n)),
          IsMaxOn (fun β ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) β (X n ω))
            univ β_hat →
          ‖β_hat - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n))} ≤ ε := by
  have hQ_eq : ∀ᶠ n in atTop, ∀ ω x,
      penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) x (X n ω) =
        (μ n)⁻¹ * (⟪x, ∑' u : ↑((X n ω).pts ∩ erodedDomain (D n) (R n)),
          z n u.1 ((X n ω).erasePt u.1)⟫_ℝ -
            intExp (volume.restrict (erodedDomain (D n) (R n))) (fun u ↦ z n u (X n ω)) x) -
          weightedL1Penalty (τ n ω) x := by
    filter_upwards [hWb] with n hWbn ω x
    rw [penalizedPseudoObj_apply, pseudoLogLik_apply]
    have := ((X n ω).finite_inter hWbn).fintype
    rw [tsum_fintype, tsum_fintype, inner_sum]
  have hQ_cont : ∀ᶠ n in atTop, ∀ ω,
      Continuous (fun x ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) x (X n ω)) := by
    filter_upwards [hWb, hWm, hz_meas, hz_bdd] with n hWbn hWmn hz_mn hz_bn ω
    exact continuous_penalizedPseudoObj hWbn hWmn (X n ω) (hz_mn ω) (hz_bn ω) (μ n) (τ n ω)
  have hQ_conc : ∀ᶠ n in atTop, ∀ ω, ConcaveOn ℝ univ
      (fun x ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) x (X n ω)) := by
    have hμ_nonneg : ∀ᶠ n in atTop, 0 ≤ μ n := (hμ.eventually_gt_atTop 0).mono fun _ h ↦ h.le
    filter_upwards [hWb, hWm, hz_meas, hz_bdd, hμ_nonneg, hτ_nonneg] with
      n hWbn hWmn hz_mn hz_bn hμn hτn ω
    exact concaveOn_penalizedPseudoObj hWbn hWmn (X n ω) (hz_mn ω) (hz_bn ω) hμn (hτn ω)
  have hscore := by simpa only [pseudoScore_apply] using hC3
  have hquad : ∃ α : ℝ, 0 < α ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (P n).real {ω | ¬ ∀ v : EuclideanSpace ℝ (Fin (p n)),
        (3 * α / 4) * μ n * ‖v‖ ^ 2 ≤
          ∫ u in erodedDomain (D n) (R n),
            ⟪v, z n u (X n ω)⟫_ℝ ^ 2 * expIntensity (fun u ↦ z n u (X n ω)) (β₀ n) u} ≤ ε := by
    obtain ⟨α, hα, hC4_ev⟩ := hC4_coercive
    refine ⟨α, hα, fun ε hε ↦ ?_⟩
    have hμ_pos : ∀ᶠ n in atTop, 0 < μ n := hμ.eventually_gt_atTop 0
    have hfluct_ev : ∀ᶠ n in atTop,
        (P n).real {ω | (α / 4) * μ n ≤
          ‖symmQuadSup (pseudoHessianSample (D n) (R n) (z n) (β₀ n) (X n ω) - Hmean n)‖} ≤ ε :=
      ((isLittleOInProb_iff.mp hC4_fluct) (α / 4) (by positivity)).eventually (Iic_mem_nhds hε)
    filter_upwards [hWb, hWm, hz_meas, hz_bdd, hμ_pos, hC4_ev, hfluct_ev] with
      n hWbn hWmn hz_mn hz_bn hμn hC4n hfn
    let G : Set (Ω n) :=
      {ω | symmQuadSup (pseudoHessianSample (D n) (R n) (z n) (β₀ n) (X n ω) - Hmean n) ≤
        (α / 4) * μ n}
    have hG_sub : G ⊆ {ω | ∀ v : EuclideanSpace ℝ (Fin (p n)),
        (3 * α / 4) * μ n * ‖v‖ ^ 2 ≤
          ∫ u in erodedDomain (D n) (R n),
            ⟪v, z n u (X n ω)⟫_ℝ ^ 2 * expIntensity (fun u ↦ z n u (X n ω)) (β₀ n) u} := by
      intro ω hω v
      have hq := quadForm_pseudoHessianSample_eq hWbn hWmn (X n ω) (hz_mn ω) (hz_bn ω) (β₀ n) v
      simp only [expCondIntensity_apply] at hq
      simp only [expIntensity_apply]
      rw [← hq]
      have hmean : α * μ n * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Hmean n).mulVec v.ofLp := by
        by_cases hv : v = 0
        · subst hv; simp
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          let u : EuclideanSpace ℝ (Fin (p n)) := ‖v‖⁻¹ • v
          have hu : ‖u‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
              inv_mul_cancel₀ hv_pos.ne']
          have h1 : α * μ n ≤ u.ofLp ⬝ᵥ (Hmean n).mulVec u.ofLp := by
            have hmul := mul_le_mul_of_nonneg_left (hC4n u hu) hμn.le
            rw [← mul_assoc, mul_inv_cancel₀ hμn.ne', one_mul, mul_comm] at hmul
            exact hmul
          rw [quadForm_eq_norm_sq_mul_unit (Hmean n) hv]
          dsimp only [u] at h1
          exact (mul_comm _ (‖v‖ ^ 2)).le.trans
            (mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖v‖))
      have hdiff_abs :
          |v.ofLp ⬝ᵥ (pseudoHessianSample (D n) (R n) (z n) (β₀ n) (X n ω) - Hmean n).mulVec
              v.ofLp| ≤
            (α / 4) * μ n * ‖v‖ ^ 2 :=
        (abs_dotProduct_mulVec_le_symmQuadSup _ v).trans
          (mul_le_mul_of_nonneg_right hω (sq_nonneg ‖v‖))
      have hdecomp :
          v.ofLp ⬝ᵥ (pseudoHessianSample (D n) (R n) (z n) (β₀ n) (X n ω)).mulVec v.ofLp =
            v.ofLp ⬝ᵥ (Hmean n).mulVec v.ofLp +
              v.ofLp ⬝ᵥ (pseudoHessianSample (D n) (R n) (z n) (β₀ n) (X n ω) - Hmean n).mulVec
                v.ofLp := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
        ring
      have hneg := neg_le_abs
        (v.ofLp ⬝ᵥ (pseudoHessianSample (D n) (R n) (z n) (β₀ n) (X n ω) - Hmean n).mulVec v.ofLp)
      linarith
    have hsub : {ω | ¬ ∀ v : EuclideanSpace ℝ (Fin (p n)),
        (3 * α / 4) * μ n * ‖v‖ ^ 2 ≤
          ∫ u in erodedDomain (D n) (R n),
            ⟪v, z n u (X n ω)⟫_ℝ ^ 2 * expIntensity (fun u ↦ z n u (X n ω)) (β₀ n) u} ⊆
        {ω | (α / 4) * μ n ≤
          ‖symmQuadSup (pseudoHessianSample (D n) (R n) (z n) (β₀ n) (X n ω) - Hmean n)‖} := by
      intro ω hω
      have hnotG : ω ∉ G := fun hG ↦ hω (hG_sub hG)
      simp only [G, mem_ofPred_eq, not_le] at hnotG
      simp only [mem_ofPred_eq]
      exact hnotG.le.trans (le_abs_self _)
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans hfn
  exact consistency_event_compl_linear_intExp hWb hWm hz_meas hz_bdd hs_le hzero hτ_nonneg hQ_eq
    hQ_cont hQ_conc hμ hscore hquad hC5 hC6_cubic hC7_1

/-- Consistency of the penalized log-pseudolikelihood estimator (`\ref{thm}`(i) for `\lambda`):
under Conditions `(\mathcal{C}.2)`–`(\mathcal{C}.5)` (with repaired `symmQuadSup` in
`(\mathcal{C}.4)`), repaired `(\mathcal{C}.6)` (`cubicIntSup`), and the first part of
`(\mathcal{C}.7)`, global maximizers of `penalizedPseudoObj` exist and remain within distance
`K * √(p_n / \mu_n)` of `β₀ n` with arbitrarily high probability. -/
theorem penalizedPseudoObj_consistency_event
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))} {R : ℕ → ℝ}
    {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {Hmean : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    (hWb : ∀ᶠ n in atTop, IsBounded (erodedDomain (D n) (R n)))
    (hWm : ∀ᶠ n in atTop, MeasurableSet (erodedDomain (D n) (R n)))
    (hz_meas : ∀ᶠ n in atTop, ∀ ω, Measurable fun u ↦ z n u (X n ω))
    (hz_bdd : ∀ᶠ n in atTop, ∀ ω, ∃ B : ℝ, 0 ≤ B ∧
      ∀ u ∈ erodedDomain (D n) (R n), ‖z n u (X n ω)‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hμ : Tendsto μ atTop atTop)
    (hC3 : IsBigOInProb P (fun n ω ↦ pseudoScore (D n) (R n) (z n) (β₀ n) (X n ω))
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC4_coercive : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
      ∀ ϕ : EuclideanSpace ℝ (Fin (p n)), ‖ϕ‖ = 1 →
        α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (Hmean n).mulVec ϕ.ofLp))
    (hC4_fluct : IsLittleOInProb P
      (fun n ω ↦ symmQuadSup (pseudoHessianSample (D n) (R n) (z n) (β₀ n) (X n ω) - Hmean n))
      μ)
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ cubicIntSup (erodedDomain (D n) (R n)) (fun u ↦ z n u (X n ω)) (β₀ n)
        (K * Real.sqrt (p n / μ n)))
      (fun n ↦ (p n : ℝ) * Real.sqrt (p n) * μ n))
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      1 - ε ≤ (P n).real {ω |
        (∃ β_hat : EuclideanSpace ℝ (Fin (p n)),
          IsMaxOn (fun β ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) β (X n ω))
            univ β_hat) ∧
        ∀ β_hat : EuclideanSpace ℝ (Fin (p n)),
          IsMaxOn (fun β ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) β (X n ω))
            univ β_hat →
          ‖β_hat - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n)} := by
  intro ε hε
  obtain ⟨K, hK, hcompl⟩ := penalizedPseudoObj_consistency_event_compl hWb hWm hz_meas hz_bdd
    hs_le hzero hτ_nonneg hμ hC3 hC4_coercive hC4_fluct hC5 hC6_cubic hC7_1 ε hε
  refine ⟨K, hK, hcompl.mono fun n hn ↦ ?_⟩
  let A : Set (Ω n) := {ω |
    (∃ β_hat : EuclideanSpace ℝ (Fin (p n)),
      IsMaxOn (fun β ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) β (X n ω))
        univ β_hat) ∧
    ∀ β_hat : EuclideanSpace ℝ (Fin (p n)),
      IsMaxOn (fun β ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) β (X n ω))
        univ β_hat →
      ‖β_hat - β₀ n‖ ≤ K * Real.sqrt ((p n : ℝ) / μ n)}
  have huniv : (1 : ℝ) ≤ (P n).real A + (P n).real Aᶜ := by
    rw [← probReal_univ (μ := P n), ← compl_union_self A, measureReal_def, measureReal_def,
      measureReal_def]
    have hle := measure_union_le (μ := P n) Aᶜ A
    have hfin := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top (P n) Aᶜ, measure_ne_top (P n) A⟩) hle
    rw [ENNReal.toReal_add (measure_ne_top (P n) Aᶜ) (measure_ne_top (P n) A)] at hfin
    linarith
  have hAc : (P n).real Aᶜ ≤ ε := hn
  linarith

/-- Consistency (`\ref{thm}`(i) for `\lambda`): any sequence of estimators `β_hat` maximizing
`penalizedPseudoObj` with probability tending to `1` satisfies
`β_hat - β₀ = O_P(\sqrt{p_n / \mu_n})`. -/
theorem penalizedPseudoObj_consistency
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))} {R : ℕ → ℝ}
    {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {Hmean : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    {β_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    (hWb : ∀ᶠ n in atTop, IsBounded (erodedDomain (D n) (R n)))
    (hWm : ∀ᶠ n in atTop, MeasurableSet (erodedDomain (D n) (R n)))
    (hz_meas : ∀ᶠ n in atTop, ∀ ω, Measurable fun u ↦ z n u (X n ω))
    (hz_bdd : ∀ᶠ n in atTop, ∀ ω, ∃ B : ℝ, 0 ≤ B ∧
      ∀ u ∈ erodedDomain (D n) (R n), ‖z n u (X n ω)‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hμ : Tendsto μ atTop atTop)
    (hC3 : IsBigOInProb P (fun n ω ↦ pseudoScore (D n) (R n) (z n) (β₀ n) (X n ω))
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC4_coercive : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
      ∀ ϕ : EuclideanSpace ℝ (Fin (p n)), ‖ϕ‖ = 1 →
        α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (Hmean n).mulVec ϕ.ofLp))
    (hC4_fluct : IsLittleOInProb P
      (fun n ω ↦ symmQuadSup (pseudoHessianSample (D n) (R n) (z n) (β₀ n) (X n ω) - Hmean n))
      μ)
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ cubicIntSup (erodedDomain (D n) (R n)) (fun u ↦ z n u (X n ω)) (β₀ n)
        (K * Real.sqrt (p n / μ n)))
      (fun n ↦ (p n : ℝ) * Real.sqrt (p n) * μ n))
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1))
    (hmax : Tendsto (fun n ↦ (P n).real {ω | ¬
      IsMaxOn (fun β ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) β (X n ω))
        univ (β_hat n ω)}) atTop (𝓝 0)) :
    IsBigOInProb P (fun n ω ↦ β_hat n ω - β₀ n) (fun n ↦ Real.sqrt ((p n : ℝ) / μ n)) :=
  isBigOInProb_of_consistency_event
    (penalizedPseudoObj_consistency_event_compl hWb hWm hz_meas hz_bdd hs_le hzero hτ_nonneg hμ
      hC3 hC4_coercive hC4_fluct hC5 hC6_cubic hC7_1)
    hmax

private lemma pseudoLogLik_coordUpdate_deriv
    {Ω : ℕ → Type*} {D : ℕ → Set (EuclideanSpace ℝ (Fin d))} {R : ℕ → ℝ} {p : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    (hWb : ∀ᶠ n in atTop, IsBounded (erodedDomain (D n) (R n)))
    (hWm : ∀ᶠ n in atTop, MeasurableSet (erodedDomain (D n) (R n)))
    (hz_meas : ∀ᶠ n in atTop, ∀ ω, Measurable fun u ↦ z n u (X n ω))
    (hz_bdd : ∀ᶠ n in atTop, ∀ ω, ∃ B : ℝ, 0 ≤ B ∧
      ∀ u ∈ erodedDomain (D n) (R n), ‖z n u (X n ω)‖ ≤ B) :
    ∀ᶠ n in atTop, ∀ ω β (j : Fin (p n)),
      HasDerivAt (fun t ↦ pseudoLogLik (D n) (R n) (z n) (coordUpdate β j t) (X n ω))
        (((∑' u : ↑((X n ω).pts ∩ erodedDomain (D n) (R n)),
          z n u.1 ((X n ω).erasePt u.1)) -
            ∫ u in erodedDomain (D n) (R n),
              Real.exp ⟪β, z n u (X n ω)⟫_ℝ • z n u (X n ω)) j) (β j) := by
  filter_upwards [hWb, hWm, hz_meas, hz_bdd] with n hWbn hWmn hz_mn hz_bn ω β j
  simpa [pseudoScore_apply] using
    hasDerivAt_pseudoLogLik_coordUpdate hWbn hWmn (X n ω) (hz_mn ω) (hz_bn ω) β j

private lemma penalizedPseudoObj_sparsity_event_compl
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))} {R : ℕ → ℝ}
    {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {Hmean : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    (hWb : ∀ᶠ n in atTop, IsBounded (erodedDomain (D n) (R n)))
    (hWm : ∀ᶠ n in atTop, MeasurableSet (erodedDomain (D n) (R n)))
    (hz_meas : ∀ᶠ n in atTop, ∀ ω, Measurable fun u ↦ z n u (X n ω))
    (hz_bdd : ∀ᶠ n in atTop, ∀ ω, ∃ B : ℝ, 0 ≤ B ∧
      ∀ u ∈ erodedDomain (D n) (R n), ‖z n u (X n ω)‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hμ : Tendsto μ atTop atTop)
    (hC3 : IsBigOInProb P (fun n ω ↦ pseudoScore (D n) (R n) (z n) (β₀ n) (X n ω))
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC4_coercive : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
      ∀ ϕ : EuclideanSpace ℝ (Fin (p n)), ‖ϕ‖ = 1 →
        α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (Hmean n).mulVec ϕ.ofLp))
    (hC4_fluct : IsLittleOInProb P
      (fun n ω ↦ symmQuadSup (pseudoHessianSample (D n) (R n) (z n) (β₀ n) (X n ω) - Hmean n))
      μ)
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ cubicIntSup (erodedDomain (D n) (R n)) (fun u ↦ z n u (X n ω)) (β₀ n)
        (K * Real.sqrt (p n / μ n)))
      (fun n ↦ (p n : ℝ) * Real.sqrt (p n) * μ n))
    (hC6_cross : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ crossIntSup (erodedDomain (D n) (R n)) (fun u ↦ z n u (X n ω)) (β₀ n)
        (K * Real.sqrt (p n / μ n)) (s n))
      (fun n ↦ Real.sqrt (p n) * μ n))
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1))
    (hC7_2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        ε * minInactiveWeight (p n) (s n) (τ n ω)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω | ¬
      ((∃ β_hat : EuclideanSpace ℝ (Fin (p n)),
        IsMaxOn (fun β ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) β (X n ω))
          univ β_hat) ∧
      ∀ β_hat : EuclideanSpace ℝ (Fin (p n)),
        IsMaxOn (fun β ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) β (X n ω))
          univ β_hat →
        ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0)}) atTop (𝓝 0) :=
  sparsity_event_compl_linear_intExp hWb hWm hz_meas hz_bdd
    (Eventually.of_forall fun _ _ _ ↦ penalizedPseudoObj_apply _ _ _ _ _ _ _)
    (pseudoLogLik_coordUpdate_deriv hWb hWm hz_meas hz_bdd)
    hμ
    (penalizedPseudoObj_consistency_event_compl hWb hWm hz_meas hz_bdd hs_le hzero hτ_nonneg hμ
      hC3 hC4_coercive hC4_fluct hC5 hC6_cubic hC7_1)
    (by simpa only [pseudoScore_apply] using hC3) hC6_cross hC7_2

/-- Sparsity of the penalized log-pseudolikelihood estimator (`\ref{thm}`(ii) for `\lambda`):
under Conditions `(\mathcal{C}.2)`–`(\mathcal{C}.7)`, global maximizers exist and vanish on all
inactive coordinates `j < p_n - s_n` with probability tending to `1`. -/
theorem penalizedPseudoObj_sparsity_event
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))} {R : ℕ → ℝ}
    {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {Hmean : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    (hWb : ∀ᶠ n in atTop, IsBounded (erodedDomain (D n) (R n)))
    (hWm : ∀ᶠ n in atTop, MeasurableSet (erodedDomain (D n) (R n)))
    (hz_meas : ∀ᶠ n in atTop, ∀ ω, Measurable fun u ↦ z n u (X n ω))
    (hz_bdd : ∀ᶠ n in atTop, ∀ ω, ∃ B : ℝ, 0 ≤ B ∧
      ∀ u ∈ erodedDomain (D n) (R n), ‖z n u (X n ω)‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hμ : Tendsto μ atTop atTop)
    (hC3 : IsBigOInProb P (fun n ω ↦ pseudoScore (D n) (R n) (z n) (β₀ n) (X n ω))
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC4_coercive : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
      ∀ ϕ : EuclideanSpace ℝ (Fin (p n)), ‖ϕ‖ = 1 →
        α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (Hmean n).mulVec ϕ.ofLp))
    (hC4_fluct : IsLittleOInProb P
      (fun n ω ↦ symmQuadSup (pseudoHessianSample (D n) (R n) (z n) (β₀ n) (X n ω) - Hmean n))
      μ)
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ cubicIntSup (erodedDomain (D n) (R n)) (fun u ↦ z n u (X n ω)) (β₀ n)
        (K * Real.sqrt (p n / μ n)))
      (fun n ↦ (p n : ℝ) * Real.sqrt (p n) * μ n))
    (hC6_cross : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ crossIntSup (erodedDomain (D n) (R n)) (fun u ↦ z n u (X n ω)) (β₀ n)
        (K * Real.sqrt (p n / μ n)) (s n))
      (fun n ↦ Real.sqrt (p n) * μ n))
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1))
    (hC7_2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        ε * minInactiveWeight (p n) (s n) (τ n ω)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω |
      (∃ β_hat : EuclideanSpace ℝ (Fin (p n)),
        IsMaxOn (fun β ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) β (X n ω))
          univ β_hat) ∧
      ∀ β_hat : EuclideanSpace ℝ (Fin (p n)),
        IsMaxOn (fun β ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) β (X n ω))
          univ β_hat →
        ∀ j : Fin (p n), j.1 < p n - s n → β_hat j = 0}) atTop (𝓝 1) :=
  sparsity_event_linear_intExp hWb hWm hz_meas hz_bdd
    (Eventually.of_forall fun _ _ _ ↦ penalizedPseudoObj_apply _ _ _ _ _ _ _)
    (pseudoLogLik_coordUpdate_deriv hWb hWm hz_meas hz_bdd)
    hμ
    (penalizedPseudoObj_consistency_event_compl hWb hWm hz_meas hz_bdd hs_le hzero hτ_nonneg hμ
      hC3 hC4_coercive hC4_fluct hC5 hC6_cubic hC7_1)
    (by simpa only [pseudoScore_apply] using hC3) hC6_cross hC7_2

/-- Sparsity (`\ref{thm}`(ii) for `\lambda`): any sequence of estimators `β_hat` maximizing
`penalizedPseudoObj` with probability tending to `1` recovers all inactive zeros with
probability tending to `1`. -/
theorem penalizedPseudoObj_sparsity
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))} {R : ℕ → ℝ}
    {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {Hmean : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    {β_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    (hWb : ∀ᶠ n in atTop, IsBounded (erodedDomain (D n) (R n)))
    (hWm : ∀ᶠ n in atTop, MeasurableSet (erodedDomain (D n) (R n)))
    (hz_meas : ∀ᶠ n in atTop, ∀ ω, Measurable fun u ↦ z n u (X n ω))
    (hz_bdd : ∀ᶠ n in atTop, ∀ ω, ∃ B : ℝ, 0 ≤ B ∧
      ∀ u ∈ erodedDomain (D n) (R n), ‖z n u (X n ω)‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hμ : Tendsto μ atTop atTop)
    (hC3 : IsBigOInProb P (fun n ω ↦ pseudoScore (D n) (R n) (z n) (β₀ n) (X n ω))
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC4_coercive : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
      ∀ ϕ : EuclideanSpace ℝ (Fin (p n)), ‖ϕ‖ = 1 →
        α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (Hmean n).mulVec ϕ.ofLp))
    (hC4_fluct : IsLittleOInProb P
      (fun n ω ↦ symmQuadSup (pseudoHessianSample (D n) (R n) (z n) (β₀ n) (X n ω) - Hmean n))
      μ)
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ cubicIntSup (erodedDomain (D n) (R n)) (fun u ↦ z n u (X n ω)) (β₀ n)
        (K * Real.sqrt (p n / μ n)))
      (fun n ↦ (p n : ℝ) * Real.sqrt (p n) * μ n))
    (hC6_cross : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ crossIntSup (erodedDomain (D n) (R n)) (fun u ↦ z n u (X n ω)) (β₀ n)
        (K * Real.sqrt (p n / μ n)) (s n))
      (fun n ↦ Real.sqrt (p n) * μ n))
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1))
    (hC7_2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        ε * minInactiveWeight (p n) (s n) (τ n ω)}) atTop (𝓝 0))
    (hmax : Tendsto (fun n ↦ (P n).real {ω | ¬
      IsMaxOn (fun β ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) β (X n ω))
        univ (β_hat n ω)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P n).real {ω |
      ∀ j : Fin (p n), j.1 < p n - s n → β_hat n ω j = 0}) atTop (𝓝 1) :=
  tendsto_prob_one_of_sparsity_event
    (penalizedPseudoObj_sparsity_event_compl hWb hWm hz_meas hz_bdd hs_le hzero hτ_nonneg hμ hC3
      hC4_coercive hC4_fluct hC5 hC6_cubic hC6_cross hC7_1 hC7_2)
    hmax

/-- Combined Theorem `\ref{thm}` for `penalizedPseudoObj`: consistency (i) and sparsity (ii). -/
theorem penalizedPseudoObj_oracle_consistency_and_sparsity
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {D : ℕ → Set (EuclideanSpace ℝ (Fin d))} {R : ℕ → ℝ}
    {p s : ℕ → ℕ}
    {z : (n : ℕ) → EuclideanSpace ℝ (Fin d) → PointConfig (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin (p n))}
    {X : (n : ℕ) → Ω n → PointConfig (EuclideanSpace ℝ (Fin d))}
    {β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin (p n))}
    {Hmean : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {μ : ℕ → ℝ} {τ : (n : ℕ) → Ω n → Fin (p n) → ℝ}
    {β_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin (p n))}
    (hWb : ∀ᶠ n in atTop, IsBounded (erodedDomain (D n) (R n)))
    (hWm : ∀ᶠ n in atTop, MeasurableSet (erodedDomain (D n) (R n)))
    (hz_meas : ∀ᶠ n in atTop, ∀ ω, Measurable fun u ↦ z n u (X n ω))
    (hz_bdd : ∀ᶠ n in atTop, ∀ ω, ∃ B : ℝ, 0 ≤ B ∧
      ∀ u ∈ erodedDomain (D n) (R n), ‖z n u (X n ω)‖ ≤ B)
    (hs_le : ∀ᶠ n in atTop, s n ≤ p n)
    (hzero : ∀ᶠ n in atTop, ∀ j : Fin (p n), j.1 < p n - s n → β₀ n j = 0)
    (hτ_nonneg : ∀ᶠ n in atTop, ∀ ω j, 0 ≤ τ n ω j)
    (hμ : Tendsto μ atTop atTop)
    (hC3 : IsBigOInProb P (fun n ω ↦ pseudoScore (D n) (R n) (z n) (β₀ n) (X n ω))
      (fun n ↦ Real.sqrt (p n * μ n)))
    (hC4_coercive : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
      ∀ ϕ : EuclideanSpace ℝ (Fin (p n)), ‖ϕ‖ = 1 →
        α ≤ (μ n)⁻¹ * (ϕ.ofLp ⬝ᵥ (Hmean n).mulVec ϕ.ofLp))
    (hC4_fluct : IsLittleOInProb P
      (fun n ω ↦ symmQuadSup (pseudoHessianSample (D n) (R n) (z n) (β₀ n) (X n ω) - Hmean n))
      μ)
    (hC5 : Tendsto (fun n ↦ (p n : ℝ) ^ 4 / μ n) atTop (𝓝 0))
    (hC6_cubic : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ cubicIntSup (erodedDomain (D n) (R n)) (fun u ↦ z n u (X n ω)) (β₀ n)
        (K * Real.sqrt (p n / μ n)))
      (fun n ↦ (p n : ℝ) * Real.sqrt (p n) * μ n))
    (hC6_cross : ∀ K : ℝ, 0 < K → IsBigOInProb P
      (fun n ω ↦ crossIntSup (erodedDomain (D n) (R n)) (fun u ↦ z n u (X n ω)) (β₀ n)
        (K * Real.sqrt (p n / μ n)) (s n))
      (fun n ↦ Real.sqrt (p n) * μ n))
    (hC7_1 : IsLittleOInProb P
      (fun n ω ↦ maxActiveWeight (p n) (s n) (τ n ω) * Real.sqrt (s n * μ n / p n))
      (fun _ ↦ 1))
    (hC7_2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | s n < p n ∧ Real.sqrt ((p n : ℝ) ^ 2 / μ n) ≥
        ε * minInactiveWeight (p n) (s n) (τ n ω)}) atTop (𝓝 0))
    (hmax : Tendsto (fun n ↦ (P n).real {ω | ¬
      IsMaxOn (fun β ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) β (X n ω))
        univ (β_hat n ω)}) atTop (𝓝 0)) :
    IsBigOInProb P (fun n ω ↦ β_hat n ω - β₀ n) (fun n ↦ Real.sqrt ((p n : ℝ) / μ n)) ∧
      Tendsto (fun n ↦ (P n).real {ω |
        ∀ j : Fin (p n), j.1 < p n - s n → β_hat n ω j = 0}) atTop (𝓝 1) :=
  ⟨penalizedPseudoObj_consistency hWb hWm hz_meas hz_bdd hs_le hzero hτ_nonneg hμ hC3 hC4_coercive
      hC4_fluct hC5 hC6_cubic hC7_1 hmax,
    penalizedPseudoObj_sparsity hWb hWm hz_meas hz_bdd hs_le hzero hτ_nonneg hμ hC3 hC4_coercive
      hC4_fluct hC5 hC6_cubic hC6_cross hC7_1 hC7_2 hmax⟩

end PseudoMainTheorem

end Papers.arxiv_2305_13470

end
