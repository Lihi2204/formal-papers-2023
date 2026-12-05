module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ante Bing, Donna Spiegelman, Daniel Nevo,
   Judith J. Lok, "Learn-As-you-GO (LAGO) Trials: Optimizing Treatments and Preventing Trial
   Failure Through Ongoing Learning", arXiv:2307.06552 (v1), https://arxiv.org/abs/2307.06552.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06552.ScoreCentralLimit
public import Papers.arxiv_2307_06552.ScoreJacobian

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Asymptotic Normality for LAGO Generalized Linear Model Estimators

This module formalizes the Bahadur linear representation and asymptotic normality theory for
Learn-As-you-GO (LAGO) generalized linear model estimators from Bing, Spiegelman, Nevo, and Lok
(`arXiv:2307.06552v1`):

1. **Bahadur Representation**: uniform Bahadur linear representation in probability
   (`tendsto_measureReal_bahadur_lago_multi`) expressing `√n • (βHat n - βStar)` as
   `J_K(β*)⁻¹ U_star n + o_P(1)`.
2. **$K$-Stage, $2$-Stage, and Log-Link Asymptotic Normality**: general $K$-stage asymptotic
   normality under compact uniqueness and positive-definite sensitivity `J`
   (`lago_asymptoticNormality_general_multi`), full-rank $K$-stage asymptotic normality
   (`lago_asymptoticNormality_multi`), general $2$-stage asymptotic normality
   (`lago_asymptoticNormality_general`), full-rank $2$-stage asymptotic normality
   (`lago_asymptoticNormality`), and log-link asymptotic normality
   (`lago_asymptoticNormality_logLink`).

## Main declarations

* `Papers.arxiv_2307_06552.tendsto_measureReal_bahadur_lago_multi`,
  `Papers.arxiv_2307_06552.lago_asymptoticNormality_general_multi`,
  `Papers.arxiv_2307_06552.lago_asymptoticNormality_multi`: $K$-stage Bahadur linearization and
  asymptotic normality with sandwich covariance `lagoSandwichCov`.
* `Papers.arxiv_2307_06552.lago_asymptoticNormality_general`,
  `Papers.arxiv_2307_06552.lago_asymptoticNormality`,
  `Papers.arxiv_2307_06552.lago_asymptoticNormality_logLink`: $2$-stage general, full-rank, and
  log-link asymptotic normality with sandwich covariance `lagoSandwichCov2`.

## Source correspondence

From `main.tex` (`arXiv:2307.06552v1`):

* Section `\ref{GLM}`, Theorem `\ref{AN_thm}`, eq. `(\ref{variance_main_body})`:
  `lago_asymptoticNormality_general`, `lago_asymptoticNormality`.
* Appendix `\ref{an_appendix_generallink}`, eqs. `(\ref{ubeta*forderivation})`--
  `(\ref{U1+U22 general link})`: `tendsto_measureReal_bahadur_lago_multi`.
* Appendix `\ref{an_appendix_log_link}`, eqs. `(\ref{aympstotic_normality})`--
  `(\ref{nominator_variance})`: `lago_asymptoticNormality_logLink`.
* Appendix `\ref{K>2}`, Theorem `\ref{K>2 thm}` (asymptotic normality part):
  `lago_asymptoticNormality_general_multi`, `lago_asymptoticNormality_multi`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2307_06552

/-! ### 0. Shared Two-Stage Reduction and Error-Moment Helpers -/

section Helpers

private lemma integral_error_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : Ω → ℝ} {ν : Measure ℝ} (he : Measurable e) (hMap : P.map e = ν) {φ : ℝ → ℝ} (hφ :
    Continuous φ) : ∫ ω, φ (e ω) ∂P = ∫ x, φ x ∂ν := by
  rw [← hMap, integral_map he.aemeasurable hφ.aestronglyMeasurable]

private lemma integral_error_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : Ω → ℝ} {ν : Measure ℝ} (he : Measurable e) (hMap : P.map e = ν) : ∫ ω, e ω ∂P = ∫ x, x ∂ν
    :=
  integral_error_comp he hMap continuous_id

private lemma condIndep_err_of_outcomes {κ : Type*} {Ω : κ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n,
    IsProbabilityMeasure (P n)] {K p q : ℕ} {J : Fin K → ℕ} {h : ℝ → ℝ} (hh : Continuous h) (βStar :
    EuclideanSpace ℝ (ParamIdx p q)) (N : κ → (k : Fin K) → Fin (J k) → ℕ) (z : (k : Fin K) → Fin (J
    k) → EuclideanSpace ℝ (Fin q)) (X_rec : ∀ n (k : Fin K), Ω n → Fin (J k) → EuclideanSpace ℝ (Fin
    p)) (hX_meas : ∀ n k, Measurable (X_rec n k)) (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ
    (Fin p) → EuclideanSpace ℝ (Fin p)) (hhAdh_cont : ∀ k j, Continuous (hAdh k j)) (ε : ∀ n (k :
    Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ) (Y : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n
    k j) → Ω n → ℝ) (hε_meas : ∀ n k j i, Measurable (ε n k j i)) (hY_eq : ∀ n k j i ω, Y n k j i ω
    = glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω) (hCI : ∀ n (k : Fin K),
    CondIndep ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap (X_rec
    n k)) (MeasurableSpace.comap (fun ω (m : Fin k) ↦ ((fun j ↦ hAdh (finCastPred k m) j (X_rec n
    (finCastPred k m) ω j)), fun r : Σ j : Fin (J (finCastPred k m)), Fin (N n (finCastPred k m) j)
    ↦ Y n (finCastPred k m) r.1 r.2 ω)) inferInstance) (MeasurableSpace.comap (fun ω ↦ ((fun j ↦
    hAdh k j (X_rec n k ω j)), fun r : Σ j : Fin (J k), Fin (N n k j) ↦ Y n k r.1 r.2 ω))
    inferInstance) (hX_meas n k).comap_le (P n)) : ∀ n (k : Fin K), CondIndep ((inferInstance :
    MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap (X_rec n k))
    (MeasurableSpace.comap (fun ω (m : Fin k) ↦ ((fun j ↦ hAdh (finCastPred k m) j (X_rec n
    (finCastPred k m) ω j)), fun r : Σ j : Fin (J (finCastPred k m)), Fin (N n (finCastPred k m) j)
    ↦ ε n (finCastPred k m) r.1 r.2 ω)) inferInstance) (MeasurableSpace.comap (fun ω (r : Σ j : Fin
    (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) inferInstance) (hX_meas n k).comap_le (P n) :=
  fun n k ↦ condIndep_glm_errors_of_outcomes hh βStar (N n) z (X_rec n) (hX_meas n) hAdh
    hhAdh_cont (ε n) (Y n) (hε_meas n) (hY_eq n) k (hCI n k)

private def twoStageJ (J₁ J₂ : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => J₁
  | ⟨1, _⟩ => J₂

private def twoStageCenter {α : Type*} {J₁ J₂ : ℕ} (f₁ : Fin J₁ → α) (f₂ : Fin J₂ → α) :
    (k : Fin 2) → Fin (twoStageJ J₁ J₂ k) → α
  | ⟨0, _⟩ => f₁
  | ⟨1, _⟩ => f₂

private def twoStageX {Ω : Type*} {p J₁ J₂ : ℕ}
    (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (X₂ : Ω → Fin J₂ → EuclideanSpace ℝ (Fin p)) :
    (k : Fin 2) → Ω → Fin (twoStageJ J₁ J₂ k) → EuclideanSpace ℝ (Fin p)
  | ⟨0, _⟩ => fun _ ↦ x₁
  | ⟨1, _⟩ => X₂

private lemma twoStageX_meas {Ω : Type*} [MeasurableSpace Ω] {p J₁ J₂ : ℕ}
    (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) {X₂ : Ω → Fin J₂ → EuclideanSpace ℝ (Fin p)}
    (hX₂_meas : Measurable X₂) : ∀ k : Fin 2, Measurable (twoStageX x₁ X₂ k)
  | ⟨0, _⟩ => measurable_const
  | ⟨1, _⟩ => hX₂_meas

private def twoStageObs {Ω : Type*} {J₁ J₂ : ℕ} {N₁ : Fin J₁ → ℕ} {N₂ : Fin J₂ → ℕ}
    (f₁ : ∀ j : Fin J₁, Fin (N₁ j) → Ω → ℝ) (f₂ : ∀ j : Fin J₂, Fin (N₂ j) → Ω → ℝ) :
    ∀ (k : Fin 2) (j : Fin (twoStageJ J₁ J₂ k)), Fin (twoStageCenter N₁ N₂ k j) → Ω → ℝ
  | ⟨0, _⟩ => f₁
  | ⟨1, _⟩ => f₂

private lemma twoStage_totalSampleSize (J₁ J₂ : ℕ) (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ) :
    totalSampleSize (twoStageJ J₁ J₂) (twoStageCenter n₁ n₂) = totalSampleSize2 J₁ J₂ n₁ n₂ := by
  simp only [totalSampleSize_def, totalSampleSize2_def, Fin.sum_univ_two]; rfl

private lemma twoStage_isProb {J₁ J₂ : ℕ} {ν₁ : Fin J₁ → Measure ℝ} {ν₂ : Fin J₂ → Measure ℝ}
    [∀ j, IsProbabilityMeasure (ν₁ j)] [∀ j, IsProbabilityMeasure (ν₂ j)] :
    ∀ (k : Fin 2) (j : Fin (twoStageJ J₁ J₂ k)),
      IsProbabilityMeasure (twoStageCenter ν₁ ν₂ k j)
  | ⟨0, _⟩, j => ‹∀ j, IsProbabilityMeasure (ν₁ j)› j
  | ⟨1, _⟩, j => ‹∀ j, IsProbabilityMeasure (ν₂ j)› j

private lemma twoStage_ratio {κ : Type*} {l : Filter κ} {J₁ J₂ : ℕ}
    (N₁ : κ → Fin J₁ → ℕ) (N₂ : κ → Fin J₂ → ℕ) (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (hR₁ : ∀ j, Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      l (𝓝 (α₁ j)))
    (hR₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      l (𝓝 (α₂ j))) :
    ∀ (k : Fin 2) (j : Fin (twoStageJ J₁ J₂ k)),
      Tendsto (fun n ↦ ((twoStageCenter (N₁ n) (N₂ n) k j : ℕ) : ℝ) /
        (totalSampleSize (twoStageJ J₁ J₂) (twoStageCenter (N₁ n) (N₂ n)) : ℝ))
        l (𝓝 (twoStageCenter α₁ α₂ k j)) := by
  intro k j
  fin_cases k
  · simpa only [twoStage_totalSampleSize, twoStageCenter] using hR₁ j
  · simpa only [twoStage_totalSampleSize, twoStageCenter] using hR₂ j

private lemma twoStage_xLim_conv {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {l : Filter κ} {p J₁ J₂ : ℕ} (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p))
    (x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p)) (X₂ : ∀ n, Ω n → Fin J₂ → EuclideanSpace ℝ (Fin p))
    (hX₂_conv : ∀ j δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X₂ n ω j) (x₂ j)})
      l (𝓝 0)) : ∀ (k : Fin 2) (j : Fin (twoStageJ J₁ J₂ k)) δ, 0 < δ → Tendsto (fun n ↦
      (P n).real {ω | δ ≤ dist (twoStageX x₁ (X₂ n) k ω j) (twoStageCenter x₁ x₂ k j)}) l (𝓝 0)
  | ⟨0, _⟩, j, δ, hδ => by
    have hE : ∀ n, {ω : Ω n | δ ≤ dist (x₁ j) (x₁ j)} = ∅ := fun _ ↦ by ext _; simp [hδ]
    change Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (x₁ j) (x₁ j)}) l (𝓝 0)
    simp_rw [hE, measureReal_empty]; exact tendsto_const_nhds
  | ⟨1, _⟩, j, δ, hδ => hX₂_conv j δ hδ

private lemma twoStage_lagoInfoJ_eq {p q J₁ J₂ : ℕ} (h : ℝ → ℝ) (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (hAdh₂ : Fin J₂ →
    EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p))
    (x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p)) (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ →
    EuclideanSpace ℝ (Fin q)) (βStar : EuclideanSpace ℝ (ParamIdx p q)) : lagoInfoJ h (twoStageJ J₁
    J₂) (twoStageCenter α₁ α₂) (fun k j ↦ twoStageCenter hAdh₁ hAdh₂ k j (twoStageCenter x₁ x₂ k j))
    (twoStageCenter z₁ z₂) βStar = lagoInfoJ2 h J₁ J₂ α₁ α₂ (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂
    j (x₂ j)) z₁ z₂ βStar := by
  simp only [lagoInfoJ_def, lagoInfoJ2_def, Fin.sum_univ_two]; rfl

private lemma twoStage_lagoSandwichCov_eq {p q J₁ J₂ : ℕ} (h : ℝ → ℝ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ) (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ) (hAdh₁ : Fin J₁ →
    EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p)
    → EuclideanSpace ℝ (Fin p)) (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (x₂ : Fin J₂ →
    EuclideanSpace ℝ (Fin p)) (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace
    ℝ (Fin q)) (βStar : EuclideanSpace ℝ (ParamIdx p q)) : lagoSandwichCov h (twoStageJ J₁ J₂)
    (twoStageCenter α₁ α₂) (twoStageCenter σSq₁ σSq₂) (fun k j ↦ twoStageCenter hAdh₁ hAdh₂ k j
    (twoStageCenter x₁ x₂ k j)) (twoStageCenter z₁ z₂) βStar = lagoSandwichCov2 h J₁ J₂ α₁ α₂ σSq₁
    σSq₂ (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar := by
  simp only [lagoSandwichCov_def, lagoSandwichCov2_def, lagoInfoJ_def, lagoInfoJ2_def,
    lagoMeatV_def, lagoMeatV2_def, Fin.sum_univ_two]; rfl

private lemma twoStage_condIndep {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p J₁ J₂ : ℕ} {N₁ : Fin J₁ → ℕ} {N₂ : Fin J₂ → ℕ} (x₁ :
    Fin J₁ → EuclideanSpace ℝ (Fin p)) (X₂ : Ω → Fin J₂ → EuclideanSpace ℝ (Fin p)) (hX₂_meas :
    Measurable X₂) (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (hAdh₂ :
    Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (Y₁ : ∀ j : Fin J₁, Fin (N₁ j) → Ω
    → ℝ) (Y₂ : ∀ j : Fin J₂, Fin (N₂ j) → Ω → ℝ) (hY₁_meas : ∀ j i, Measurable (Y₁ j i)) (hCI :
    CondIndep ((inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap X₂)
    (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)), fun r : Σ j : Fin J₁, Fin (N₁ j) ↦ Y₁
    r.1 r.2 ω)) inferInstance) (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₂ j (X₂ ω j)), fun r :
    Σ j : Fin J₂, Fin (N₂ j) ↦ Y₂ r.1 r.2 ω)) inferInstance) hX₂_meas.comap_le P) : ∀ k : Fin 2,
    CondIndep ((inferInstance : MeasurableSpace (Fin (twoStageJ J₁ J₂ k) → EuclideanSpace ℝ (Fin
    p))).comap (twoStageX x₁ X₂ k)) (MeasurableSpace.comap (fun ω (m : Fin k) ↦ ((fun j ↦
    twoStageCenter hAdh₁ hAdh₂ (finCastPred k m) j (twoStageX x₁ X₂ (finCastPred k m) ω j)), fun r :
    Σ j : Fin (twoStageJ J₁ J₂ (finCastPred k m)), Fin (twoStageCenter N₁ N₂ (finCastPred k m) j) ↦
    twoStageObs Y₁ Y₂ (finCastPred k m) r.1 r.2 ω)) inferInstance) (MeasurableSpace.comap (fun ω ↦
    ((fun j ↦ twoStageCenter hAdh₁ hAdh₂ k j (twoStageX x₁ X₂ k ω j)), fun r : Σ j : Fin (twoStageJ
    J₁ J₂ k), Fin (twoStageCenter N₁ N₂ k j) ↦ twoStageObs Y₁ Y₂ k r.1 r.2 ω)) inferInstance)
    (twoStageX_meas x₁ hX₂_meas k).comap_le P := by
  intro k; rcases k with ⟨_ | _ | k, isLt⟩
  · have hFBot : MeasurableSpace.comap (fun ω (m : Fin (⟨0, isLt⟩ : Fin 2)) ↦
        ((fun j ↦ twoStageCenter hAdh₁ hAdh₂ (finCastPred ⟨0, isLt⟩ m) j
            (twoStageX x₁ X₂ (finCastPred ⟨0, isLt⟩ m) ω j)),
          fun r : Σ j : Fin (twoStageJ J₁ J₂ (finCastPred ⟨0, isLt⟩ m)),
              Fin (twoStageCenter N₁ N₂ (finCastPred ⟨0, isLt⟩ m) j) ↦
            twoStageObs Y₁ Y₂ (finCastPred ⟨0, isLt⟩ m) r.1 r.2 ω)) inferInstance = ⊥ := by
      have hEq : (fun ω (m : Fin (⟨0, isLt⟩ : Fin 2)) ↦
          ((fun j ↦ twoStageCenter hAdh₁ hAdh₂ (finCastPred ⟨0, isLt⟩ m) j
              (twoStageX x₁ X₂ (finCastPred ⟨0, isLt⟩ m) ω j)),
            fun r : Σ j : Fin (twoStageJ J₁ J₂ (finCastPred ⟨0, isLt⟩ m)),
                Fin (twoStageCenter N₁ N₂ (finCastPred ⟨0, isLt⟩ m) j) ↦
              twoStageObs Y₁ Y₂ (finCastPred ⟨0, isLt⟩ m) r.1 r.2 ω)) =
          fun _ (m : Fin (⟨0, isLt⟩ : Fin 2)) ↦ Fin.elim0 m :=
        funext fun _ ↦ funext fun m ↦ Fin.elim0 m
      rw [hEq]; exact @MeasurableSpace.comap_const _ _ inferInstance
        fun m : Fin (⟨0, isLt⟩ : Fin 2) ↦ Fin.elim0 m
    have hGM : Measurable (fun ω ↦ ((fun j : Fin J₁ ↦ hAdh₁ j (x₁ j)),
        fun r : Σ j : Fin J₁, Fin (N₁ j) ↦ Y₁ r.1 r.2 ω)) :=
      measurable_const.prodMk (measurable_pi_iff.mpr fun r ↦ hY₁_meas r.1 r.2)
    change CondIndep _ _ _ _ P; rw [hFBot]
    exact TauCeti.Probability.condIndep_of_indicator_condExp_eq bot_le
      (measurable_const (a := x₁)).comap_le hGM.comap_le fun _ _ ↦ by rw [bot_sup_eq]
  · let T₀ := (Fin J₁ → EuclideanSpace ℝ (Fin p)) × ((Σ j : Fin J₁, Fin (N₁ j)) → ℝ)
    let T (m : Fin (⟨1, isLt⟩ : Fin 2)) :=
      (Fin (twoStageJ J₁ J₂ (finCastPred ⟨1, isLt⟩ m)) → EuclideanSpace ℝ (Fin p)) ×
      ((Σ j : Fin (twoStageJ J₁ J₂ (finCastPred ⟨1, isLt⟩ m)),
        Fin (twoStageCenter N₁ N₂ (finCastPred ⟨1, isLt⟩ m) j)) → ℝ)
    let φ : T₀ → ∀ m, T m := fun q m ↦ match m with
      | ⟨0, _⟩ => q | ⟨j + 1, hj⟩ => False.elim (Nat.not_lt_zero j (Nat.succ_lt_succ_iff.mp hj))
    let f₁ := fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)), fun r : Σ j : Fin J₁, Fin (N₁ j) ↦ Y₁ r.1 r.2 ω)
    let fP := fun ω (m : Fin (⟨1, isLt⟩ : Fin 2)) ↦
      ((fun j ↦ twoStageCenter hAdh₁ hAdh₂ (finCastPred ⟨1, isLt⟩ m) j
          (twoStageX x₁ X₂ (finCastPred ⟨1, isLt⟩ m) ω j)),
        fun r : Σ j : Fin (twoStageJ J₁ J₂ (finCastPred ⟨1, isLt⟩ m)),
            Fin (twoStageCenter N₁ N₂ (finCastPred ⟨1, isLt⟩ m) j) ↦
          twoStageObs Y₁ Y₂ (finCastPred ⟨1, isLt⟩ m) r.1 r.2 ω)
    have hφ : Measurable φ := measurable_pi_iff.mpr fun m ↦ by
      rcases m with ⟨_ | j, hj⟩
      · exact measurable_id
      · exact False.elim (Nat.not_lt_zero j (Nat.succ_lt_succ_iff.mp hj))
    have h1 : fP = φ ∘ f₁ := by
      ext ω m <;> rcases m with ⟨_ | j, hj⟩ <;>
        first | rfl | exact False.elim (Nat.not_lt_zero j (Nat.succ_lt_succ_iff.mp hj))
    have hComap : MeasurableSpace.comap fP inferInstance =
        MeasurableSpace.comap f₁ inferInstance := le_antisymm
      (by rw [h1, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono hφ.comap_le)
      (by change MeasurableSpace.comap ((fun q : ∀ m, T m ↦ q ⟨0, Nat.zero_lt_one⟩) ∘ fP)
            inferInstance ≤ _; rw [← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono
            (measurable_pi_apply (⟨0, Nat.zero_lt_one⟩ : Fin (⟨1, isLt⟩ : Fin 2))).comap_le)
    change CondIndep _ (MeasurableSpace.comap fP inferInstance) _ _ P; rw [hComap]; exact hCI
  · exact False.elim (by omega)

private lemma twoStage_condLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p J₁ J₂ : ℕ} {N₁ : Fin J₁ → ℕ} {N₂ : Fin J₂ → ℕ} (x₁ : Fin J₁ →
    EuclideanSpace ℝ (Fin p)) (X₂ : Ω → Fin J₂ → EuclideanSpace ℝ (Fin p)) (ε₁ : ∀ j : Fin J₁, Fin
    (N₁ j) → Ω → ℝ) (ε₂ : ∀ j : Fin J₂, Fin (N₂ j) → Ω → ℝ) (hε₁_meas : ∀ j i, Measurable (ε₁ j i))
    (ν₁ : Fin J₁ → Measure ℝ) (ν₂ : Fin J₂ → Measure ℝ) (hCondLaw₁ : ∀ s : Set ((Σ j : Fin J₁, Fin
    (N₁ j)) → ℝ), MeasurableSet s → P.real ((fun ω (r : Σ j : Fin J₁, Fin (N₁ j)) ↦ ε₁ r.1 r.2 ω)
    ⁻¹' s) = (Measure.pi (fun r : Σ j : Fin J₁, Fin (N₁ j) ↦ ν₁ r.1)).real s) (hCondLaw₂ : ∀ s : Set
    ((Σ j : Fin J₂, Fin (N₂ j)) → ℝ), MeasurableSet s → P[s.indicator (fun _ ↦ (1 : ℝ)) ∘ (fun ω (r
    : Σ j : Fin J₂, Fin (N₂ j)) ↦ ε₂ r.1 r.2 ω) | (inferInstance : MeasurableSpace (Fin J₂ →
    EuclideanSpace ℝ (Fin p))).comap X₂] =ᵐ[P] fun _ ↦ (Measure.pi (fun r : Σ j : Fin J₂, Fin (N₂ j)
    ↦ ν₂ r.1)).real s) : ∀ (k : Fin 2) (s : Set ((Σ j : Fin (twoStageJ J₁ J₂ k), Fin (twoStageCenter
    N₁ N₂ k j)) → ℝ)), MeasurableSet s → P[s.indicator (fun _ ↦ (1 : ℝ)) ∘ (fun ω (r : Σ j : Fin
    (twoStageJ J₁ J₂ k), Fin (twoStageCenter N₁ N₂ k j)) ↦ twoStageObs ε₁ ε₂ k r.1 r.2 ω) |
    (inferInstance : MeasurableSpace (Fin (twoStageJ J₁ J₂ k) → EuclideanSpace ℝ (Fin p))).comap
    (twoStageX x₁ X₂ k)] =ᵐ[P] fun _ ↦ (Measure.pi (fun r : Σ j : Fin (twoStageJ J₁ J₂ k), Fin
    (twoStageCenter N₁ N₂ k j) ↦ twoStageCenter ν₁ ν₂ k r.1)).real s := by
  intro k s hs; rcases k with ⟨_ | _ | k, hk⟩
  · have hBot : (inferInstance : MeasurableSpace (Fin (twoStageJ J₁ J₂ ⟨0, hk⟩) →
        EuclideanSpace ℝ (Fin p))).comap (twoStageX x₁ X₂ ⟨0, hk⟩) = ⊥ :=
      @MeasurableSpace.comap_const _ _ inferInstance x₁
    rw [hBot, condExp_bot _]; refine Filter.EventuallyEq.of_eq ?_; ext ω
    have hS : MeasurableSet (s : Set ((Σ j : Fin J₁, Fin (N₁ j)) → ℝ)) := hs
    have hInd : s.indicator (fun _ ↦ (1 : ℝ)) ∘ (fun ω' (r : Σ j : Fin (twoStageJ J₁ J₂ ⟨0, hk⟩),
        Fin (twoStageCenter N₁ N₂ ⟨0, hk⟩ j)) ↦ twoStageObs ε₁ ε₂ ⟨0, hk⟩ r.1 r.2 ω') =
        ((fun ω' (r : Σ j : Fin J₁, Fin (N₁ j)) ↦ ε₁ r.1 r.2 ω') ⁻¹' s).indicator
          (fun _ ↦ (1 : ℝ)) := rfl
    erw [hInd, integral_indicator ((measurable_pi_iff.mpr fun r ↦ hε₁_meas r.1 r.2) hS),
      setIntegral_const, smul_eq_mul, mul_one]; exact hCondLaw₁ s hS
  · exact hCondLaw₂ s hs
  · exact False.elim (by omega)

end Helpers

/-! ### 1. Bahadur Representation and Main Asymptotic Normality Theorems -/

section AsymptoticNormalityMain

private lemma bahadur_U_star_tight
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure
    (P n)] {K p q : ℕ} {J : Fin K → ℕ} {h : ℝ → ℝ} (βStar : EuclideanSpace ℝ (ParamIdx p q)) (N : ℕ
    → (k : Fin K) → Fin (J k) → ℕ) (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q)) (aLim :
    (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p)) (ε : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N
    n k j) → Ω n → ℝ) (hε_meas : ∀ n k j i, Measurable (ε n k j i)) (ν_center : (k : Fin K) → Fin (J
    k) → Measure ℝ) (hν_mean : ∀ k j, ∫ e, e ∂(ν_center k j) = 0) {C_err : ℝ}
    (hε_bdd : ∀ n k j i ω, |ε n k j i ω| ≤ C_err) (hIndep : ∀ n, iIndepFun (fun idx : Σ k : Fin K,
      Σ j : Fin (J k), Fin (N n k j) ↦ ε n idx.1 idx.2.1 idx.2.2) (P n) ∧ ∀ k j i,
      Measure.map (ε n k j i) (P n) = ν_center k j) {r : ℝ} (hr : 0 < r) :
    let C_score_max : ℝ := Finset.univ.fold max 0
      (fun kj : Σ k : Fin K, Fin (J k) ↦ ‖glmScoreFactor h (aLim kj.1 kj.2) (z kj.1 kj.2) βStar‖)
    let M_bound : ℝ := max C_err 0 * C_score_max
    let R : ℝ := 2 * (M_bound + 1) / Real.sqrt r
    let U_star : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q) := fun n ω ↦
      (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
        ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
          ε n k j i ω • glmScoreFactor h (aLim k j) (z k j) βStar
    ∀ n, (P n).real {ω | R ≤ ‖U_star n ω‖} ≤ r / 4 := by
  intro C_score_max M_bound R U_star n
  have hScore_le : ∀ k j, ‖glmScoreFactor h (aLim k j) (z k j) βStar‖ ≤ C_score_max := fun k j ↦
    (Finset.le_fold_max _).mpr (Or.inr ⟨⟨k, j⟩, Finset.mem_univ _, le_rfl⟩)
  have hC_score_nn : 0 ≤ C_score_max := by
    rcases isEmpty_or_nonempty (Σ k : Fin K, Fin (J k)) with hE | ⟨⟨k₀, j₀⟩⟩
    · simp [C_score_max]
    · exact (norm_nonneg _).trans (hScore_le k₀ j₀)
  have hM_nn : 0 ≤ M_bound := mul_nonneg (le_max_right _ _) hC_score_nn
  have hR_pos : 0 < R := by positivity
  let Idx := Σ k : Fin K, Σ j : Fin (J k), Fin (N n k j)
  let c : ℝ := (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹
  let f : Idx → Ω n → EuclideanSpace ℝ (ParamIdx p q) := fun idx ω ↦
    c • (ε n idx.1 idx.2.1 idx.2.2 ω •
      glmScoreFactor h (aLim idx.1 idx.2.1) (z idx.1 idx.2.1) βStar)
  have hUeq : ∀ ω, U_star n ω = ∑ idx : Idx, f idx ω := fun ω ↦ by
    dsimp [U_star, f]; rw [Finset.smul_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.smul_sum, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.smul_sum
  have hf_bdd_pt : ∀ idx ω, ‖f idx ω‖ ≤ |c| * M_bound := fun idx ω ↦ by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul ((hε_bdd n _ _ _ ω).trans (le_max_left _ _))
      (hScore_le _ _) (norm_nonneg _) (le_max_right _ _)) (abs_nonneg _)
  have hf_mem : ∀ idx, MemLp (f idx) 2 (P n) := fun idx ↦ MemLp.of_bound
    ((((hε_meas n idx.1 idx.2.1 idx.2.2).smul_const _).const_smul c).aestronglyMeasurable)
    (|c| * M_bound) (ae_of_all _ (hf_bdd_pt idx))
  have hf_mean : ∀ idx, ∫ ω, f idx ω ∂(P n) = 0 := fun idx ↦ by
    have h0 : ∫ ω, ε n idx.1 idx.2.1 idx.2.2 ω ∂(P n) = 0 :=
      (integral_error_id (hε_meas n idx.1 idx.2.1 idx.2.2)
        ((hIndep n).2 idx.1 idx.2.1 idx.2.2)).trans (hν_mean idx.1 idx.2.1)
    change ∫ ω, c • (ε n idx.1 idx.2.1 idx.2.2 ω • _) ∂(P n) = 0
    rw [integral_smul, integral_smul_const, h0, zero_smul, smul_zero]
  have hf_indep : iIndepFun f (P n) := (hIndep n).1.comp
    (fun idx e ↦ c • (e • glmScoreFactor h (aLim idx.1 idx.2.1) (z idx.1 idx.2.1) βStar))
    fun _ ↦ (measurable_id.smul_const _).const_smul c
  have hUMem : MemLp (U_star n) 2 (P n) :=
    (memLp_finsetSum' Finset.univ fun idx _ ↦ hf_mem idx).ae_eq
      (ae_of_all _ fun ω ↦ by rw [Finset.sum_apply, hUeq ω])
  have hVar_le : ∫ ω, ‖U_star n ω‖ ^ 2 ∂(P n) ≤ M_bound ^ 2 := by
    simp_rw [hUeq]; rw [TauCeti.integral_norm_sum_sq_of_pairwise_indepFun
      (fun idx _ ↦ hf_mem idx) (fun idx _ ↦ hf_mean idx) fun _ _ _ _ hij ↦ hf_indep.indepFun hij]
    calc ∑ idx : Idx, ∫ ω, ‖f idx ω‖ ^ 2 ∂(P n)
        ≤ ∑ _ : Idx, (c ^ 2 * M_bound ^ 2) := Finset.sum_le_sum fun idx _ ↦
          (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const _)
            (ae_of_all _ fun ω ↦ (pow_le_pow_left₀ (norm_nonneg _) (hf_bdd_pt idx ω) 2).trans_eq
              (by rw [mul_pow, sq_abs]))).trans_eq (by simp)
      _ = (totalSampleSize J (N n) : ℝ) * c ^ 2 * M_bound ^ 2 := by
          simp [Idx, totalSampleSize_def, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ 1 * M_bound ^ 2 := mul_le_mul_of_nonneg_right (by
          rcases Nat.eq_zero_or_pos (totalSampleSize J (N n)) with h0 | hpos
          · simp [h0]
          · have hposR : (0 : ℝ) < totalSampleSize J (N n) := Nat.cast_pos.mpr hpos
            simp only [c, inv_pow, Real.sq_sqrt hposR.le]; rw [mul_inv_cancel₀ hposR.ne'])
          (sq_nonneg M_bound)
      _ = M_bound ^ 2 := one_mul _
  have hRealCheb : (P n).real {ω | R ≤ ‖U_star n ω‖} ≤ (∫ ω, ‖U_star n ω‖ ^ 2 ∂(P n)) / R ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (TauCeti.meas_ge_le_integral_norm_sq_div_sq
      ((memLp_two_iff_integrable_sq_norm hUMem.aestronglyMeasurable).mp hUMem) hR_pos)
  have hR_bound : M_bound ^ 2 / R ^ 2 ≤ r / 4 := by
    have hM1 : M_bound ≤ M_bound + 1 := by linarith
    have hM1_ne : M_bound + 1 ≠ 0 := by positivity
    calc M_bound ^ 2 / R ^ 2
        ≤ (M_bound + 1) ^ 2 / R ^ 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hM_nn hM1 2) (sq_nonneg R)
      _ = r / 4 := by
          dsimp [R]; rw [div_pow, Real.sq_sqrt hr.le]; field_simp [hM1_ne, hr.ne']; ring
  exact hRealCheb.trans ((div_le_div_of_nonneg_right hVar_le (sq_nonneg R)).trans hR_bound)

private lemma bddAbove_lagoEstDeriv_ball {K p q : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (J : Fin K → ℕ) (n_jk : (k : Fin K) → Fin (J k) → ℕ) (a aLim : (k : Fin K) → Fin (J k) →
    EuclideanSpace ℝ (Fin p)) (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q)) (Y : (k : Fin
    K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ) (α : (k : Fin K) → Fin (J k) → ℝ) (βStar :
    EuclideanSpace ℝ (ParamIdx p q)) : BddAbove ((fun β : Metric.closedBall βStar 1 ↦ ‖matToEuclid
    (-lagoEstDeriv h J n_jk a z Y β.1) - matToEuclid (lagoLimitNegDeriv h J α aLim z βStar β.1)‖) ''
    Set.univ) := by
  refine (isCompact_iff_isCompact_univ.mp (isCompact_closedBall βStar 1)).bddAbove_image ?_
  refine Continuous.continuousOn (Continuous.norm ((continuous_matToEuclid.comp ?_).sub
    (continuous_matToEuclid.comp ((continuous_lagoLimitNegDeriv hh J α aLim z βStar).comp
      continuous_subtype_val))))
  refine continuous_pi_iff.mpr fun r' ↦ continuous_pi_iff.mpr fun c ↦ ?_
  simp only [lagoEstDeriv_def, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.sub_apply, smul_eq_mul]
  refine Continuous.neg (Continuous.const_mul (continuous_finsetSum Finset.univ fun k _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_finsetSum Finset.univ fun i _ ↦ ?_) _)
  have hη : Continuous (fun β : Metric.closedBall βStar 1 ↦ ⟪designVec (a k j) (z k j), β.1⟫_ℝ) :=
    continuous_const.inner continuous_subtype_val
  have h1 : Continuous (fun β : Metric.closedBall βStar 1 ↦
      (Y k j i - h ⟪designVec (a k j) (z k j), β.1⟫_ℝ) *
        deriv (deriv h) ⟪designVec (a k j) (z k j), β.1⟫_ℝ *
        outerProd (designVec (a k j) (z k j)) r' c) :=
    ((continuous_const.sub ((hh.of_le one_le_two).continuous.comp hη)).mul
      ((hh.deriv' (n := 1)).continuous_deriv_one.comp hη)).mul continuous_const
  have h2 : Continuous (fun β : Metric.closedBall βStar 1 ↦
      outerProd (glmScoreFactor h (a k j) (z k j) β.1) r' c) :=
    (((continuous_apply c).comp ((continuous_apply r').comp continuous_outerProd)).comp
      (((hh.of_le one_le_two).continuous_deriv_one.comp hη).smul continuous_const))
  exact h1.sub h2

/-- **Bahadur linear representation in probability for $K$-stage LAGO estimators**: under $C^2$
inverse link `h`, compact parameter set `B`, unique zero `βStar` of `u_K^{(g)}` on `B`, positive
definite sensitivity matrix `J_K(β*)`, and outcome-level conditional independence
(Assumption `\ref{k>3_main_assum_1_1}`), `√n • (βHat n - βStar)` admits the uniform Bahadur
expansion `J_K(β*)⁻¹ U_star n + o_P(1)` where `U_star n` is the limiting-design normalized score. -/
theorem tendsto_measureReal_bahadur_lago_multi
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)] {P : ∀ n, Measure
    (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {K p q : ℕ} {J : Fin K → ℕ} {h : ℝ → ℝ} (hh : ContDiff
    ℝ 2 h) {B : Set (EuclideanSpace ℝ (ParamIdx p q))} (hB : IsCompact B) (βStar : EuclideanSpace ℝ
    (ParamIdx p q)) (N : ℕ → (k : Fin K) → Fin (J k) → ℕ) (htot : Tendsto (fun n ↦ (totalSampleSize
    J (N n) : ℝ)) atTop atTop) (α : (k : Fin K) → Fin (J k) → ℝ) (hα_pos : ∀ k j, 0 < α k j) (hRatio
    : ∀ k j, Tendsto (fun n ↦ (N n k j : ℝ) / (totalSampleSize J (N n) : ℝ)) atTop (𝓝 (α k j))) (z :
    (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q)) (X_rec : ∀ n (k : Fin K), Ω n → (Fin (J k) →
    EuclideanSpace ℝ (Fin p))) (hX_meas : ∀ n k, Measurable (X_rec n k)) (hAdh : (k : Fin K) → Fin
    (J k) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (hhAdh_cont : ∀ k j, Continuous
    (hAdh k j)) (xLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p)) (hX_conv : ∀ k j δ, 0 <
    δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X_rec n k ω j) (xLim k j)}) atTop (𝓝 0)) (ε : ∀ n
    (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ) (hε_meas : ∀ n k j i, Measurable (ε n k j
    i)) (ν_center : (k : Fin K) → Fin (J k) → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν_center k
    j)] (hν_mean : ∀ k j, ∫ e, e ∂(ν_center k j) = 0) {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j i
    ω| ≤ C_err) (Y : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ) (hY_eq : ∀ n k j i ω,
    Y n k j i ω = glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω) (hCI : ∀ n (k :
    Fin K), CondIndep ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin
    p))).comap (X_rec n k)) (MeasurableSpace.comap (fun ω (m : Fin k) ↦ ((fun j ↦ hAdh (finCastPred
    k m) j (X_rec n (finCastPred k m) ω j)), fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N n
    (finCastPred k m) j)) ↦ Y n (finCastPred k m) r.1 r.2 ω)) inferInstance) (MeasurableSpace.comap
    (fun ω ↦ ((fun j ↦ hAdh k j (X_rec n k ω j)), fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦ Y n k
    r.1 r.2 ω)) inferInstance) (hX_meas n k).comap_le (P n)) (hCondLaw : ∀ n (k : Fin K) (s : Set
    ((Σ j : Fin (J k), Fin (N n k j)) → ℝ)), MeasurableSet s → (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
    (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) | (inferInstance :
    MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap (X_rec n k)] =ᵐ[P n] fun _ ↦
    (Measure.pi (fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦ ν_center k r.1)).real s) (hUniq : ∀ β ∈
    B, β ≠ βStar → lagoLimitEq h J α (fun k j ↦ hAdh k j (xLim k j)) z βStar β ≠ 0) (hJ_posDef :
    (lagoInfoJ h J α (fun k j ↦ hAdh k j (xLim k j)) z βStar).PosDef) (βHat : ∀ n, Ω n →
    EuclideanSpace ℝ (ParamIdx p q)) (hβHat_mem : ∀ n ω, βHat n ω ∈ B) (hβHat_root : ∀ n ω,
    lagoEstEq h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z (fun k j i ↦ Y n k j i ω) (βHat n ω)
    = 0) :
    let aLim := fun k j ↦ hAdh k j (xLim k j)
    let JMat := lagoInfoJ h J α aLim z βStar
    let U_star : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q) := fun n ω ↦
      (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
        ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
          ε n k j i ω • glmScoreFactor h (aLim k j) (z k j) βStar
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real
      {ω | δ ≤ ‖Real.sqrt (totalSampleSize J (N n) : ℝ) • (βHat n ω - βStar) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) JMat⁻¹ (U_star n ω)‖}) atTop (𝓝 0) := by
  intro aLim JMat U_star δ hδ
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hCI_err := condIndep_err_of_outcomes hh1.continuous βStar N z X_rec hX_meas hAdh
    hhAdh_cont ε Y hε_meas hY_eq hCI
  have hCons := lago_consistency_general_multi hh1 hB βStar N htot α hα_pos hRatio z
    X_rec hX_meas hAdh hhAdh_cont xLim hX_conv ε hε_meas ν_center hν_mean hε_bdd
    Y hY_eq hCI hCondLaw hUniq βHat hβHat_mem hβHat_root
  let T₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) JMat
  let T₀Inv := Matrix.toEuclideanCLM (𝕜 := ℝ) JMat⁻¹
  have hT_inv : ∀ v, T₀Inv (T₀ v) = v := fun v ↦ by
    have hJ_mul : JMat⁻¹ * JMat = 1 :=
      Matrix.nonsing_inv_mul JMat ((Matrix.isUnit_iff_isUnit_det JMat).mp hJ_posDef.isUnit)
    have heq : T₀Inv (T₀ v) = Matrix.toEuclideanCLM (𝕜 := ℝ) (JMat⁻¹ * JMat) v := by
      ext r; simp [T₀, T₀Inv, Matrix.mulVec_mulVec]
    rw [heq, hJ_mul]; ext r; simp
  let C : ℝ := max ‖T₀Inv‖ 1
  have hC_pos : 0 < C := by positivity
  have hC_op : ‖T₀Inv‖ ≤ C := le_max_left _ _
  rw [Metric.tendsto_nhds]; intro r hr
  have hTotPosEv : ∀ᶠ n in atTop, 0 < totalSampleSize J (N n) :=
    (htot.eventually_ge_atTop 1).mono fun n hn ↦ Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one hn)
  have hIndep := fun n ↦ iIndepFun_all_errors J (N n) (X_rec n) (hX_meas n)
    (fun k x j ↦ hAdh k j (x j))
    (fun k ↦ measurable_pi_iff.mpr fun j ↦ (hhAdh_cont k j).measurable.comp (measurable_pi_apply j))
    (ε n) (hε_meas n) ν_center (hCI_err n) (hCondLaw n)
  let C_score_max : ℝ := Finset.univ.fold max 0
    (fun kj : Σ k : Fin K, Fin (J k) ↦ ‖glmScoreFactor h (aLim kj.1 kj.2) (z kj.1 kj.2) βStar‖)
  let R : ℝ := 2 * (max C_err 0 * C_score_max + 1) / Real.sqrt r
  have hR_nn : 0 ≤ R := by
    have hC_score_nn : 0 ≤ C_score_max := by
      rcases isEmpty_or_nonempty (Σ k : Fin K, Fin (J k)) with hE | ⟨⟨k₀, j₀⟩⟩
      · simp [C_score_max]
      · exact (norm_nonneg _).trans
          ((Finset.le_fold_max _).mpr (Or.inr ⟨⟨k₀, j₀⟩, Finset.mem_univ _, le_rfl⟩))
    positivity
  have hTight := bahadur_U_star_tight (h := h) βStar N z aLim ε hε_meas ν_center hν_mean
    hε_bdd hIndep hr
  let δ_drift : ℝ := δ / (2 * C)
  have hDriftEv : ∀ᶠ n in atTop, (P n).real {ω | δ_drift ≤
      ‖(Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
        ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
          ε n k j i ω • (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
            glmScoreFactor h (aLim k j) (z k j) βStar)‖} < r / 4 :=
    (Metric.tendsto_nhds.mp (tendsto_measureReal_scoreDrift_ge hh1 βStar N z X_rec hX_meas hAdh
      hhAdh_cont xLim hX_conv ε hε_meas ν_center hν_mean hε_bdd hCI_err hCondLaw δ_drift
      (by positivity)) (r / 4) (by positivity)).mono fun n hn ↦ by
      simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg, aLim] using hn
  let η : ℝ := min ((2 * C)⁻¹) (δ / (4 * C ^ 2 * (R + δ_drift + 1)))
  have hη_pos : 0 < η := by positivity
  let M_param : ℕ := Fintype.card (ParamIdx p q)
  have hM_param_pos : 0 < M_param := Fintype.card_pos
  obtain ⟨δ_beta, hδ_beta_pos, hBallCont⟩ := Metric.continuousAt_iff.mp
    (continuous_matToEuclid.continuousAt.comp
      (continuous_lagoLimitNegDeriv hh J α aLim z βStar).continuousAt)
    (η / (2 * (M_param : ℝ))) (by positivity)
  let δ_beta' : ℝ := min δ_beta 1
  have hConsEv : ∀ᶠ n in atTop, (P n).real {ω | δ_beta' ≤ dist (βHat n ω) βStar} < r / 4 :=
    (Metric.tendsto_nhds.mp (hCons δ_beta' (lt_min hδ_beta_pos zero_lt_one))
      (r / 4) (by positivity)).mono fun n hn ↦ by
      simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hn
  have hDerivEv : ∀ᶠ n in atTop, (P n).real
      {ω | η / (2 * (M_param : ℝ)) ≤ sSup ((fun β : Metric.closedBall βStar 1 ↦
        ‖matToEuclid (-lagoEstDeriv h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
          (fun k j i ↦ Y n k j i ω) β.1) -
        matToEuclid (lagoLimitNegDeriv h J α aLim z βStar β.1)‖) '' Set.univ)} < r / 4 :=
    (Metric.tendsto_nhds.mp (tendsto_measureReal_sSup_lagoEstDeriv_ge hh
      (isCompact_closedBall βStar 1) βStar N htot α hα_pos hRatio z X_rec hX_meas hAdh hhAdh_cont
      xLim hX_conv ε hε_meas ν_center hν_mean hε_bdd hCI_err hCondLaw Y hY_eq
      (η / (2 * (M_param : ℝ))) (by positivity)) (r / 4) (by positivity)).mono fun n hn ↦ by
      simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg, aLim] using hn
  filter_upwards [hTotPosEv, hDriftEv, hConsEv, hDerivEv] with n hnTot hnDrift hnCons hnDeriv
  have hSub : {ω : Ω n | δ ≤
      ‖Real.sqrt (totalSampleSize J (N n) : ℝ) • (βHat n ω - βStar) - T₀Inv (U_star n ω)‖} ⊆
      {ω : Ω n | R ≤ ‖U_star n ω‖} ∪ ({ω : Ω n | δ_drift ≤
        ‖(Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
          ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
            ε n k j i ω • (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
              glmScoreFactor h (aLim k j) (z k j) βStar)‖} ∪
      ({ω : Ω n | δ_beta' ≤ dist (βHat n ω) βStar} ∪
      {ω : Ω n | η / (2 * (M_param : ℝ)) ≤ sSup ((fun β : Metric.closedBall βStar 1 ↦
        ‖matToEuclid (-lagoEstDeriv h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
          (fun k j i ↦ Y n k j i ω) β.1) -
        matToEuclid (lagoLimitNegDeriv h J α aLim z βStar β.1)‖) '' Set.univ)})) := by
    intro ω hω; by_contra hNot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hNot
    rcases hNot with ⟨hUω, hDω, hBω, hJω⟩
    obtain ⟨βTilde, hTildeDist, hMvt⟩ := exists_rowwise_mvt_lagoEstEq hh J (N n)
      (fun k j ↦ hAdh k j (X_rec n k ω j)) z (fun k j i ↦ Y n k j i ω) βStar (βHat n ω)
    let F_row : ParamIdx p q → Matrix (ParamIdx p q) (ParamIdx p q) ℝ := fun r' ↦
      -lagoEstDeriv h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
        (fun k j i ↦ Y n k j i ω) (βTilde r')
    let M_mat : Matrix (ParamIdx p q) (ParamIdx p q) ℝ := Matrix.of fun r' c ↦ F_row r' r' c
    let M_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) M_mat
    let U_full : EuclideanSpace ℝ (ParamIdx p q) := Real.sqrt (totalSampleSize J (N n) : ℝ) •
      lagoEstEq h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z (fun k j i ↦ Y n k j i ω) βStar
    have hMvt' : M_clm (Real.sqrt (totalSampleSize J (N n) : ℝ) • (βHat n ω - βStar)) = U_full :=
      by dsimp [M_clm, M_mat, F_row, U_full]; rw [map_smul, hMvt, hβHat_root n ω, sub_zero]
    have hBddSup := bddAbove_lagoEstDeriv_ball hh J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j))
      aLim z (fun k j i ↦ Y n k j i ω) α βStar
    have hRowLe : ∀ r' : ParamIdx p q, ‖matToEuclid (F_row r') - matToEuclid JMat‖ ≤
        η / (M_param : ℝ) := fun r' ↦ by
      have h1 : ‖matToEuclid (F_row r') -
          matToEuclid (lagoLimitNegDeriv h J α aLim z βStar (βTilde r'))‖ <
          η / (2 * (M_param : ℝ)) := by
        refine (le_csSup hBddSup ⟨⟨βTilde r', ?_⟩, Set.mem_univ _, rfl⟩).trans_lt hJω
        exact Metric.mem_closedBall.mpr ((hTildeDist r').trans (hBω.le.trans (min_le_right _ _)))
      have h2 : ‖matToEuclid (lagoLimitNegDeriv h J α aLim z βStar (βTilde r')) -
          matToEuclid JMat‖ < η / (2 * (M_param : ℝ)) := by
        simpa only [Function.comp_apply, lagoLimitNegDeriv_self, dist_eq_norm] using
          hBallCont ((hTildeDist r').trans_lt (hBω.trans_le (min_le_left _ _)))
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (le_trans (add_lt_add h1 h2).le (by ring_nf; rfl))
    have hM_op : ‖M_clm - T₀‖ ≤ η := by
      have hEq : M_clm - T₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) (M_mat - JMat) := by
        ext x r'; simp [M_clm, T₀]
      rw [hEq]; calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M_mat - JMat)‖
          ≤ ∑ r' : ParamIdx p q, ‖matToEuclid (F_row r') - matToEuclid JMat‖ :=
            opNorm_rowwise_mat_sub_le F_row JMat
        _ ≤ ∑ _ : ParamIdx p q, (η / (M_param : ℝ)) := Finset.sum_le_sum fun r' _ ↦ hRowLe r'
        _ = (M_param : ℝ) * (η / (M_param : ℝ)) := by simp [M_param, Finset.sum_const, nsmul_eq_mul]
        _ = η := mul_div_cancel₀ η (Nat.cast_pos.mpr hM_param_pos).ne'
    let D_score : EuclideanSpace ℝ (ParamIdx p q) := (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
      ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
        ε n k j i ω • (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
          glmScoreFactor h (aLim k j) (z k j) βStar)
    have hU_split : U_full = U_star n ω + D_score := by
      have hPosR : (0 : ℝ) < totalSampleSize J (N n) := Nat.cast_pos.mpr hnTot
      have hCoeff : Real.sqrt (totalSampleSize J (N n) : ℝ) *
          ((1 : ℝ) / (totalSampleSize J (N n) : ℝ)) =
          (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ := by
        rw [one_div]; conv_lhs => rhs; rw [← Real.mul_self_sqrt hPosR.le]
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hPosR).ne', one_mul]
      have hTerm : ∀ k j i,
          glmObsScore h (hAdh k j (X_rec n k ω j)) (z k j) (Y n k j i ω) βStar =
          ε n k j i ω • glmScoreFactor h (aLim k j) (z k j) βStar +
            ε n k j i ω • (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
              glmScoreFactor h (aLim k j) (z k j) βStar) := fun k j i ↦ by
        rw [glmObsScore_def, hY_eq, add_sub_cancel_left, ← smul_add, add_sub_cancel]
      simp only [U_full, lagoEstEq_def, smul_smul, hCoeff]
      simp_rw [hTerm, Finset.sum_add_distrib]; rw [smul_add]
    have hU_bound : ‖U_full‖ ≤ R + δ_drift :=
      hU_split ▸ (norm_add_le _ _).trans (add_le_add hUω.le hDω.le)
    have hD_nn : 0 ≤ δ_drift := by positivity
    have hTerm1 : ‖Real.sqrt (totalSampleSize J (N n) : ℝ) • (βHat n ω - βStar) -
        T₀Inv U_full‖ < δ / 2 := by
      have hAlg : 2 * C ^ 2 * (δ / (4 * C ^ 2 * (R + δ_drift + 1))) * (R + δ_drift) =
          (δ / 2) * ((R + δ_drift) / (R + δ_drift + 1)) := by
        have hCne : C ≠ 0 := hC_pos.ne'; have hRne : R + δ_drift + 1 ≠ 0 := by positivity
        field_simp [hCne, hRne]; ring
      calc ‖Real.sqrt (totalSampleSize J (N n) : ℝ) • (βHat n ω - βStar) - T₀Inv U_full‖
          ≤ 2 * C ^ 2 * ‖M_clm - T₀‖ * ‖U_full‖ := norm_sub_inv_le_of_apply_eq
            T₀ T₀Inv hT_inv hC_pos hC_op M_clm hMvt' (hM_op.trans (min_le_left _ _))
        _ ≤ 2 * C ^ 2 * (δ / (4 * C ^ 2 * (R + δ_drift + 1))) * (R + δ_drift) := mul_le_mul
            (mul_le_mul_of_nonneg_left (hM_op.trans (min_le_right _ _)) (by positivity))
            hU_bound (norm_nonneg _) (by positivity)
        _ = (δ / 2) * ((R + δ_drift) / (R + δ_drift + 1)) := hAlg
        _ < δ / 2 := (mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith))
            (half_pos hδ)).trans_eq (mul_one _)
    have hTerm2 : ‖T₀Inv U_full - T₀Inv (U_star n ω)‖ < δ / 2 := by
      have hSubU : U_full - U_star n ω = D_score := by rw [hU_split]; abel
      rw [← map_sub, hSubU]
      calc ‖T₀Inv D_score‖ ≤ C * ‖D_score‖ :=
            (T₀Inv.le_opNorm _).trans (mul_le_mul_of_nonneg_right hC_op (norm_nonneg _))
        _ < C * δ_drift := mul_lt_mul_of_pos_left hDω hC_pos
        _ = δ / 2 := by dsimp [δ_drift]; field_simp [hC_pos.ne']
    exact (not_le_of_gt ((norm_sub_le_norm_sub_add_norm_sub _ (T₀Inv U_full) _).trans_lt
      (by linarith [hTerm1, hTerm2]))) hω
  have hTotalLe : (P n).real {ω | δ ≤
      ‖Real.sqrt (totalSampleSize J (N n) : ℝ) • (βHat n ω - βStar) -
        T₀Inv (U_star n ω)‖} < r :=
    calc (P n).real {ω | δ ≤ ‖Real.sqrt (totalSampleSize J (N n) : ℝ) • (βHat n ω - βStar) -
          T₀Inv (U_star n ω)‖}
        ≤ (P n).real ({ω : Ω n | R ≤ ‖U_star n ω‖} ∪ _) :=
          measureReal_mono hSub (measure_ne_top (P n) _)
      _ ≤ (P n).real {ω | R ≤ ‖U_star n ω‖} + (_ + (_ + _)) :=
          (measureReal_union_le _ _).trans (add_le_add le_rfl
            ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))))
      _ < r / 4 + (r / 4 + (r / 4 + r / 4)) := by linarith [hTight n, hnDrift, hnCons, hnDeriv]
      _ = r := by ring
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hTotalLe

/-- **General asymptotic normality of $K$-stage LAGO generalized linear model estimators**:
under $C^2$ inverse link `h`, compact parameter set `B`, unique zero `βStar` of `u_K^{(g)}` on `B`,
positive-definite sensitivity matrix `J_K(β*)`, and outcome-level conditional independence
(Assumption `\ref{k>3_main_assum_1_1}`), `√n • (βHat n - βStar)` converges in distribution to
`multivariateGaussian 0 (lagoSandwichCov h J α σSq (fun k j ↦ hAdh k j (xLim k j)) z βStar)`. -/
theorem lago_asymptoticNormality_general_multi
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)] {P : ∀ n, Measure
    (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {K p q : ℕ} {J : Fin K → ℕ} {h : ℝ → ℝ} (hh : ContDiff
    ℝ 2 h) {B : Set (EuclideanSpace ℝ (ParamIdx p q))} (hB : IsCompact B) (βStar : EuclideanSpace ℝ
    (ParamIdx p q)) (N : ℕ → (k : Fin K) → Fin (J k) → ℕ) (htot : Tendsto (fun n ↦ (totalSampleSize
    J (N n) : ℝ)) atTop atTop) (α : (k : Fin K) → Fin (J k) → ℝ) (hα_pos : ∀ k j, 0 < α k j) (hRatio
    : ∀ k j, Tendsto (fun n ↦ (N n k j : ℝ) / (totalSampleSize J (N n) : ℝ)) atTop (𝓝 (α k j))) (z :
    (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q)) (X_rec : ∀ n (k : Fin K), Ω n → (Fin (J k) →
    EuclideanSpace ℝ (Fin p))) (hX_meas : ∀ n k, Measurable (X_rec n k)) (hAdh : (k : Fin K) → Fin
    (J k) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (hhAdh_cont : ∀ k j, Continuous
    (hAdh k j)) (xLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p)) (hX_conv : ∀ k j δ, 0 <
    δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X_rec n k ω j) (xLim k j)}) atTop (𝓝 0)) (ε : ∀ n
    (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ) (hε_meas : ∀ n k j i, Measurable (ε n k j
    i)) (ν_center : (k : Fin K) → Fin (J k) → Measure ℝ) [∀ k j, IsProbabilityMeasure (ν_center k
    j)] (hν_mean : ∀ k j, ∫ e, e ∂(ν_center k j) = 0) (σSq : (k : Fin K) → Fin (J k) → ℝ) (hσSq : ∀
    k j, ∫ e, e ^ 2 ∂(ν_center k j) = σSq k j) {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j i ω| ≤
    C_err) (Y : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ) (hY_eq : ∀ n k j i ω, Y n
    k j i ω = glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω) (hCI : ∀ n (k : Fin
    K), CondIndep ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap
    (X_rec n k)) (MeasurableSpace.comap (fun ω (m : Fin k) ↦ ((fun j ↦ hAdh (finCastPred k m) j
    (X_rec n (finCastPred k m) ω j)), fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N n
    (finCastPred k m) j)) ↦ Y n (finCastPred k m) r.1 r.2 ω)) inferInstance) (MeasurableSpace.comap
    (fun ω ↦ ((fun j ↦ hAdh k j (X_rec n k ω j)), fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦ Y n k
    r.1 r.2 ω)) inferInstance) (hX_meas n k).comap_le (P n)) (hCondLaw : ∀ n (k : Fin K) (s : Set
    ((Σ j : Fin (J k), Fin (N n k j)) → ℝ)), MeasurableSet s → (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
    (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) | (inferInstance :
    MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap (X_rec n k)] =ᵐ[P n] fun _ ↦
    (Measure.pi (fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦ ν_center k r.1)).real s) (hUniq : ∀ β ∈
    B, β ≠ βStar → lagoLimitEq h J α (fun k j ↦ hAdh k j (xLim k j)) z βStar β ≠ 0) (hJ_posDef :
    (lagoInfoJ h J α (fun k j ↦ hAdh k j (xLim k j)) z βStar).PosDef) (βHat : ∀ n, Ω n →
    EuclideanSpace ℝ (ParamIdx p q)) (hβHat_meas : ∀ n, Measurable (βHat n)) (hβHat_mem : ∀ n ω,
    βHat n ω ∈ B) (hβHat_root : ∀ n ω, lagoEstEq h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
    (fun k j i ↦ Y n k j i ω) (βHat n ω) = 0) : TendstoInDistribution (fun n ω ↦ Real.sqrt
    (totalSampleSize J (N n) : ℝ) • (βHat n ω - βStar)) atTop (id : EuclideanSpace ℝ (ParamIdx p q)
    → EuclideanSpace ℝ (ParamIdx p q)) P (multivariateGaussian 0 (lagoSandwichCov h J α σSq (fun k j
    ↦ hAdh k j (xLim k j)) z βStar)) := by
  let aLim := fun k j ↦ hAdh k j (xLim k j)
  let JMat := lagoInfoJ h J α aLim z βStar
  let VMat := lagoMeatV h J α σSq aLim z βStar
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hCI_err := condIndep_err_of_outcomes hh1.continuous βStar N z X_rec hX_meas hAdh
    hhAdh_cont ε Y hε_meas hY_eq hCI
  have hScore_full := tendstoInDistribution_sqrt_smul_lagoEstEq_star hh1 βStar N htot α hα_pos
    hRatio z X_rec hX_meas hAdh hhAdh_cont xLim hX_conv ε hε_meas ν_center hν_mean σSq hσSq
    hε_bdd hCI_err hCondLaw
  let U_star : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q) := fun n ω ↦
    (Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
      ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
        ε n k j i ω • glmScoreFactor h (aLim k j) (z k j) βStar
  have hU_meas : ∀ n, AEMeasurable (U_star n) (P n) := fun n ↦
    ((Finset.measurable_fun_sum Finset.univ fun k _ ↦
      Finset.measurable_fun_sum Finset.univ fun j _ ↦
        Finset.measurable_fun_sum Finset.univ fun i _ ↦
          (hε_meas n k j i).smul_const (glmScoreFactor h (aLim k j) (z k j) βStar)).const_smul
      ((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹)).aemeasurable
  have hScore : TendstoInDistribution U_star atTop
      (id : EuclideanSpace ℝ (ParamIdx p q) → EuclideanSpace ℝ (ParamIdx p q))
      P (multivariateGaussian 0 VMat) :=
    tendstoInDistribution_of_tendsto_measure_dist_ge hScore_full hU_meas fun δ hδ ↦ by
      have hDiff : ∀ n (ω : Ω n), dist (U_star n ω)
            ((Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
              ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
                ε n k j i ω • glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar) =
          ‖(Real.sqrt (totalSampleSize J (N n) : ℝ))⁻¹ •
            ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (N n k j),
              ε n k j i ω • (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
                glmScoreFactor h (aLim k j) (z k j) βStar)‖ := fun n ω ↦ by
        rw [dist_comm, dist_eq_norm, ← smul_sub, ← Finset.sum_sub_distrib]
        congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
      simp_rw [hDiff]
      exact tendsto_measureReal_scoreDrift_ge hh1 βStar N z X_rec hX_meas hAdh hhAdh_cont xLim
        hX_conv ε hε_meas ν_center hν_mean hε_bdd hCI_err hCondLaw δ hδ
  let T₀Inv := Matrix.toEuclideanCLM (𝕜 := ℝ) JMat⁻¹
  have hV_psd : VMat.PosSemidef := posSemidef_lagoMeatV h J α σSq aLim z βStar
    (fun k j ↦ (hα_pos k j).le) fun k j ↦ by
      rw [← hσSq k j]; exact integral_nonneg fun e ↦ sq_nonneg e
  have hJInv_trans : (JMat⁻¹)ᵀ = JMat⁻¹ := by
    have hHermInv : JMat⁻¹.IsHermitian := (isHermitian_lagoInfoJ h J α aLim z βStar).inv
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hHermInv.eq
  have hLinGauss : TendstoInDistribution (fun n ω ↦ T₀Inv (U_star n ω)) atTop
      (id : EuclideanSpace ℝ (ParamIdx p q) → EuclideanSpace ℝ (ParamIdx p q))
      P (multivariateGaussian 0 (JMat⁻¹ * VMat * JMat⁻¹)) := by
    have hMapEq : Measure.map (⇑T₀Inv) (multivariateGaussian 0 VMat) =
        Measure.map id (multivariateGaussian 0 (JMat⁻¹ * VMat * JMat⁻¹)) := by
      have hFun : (⇑T₀Inv : EuclideanSpace ℝ (ParamIdx p q) → _) =
          fun x ↦ Matrix.toEuclideanLin JMat⁻¹ x + 0 := by ext x; simp [T₀Inv]
      rw [hFun, TauCeti.Probability.map_affine_multivariateGaussian 0 hV_psd JMat⁻¹ 0,
        Measure.map_id]
      simp [hJInv_trans]
    exact (tendstoInDistribution_congr_target_law T₀Inv.continuous.aemeasurable
      aemeasurable_id hMapEq).mp (hScore.continuous_comp T₀Inv.continuous)
  have hX_meas' : ∀ n, AEMeasurable
      (fun ω ↦ Real.sqrt (totalSampleSize J (N n) : ℝ) • (βHat n ω - βStar)) (P n) := fun n ↦
    (((hβHat_meas n).sub_const βStar).const_smul
      (Real.sqrt (totalSampleSize J (N n) : ℝ))).aemeasurable
  rw [lagoSandwichCov_def]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hLinGauss hX_meas' fun δ hδ ↦ ?_
  simpa only [dist_eq_norm] using
    tendsto_measureReal_bahadur_lago_multi hh hB βStar N htot α hα_pos hRatio z X_rec hX_meas
      hAdh hhAdh_cont xLim hX_conv ε hε_meas ν_center hν_mean hε_bdd Y hY_eq hCI hCondLaw
      hUniq hJ_posDef βHat hβHat_mem hβHat_root δ hδ

/-- **Asymptotic normality of $K$-stage LAGO generalized linear model estimators under full-rank
design variation** (Theorem `\ref{K>2 thm}`, asymptotic normality part): when `h` is $C^2$ and
strictly increasing with `0 < deriv h t` everywhere and the active limiting design vectors span
`ℝ^{1 + p + q}`, `lago_asymptoticNormality_general_multi` yields convergence in distribution to
`multivariateGaussian 0 (lagoSandwichCov ...)`. -/
theorem lago_asymptoticNormality_multi
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)] {P : ∀ n, Measure
    (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {K p q : ℕ} {J : Fin K → ℕ} {h : ℝ → ℝ} (hh : ContDiff
    ℝ 2 h) (hh_mono : StrictMono h) (hh_deriv : ∀ t : ℝ, 0 < deriv h t) {B : Set (EuclideanSpace ℝ
    (ParamIdx p q))} (hB : IsCompact B) (βStar : EuclideanSpace ℝ (ParamIdx p q)) (N : ℕ → (k : Fin
    K) → Fin (J k) → ℕ) (htot : Tendsto (fun n ↦ (totalSampleSize J (N n) : ℝ)) atTop atTop) (α : (k
    : Fin K) → Fin (J k) → ℝ) (hα_pos : ∀ k j, 0 < α k j) (hRatio : ∀ k j, Tendsto (fun n ↦ (N n k j
    : ℝ) / (totalSampleSize J (N n) : ℝ)) atTop (𝓝 (α k j))) (z : (k : Fin K) → Fin (J k) →
    EuclideanSpace ℝ (Fin q)) (X_rec : ∀ n (k : Fin K), Ω n → (Fin (J k) → EuclideanSpace ℝ (Fin
    p))) (hX_meas : ∀ n k, Measurable (X_rec n k)) (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace
    ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (hhAdh_cont : ∀ k j, Continuous (hAdh k j)) (xLim : (k :
    Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p)) (hX_conv : ∀ k j δ, 0 < δ → Tendsto (fun n ↦ (P
    n).real {ω | δ ≤ dist (X_rec n k ω j) (xLim k j)}) atTop (𝓝 0)) (hspan : Submodule.span ℝ
    {designVec (hAdh k j (xLim k j)) (z k j) | (k : Fin K) (j : Fin (J k)) (_ : 0 < α k j)} = ⊤) (ε
    : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ) (hε_meas : ∀ n k j i, Measurable (ε
    n k j i)) (ν_center : (k : Fin K) → Fin (J k) → Measure ℝ) [∀ k j, IsProbabilityMeasure
    (ν_center k j)] (hν_mean : ∀ k j, ∫ e, e ∂(ν_center k j) = 0) (σSq : (k : Fin K) → Fin (J k) →
    ℝ) (hσSq : ∀ k j, ∫ e, e ^ 2 ∂(ν_center k j) = σSq k j) {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n
    k j i ω| ≤ C_err) (Y : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ) (hY_eq : ∀ n k
    j i ω, Y n k j i ω = glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω) (hCI : ∀
    n (k : Fin K), CondIndep ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin
    p))).comap (X_rec n k)) (MeasurableSpace.comap (fun ω (m : Fin k) ↦ ((fun j ↦ hAdh (finCastPred
    k m) j (X_rec n (finCastPred k m) ω j)), fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N n
    (finCastPred k m) j)) ↦ Y n (finCastPred k m) r.1 r.2 ω)) inferInstance) (MeasurableSpace.comap
    (fun ω ↦ ((fun j ↦ hAdh k j (X_rec n k ω j)), fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦ Y n k
    r.1 r.2 ω)) inferInstance) (hX_meas n k).comap_le (P n)) (hCondLaw : ∀ n (k : Fin K) (s : Set
    ((Σ j : Fin (J k), Fin (N n k j)) → ℝ)), MeasurableSet s → (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
    (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) | (inferInstance :
    MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap (X_rec n k)] =ᵐ[P n] fun _ ↦
    (Measure.pi (fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦ ν_center k r.1)).real s) (βHat : ∀ n, Ω
    n → EuclideanSpace ℝ (ParamIdx p q)) (hβHat_meas : ∀ n, Measurable (βHat n)) (hβHat_mem : ∀ n ω,
    βHat n ω ∈ B) (hβHat_root : ∀ n ω, lagoEstEq h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
    (fun k j i ↦ Y n k j i ω) (βHat n ω) = 0) : TendstoInDistribution (fun n ω ↦ Real.sqrt
    (totalSampleSize J (N n) : ℝ) • (βHat n ω - βStar)) atTop (id : EuclideanSpace ℝ (ParamIdx p q)
    → EuclideanSpace ℝ (ParamIdx p q)) P (multivariateGaussian 0 (lagoSandwichCov h J α σSq (fun k j
    ↦ hAdh k j (xLim k j)) z βStar)) := by
  have hUniq : ∀ β ∈ B, β ≠ βStar →
      lagoLimitEq h J α (fun k j ↦ hAdh k j (xLim k j)) z βStar β ≠ 0 :=
    fun β _ hne hzero ↦ hne (unique_zero_lagoLimitEq_of_fullRank hh_mono hh_deriv
      (fun k j ↦ (hα_pos k j).le) hspan β hzero)
  have hspan' : Submodule.span ℝ {designVec (hAdh k j (xLim k j)) (z k j) |
      (k : Fin K) (j : Fin (J k))
      (_ : 0 < α k j ∧ deriv h ⟪designVec (hAdh k j (xLim k j)) (z k j), βStar⟫_ℝ ≠ 0)} = ⊤ := by
    convert hspan using 2; ext x; simp only [Set.mem_ofPred_eq]
    exact exists_congr fun k ↦ exists_congr fun j ↦ by simp [(hh_deriv _).ne']
  exact lago_asymptoticNormality_general_multi hh hB βStar N htot α hα_pos hRatio z
    X_rec hX_meas hAdh hhAdh_cont xLim hX_conv ε hε_meas ν_center hν_mean σSq hσSq hε_bdd
    Y hY_eq hCI hCondLaw hUniq
    (posDef_lagoInfoJ_of_fullRank (fun k j ↦ (hα_pos k j).le) hspan')
    βHat hβHat_meas hβHat_mem hβHat_root

/-- **General asymptotic normality of two-stage LAGO generalized linear model estimators**
(Theorem `\ref{AN_thm}`, eq. `(\ref{variance_main_body})`): under $C^2$ inverse link `h`,
Assumptions `\ref{glm_model_assumption}`--`\ref{ind_error}` (with verbatim outcome-level
Assumption `\ref{main_assum_1}`), unique zero `βStar` of `u^{(g)}` on compact `B`, and
positive-definite sensitivity matrix `J(β*)`, `√n • (βHat n - βStar)` converges in distribution
to `multivariateGaussian 0 (lagoSandwichCov2 ...)`. -/
theorem lago_asymptoticNormality_general
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)] {P : ∀ n, Measure
    (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {p q J₁ J₂ : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {B :
    Set (EuclideanSpace ℝ (ParamIdx p q))} (hB : IsCompact B) (βStar : EuclideanSpace ℝ (ParamIdx p
    q)) (N₁ : ℕ → Fin J₁ → ℕ) (N₂ : ℕ → Fin J₂ → ℕ) (htot : Tendsto (fun n ↦ (totalSampleSize2 J₁ J₂
    (N₁ n) (N₂ n) : ℝ)) atTop atTop) (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ) (hα₁ : ∀ j, 0 < α₁ j) (hα₂
    : ∀ j, 0 < α₂ j) (hRatio₁ : ∀ j, Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n)
    (N₂ n) : ℝ)) atTop (𝓝 (α₁ j))) (hRatio₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2
    J₁ J₂ (N₁ n) (N₂ n) : ℝ)) atTop (𝓝 (α₂ j))) (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin
    J₂ → EuclideanSpace ℝ (Fin q)) (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (X₂ : ∀ n, Ω n → (Fin J₂
    → EuclideanSpace ℝ (Fin p))) (hX₂_meas : ∀ n, Measurable (X₂ n)) (hAdh₁ : Fin J₁ →
    EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p)
    → EuclideanSpace ℝ (Fin p)) (hhAdh₁_cont : ∀ j, Continuous (hAdh₁ j)) (hhAdh₂_cont : ∀ j,
    Continuous (hAdh₂ j)) (x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p)) (hX₂_conv : ∀ j δ, 0 < δ →
    Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X₂ n ω j) (x₂ j)}) atTop (𝓝 0)) (ε₁ : ∀ n (j : Fin
    J₁), Fin (N₁ n j) → Ω n → ℝ) (ε₂ : ∀ n (j : Fin J₂), Fin (N₂ n j) → Ω n → ℝ) (hε₁_meas : ∀ n j
    i, Measurable (ε₁ n j i)) (hε₂_meas : ∀ n j i, Measurable (ε₂ n j i)) (ν₁ : Fin J₁ → Measure ℝ)
    (ν₂ : Fin J₂ → Measure ℝ) [∀ j, IsProbabilityMeasure (ν₁ j)] [∀ j, IsProbabilityMeasure (ν₂ j)]
    (hν₁_mean : ∀ j, ∫ e, e ∂(ν₁ j) = 0) (hν₂_mean : ∀ j, ∫ e, e ∂(ν₂ j) = 0) (σSq₁ : Fin J₁ → ℝ)
    (σSq₂ : Fin J₂ → ℝ) (hσSq₁ : ∀ j, ∫ e, e ^ 2 ∂(ν₁ j) = σSq₁ j) (hσSq₂ : ∀ j, ∫ e, e ^ 2 ∂(ν₂ j)
    = σSq₂ j) {C_err : ℝ} (hε₁_bdd : ∀ n j i ω, |ε₁ n j i ω| ≤ C_err) (hε₂_bdd : ∀ n j i ω, |ε₂ n j
    i ω| ≤ C_err) (Y₁ : ∀ n (j : Fin J₁), Fin (N₁ n j) → Ω n → ℝ) (Y₂ : ∀ n (j : Fin J₂), Fin (N₂ n
    j) → Ω n → ℝ) (hY₁_eq : ∀ n j i ω, Y₁ n j i ω = glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j
    i ω) (hY₂_eq : ∀ n j i ω, Y₂ n j i ω = glmMean h (hAdh₂ j (X₂ n ω j)) (z₂ j) βStar + ε₂ n j i ω)
    (hCI : ∀ n, CondIndep ((inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin
    p))).comap (X₂ n)) (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)), fun r : (Σ j : Fin
    J₁, Fin (N₁ n j)) ↦ Y₁ n r.1 r.2 ω)) inferInstance) (MeasurableSpace.comap (fun ω ↦ ((fun j ↦
    hAdh₂ j (X₂ n ω j)), fun r : (Σ j : Fin J₂, Fin (N₂ n j)) ↦ Y₂ n r.1 r.2 ω)) inferInstance)
    (hX₂_meas n).comap_le (P n)) (hCondLaw₁ : ∀ n (s : Set ((Σ j : Fin J₁, Fin (N₁ n j)) → ℝ)),
    MeasurableSet s → (P n).real ((fun ω (r : Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.1 r.2 ω) ⁻¹' s) =
    (Measure.pi (fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ ν₁ r.1)).real s) (hCondLaw₂ : ∀ n (s : Set
    ((Σ j : Fin J₂, Fin (N₂ n j)) → ℝ)), MeasurableSet s → (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
    (fun ω (r : Σ j : Fin J₂, Fin (N₂ n j)) ↦ ε₂ n r.1 r.2 ω) | (inferInstance : MeasurableSpace
    (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap (X₂ n)] =ᵐ[P n] fun _ ↦ (Measure.pi (fun r : (Σ j :
    Fin J₂, Fin (N₂ n j)) ↦ ν₂ r.1)).real s) (hUniq : ∀ β ∈ B, β ≠ βStar → lagoLimitEq2 h J₁ J₂ α₁
    α₂ (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar β ≠ 0) (hJ_posDef : (lagoInfoJ2
    h J₁ J₂ α₁ α₂ (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar).PosDef) (βHat : ∀
    n, Ω n → EuclideanSpace ℝ (ParamIdx p q)) (hβHat_meas : ∀ n, Measurable (βHat n)) (hβHat_mem : ∀
    n ω, βHat n ω ∈ B) (hβHat_root : ∀ n ω, lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁
    j)) (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) (βHat n ω)
    = 0) : TendstoInDistribution (fun n ω ↦ Real.sqrt (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ) •
    (βHat n ω - βStar)) atTop (id : EuclideanSpace ℝ (ParamIdx p q) → EuclideanSpace ℝ (ParamIdx p
    q)) P (multivariateGaussian 0 (lagoSandwichCov2 h J₁ J₂ α₁ α₂ σSq₁ σSq₂ (fun j ↦ hAdh₁ j (x₁ j))
    (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar)) := by
  let _ := twoStage_isProb (ν₁ := ν₁) (ν₂ := ν₂)
  have hY₁_meas : ∀ n j i, Measurable (Y₁ n j i) := fun n j i ↦ by
    have heq : Y₁ n j i = fun ω ↦ glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω :=
      funext (hY₁_eq n j i)
    rw [heq]; exact measurable_const.add (hε₁_meas n j i)
  have hMain := lago_asymptoticNormality_general_multi (K := 2) (J := twoStageJ J₁ J₂) hh hB βStar
    (fun n ↦ twoStageCenter (N₁ n) (N₂ n))
    (by simpa only [twoStage_totalSampleSize] using htot) (twoStageCenter α₁ α₂)
    (fun k j ↦ by fin_cases k <;> [exact hα₁ j; exact hα₂ j])
    (twoStage_ratio N₁ N₂ α₁ α₂ hRatio₁ hRatio₂)
    (twoStageCenter z₁ z₂) (fun n ↦ twoStageX x₁ (X₂ n))
    (fun n ↦ twoStageX_meas x₁ (hX₂_meas n)) (twoStageCenter hAdh₁ hAdh₂)
    (fun k j ↦ by fin_cases k <;> [exact hhAdh₁_cont j; exact hhAdh₂_cont j])
    (twoStageCenter x₁ x₂) (twoStage_xLim_conv x₁ x₂ X₂ hX₂_conv)
    (fun n ↦ twoStageObs (ε₁ n) (ε₂ n))
    (fun n k j i ↦ by fin_cases k <;> [exact hε₁_meas n j i; exact hε₂_meas n j i])
    (twoStageCenter ν₁ ν₂) (fun k j ↦ by fin_cases k <;> [exact hν₁_mean j; exact hν₂_mean j])
    (twoStageCenter σSq₁ σSq₂) (fun k j ↦ by fin_cases k <;> [exact hσSq₁ j; exact hσSq₂ j])
    (fun n k j i ω ↦ by fin_cases k <;> [exact hε₁_bdd n j i ω; exact hε₂_bdd n j i ω])
    (fun n ↦ twoStageObs (Y₁ n) (Y₂ n))
    (fun n k ↦ by fin_cases k <;> [exact hY₁_eq n; exact hY₂_eq n])
    (fun n ↦ twoStage_condIndep x₁ (X₂ n) (hX₂_meas n) hAdh₁ hAdh₂
      (Y₁ n) (Y₂ n) (hY₁_meas n) (hCI n))
    (fun n ↦ twoStage_condLaw x₁ (X₂ n) (ε₁ n) (ε₂ n) (hε₁_meas n) ν₁ ν₂
      (hCondLaw₁ n) (hCondLaw₂ n))
    (fun β hβB hne hzero ↦ hUniq β hβB hne (by
      have hLimEq : lagoLimitEq h (twoStageJ J₁ J₂) (twoStageCenter α₁ α₂)
          (fun k j ↦ twoStageCenter hAdh₁ hAdh₂ k j (twoStageCenter x₁ x₂ k j))
          (twoStageCenter z₁ z₂) βStar β = lagoLimitEq2 h J₁ J₂ α₁ α₂
            (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar β := by
        simp only [lagoLimitEq_def, lagoLimitEq2_def, Fin.sum_univ_two]; rfl
      rwa [← hLimEq]))
    (by rwa [twoStage_lagoInfoJ_eq]) βHat hβHat_meas hβHat_mem
    (fun n ω ↦ by
      have hEstEq : lagoEstEq h (twoStageJ J₁ J₂) (twoStageCenter (N₁ n) (N₂ n))
          (fun k j ↦ twoStageCenter hAdh₁ hAdh₂ k j (twoStageX x₁ (X₂ n) k ω j))
          (twoStageCenter z₁ z₂) (fun k j i ↦ twoStageObs (Y₁ n) (Y₂ n) k j i ω) (βHat n ω) =
          lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
            (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂
            (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) (βHat n ω) := by
        simp only [lagoEstEq_def, lagoEstEq2_def, Fin.sum_univ_two, twoStage_totalSampleSize]
        rfl
      rw [hEstEq]; exact hβHat_root n ω)
  simpa only [twoStage_totalSampleSize, twoStage_lagoSandwichCov_eq] using hMain

/-- **Asymptotic normality of two-stage LAGO generalized linear model estimators under full-rank
design variation** (Theorem `\ref{AN_thm}`, eq. `(\ref{variance_main_body})`): when `h` is $C^2$ and
strictly increasing with `0 < deriv h t` everywhere and the active limiting design vectors span
`ℝ^{1 + p + q}`, `lago_asymptoticNormality_general` yields convergence in distribution to
`multivariateGaussian 0 (lagoSandwichCov2 ...)`. -/
theorem lago_asymptoticNormality
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)] {P : ∀ n, Measure
    (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {p q J₁ J₂ : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hh_mono : StrictMono h) (hh_deriv : ∀ t : ℝ, 0 < deriv h t) {B : Set (EuclideanSpace ℝ
    (ParamIdx p q))} (hB : IsCompact B) (βStar : EuclideanSpace ℝ (ParamIdx p q)) (N₁ : ℕ → Fin J₁ →
    ℕ) (N₂ : ℕ → Fin J₂ → ℕ) (htot : Tendsto (fun n ↦ (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
    atTop atTop) (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ) (hα₁ : ∀ j, 0 < α₁ j) (hα₂ : ∀ j, 0 < α₂ j)
    (hRatio₁ : ∀ j, Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
    atTop (𝓝 (α₁ j))) (hRatio₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n)
    (N₂ n) : ℝ)) atTop (𝓝 (α₂ j))) (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ →
    EuclideanSpace ℝ (Fin q)) (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (X₂ : ∀ n, Ω n → (Fin J₂ →
    EuclideanSpace ℝ (Fin p))) (hX₂_meas : ∀ n, Measurable (X₂ n)) (hAdh₁ : Fin J₁ → EuclideanSpace
    ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin p)) (hhAdh₁_cont : ∀ j, Continuous (hAdh₁ j)) (hhAdh₂_cont : ∀ j,
    Continuous (hAdh₂ j)) (x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p)) (hX₂_conv : ∀ j δ, 0 < δ →
    Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X₂ n ω j) (x₂ j)}) atTop (𝓝 0)) (hspan :
    Submodule.span ℝ ({designVec (hAdh₁ j (x₁ j)) (z₁ j) | (j : Fin J₁) (_ : 0 < α₁ j)} ∪ {designVec
    (hAdh₂ j (x₂ j)) (z₂ j) | (j : Fin J₂) (_ : 0 < α₂ j)}) = ⊤) (ε₁ : ∀ n (j : Fin J₁), Fin (N₁ n
    j) → Ω n → ℝ) (ε₂ : ∀ n (j : Fin J₂), Fin (N₂ n j) → Ω n → ℝ) (hε₁_meas : ∀ n j i, Measurable
    (ε₁ n j i)) (hε₂_meas : ∀ n j i, Measurable (ε₂ n j i)) (ν₁ : Fin J₁ → Measure ℝ) (ν₂ : Fin J₂ →
    Measure ℝ) [∀ j, IsProbabilityMeasure (ν₁ j)] [∀ j, IsProbabilityMeasure (ν₂ j)] (hν₁_mean : ∀
    j, ∫ e, e ∂(ν₁ j) = 0) (hν₂_mean : ∀ j, ∫ e, e ∂(ν₂ j) = 0) (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ →
    ℝ) (hσSq₁ : ∀ j, ∫ e, e ^ 2 ∂(ν₁ j) = σSq₁ j) (hσSq₂ : ∀ j, ∫ e, e ^ 2 ∂(ν₂ j) = σSq₂ j) {C_err
    : ℝ} (hε₁_bdd : ∀ n j i ω, |ε₁ n j i ω| ≤ C_err) (hε₂_bdd : ∀ n j i ω, |ε₂ n j i ω| ≤ C_err) (Y₁
    : ∀ n (j : Fin J₁), Fin (N₁ n j) → Ω n → ℝ) (Y₂ : ∀ n (j : Fin J₂), Fin (N₂ n j) → Ω n → ℝ)
    (hY₁_eq : ∀ n j i ω, Y₁ n j i ω = glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω) (hY₂_eq
    : ∀ n j i ω, Y₂ n j i ω = glmMean h (hAdh₂ j (X₂ n ω j)) (z₂ j) βStar + ε₂ n j i ω) (hCI : ∀ n,
    CondIndep ((inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap (X₂ n))
    (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)), fun r : (Σ j : Fin J₁, Fin (N₁ n j))
    ↦ Y₁ n r.1 r.2 ω)) inferInstance) (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₂ j (X₂ n ω j)),
    fun r : (Σ j : Fin J₂, Fin (N₂ n j)) ↦ Y₂ n r.1 r.2 ω)) inferInstance) (hX₂_meas n).comap_le (P
    n)) (hCondLaw₁ : ∀ n (s : Set ((Σ j : Fin J₁, Fin (N₁ n j)) → ℝ)), MeasurableSet s → (P n).real
    ((fun ω (r : Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.1 r.2 ω) ⁻¹' s) = (Measure.pi (fun r : (Σ j :
    Fin J₁, Fin (N₁ n j)) ↦ ν₁ r.1)).real s) (hCondLaw₂ : ∀ n (s : Set ((Σ j : Fin J₂, Fin (N₂ n j))
    → ℝ)), MeasurableSet s → (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘ (fun ω (r : Σ j : Fin J₂, Fin (N₂
    n j)) ↦ ε₂ n r.1 r.2 ω) | (inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin
    p))).comap (X₂ n)] =ᵐ[P n] fun _ ↦ (Measure.pi (fun r : (Σ j : Fin J₂, Fin (N₂ n j)) ↦ ν₂
    r.1)).real s) (βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q)) (hβHat_meas : ∀ n, Measurable
    (βHat n)) (hβHat_mem : ∀ n ω, βHat n ω ∈ B) (hβHat_root : ∀ n ω, lagoEstEq2 h J₁ J₂ (N₁ n) (N₂
    n) (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦
    Y₂ n j i ω) (βHat n ω) = 0) : TendstoInDistribution (fun n ω ↦ Real.sqrt (totalSampleSize2 J₁ J₂
    (N₁ n) (N₂ n) : ℝ) • (βHat n ω - βStar)) atTop (id : EuclideanSpace ℝ (ParamIdx p q) →
    EuclideanSpace ℝ (ParamIdx p q)) P (multivariateGaussian 0 (lagoSandwichCov2 h J₁ J₂ α₁ α₂ σSq₁
    σSq₂ (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar)) := by
  have hUniq : ∀ β ∈ B, β ≠ βStar → lagoLimitEq2 h J₁ J₂ α₁ α₂ (fun j ↦ hAdh₁ j (x₁ j))
      (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar β ≠ 0 :=
    fun β _ hne hzero ↦ hne (unique_zero_lagoLimitEq2_of_fullRank hh_mono hh_deriv
      (fun j ↦ (hα₁ j).le) (fun j ↦ (hα₂ j).le) hspan β hzero)
  have hspan' : Submodule.span ℝ ({designVec (hAdh₁ j (x₁ j)) (z₁ j) |
      (j : Fin J₁) (_ : 0 < α₁ j ∧ deriv h ⟪designVec (hAdh₁ j (x₁ j)) (z₁ j), βStar⟫_ℝ ≠ 0)} ∪
    {designVec (hAdh₂ j (x₂ j)) (z₂ j) |
      (j : Fin J₂) (_ : 0 < α₂ j ∧ deriv h ⟪designVec (hAdh₂ j (x₂ j)) (z₂ j), βStar⟫_ℝ ≠ 0)}) =
      ⊤ := by
    convert hspan using 2; ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact or_congr (exists_congr fun j ↦ by simp [(hh_deriv _).ne'])
      (exists_congr fun j ↦ by simp [(hh_deriv _).ne'])
  exact lago_asymptoticNormality_general hh hB βStar N₁ N₂ htot α₁ α₂ hα₁ hα₂ hRatio₁ hRatio₂
    z₁ z₂ x₁ X₂ hX₂_meas hAdh₁ hAdh₂ hhAdh₁_cont hhAdh₂_cont x₂ hX₂_conv
    ε₁ ε₂ hε₁_meas hε₂_meas ν₁ ν₂ hν₁_mean hν₂_mean σSq₁ σSq₂ hσSq₁ hσSq₂
    hε₁_bdd hε₂_bdd Y₁ Y₂ hY₁_eq hY₂_eq hCI hCondLaw₁ hCondLaw₂ hUniq
    (posDef_lagoInfoJ2_of_fullRank (fun j ↦ (hα₁ j).le) (fun j ↦ (hα₂ j).le) hspan')
    βHat hβHat_meas hβHat_mem hβHat_root

/-- **Two-stage LAGO asymptotic normality for the log link function**
(Appendix `\ref{an_appendix_log_link}`, eqs. `(\ref{aympstotic_normality})`--
`(\ref{nominator_variance})`): specialization of `lago_asymptoticNormality` to $g = \log$,
$h = \exp$. -/
theorem lago_asymptoticNormality_logLink
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)] {P : ∀ n, Measure
    (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {p q J₁ J₂ : ℕ} {B : Set (EuclideanSpace ℝ (ParamIdx p
    q))} (hB : IsCompact B) (βStar : EuclideanSpace ℝ (ParamIdx p q)) (N₁ : ℕ → Fin J₁ → ℕ) (N₂ : ℕ
    → Fin J₂ → ℕ) (htot : Tendsto (fun n ↦ (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) atTop atTop)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ) (hα₁ : ∀ j, 0 < α₁ j) (hα₂ : ∀ j, 0 < α₂ j) (hRatio₁ : ∀ j,
    Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) atTop (𝓝 (α₁ j)))
    (hRatio₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
    atTop (𝓝 (α₂ j))) (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin
    q)) (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (X₂ : ∀ n, Ω n → (Fin J₂ → EuclideanSpace ℝ (Fin
    p))) (hX₂_meas : ∀ n, Measurable (X₂ n)) (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin p)) (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh₁_cont : ∀ j, Continuous (hAdh₁ j)) (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j)) (x₂ : Fin J₂
    → EuclideanSpace ℝ (Fin p)) (hX₂_conv : ∀ j δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist
    (X₂ n ω j) (x₂ j)}) atTop (𝓝 0)) (hspan : Submodule.span ℝ ({designVec (hAdh₁ j (x₁ j)) (z₁ j) |
    (j : Fin J₁) (_ : 0 < α₁ j)} ∪ {designVec (hAdh₂ j (x₂ j)) (z₂ j) | (j : Fin J₂) (_ : 0 < α₂
    j)}) = ⊤) (ε₁ : ∀ n (j : Fin J₁), Fin (N₁ n j) → Ω n → ℝ) (ε₂ : ∀ n (j : Fin J₂), Fin (N₂ n j) →
    Ω n → ℝ) (hε₁_meas : ∀ n j i, Measurable (ε₁ n j i)) (hε₂_meas : ∀ n j i, Measurable (ε₂ n j i))
    (ν₁ : Fin J₁ → Measure ℝ) (ν₂ : Fin J₂ → Measure ℝ) [∀ j, IsProbabilityMeasure (ν₁ j)] [∀ j,
    IsProbabilityMeasure (ν₂ j)] (hν₁_mean : ∀ j, ∫ e, e ∂(ν₁ j) = 0) (hν₂_mean : ∀ j, ∫ e, e ∂(ν₂
    j) = 0) (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ) (hσSq₁ : ∀ j, ∫ e, e ^ 2 ∂(ν₁ j) = σSq₁ j)
    (hσSq₂ : ∀ j, ∫ e, e ^ 2 ∂(ν₂ j) = σSq₂ j) {C_err : ℝ} (hε₁_bdd : ∀ n j i ω, |ε₁ n j i ω| ≤
    C_err) (hε₂_bdd : ∀ n j i ω, |ε₂ n j i ω| ≤ C_err) (Y₁ : ∀ n (j : Fin J₁), Fin (N₁ n j) → Ω n →
    ℝ) (Y₂ : ∀ n (j : Fin J₂), Fin (N₂ n j) → Ω n → ℝ) (hY₁_eq : ∀ n j i ω, Y₁ n j i ω = glmMean
    Real.exp (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω) (hY₂_eq : ∀ n j i ω, Y₂ n j i ω = glmMean
    Real.exp (hAdh₂ j (X₂ n ω j)) (z₂ j) βStar + ε₂ n j i ω) (hCI : ∀ n, CondIndep ((inferInstance :
    MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap (X₂ n)) (MeasurableSpace.comap (fun ω
    ↦ ((fun j ↦ hAdh₁ j (x₁ j)), fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ Y₁ n r.1 r.2 ω))
    inferInstance) (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₂ j (X₂ n ω j)), fun r : (Σ j : Fin
    J₂, Fin (N₂ n j)) ↦ Y₂ n r.1 r.2 ω)) inferInstance) (hX₂_meas n).comap_le (P n)) (hCondLaw₁ : ∀
    n (s : Set ((Σ j : Fin J₁, Fin (N₁ n j)) → ℝ)), MeasurableSet s → (P n).real ((fun ω (r : Σ j :
    Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.1 r.2 ω) ⁻¹' s) = (Measure.pi (fun r : (Σ j : Fin J₁, Fin (N₁ n
    j)) ↦ ν₁ r.1)).real s) (hCondLaw₂ : ∀ n (s : Set ((Σ j : Fin J₂, Fin (N₂ n j)) → ℝ)),
    MeasurableSet s → (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘ (fun ω (r : Σ j : Fin J₂, Fin (N₂ n j))
    ↦ ε₂ n r.1 r.2 ω) | (inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap
    (X₂ n)] =ᵐ[P n] fun _ ↦ (Measure.pi (fun r : (Σ j : Fin J₂, Fin (N₂ n j)) ↦ ν₂ r.1)).real s)
    (βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q)) (hβHat_meas : ∀ n, Measurable (βHat n))
    (hβHat_mem : ∀ n ω, βHat n ω ∈ B) (hβHat_root : ∀ n ω, lagoEstEq2 Real.exp J₁ J₂ (N₁ n) (N₂ n)
    (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂
    n j i ω) (βHat n ω) = 0) : TendstoInDistribution (fun n ω ↦ Real.sqrt (totalSampleSize2 J₁ J₂
    (N₁ n) (N₂ n) : ℝ) • (βHat n ω - βStar)) atTop (id : EuclideanSpace ℝ (ParamIdx p q) →
    EuclideanSpace ℝ (ParamIdx p q)) P (multivariateGaussian 0 (lagoSandwichCov2 Real.exp J₁ J₂ α₁
    α₂ σSq₁ σSq₂ (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar)) :=
  lago_asymptoticNormality (Real.contDiff_exp (n := 2)) Real.exp_strictMono
    (fun t ↦ by rw [Real.deriv_exp]; exact Real.exp_pos t)
    hB βStar N₁ N₂ htot α₁ α₂ hα₁ hα₂ hRatio₁ hRatio₂ z₁ z₂ x₁ X₂ hX₂_meas
    hAdh₁ hAdh₂ hhAdh₁_cont hhAdh₂_cont x₂ hX₂_conv hspan
    ε₁ ε₂ hε₁_meas hε₂_meas ν₁ ν₂ hν₁_mean hν₂_mean σSq₁ σSq₂ hσSq₁ hσSq₂
    hε₁_bdd hε₂_bdd Y₁ Y₂ hY₁_eq hY₂_eq hCI hCondLaw₁ hCondLaw₂
    βHat hβHat_meas hβHat_mem hβHat_root

end AsymptoticNormalityMain

end Papers.arxiv_2307_06552
