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

public import Papers.arxiv_2307_06552.Consistency

import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Empirical Bread, Meat, and Sandwich Variance Consistency for LAGO Estimators

This module formalizes the entrywise consistency in probability of the empirical plug-in sandwich
variance estimators for Learn-As-you-GO (LAGO) generalized linear model estimators from Bing,
Spiegelman, Nevo, and Lok (`arXiv:2307.06552v1`):

1. **Empirical Bread & Meat Consistency**: entrywise convergence in probability of the plug-in
   sensitivity estimator `lagoEstJ` (`tendsto_measureReal_lagoEstJ_entry`) and the empirical meat
   covariance estimator `lagoEstV` (`tendsto_measureReal_lagoEstV_entry`).
2. **Empirical Sandwich Covariance Consistency**: entrywise convergence in probability of the
   $K$-stage and $2$-stage empirical sandwich covariance estimators `lagoEstSandwichCov` and
   `lagoEstSandwichCov2` (`tendsto_measureReal_lagoEstSandwichCov_entry`,
   `tendsto_measureReal_lagoEstSandwichCov2_entry`).

## Main declarations

* `Papers.arxiv_2307_06552.tendsto_measureReal_lagoEstJ_entry`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_lagoEstV_entry`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_lagoEstSandwichCov_entry`,
  `Papers.arxiv_2307_06552.tendsto_measureReal_lagoEstSandwichCov2_entry`: entrywise consistency
  in probability of empirical plug-in sensitivity, meat, and sandwich covariance estimators.

## Source correspondence

From `main.tex` (`arXiv:2307.06552v1`):

* Section `\ref{GLM}`, Theorem `\ref{AN_thm}`, eq. `(\ref{variance_main_body})`:
  `tendsto_measureReal_lagoEstSandwichCov2_entry`.
* Appendix `\ref{an_appendix_generallink}`, eqs. `(\ref{estimator J})`--`(\ref{estimator V})`:
  `tendsto_measureReal_lagoEstJ_entry`, `tendsto_measureReal_lagoEstV_entry`,
  `tendsto_measureReal_lagoEstSandwichCov_entry`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2307_06552

/-! ### 0. Two-Stage Reduction and Error-Moment Helpers -/

section Helpers

private lemma integral_error_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : Ω → ℝ} {ν : Measure ℝ} (he : Measurable e) (hMap : P.map e = ν) {φ : ℝ → ℝ} (hφ :
    Continuous φ) : ∫ ω, φ (e ω) ∂P = ∫ x, φ x ∂ν := by
  rw [← hMap, integral_map he.aemeasurable hφ.aestronglyMeasurable]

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

/-! ### 1. Empirical Bread, Meat, and Sandwich Covariance Consistency -/

section SandwichConsistency

private lemma tendsto_measureReal_abs_add_ge_const {κ : Type*} {Ω : κ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter
    κ} {f g : ∀ n, Ω n → ℝ} {a b : ℝ} (hf : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ |f n ω -
    a|}) l (𝓝 0)) (hg : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ |g n ω - b|}) l (𝓝 0)) : ∀ δ >
    0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ |(f n ω + g n ω) - (a + b)|}) l (𝓝 0) :=
  fun δ hδ ↦ by
    simp_rw [show ∀ n (ω : Ω n), (f n ω + g n ω) - (a + b) = (f n ω - a) + (g n ω - b) from
      fun _ _ ↦ by ring]
    exact tendsto_measureReal_abs_add_ge hf hg hδ

private lemma tendsto_measureReal_abs_finset_sum_ge {κ ι : Type*} {Ω : κ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter
    κ} (s : Finset ι) (f : ι → ∀ n, Ω n → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, ∀ δ > 0, Tendsto (fun n ↦ (P
    n).real {ω | δ ≤ |f i n ω - a i|}) l (𝓝 0)) : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ |∑ i
    ∈ s, f i n ω - ∑ i ∈ s, a i|}) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro δ hδ; simp only [Finset.sum_empty]
    simp_rw [show ∀ n, {ω : Ω n | δ ≤ |(0 : ℝ) - 0|} = ∅ from fun _ ↦ by ext _; simp [hδ],
      measureReal_empty]; exact tendsto_const_nhds
  | @insert x s hx ih =>
    intro δ hδ; simp_rw [Finset.sum_insert hx]
    exact tendsto_measureReal_abs_add_ge_const (hf x (Finset.mem_insert_self x s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) δ hδ

private lemma tendsto_measureReal_abs_mul_ge {κ : Type*} {Ω : κ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter
    κ} {f g : ∀ n, Ω n → ℝ} {a b : ℝ} (hf : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ |f n ω -
    a|}) l (𝓝 0)) (hg : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ |g n ω - b|}) l (𝓝 0)) : ∀ δ >
    0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ |f n ω * g n ω - a * b|}) l (𝓝 0) := by
  intro δ hδ
  let C₁ : ℝ := |a| + 1; let C₂ : ℝ := |b| + 1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  let η₁ : ℝ := min 1 (δ / (2 * C₂)); let η₂ : ℝ := δ / (2 * C₁)
  have hSub : ∀ n, {ω : Ω n | δ ≤ |f n ω * g n ω - a * b|} ⊆
      {ω : Ω n | η₁ ≤ |f n ω - a|} ∪ {ω : Ω n | η₂ ≤ |g n ω - b|} := fun n ω hω ↦ by
    by_contra hNot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hNot
    rcases hNot with ⟨hf_lt, hg_lt⟩
    have hf_bd : |f n ω| ≤ C₁ := by
      have htri : |f n ω| ≤ |f n ω - a| + |a| := by
        simpa only [sub_add_cancel] using abs_add_le (f n ω - a) a
      linarith [hf_lt.le.trans (min_le_left _ _)]
    have hId : f n ω * g n ω - a * b = f n ω * (g n ω - b) + (f n ω - a) * b := by ring
    have hTerm1 : |f n ω| * |g n ω - b| < C₁ * η₂ :=
      (mul_le_mul_of_nonneg_right hf_bd (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hg_lt hC₁)
    have hTerm2 : |f n ω - a| * |b| < (δ / (2 * C₂)) * C₂ :=
      (mul_le_mul_of_nonneg_left (by dsimp [C₂]; linarith) (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right (hf_lt.trans_le (min_le_right _ _)) hC₂)
    have hLt : |f n ω * g n ω - a * b| < δ := by
      calc |f n ω * g n ω - a * b|
          ≤ |f n ω| * |g n ω - b| + |f n ω - a| * |b| := by
            simpa only [hId, abs_mul] using abs_add_le (f n ω * (g n ω - b)) ((f n ω - a) * b)
        _ < C₁ * η₂ + (δ / (2 * C₂)) * C₂ := add_lt_add hTerm1 hTerm2
        _ = δ := by dsimp [η₂]; field_simp [hC₁.ne', hC₂.ne']; ring
    exact (not_le_of_gt hLt) hω
  refine squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (measureReal_mono (hSub n) (measure_ne_top (P n) _)).trans (measureReal_union_le _ _))
    (by simpa using (hf η₁ (lt_min zero_lt_one (by positivity))).add (hg η₂ (by positivity)))

private lemma tendsto_measureReal_pair_dist_ge {κ : Type*} {Ω : κ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter κ}
    {X : ∀ n, Ω n → α} {x₀ : α} {Y : ∀ n, Ω n → β} {y₀ : β}
    (hX : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X n ω) x₀}) l (𝓝 0))
    (hY : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (Y n ω) y₀}) l (𝓝 0)) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X n ω, Y n ω) (x₀, y₀)}) l (𝓝 0) := by
  intro δ hδ
  have hSub : ∀ n, {ω : Ω n | δ ≤ dist (X n ω, Y n ω) (x₀, y₀)} ⊆
      {ω : Ω n | δ ≤ dist (X n ω) x₀} ∪ {ω : Ω n | δ ≤ dist (Y n ω) y₀} := fun n ω hω ↦ by
    simpa only [Set.mem_union, Set.mem_ofPred_eq, Prod.dist_eq, le_max_iff] using hω
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (measureReal_mono (hSub n) (measure_ne_top (P n) _)).trans
      (measureReal_union_le _ _))
    (by simpa using (hX δ hδ).add (hY δ hδ))

private lemma continuous_scoreFactorProd {p q : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (z₀ : EuclideanSpace ℝ (Fin q)) (r c : ParamIdx p q) : Continuous (fun p' : EuclideanSpace ℝ
    (Fin p) × EuclideanSpace ℝ (ParamIdx p q) ↦ glmScoreFactor h p'.1 z₀ p'.2 r * glmScoreFactor h
    p'.1 z₀ p'.2 c) := by
  have hSc : Continuous (fun p' : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (ParamIdx p q) ↦
      glmScoreFactor h p'.1 z₀ p'.2) :=
    (hh.continuous_deriv_one.comp
      (((continuous_designVec_left z₀).comp continuous_fst).inner continuous_snd)).smul
      ((continuous_designVec_left z₀).comp continuous_fst)
  exact ((PiLp.continuous_apply 2 (fun _ : ParamIdx p q ↦ ℝ) r).comp hSc).mul
    ((PiLp.continuous_apply 2 (fun _ : ParamIdx p q ↦ ℝ) c).comp hSc)

private theorem tendsto_measureReal_sandwich_entry {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P
    n)] {l : Filter κ} (JHat VHat : ∀ n, Ω n → Matrix ι ι ℝ) (J₀ V₀ : Matrix ι ι ℝ) (hJ₀ : J₀.det ≠
    0) (hJ : ∀ r c δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ |JHat n ω r c - J₀ r c|}) l (𝓝
    0)) (hV : ∀ r c δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ |VHat n ω r c - V₀ r c|}) l (𝓝
    0)) : ∀ r c δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ |((JHat n ω)⁻¹ * VHat n ω * (JHat n
    ω)⁻¹) r c - (J₀⁻¹ * V₀ * J₀⁻¹) r c|}) l (𝓝 0) := by
  have hContInv : ContinuousAt Inv.inv J₀ :=
    continuousAt_matrix_inv J₀ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hJ₀)
  have hJInv : ∀ r c δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ |(JHat n ω)⁻¹ r c - J₀⁻¹ r c|})
      l (𝓝 0) := fun r c _ hδ ↦ tendsto_measureReal_abs_sub_ge_of_continuousAt hContInv hJ r c hδ
  have hMul : ∀ (AHat BHat : ∀ n, Ω n → Matrix ι ι ℝ) (A₀ B₀ : Matrix ι ι ℝ),
      (∀ r c δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ |AHat n ω r c - A₀ r c|}) l (𝓝 0)) →
      (∀ r c δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ |BHat n ω r c - B₀ r c|}) l (𝓝 0)) →
      ∀ r c δ, 0 < δ → Tendsto (fun n ↦ (P n).real
        {ω | δ ≤ |(AHat n ω * BHat n ω) r c - (A₀ * B₀) r c|}) l (𝓝 0) :=
    fun AHat BHat A₀ B₀ hA hB r c δ hδ ↦ by
      simp only [Matrix.mul_apply]; exact tendsto_measureReal_abs_finset_sum_ge Finset.univ
        (fun k n ω ↦ AHat n ω r k * BHat n ω k c) (fun k ↦ A₀ r k * B₀ k c)
        (fun k _ ↦ tendsto_measureReal_abs_mul_ge (hA r k) (hB k c)) δ hδ
  exact hMul (fun n ω ↦ (JHat n ω)⁻¹ * VHat n ω) (fun n ω ↦ (JHat n ω)⁻¹) (J₀⁻¹ * V₀) J₀⁻¹
    (hMul (fun n ω ↦ (JHat n ω)⁻¹) VHat J₀⁻¹ V₀ hJInv hV) hJInv

private lemma tendsto_measureReal_ratio_sub {κ : Type*} {Ω : κ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {l : Filter κ} {r : κ → ℝ} {α : ℝ} (hRatio
    : Tendsto r l (𝓝 α)) : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {_ω : Ω n | δ ≤ |r n - α|}) l (𝓝 0)
    := fun δ hδ ↦ by
  refine tendsto_const_nhds.congr' ((Metric.tendsto_nhds.mp hRatio δ hδ).mono fun n hn ↦ ?_)
  have hEmpty : {_ω : Ω n | δ ≤ |r n - α|} = ∅ := by ext _; simp [(Real.dist_eq _ _ ▸ hn).not_ge]
  change 0 = (P n).real {_ω : Ω n | δ ≤ |r n - α|}; rw [hEmpty, measureReal_empty]

private lemma tendsto_measureReal_avg_cross_zero {κ : Type*} {Ω : κ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] {l : Filter
    κ} (n_k : κ → ℕ) (tot : κ → ℕ) (hle : ∀ n, n_k n ≤ tot n) (e : ∀ n, Fin (n_k n) → Ω n → ℝ)
    (C_err : ℝ) (he_bdd : ∀ n i ω, |e n i ω| ≤ C_err) (Δ : ∀ n, Ω n → ℝ) (hΔ : ∀ η > 0, Tendsto (fun
    n ↦ (P n).real {ω | η ≤ |Δ n ω|}) l (𝓝 0)) : ∀ r' > 0, Tendsto (fun n ↦ (P n).real {ω | r' ≤
    |((n_k n : ℝ) / (tot n : ℝ)) * ((n_k n : ℝ)⁻¹ * ∑ i : Fin (n_k n), (2 * e n i ω * Δ n ω + Δ n ω
    ^ 2))|}) l (𝓝 0) := by
  intro r' hr'; let C' : ℝ := max C_err 0; let δ₀ : ℝ := min 1 (r' / (2 * C' + 2))
  have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hΔ δ₀ hδ₀)
  by_cases hN0 : n_k n = 0
  · simp [hN0, hr'.not_ge, measureReal_nonneg]
  · have hNpos : (0 : ℝ) < n_k n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hTotPos : (0 : ℝ) < tot n :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pos_of_ne_zero hN0) (hle n))
    have hRatioLe : |(n_k n : ℝ) / (tot n : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one hTotPos]; exact Nat.cast_le.mpr (hle n)
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top (P n) _)
    by_contra hNot; simp only [Set.mem_ofPred_eq, not_le] at hNot
    have hΔ1 : |Δ n ω| ≤ 1 := hNot.le.trans (min_le_left _ _)
    have hΔ2 : |Δ n ω| < r' / (2 * C' + 2) := hNot.trans_le (min_le_right _ _)
    have hTermBd : ∀ i : Fin (n_k n), |2 * e n i ω * Δ n ω + Δ n ω ^ 2| ≤ (2 * C' + 1) * |Δ n ω| :=
      fun i ↦ by
        have hεi : |e n i ω| ≤ C' := (he_bdd n i ω).trans (le_max_left _ _)
        calc |2 * e n i ω * Δ n ω + Δ n ω ^ 2|
            ≤ |2 * e n i ω * Δ n ω| + |Δ n ω ^ 2| := abs_add_le _ _
          _ = 2 * |e n i ω| * |Δ n ω| + |Δ n ω| * |Δ n ω| := by
              rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, sq, abs_mul]
          _ ≤ 2 * C' * |Δ n ω| + 1 * |Δ n ω| := add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hεi zero_le_two) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hΔ1 (abs_nonneg _))
          _ = (2 * C' + 1) * |Δ n ω| := by ring
    have hAvgBd : |(n_k n : ℝ)⁻¹ * ∑ i : Fin (n_k n), (2 * e n i ω * Δ n ω + Δ n ω ^ 2)| ≤
        (2 * C' + 1) * |Δ n ω| := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
      calc (n_k n : ℝ)⁻¹ * |∑ i : Fin (n_k n), (2 * e n i ω * Δ n ω + Δ n ω ^ 2)|
          ≤ (n_k n : ℝ)⁻¹ * ∑ i : Fin (n_k n), |2 * e n i ω * Δ n ω + Δ n ω ^ 2| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
        _ ≤ (n_k n : ℝ)⁻¹ * ∑ _ : Fin (n_k n), ((2 * C' + 1) * |Δ n ω|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hTermBd i)
              (inv_nonneg.mpr hNpos.le)
        _ = (2 * C' + 1) * |Δ n ω| := by
            simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hNpos.ne']
    have hLt : |((n_k n : ℝ) / (tot n : ℝ)) * ((n_k n : ℝ)⁻¹ *
        ∑ i : Fin (n_k n), (2 * e n i ω * Δ n ω + Δ n ω ^ 2))| < r' := calc
      |((n_k n : ℝ) / (tot n : ℝ)) * ((n_k n : ℝ)⁻¹ *
          ∑ i : Fin (n_k n), (2 * e n i ω * Δ n ω + Δ n ω ^ 2))|
          = |(n_k n : ℝ) / (tot n : ℝ)| * |(n_k n : ℝ)⁻¹ *
              ∑ i : Fin (n_k n), (2 * e n i ω * Δ n ω + Δ n ω ^ 2)| := abs_mul _ _
      _ ≤ 1 * ((2 * C' + 1) * |Δ n ω|) := mul_le_mul hRatioLe hAvgBd (abs_nonneg _) zero_le_one
      _ ≤ (2 * C' + 2) * |Δ n ω| := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith [le_max_right C_err 0])
            (abs_nonneg _)
      _ < (2 * C' + 2) * (r' / (2 * C' + 2)) := mul_lt_mul_of_pos_left hΔ2 (by positivity)
      _ = r' := mul_div_cancel₀ r' (by positivity)
    exact (not_le_of_gt hLt) hω

private lemma tendsto_measureReal_lagoEstV_block_sq
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ}
    (n_k tot : κ → ℕ) (hle : ∀ n, n_k n ≤ tot n)
    (hN_top : Tendsto n_k l atTop)
    (α_k : ℝ) (hRatio_k : Tendsto (fun n ↦ (n_k n : ℝ) / (tot n : ℝ)) l (𝓝 α_k))
    (e : ∀ n, Fin (n_k n) → Ω n → ℝ) (he_meas : ∀ n i, Measurable (e n i))
    (he_indep : ∀ n, iIndepFun (e n) (P n))
    (ν_k : Measure ℝ)
    (he_map : ∀ n i, Measure.map (e n i) (P n) = ν_k)
    (σSq_k : ℝ) (hσSq_k : ∫ x, x ^ 2 ∂ν_k = σSq_k)
    {C_err : ℝ} (he_bdd : ∀ n i ω, |e n i ω| ≤ C_err)
    (Δμ : ∀ n, Ω n → ℝ)
    (hΔμ_conv : ∀ η' > 0, Tendsto (fun n ↦ (P n).real {ω | η' ≤ |Δμ n ω|}) l (𝓝 0))
    (y_sub : ∀ n, Fin (n_k n) → Ω n → ℝ)
    (hy_sub : ∀ n i ω, y_sub n i ω = e n i ω + Δμ n ω) :
    ∀ η > 0, Tendsto (fun n ↦ (P n).real {ω | η ≤
      |(tot n : ℝ)⁻¹ * ∑ i : Fin (n_k n), y_sub n i ω ^ 2 - α_k * σSq_k|}) l (𝓝 0) := by
  intro η hη
  let X_sq : ∀ n, Fin (n_k n) → Ω n → ℝ := fun n i ω ↦ e n i ω ^ 2 - σSq_k
  have hX_meas : ∀ n i, Measurable (X_sq n i) := fun n i ↦
    ((he_meas n i).pow_const 2).sub_const _
  have hX_indep : ∀ n, iIndepFun (X_sq n) (P n) := fun n ↦
    (he_indep n).comp (fun _ x ↦ x ^ 2 - σSq_k)
      fun _ ↦ (measurable_id.pow_const 2).sub_const _
  have hX_mean : ∀ n i, ∫ ω, X_sq n i ω ∂(P n) = 0 := fun n i ↦ by
    have hInt1 : Integrable (fun ω ↦ e n i ω ^ 2) (P n) :=
      Integrable.of_bound ((he_meas n i).pow_const 2).aestronglyMeasurable
        (max C_err (0 : ℝ) ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_sq, ← sq_abs (e n i ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((he_bdd n i ω).trans (le_max_left _ _)) 2)
    change ∫ ω, (e n i ω ^ 2 - σSq_k) ∂(P n) = 0
    rw [integral_sub hInt1 (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
      one_mul, integral_error_comp (he_meas n i) (he_map n i) (continuous_pow 2),
      hσSq_k, sub_self]
  have hX_bdd : ∀ n i ω, ‖X_sq n i ω‖ ≤ max C_err (0 : ℝ) ^ 2 + |σSq_k| := fun n i ω ↦ by
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_sq, ← sq_abs (e n i ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((he_bdd n i ω).trans (le_max_left _ _)) 2
  have hWLLN : ∀ δ' > 0, Tendsto (fun n ↦ (P n).real
      {ω | δ' ≤ ‖(n_k n : ℝ)⁻¹ • ∑ i : Fin (n_k n), X_sq n i ω‖}) l (𝓝 0) :=
    tendsto_measureReal_inv_mul_sum_norm_ge_of_indep hN_top X_sq hX_meas hX_indep hX_mean hX_bdd
  let T₁ : ∀ n, Ω n → ℝ := fun n ω ↦ ((n_k n : ℝ) / (tot n : ℝ)) *
    ((n_k n : ℝ)⁻¹ * ∑ i : Fin (n_k n), e n i ω ^ 2)
  let T₂ : ∀ n, Ω n → ℝ := fun n ω ↦ ((n_k n : ℝ) / (tot n : ℝ)) *
    ((n_k n : ℝ)⁻¹ * ∑ i : Fin (n_k n), (2 * e n i ω * Δμ n ω + Δμ n ω ^ 2))
  have hAvg_sq : ∀ δ' > 0, Tendsto (fun n ↦ (P n).real
      {ω | δ' ≤ |(n_k n : ℝ)⁻¹ * ∑ i : Fin (n_k n), e n i ω ^ 2 - σSq_k|}) l (𝓝 0) :=
    fun δ' hδ' ↦ (hWLLN δ' hδ').congr' ((hN_top.eventually_ge_atTop 1).mono fun n hn ↦ by
      have hNpos : (0 : ℝ) < n_k n := Nat.cast_pos.mpr hn
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, smul_eq_mul, Real.norm_eq_abs, X_sq,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hNpos.ne'])
  have hT₁_conv : ∀ δ' > 0, Tendsto (fun n ↦ (P n).real
      {ω | δ' ≤ |T₁ n ω - α_k * σSq_k|}) l (𝓝 0) :=
    tendsto_measureReal_abs_mul_ge (tendsto_measureReal_ratio_sub hRatio_k) hAvg_sq
  have hT₂_conv : ∀ η' > 0, Tendsto (fun n ↦ (P n).real
      {ω | η' ≤ |T₂ n ω - 0|}) l (𝓝 0) := fun η' hη' ↦ by
    simpa only [sub_zero] using tendsto_measureReal_avg_cross_zero n_k tot hle e C_err he_bdd
      Δμ hΔμ_conv η' hη'
  have hSumT := tendsto_measureReal_abs_add_ge_const (f := T₁) (g := T₂)
    (a := α_k * σSq_k) (b := 0) hT₁_conv hT₂_conv
  refine (hSumT η hη).congr' ((hN_top.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hNne : (n_k n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  congr 1; ext ω
  have hEqS : (tot n : ℝ)⁻¹ * ∑ i : Fin (n_k n), y_sub n i ω ^ 2 = T₁ n ω + T₂ n ω := by
    have hSq : ∀ i, y_sub n i ω ^ 2 =
        e n i ω ^ 2 + (2 * e n i ω * Δμ n ω + Δμ n ω ^ 2) := fun i ↦ by
      rw [hy_sub]; ring
    simp_rw [hSq]; rw [Finset.sum_add_distrib, mul_add]; dsimp [T₁, T₂]
    congr 1 <;> field_simp [hNne]
  simp only [Set.mem_ofPred_eq, hEqS, add_zero]

/-- **Entrywise consistency in probability of the empirical plug-in sensitivity matrix
`lagoEstJ`** (Appendix `\ref{an_appendix_generallink}`, eq. `(\ref{estimator J})`): under $C^1$
inverse link `h`, converging sample-size ratios, converging interventions, continuous adherence
maps, and `βHat →_P βStar`, each entry of `lagoEstJ` converges in probability to the corresponding
entry of `lagoInfoJ`. -/
theorem tendsto_measureReal_lagoEstJ_entry
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n,
    IsFiniteMeasure (P n)] {l : Filter κ} {K p q : ℕ} {J : Fin K → ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1
    h) (βStar : EuclideanSpace ℝ (ParamIdx p q)) (N : κ → (k : Fin K) → Fin (J k) → ℕ) (α : (k : Fin
    K) → Fin (J k) → ℝ) (hRatio : ∀ k j, Tendsto (fun n ↦ (N n k j : ℝ) / (totalSampleSize J (N n) :
    ℝ)) l (𝓝 (α k j))) (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q)) (X_rec : ∀ n (k :
    Fin K), Ω n → (Fin (J k) → EuclideanSpace ℝ (Fin p))) (hAdh : (k : Fin K) → Fin (J k) →
    EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (hhAdh_cont : ∀ k j, Continuous (hAdh k j))
    (xLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p)) (hX_conv : ∀ k j δ, 0 < δ → Tendsto
    (fun n ↦ (P n).real {ω | δ ≤ dist (X_rec n k ω j) (xLim k j)}) l (𝓝 0)) (βHat : ∀ n, Ω n →
    EuclideanSpace ℝ (ParamIdx p q)) (hβHat_conv : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
    dist (βHat n ω) βStar}) l (𝓝 0)) : ∀ (r c : ParamIdx p q) (δ : ℝ), 0 < δ → Tendsto (fun n ↦ (P
    n).real {ω | δ ≤ |lagoEstJ h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z (βHat n ω) r c -
    lagoInfoJ h J α (fun k j ↦ hAdh k j (xLim k j)) z βStar r c|}) l (𝓝 0) := by
  intro r c δ hδ
  simp only [lagoEstJ_def, lagoInfoJ_def, Matrix.sum_apply, Matrix.smul_apply, outerProd_apply,
    smul_eq_mul]
  refine tendsto_measureReal_abs_finset_sum_ge Finset.univ _ _ (fun k _ ↦
    tendsto_measureReal_abs_finset_sum_ge Finset.univ _ _ (fun j _ ↦
      tendsto_measureReal_abs_mul_ge (tendsto_measureReal_ratio_sub (hRatio k j)) fun η hη ↦ by
        have hA := tendsto_measureReal_actualIntervention_dist_ge (fun n ω ↦ X_rec n k ω j)
          (xLim k j) (hAdh k j) (hX_conv k j) (hhAdh_cont k j).continuousAt
        simpa only [Real.dist_eq] using tendsto_measureReal_dist_ge_of_continuousAt
          (tendsto_measureReal_pair_dist_ge hA hβHat_conv)
          (continuous_scoreFactorProd hh (z k j) r c).continuousAt η hη)) δ hδ

/-- **Entrywise consistency in probability of the empirical plug-in sandwich meat matrix
`lagoEstV`** (Appendix `\ref{an_appendix_generallink}`, eq. `(\ref{estimator V})`): under $C^1$
inverse link `h`, diverging sample sizes with positive proportions, converging interventions,
bounded errors with second moments `σSq`, outcome-level conditional independence, and
`βHat →_P βStar`, each entry of `lagoEstV` converges in probability to the corresponding entry of
`lagoMeatV`. -/
theorem tendsto_measureReal_lagoEstV_entry
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)] {P : ∀
    n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ} {K p q : ℕ} {J : Fin K → ℕ}
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (βStar : EuclideanSpace ℝ (ParamIdx p q)) (N : κ → (k : Fin K)
    → Fin (J k) → ℕ) (htot : Tendsto (fun n ↦ (totalSampleSize J (N n) : ℝ)) l atTop) (α : (k : Fin
    K) → Fin (J k) → ℝ) (hα_pos : ∀ k j, 0 < α k j) (hRatio : ∀ k j, Tendsto (fun n ↦ (N n k j : ℝ)
    / (totalSampleSize J (N n) : ℝ)) l (𝓝 (α k j))) (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ
    (Fin q)) (X_rec : ∀ n (k : Fin K), Ω n → (Fin (J k) → EuclideanSpace ℝ (Fin p))) (hX_meas : ∀ n
    k, Measurable (X_rec n k)) (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin p)) (hhAdh_cont : ∀ k j, Continuous (hAdh k j)) (xLim : (k : Fin K) → Fin
    (J k) → EuclideanSpace ℝ (Fin p)) (hX_conv : ∀ k j δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ
    ≤ dist (X_rec n k ω j) (xLim k j)}) l (𝓝 0)) (ε : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j)
    → Ω n → ℝ) (hε_meas : ∀ n k j i, Measurable (ε n k j i)) (ν_center : (k : Fin K) → Fin (J k) →
    Measure ℝ) [∀ k j, IsProbabilityMeasure (ν_center k j)] (σSq : (k : Fin K) → Fin (J k) → ℝ)
    (hσSq : ∀ k j, ∫ e, e ^ 2 ∂(ν_center k j) = σSq k j) {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j
    i ω| ≤ C_err) (Y : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ) (hY_eq : ∀ n k j i
    ω, Y n k j i ω = glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω) (hCI : ∀ n (k
    : Fin K), CondIndep ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin
    p))).comap (X_rec n k)) (MeasurableSpace.comap (fun ω (m : Fin k) ↦ ((fun j ↦ hAdh (finCastPred
    k m) j (X_rec n (finCastPred k m) ω j)), fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N n
    (finCastPred k m) j)) ↦ Y n (finCastPred k m) r.1 r.2 ω)) inferInstance) (MeasurableSpace.comap
    (fun ω ↦ ((fun j ↦ hAdh k j (X_rec n k ω j)), fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦ Y n k
    r.1 r.2 ω)) inferInstance) (hX_meas n k).comap_le (P n)) (hCondLaw : ∀ n (k : Fin K) (s : Set
    ((Σ j : Fin (J k), Fin (N n k j)) → ℝ)), MeasurableSet s → (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
    (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) | (inferInstance :
    MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap (X_rec n k)] =ᵐ[P n] fun _ ↦
    (Measure.pi (fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦ ν_center k r.1)).real s) (βHat : ∀ n, Ω
    n → EuclideanSpace ℝ (ParamIdx p q)) (hβHat_conv : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
    dist (βHat n ω) βStar}) l (𝓝 0)) : ∀ (r c : ParamIdx p q) (δ : ℝ), 0 < δ → Tendsto (fun n ↦ (P
    n).real {ω | δ ≤ |lagoEstV h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z (fun k j i ↦ Y n k j
    i ω) (βHat n ω) r c - lagoMeatV h J α σSq (fun k j ↦ hAdh k j (xLim k j)) z βStar r c|}) l (𝓝 0)
    := by
  intro r c δ hδ
  have hCI_err := condIndep_err_of_outcomes hh.continuous βStar N z X_rec hX_meas hAdh
    hhAdh_cont ε Y hε_meas hY_eq hCI
  have hIndep := fun n ↦ iIndepFun_all_errors J (N n) (X_rec n) (hX_meas n)
    (fun k x j ↦ hAdh k j (x j))
    (fun k ↦ measurable_pi_iff.mpr fun j ↦ (hhAdh_cont k j).measurable.comp (measurable_pi_apply j))
    (ε n) (hε_meas n) ν_center (hCI_err n) (hCondLaw n)
  have hEstV_eq : ∀ n ω, lagoEstV h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
        (fun k j i ↦ Y n k j i ω) (βHat n ω) r c =
      ∑ k : Fin K, ∑ j : Fin (J k), ((totalSampleSize J (N n) : ℝ)⁻¹ * ∑ i : Fin (N n k j),
          (Y n k j i ω - glmMean h (hAdh k j (X_rec n k ω j)) (z k j) (βHat n ω)) ^ 2) *
        (glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) (βHat n ω) r *
          glmScoreFactor h (hAdh k j (X_rec n k ω j)) (z k j) (βHat n ω) c) := fun n ω ↦ by
    simp only [lagoEstV_def, Matrix.smul_apply, Matrix.sum_apply, outerProd_apply, smul_eq_mul,
      one_div]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc]
  simp_rw [hEstV_eq]
  simp only [lagoMeatV_def, Matrix.sum_apply, Matrix.smul_apply, outerProd_apply, smul_eq_mul]
  refine tendsto_measureReal_abs_finset_sum_ge Finset.univ _ _ (fun k _ ↦
    tendsto_measureReal_abs_finset_sum_ge Finset.univ _ _ (fun j _ ↦ ?_)) δ hδ
  have hPair := tendsto_measureReal_pair_dist_ge (tendsto_measureReal_actualIntervention_dist_ge
    (fun n ω ↦ X_rec n k ω j) (xLim k j) (hAdh k j) (hX_conv k j) (hhAdh_cont k j).continuousAt)
    hβHat_conv
  refine tendsto_measureReal_abs_mul_ge (fun η hη ↦ ?_) (fun η hη ↦ ?_)
  · have hN_top := tendsto_natCast_of_ratio_pos (hα_pos k j) htot (hRatio k j)
    let Δμ : ∀ n, Ω n → ℝ := fun n ω ↦ glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar -
      glmMean h (hAdh k j (X_rec n k ω j)) (z k j) (βHat n ω)
    have hΔμ_conv : ∀ η' > 0, Tendsto (fun n ↦ (P n).real {ω | η' ≤ |Δμ n ω|}) l (𝓝 0) :=
      fun η' hη' ↦ by
        have hg : Continuous
            (fun p' : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (ParamIdx p q) ↦
              glmMean h p'.1 (z k j) βStar - glmMean h p'.1 (z k j) p'.2) :=
          ((continuous_glmMean hh.continuous).comp
            ((continuous_fst.prodMk continuous_const).prodMk continuous_const)).sub
            ((continuous_glmMean hh.continuous).comp
              ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
        simpa only [Real.dist_eq, sub_self, sub_zero] using
          tendsto_measureReal_dist_ge_of_continuousAt hPair hg.continuousAt η' hη'
    have he_indep : ∀ n, iIndepFun (ε n k j) (P n) := fun n ↦ by
      let idxMap : Fin (N n k j) → (Σ k' : Fin K, Σ j' : Fin (J k'), Fin (N n k' j')) :=
        fun i ↦ ⟨k, j, i⟩
      have hidx : Function.Injective idxMap := fun i₁ i₂ h ↦ by
        have : (⟨k, j, i₁⟩ : Σ k' : Fin K, Σ j' : Fin (J k'), Fin (N n k' j')) =
            ⟨k, j, i₂⟩ := h
        cases this; rfl
      exact (hIndep n).1.precomp (g := idxMap) hidx
    have hle : ∀ n, N n k j ≤ totalSampleSize J (N n) := fun n ↦ by
      rw [totalSampleSize_def]
      exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k' ↦ ∑ j' : Fin (J k'), N n k' j')
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
    exact tendsto_measureReal_lagoEstV_block_sq (fun n ↦ N n k j)
      (fun n ↦ totalSampleSize J (N n)) hle hN_top (α k j) (hRatio k j)
      (fun n ↦ ε n k j) (fun n i ↦ hε_meas n k j i) he_indep (ν_center k j)
      (fun n i ↦ (hIndep n).2 k j i) (σSq k j) (hσSq k j) (fun n i ω ↦ hε_bdd n k j i ω)
      Δμ hΔμ_conv
      (fun n i ω ↦ Y n k j i ω - glmMean h (hAdh k j (X_rec n k ω j)) (z k j) (βHat n ω))
      (fun n i ω ↦ by rw [hY_eq]; dsimp [Δμ]; ring) η hη
  · simpa only [Real.dist_eq] using tendsto_measureReal_dist_ge_of_continuousAt
      hPair (continuous_scoreFactorProd hh (z k j) r c).continuousAt η hη

/-- **Entrywise consistency in probability of the $K$-stage empirical sandwich covariance
estimator `lagoEstSandwichCov`** (Appendix `\ref{an_appendix_generallink}`, eqs.
`(\ref{estimator J})`--`(\ref{estimator V})`). -/
theorem tendsto_measureReal_lagoEstSandwichCov_entry
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)] {P : ∀
    n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ} {K p q : ℕ} {J : Fin K → ℕ}
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (βStar : EuclideanSpace ℝ (ParamIdx p q)) (N : κ → (k : Fin K)
    → Fin (J k) → ℕ) (htot : Tendsto (fun n ↦ (totalSampleSize J (N n) : ℝ)) l atTop) (α : (k : Fin
    K) → Fin (J k) → ℝ) (hα_pos : ∀ k j, 0 < α k j) (hRatio : ∀ k j, Tendsto (fun n ↦ (N n k j : ℝ)
    / (totalSampleSize J (N n) : ℝ)) l (𝓝 (α k j))) (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ
    (Fin q)) (X_rec : ∀ n (k : Fin K), Ω n → (Fin (J k) → EuclideanSpace ℝ (Fin p))) (hX_meas : ∀ n
    k, Measurable (X_rec n k)) (hAdh : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin p)) (hhAdh_cont : ∀ k j, Continuous (hAdh k j)) (xLim : (k : Fin K) → Fin
    (J k) → EuclideanSpace ℝ (Fin p)) (hX_conv : ∀ k j δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ
    ≤ dist (X_rec n k ω j) (xLim k j)}) l (𝓝 0)) (ε : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j)
    → Ω n → ℝ) (hε_meas : ∀ n k j i, Measurable (ε n k j i)) (ν_center : (k : Fin K) → Fin (J k) →
    Measure ℝ) [∀ k j, IsProbabilityMeasure (ν_center k j)] (σSq : (k : Fin K) → Fin (J k) → ℝ)
    (hσSq : ∀ k j, ∫ e, e ^ 2 ∂(ν_center k j) = σSq k j) {C_err : ℝ} (hε_bdd : ∀ n k j i ω, |ε n k j
    i ω| ≤ C_err) (Y : ∀ n (k : Fin K) (j : Fin (J k)), Fin (N n k j) → Ω n → ℝ) (hY_eq : ∀ n k j i
    ω, Y n k j i ω = glmMean h (hAdh k j (X_rec n k ω j)) (z k j) βStar + ε n k j i ω) (hCI : ∀ n (k
    : Fin K), CondIndep ((inferInstance : MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin
    p))).comap (X_rec n k)) (MeasurableSpace.comap (fun ω (m : Fin k) ↦ ((fun j ↦ hAdh (finCastPred
    k m) j (X_rec n (finCastPred k m) ω j)), fun r : (Σ j : Fin (J (finCastPred k m)), Fin (N n
    (finCastPred k m) j)) ↦ Y n (finCastPred k m) r.1 r.2 ω)) inferInstance) (MeasurableSpace.comap
    (fun ω ↦ ((fun j ↦ hAdh k j (X_rec n k ω j)), fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦ Y n k
    r.1 r.2 ω)) inferInstance) (hX_meas n k).comap_le (P n)) (hCondLaw : ∀ n (k : Fin K) (s : Set
    ((Σ j : Fin (J k), Fin (N n k j)) → ℝ)), MeasurableSet s → (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
    (fun ω (r : Σ j : Fin (J k), Fin (N n k j)) ↦ ε n k r.1 r.2 ω) | (inferInstance :
    MeasurableSpace (Fin (J k) → EuclideanSpace ℝ (Fin p))).comap (X_rec n k)] =ᵐ[P n] fun _ ↦
    (Measure.pi (fun r : (Σ j : Fin (J k), Fin (N n k j)) ↦ ν_center k r.1)).real s) (hJ_posDef :
    (lagoInfoJ h J α (fun k j ↦ hAdh k j (xLim k j)) z βStar).PosDef) (βHat : ∀ n, Ω n →
    EuclideanSpace ℝ (ParamIdx p q)) (hβHat_conv : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
    dist (βHat n ω) βStar}) l (𝓝 0)) : ∀ (r c : ParamIdx p q) (δ : ℝ), 0 < δ → Tendsto (fun n ↦ (P
    n).real {ω | δ ≤ |lagoEstSandwichCov h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z (fun k j i
    ↦ Y n k j i ω) (βHat n ω) r c - lagoSandwichCov h J α σSq (fun k j ↦ hAdh k j (xLim k j)) z
    βStar r c|}) l (𝓝 0) := by
  simp only [lagoEstSandwichCov_def, lagoSandwichCov_def]
  exact tendsto_measureReal_sandwich_entry
    (fun n ω ↦ lagoEstJ h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z (βHat n ω))
    (fun n ω ↦ lagoEstV h J (N n) (fun k j ↦ hAdh k j (X_rec n k ω j)) z
      (fun k j i ↦ Y n k j i ω) (βHat n ω))
    (lagoInfoJ h J α (fun k j ↦ hAdh k j (xLim k j)) z βStar)
    (lagoMeatV h J α σSq (fun k j ↦ hAdh k j (xLim k j)) z βStar) hJ_posDef.det_pos.ne'
    (tendsto_measureReal_lagoEstJ_entry hh βStar N α hRatio z X_rec hAdh hhAdh_cont xLim
      hX_conv βHat hβHat_conv)
    (tendsto_measureReal_lagoEstV_entry hh βStar N htot α hα_pos hRatio z X_rec hX_meas hAdh
      hhAdh_cont xLim hX_conv ε hε_meas ν_center σSq hσSq hε_bdd Y hY_eq hCI hCondLaw
      βHat hβHat_conv)

/-- **Entrywise consistency in probability of the two-stage empirical sandwich covariance
estimator `lagoEstSandwichCov2`** (Theorem `\ref{AN_thm}`, eq. `(\ref{variance_main_body})`, and
eqs. `(\ref{estimator J})`--`(\ref{estimator V})`). -/
theorem tendsto_measureReal_lagoEstSandwichCov2_entry
    {κ : Type*} {Ω : κ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)] {P : ∀
    n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {l : Filter κ} {p q J₁ J₂ : ℕ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (βStar : EuclideanSpace ℝ (ParamIdx p q)) (N₁ : κ → Fin J₁ → ℕ) (N₂ : κ →
    Fin J₂ → ℕ) (htot : Tendsto (fun n ↦ (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) l atTop) (α₁ :
    Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ) (hα₁ : ∀ j, 0 < α₁ j) (hα₂ : ∀ j, 0 < α₂ j) (hRatio₁ : ∀ j,
    Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) l (𝓝 (α₁ j)))
    (hRatio₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) l (𝓝
    (α₂ j))) (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q)) (x₁ :
    Fin J₁ → EuclideanSpace ℝ (Fin p)) (X₂ : ∀ n, Ω n → (Fin J₂ → EuclideanSpace ℝ (Fin p)))
    (hX₂_meas : ∀ n, Measurable (X₂ n)) (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace
    ℝ (Fin p)) (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (hhAdh₁_cont :
    ∀ j, Continuous (hAdh₁ j)) (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j)) (x₂ : Fin J₂ →
    EuclideanSpace ℝ (Fin p)) (hX₂_conv : ∀ j δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist
    (X₂ n ω j) (x₂ j)}) l (𝓝 0)) (ε₁ : ∀ n (j : Fin J₁), Fin (N₁ n j) → Ω n → ℝ) (ε₂ : ∀ n (j : Fin
    J₂), Fin (N₂ n j) → Ω n → ℝ) (hε₁_meas : ∀ n j i, Measurable (ε₁ n j i)) (hε₂_meas : ∀ n j i,
    Measurable (ε₂ n j i)) (ν₁ : Fin J₁ → Measure ℝ) (ν₂ : Fin J₂ → Measure ℝ) [∀ j,
    IsProbabilityMeasure (ν₁ j)] [∀ j, IsProbabilityMeasure (ν₂ j)] (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin
    J₂ → ℝ) (hσSq₁ : ∀ j, ∫ e, e ^ 2 ∂(ν₁ j) = σSq₁ j) (hσSq₂ : ∀ j, ∫ e, e ^ 2 ∂(ν₂ j) = σSq₂ j)
    {C_err : ℝ} (hε₁_bdd : ∀ n j i ω, |ε₁ n j i ω| ≤ C_err) (hε₂_bdd : ∀ n j i ω, |ε₂ n j i ω| ≤
    C_err) (Y₁ : ∀ n (j : Fin J₁), Fin (N₁ n j) → Ω n → ℝ) (Y₂ : ∀ n (j : Fin J₂), Fin (N₂ n j) → Ω
    n → ℝ) (hY₁_eq : ∀ n j i ω, Y₁ n j i ω = glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω)
    (hY₂_eq : ∀ n j i ω, Y₂ n j i ω = glmMean h (hAdh₂ j (X₂ n ω j)) (z₂ j) βStar + ε₂ n j i ω) (hCI
    : ∀ n, CondIndep ((inferInstance : MeasurableSpace (Fin J₂ → EuclideanSpace ℝ (Fin p))).comap
    (X₂ n)) (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)), fun r : (Σ j : Fin J₁, Fin
    (N₁ n j)) ↦ Y₁ n r.1 r.2 ω)) inferInstance) (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₂ j
    (X₂ n ω j)), fun r : (Σ j : Fin J₂, Fin (N₂ n j)) ↦ Y₂ n r.1 r.2 ω)) inferInstance) (hX₂_meas
    n).comap_le (P n)) (hCondLaw₁ : ∀ n (s : Set ((Σ j : Fin J₁, Fin (N₁ n j)) → ℝ)), MeasurableSet
    s → (P n).real ((fun ω (r : Σ j : Fin J₁, Fin (N₁ n j)) ↦ ε₁ n r.1 r.2 ω) ⁻¹' s) = (Measure.pi
    (fun r : (Σ j : Fin J₁, Fin (N₁ n j)) ↦ ν₁ r.1)).real s) (hCondLaw₂ : ∀ n (s : Set ((Σ j : Fin
    J₂, Fin (N₂ n j)) → ℝ)), MeasurableSet s → (P n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘ (fun ω (r : Σ j
    : Fin J₂, Fin (N₂ n j)) ↦ ε₂ n r.1 r.2 ω) | (inferInstance : MeasurableSpace (Fin J₂ →
    EuclideanSpace ℝ (Fin p))).comap (X₂ n)] =ᵐ[P n] fun _ ↦ (Measure.pi (fun r : (Σ j : Fin J₂, Fin
    (N₂ n j)) ↦ ν₂ r.1)).real s) (hJ_posDef : (lagoInfoJ2 h J₁ J₂ α₁ α₂ (fun j ↦ hAdh₁ j (x₁ j))
    (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar).PosDef) (βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p
    q)) (hβHat_conv : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (βHat n ω) βStar}) l (𝓝 0))
    : ∀ (r c : ParamIdx p q) (δ : ℝ), 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤
    |lagoEstSandwichCov2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂ j (X₂ n ω j))
    z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) (βHat n ω) r c - lagoSandwichCov2 h J₁ J₂ α₁
    α₂ σSq₁ σSq₂ (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar r c|}) l (𝓝 0) := by
  let _ := twoStage_isProb (ν₁ := ν₁) (ν₂ := ν₂)
  have hY₁_meas : ∀ n j i, Measurable (Y₁ n j i) := fun n j i ↦ by
    rw [show Y₁ n j i = fun ω ↦ glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω from
      funext (hY₁_eq n j i)]
    exact measurable_const.add (hε₁_meas n j i)
  have hMain := tendsto_measureReal_lagoEstSandwichCov_entry (K := 2) (J := twoStageJ J₁ J₂)
    hh βStar (fun n ↦ twoStageCenter (N₁ n) (N₂ n))
    (by simpa only [twoStage_totalSampleSize] using htot) (twoStageCenter α₁ α₂)
    (fun k j ↦ by fin_cases k <;> [exact hα₁ j; exact hα₂ j])
    (twoStage_ratio N₁ N₂ α₁ α₂ hRatio₁ hRatio₂)
    (twoStageCenter z₁ z₂) (fun n ↦ twoStageX x₁ (X₂ n))
    (fun n ↦ twoStageX_meas x₁ (hX₂_meas n)) (twoStageCenter hAdh₁ hAdh₂)
    (fun k j ↦ by fin_cases k <;> [exact hhAdh₁_cont j; exact hhAdh₂_cont j])
    (twoStageCenter x₁ x₂) (twoStage_xLim_conv x₁ x₂ X₂ hX₂_conv)
    (fun n ↦ twoStageObs (ε₁ n) (ε₂ n))
    (fun n k j i ↦ by fin_cases k <;> [exact hε₁_meas n j i; exact hε₂_meas n j i])
    (twoStageCenter ν₁ ν₂) (twoStageCenter σSq₁ σSq₂)
    (fun k j ↦ by fin_cases k <;> [exact hσSq₁ j; exact hσSq₂ j])
    (fun n k j i ω ↦ by fin_cases k <;> [exact hε₁_bdd n j i ω; exact hε₂_bdd n j i ω])
    (fun n ↦ twoStageObs (Y₁ n) (Y₂ n))
    (fun n k ↦ by fin_cases k <;> [exact hY₁_eq n; exact hY₂_eq n])
    (fun n ↦ twoStage_condIndep x₁ (X₂ n) (hX₂_meas n) hAdh₁ hAdh₂
      (Y₁ n) (Y₂ n) (hY₁_meas n) (hCI n))
    (fun n ↦ twoStage_condLaw x₁ (X₂ n) (ε₁ n) (ε₂ n) (hε₁_meas n) ν₁ ν₂
      (hCondLaw₁ n) (hCondLaw₂ n))
    (by rwa [twoStage_lagoInfoJ_eq]) βHat hβHat_conv
  have hEstCovEq : ∀ n ω,
      lagoEstSandwichCov h (twoStageJ J₁ J₂) (twoStageCenter (N₁ n) (N₂ n))
          (fun k j ↦ twoStageCenter hAdh₁ hAdh₂ k j (twoStageX x₁ (X₂ n) k ω j))
          (twoStageCenter z₁ z₂) (fun k j i ↦ twoStageObs (Y₁ n) (Y₂ n) k j i ω) (βHat n ω) =
        lagoEstSandwichCov2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
          (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)
          (βHat n ω) := fun n ω ↦ by
    simp only [lagoEstSandwichCov_def, lagoEstSandwichCov2_def, lagoEstJ_def, lagoEstJ2_def,
      lagoEstV_def, lagoEstV2_def, Fin.sum_univ_two, twoStage_totalSampleSize]; rfl
  intro r c δ hδ
  simpa only [twoStage_lagoSandwichCov_eq, hEstCovEq] using hMain r c δ hδ

end SandwichConsistency

end Papers.arxiv_2307_06552
