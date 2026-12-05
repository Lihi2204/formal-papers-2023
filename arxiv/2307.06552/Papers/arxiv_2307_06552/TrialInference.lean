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

public import Papers.arxiv_2307_06552.AsymptoticNormality
public import Papers.arxiv_2307_06552.ConfidenceBands
public import Papers.arxiv_2307_06552.ConfidenceRegions
public import Papers.arxiv_2307_06552.HypothesisTesting
public import Papers.arxiv_2307_06552.VarianceConsistency

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Conditional
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# End-to-End Two-Stage LAGO Trial Inference and Adaptive Non-Vacuity

This module connects the two-stage LAGO asymptotic normality theorem
(`lago_asymptoticNormality`) and sandwich variance consistency theorem
(`tendsto_measureReal_lagoEstSandwichCov2_entry`) directly to the inferential procedures of
Sections 5 and 6 of Bing, Spiegelman, Nevo, and Lok (`arXiv:2307.06552v1`), and establishes joint
non-vacuity of all two-stage assumptions on a concrete, genuinely adaptive two-stage LAGO trial:

1. **End-to-End Two-Stage Inference Corollaries**: under Assumptions 1–5 with strictly positive
   center error variances `0 < σSq₁ j` and `0 < σSq₂ j`, we deduce asymptotic Type I error control
   for the multi-component Wald test (`lago_waldTest_asymptoticLevel`), asymptotic pointwise
   coverage `1 - α` for `lagoMeanCI` (`lago_meanCI_asymptoticCoverage`), asymptotic `1 - α`
   coverage for `lagoOptConfidenceSet` at binding optima
   (`lago_optConfidenceSet_asymptoticCoverage_of_binding`), unconditional asymptotic coverage
   `≥ 1 - α / 2` for the repaired one-sided set `lagoOptUpperConfidenceSet` across the entire
   feasible set (`lago_optUpperConfidenceSet_asymptoticCoverage`), and simultaneous asymptotic
   coverage `≥ 1 - α` for the Scheffé confidence band `lagoMeanBand`
   (`lago_meanBand_asymptoticSimultaneousCoverage`), using the empirical estimator
   `lagoEstSandwichCov2` without redundant measurability or symmetry binders.
2. **Concrete Non-Degenerate Adaptive Two-Stage LAGO Trial**:
   `exists_nondegenerate_adaptive_lago_trial` exhibits a concrete two-stage LAGO trial (`p = 1`,
   `q = 1`, `J₁ = 3`, `J₂ = 1`, identity link, symmetric Rademacher errors, non-constant
   stage-1-dependent stage-2 intervention `X₂`, and an exact compactly bounded GEE root `βHat`)
   simultaneously satisfying `treatmentCoeff βStar ≠ 0`, genuine stage-2 adaptivity
   (`∃ ω₁ ω₂, X₂ n ω₁ ≠ X₂ n ω₂`), consistency, asymptotic normality with positive-definite
   sandwich covariance, and sandwich variance consistency.

## Main declarations

* `Papers.arxiv_2307_06552.lago_waldTest_asymptoticLevel`: end-to-end asymptotic level `α` of
  the LAGO Wald test using `lagoEstSandwichCov2`.
* `Papers.arxiv_2307_06552.lago_meanCI_asymptoticCoverage`: end-to-end asymptotic `1 - α`
  pointwise coverage of `lagoMeanCI`.
* `Papers.arxiv_2307_06552.lago_optConfidenceSet_asymptoticCoverage_of_binding`: end-to-end
  asymptotic `1 - α` coverage of `lagoOptConfidenceSet` at binding optimal interventions.
* `Papers.arxiv_2307_06552.lago_optUpperConfidenceSet_asymptoticCoverage`: end-to-end
  unconditional asymptotic `≥ 1 - α / 2` coverage of `lagoOptUpperConfidenceSet`.
* `Papers.arxiv_2307_06552.lago_meanBand_asymptoticSimultaneousCoverage`: end-to-end
  simultaneous asymptotic `≥ 1 - α` coverage of `lagoMeanBand`.
* `Papers.arxiv_2307_06552.exists_nondegenerate_adaptive_lago_trial`: joint non-vacuity witness
  on a concrete adaptive two-stage LAGO trial.

## Source correspondence

From `main.tex` (`arXiv:2307.06552v1`):

* Section `\ref{GLM}` (Theorem `\ref{AN_thm}`), Section `\ref{testing section}`, and Section
  `\ref{confidence}` (eq. `(\ref{CB})`, with one-sided repair `lagoOptUpperConfidenceSet` and
  Scheffé band `lagoMeanBand` as documented in `ConfidenceRegions` and `ConfidenceBands`).

## Formalization Notes

None (see `Papers.arxiv_2307_06552.ConfidenceRegions` and
`Papers.arxiv_2307_06552.ConfidenceBands` for the two Section 6 errata).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2307_06552

/-! ### 1. End-to-End Two-Stage LAGO Trial Inference Corollaries -/

section EndToEndInference

private lemma measurable_inner_param {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {u v : Ω → EuclideanSpace ℝ (ParamIdx p q)} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) := by
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((PiLp.continuous_apply 2 (fun _ : ParamIdx p q ↦ ℝ) i).measurable.comp hv).mul
      ((PiLp.continuous_apply 2 (fun _ : ParamIdx p q ↦ ℝ) i).measurable.comp hu)

private lemma measurable_designVec_comp {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {a : Ω → EuclideanSpace ℝ (Fin p)} (ha : Measurable a) (z : EuclideanSpace ℝ (Fin q)) :
    Measurable (fun ω ↦ designVec (a ω) z) :=
  (continuous_designVec_left z).measurable.comp ha

private lemma measurable_scoreFactorProd {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (a : Ω → EuclideanSpace ℝ (Fin p)) (ha : Measurable a)
    (z : EuclideanSpace ℝ (Fin q)) (β : Ω → EuclideanSpace ℝ (ParamIdx p q))
    (hβ : Measurable β) (r c : ParamIdx p q) :
    Measurable (fun ω ↦ glmScoreFactor h (a ω) z (β ω) r *
      glmScoreFactor h (a ω) z (β ω) c) := by
  have hd : Measurable (fun ω ↦ designVec (a ω) z) := measurable_designVec_comp ha z
  have hη : Measurable (fun ω ↦ deriv h ⟪designVec (a ω) z, β ω⟫_ℝ) :=
    hh.continuous_deriv_one.measurable.comp (measurable_inner_param hd hβ)
  have hcoord : ∀ idx : ParamIdx p q,
      Measurable (fun ω ↦ glmScoreFactor h (a ω) z (β ω) idx) := fun idx ↦ by
    simp only [glmScoreFactor_apply, PiLp.smul_apply, smul_eq_mul]
    exact hη.mul ((PiLp.continuous_apply 2 (fun _ : ParamIdx p q ↦ ℝ) idx).measurable.comp hd)
  exact (hcoord r).mul (hcoord c)

private lemma measurable_glmMean_comp {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {h : ℝ → ℝ} (hh : Continuous h) (a : Ω → EuclideanSpace ℝ (Fin p)) (ha : Measurable a)
    (z : EuclideanSpace ℝ (Fin q)) (β : Ω → EuclideanSpace ℝ (ParamIdx p q))
    (hβ : Measurable β) :
    Measurable (fun ω ↦ glmMean h (a ω) z (β ω)) := by
  simp_rw [glmMean_apply]
  exact hh.measurable.comp (measurable_inner_param (measurable_designVec_comp ha z) hβ)

private lemma measurable_lagoEstSandwichCov2 {Ω : Type*} [MeasurableSpace Ω] {p q J₁ J₂ : ℕ}
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ)
    (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) {X₂ : Ω → Fin J₂ → EuclideanSpace ℝ (Fin p)}
    (hX₂_meas : Measurable X₂)
    (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    {Y₁ : ∀ j : Fin J₁, Fin (n₁ j) → Ω → ℝ} {Y₂ : ∀ j : Fin J₂, Fin (n₂ j) → Ω → ℝ}
    (hY₁_meas : ∀ j i, Measurable (Y₁ j i)) (hY₂_meas : ∀ j i, Measurable (Y₂ j i))
    {βHat : Ω → EuclideanSpace ℝ (ParamIdx p q)} (hβHat_meas : Measurable βHat) :
    Measurable (fun ω ↦ lagoEstSandwichCov2 h J₁ J₂ n₁ n₂ (fun j ↦ hAdh₁ j (x₁ j))
      (fun j ↦ hAdh₂ j (X₂ ω j)) z₁ z₂ (fun j i ↦ Y₁ j i ω) (fun j i ↦ Y₂ j i ω)
      (βHat ω)) := by
  have hAdh₂X₂ : ∀ j : Fin J₂, Measurable (fun ω ↦ hAdh₂ j (X₂ ω j)) := fun j ↦
    (hhAdh₂_cont j).measurable.comp ((measurable_pi_apply j).comp hX₂_meas)
  have hJ_meas : Measurable (fun ω ↦ lagoEstJ2 h J₁ J₂ n₁ n₂ (fun j ↦ hAdh₁ j (x₁ j))
      (fun j ↦ hAdh₂ j (X₂ ω j)) z₁ z₂ (βHat ω)) := by
    refine Matrix.measurable_iff.mpr fun r c ↦ ?_
    simp only [lagoEstJ2_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, outerProd_apply]
    refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).add
        (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
    · exact (measurable_scoreFactorProd hh (fun _ ↦ hAdh₁ j (x₁ j)) measurable_const (z₁ j)
        βHat hβHat_meas r c).const_mul _
    · exact (measurable_scoreFactorProd hh _ (hAdh₂X₂ j) (z₂ j) βHat hβHat_meas r c).const_mul _
  have hV_meas : Measurable (fun ω ↦ lagoEstV2 h J₁ J₂ n₁ n₂ (fun j ↦ hAdh₁ j (x₁ j))
      (fun j ↦ hAdh₂ j (X₂ ω j)) z₁ z₂ (fun j i ↦ Y₁ j i ω) (fun j i ↦ Y₂ j i ω)
      (βHat ω)) := by
    refine Matrix.measurable_iff.mpr fun r c ↦ ?_
    simp only [lagoEstV2_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, outerProd_apply]
    refine ((Finset.measurable_sum Finset.univ fun j _ ↦ ?_).add
        (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)).const_mul _
    · have hμ := measurable_glmMean_comp hh.continuous (fun _ ↦ hAdh₁ j (x₁ j))
        measurable_const (z₁ j) βHat hβHat_meas
      have hss : Measurable (fun ω ↦ ∑ i : Fin (n₁ j),
          (Y₁ j i ω - glmMean h (hAdh₁ j (x₁ j)) (z₁ j) (βHat ω)) ^ 2) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ ((hY₁_meas j i).sub hμ).pow_const 2
      exact hss.mul (measurable_scoreFactorProd hh (fun _ ↦ hAdh₁ j (x₁ j)) measurable_const
        (z₁ j) βHat hβHat_meas r c)
    · have hμ := measurable_glmMean_comp hh.continuous _ (hAdh₂X₂ j) (z₂ j) βHat hβHat_meas
      have hss : Measurable (fun ω ↦ ∑ i : Fin (n₂ j),
          (Y₂ j i ω - glmMean h (hAdh₂ j (X₂ ω j)) (z₂ j) (βHat ω)) ^ 2) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ ((hY₂_meas j i).sub hμ).pow_const 2
      exact hss.mul (measurable_scoreFactorProd hh _ (hAdh₂X₂ j) (z₂ j) βHat hβHat_meas r c)
  simp_rw [lagoEstSandwichCov2_def]
  exact (hJ_meas.inv.mul hV_meas).mul hJ_meas.inv

private lemma isHermitian_lagoEstSandwichCov2 {p q J₁ J₂ : ℕ} (h : ℝ → ℝ)
    (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (Y₁ : ∀ j : Fin J₁, Fin (n₁ j) → ℝ) (Y₂ : ∀ j : Fin J₂, Fin (n₂ j) → ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    (lagoEstSandwichCov2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ Y₁ Y₂ βHat).IsHermitian := by
  rw [← lagoEstSandwichCov_two]
  exact (posSemidef_lagoEstSandwichCov h ![J₁, J₂] (pairStageCenter n₁ n₂)
    (pairStageCenter a₁ a₂) (pairStageCenter z₁ z₂) (pairStageObs Y₁ Y₂) βHat).isHermitian

private lemma twoStage_lago_endToEnd_data
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {p q J₁ J₂ : ℕ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hh_mono : StrictMono h) (hh_deriv : ∀ t : ℝ, 0 < deriv h t)
    {B : Set (EuclideanSpace ℝ (ParamIdx p q))} (hB : IsCompact B)
    {βStar : EuclideanSpace ℝ (ParamIdx p q)} {N₁ : ℕ → Fin J₁ → ℕ} {N₂ : ℕ → Fin J₂ → ℕ}
    (htot : Tendsto (fun n ↦ (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) atTop atTop)
    {α₁ : Fin J₁ → ℝ} {α₂ : Fin J₂ → ℝ} (hα₁ : ∀ j, 0 < α₁ j) (hα₂ : ∀ j, 0 < α₂ j)
    (hRatio₁ : ∀ j, Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      atTop (𝓝 (α₁ j)))
    (hRatio₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      atTop (𝓝 (α₂ j)))
    {z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)} {z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q)}
    {x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)}
    {X₂ : ∀ n, Ω n → Fin J₂ → EuclideanSpace ℝ (Fin p)} (hX₂_meas : ∀ n, Measurable (X₂ n))
    {hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hhAdh₁_cont : ∀ j, Continuous (hAdh₁ j)) (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j))
    {x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p)}
    (hX₂_conv : ∀ j δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X₂ n ω j) (x₂ j)})
      atTop (𝓝 0))
    (hspan : Submodule.span ℝ ({designVec (hAdh₁ j (x₁ j)) (z₁ j) | (j : Fin J₁) (_ : 0 < α₁ j)}
      ∪ {designVec (hAdh₂ j (x₂ j)) (z₂ j) | (j : Fin J₂) (_ : 0 < α₂ j)}) = ⊤)
    {ε₁ : ∀ n j, Fin (N₁ n j) → Ω n → ℝ} {ε₂ : ∀ n j, Fin (N₂ n j) → Ω n → ℝ}
    (hε₁_meas : ∀ n j i, Measurable (ε₁ n j i)) (hε₂_meas : ∀ n j i, Measurable (ε₂ n j i))
    {ν₁ : Fin J₁ → Measure ℝ} {ν₂ : Fin J₂ → Measure ℝ}
    [∀ j, IsProbabilityMeasure (ν₁ j)] [∀ j, IsProbabilityMeasure (ν₂ j)]
    (hν₁_mean : ∀ j, ∫ e, e ∂(ν₁ j) = 0) (hν₂_mean : ∀ j, ∫ e, e ∂(ν₂ j) = 0)
    {σSq₁ : Fin J₁ → ℝ} {σSq₂ : Fin J₂ → ℝ} (hσSq₁ : ∀ j, ∫ e, e ^ 2 ∂(ν₁ j) = σSq₁ j)
    (hσSq₂ : ∀ j, ∫ e, e ^ 2 ∂(ν₂ j) = σSq₂ j) (hσSq₁_pos : ∀ j, 0 < σSq₁ j)
    (hσSq₂_pos : ∀ j, 0 < σSq₂ j) {C_err : ℝ} (hε₁_bdd : ∀ n j i ω, |ε₁ n j i ω| ≤ C_err)
    (hε₂_bdd : ∀ n j i ω, |ε₂ n j i ω| ≤ C_err)
    {Y₁ : ∀ n j, Fin (N₁ n j) → Ω n → ℝ} {Y₂ : ∀ n j, Fin (N₂ n j) → Ω n → ℝ}
    (hY₁_eq : ∀ n j i ω, Y₁ n j i ω = glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω)
    (hY₂_eq : ∀ n j i ω, Y₂ n j i ω = glmMean h (hAdh₂ j (X₂ n ω j)) (z₂ j) βStar + ε₂ n j i ω)
    (hCI : ∀ n, CondIndep ((inferInstance : MeasurableSpace _).comap (X₂ n))
      (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
        fun r : Σ j, Fin (N₁ n j) ↦ Y₁ n r.1 r.2 ω)) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₂ j (X₂ n ω j)),
        fun r : Σ j, Fin (N₂ n j) ↦ Y₂ n r.1 r.2 ω)) inferInstance)
      (hX₂_meas n).comap_le (P n))
    (hCondLaw₁ : ∀ n (s : Set ((Σ j, Fin (N₁ n j)) → ℝ)), MeasurableSet s →
      (P n).real ((fun ω r ↦ ε₁ n r.1 r.2 ω) ⁻¹' s) = (Measure.pi fun r ↦ ν₁ r.1).real s)
    (hCondLaw₂ : ∀ n (s : Set ((Σ j, Fin (N₂ n j)) → ℝ)), MeasurableSet s →
      (P n)[s.indicator (fun _ ↦ 1) ∘ (fun ω r ↦ ε₂ n r.1 r.2 ω) | (inferInstance :
        MeasurableSpace _).comap (X₂ n)] =ᵐ[P n] fun _ ↦ (Measure.pi fun r ↦ ν₂ r.1).real s)
    {βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q)} (hβHat_meas : ∀ n, Measurable (βHat n))
    (hβHat_mem : ∀ n ω, βHat n ω ∈ B)
    (hβHat_root : ∀ n ω, lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
      (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)
      (βHat n ω) = 0) :
    let S := lagoSandwichCov2 h J₁ J₂ α₁ α₂ σSq₁ σSq₂
      (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂ j (x₂ j)) z₁ z₂ βStar
    let SHat := fun n ω ↦ lagoEstSandwichCov2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
      (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)
      (βHat n ω)
    S.PosDef ∧
      TendstoInDistribution (fun n ω ↦ Real.sqrt (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ) •
        (βHat n ω - βStar)) atTop
        (id : EuclideanSpace ℝ (ParamIdx p q) → EuclideanSpace ℝ (ParamIdx p q)) P
        (multivariateGaussian 0 S) ∧
      (∀ n, AEMeasurable (SHat n) (P n)) ∧ (∀ n ω, (SHat n ω).IsHermitian) ∧
      (∀ r c : ParamIdx p q, ∀ δ > 0,
        Tendsto (fun n ↦ (P n).real {ω | δ ≤ |SHat n ω r c - S r c|}) atTop (𝓝 0)) ∧
      (∀ᶠ n in atTop, 0 < totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n)) := by
  have hh₁ : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hspan' : Submodule.span ℝ ({designVec (hAdh₁ j (x₁ j)) (z₁ j) |
      (j : Fin J₁) (_ : 0 < α₁ j ∧ deriv h ⟪designVec (hAdh₁ j (x₁ j)) (z₁ j), βStar⟫_ℝ ≠ 0)} ∪
    {designVec (hAdh₂ j (x₂ j)) (z₂ j) |
      (j : Fin J₂) (_ : 0 < α₂ j ∧ deriv h ⟪designVec (hAdh₂ j (x₂ j)) (z₂ j), βStar⟫_ℝ ≠ 0)}) =
      ⊤ := by
    convert hspan using 2; ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact or_congr (exists_congr fun j ↦ by simp [(hh_deriv _).ne'])
      (exists_congr fun j ↦ by simp [(hh_deriv _).ne'])
  have hS_posDef := posDef_lagoSandwichCov2_of_fullRank
    (fun j ↦ (hα₁ j).le) (fun j ↦ (hα₂ j).le) hσSq₁_pos hσSq₂_pos hspan'
  have hJ_posDef := posDef_lagoInfoJ2_of_fullRank
    (fun j ↦ (hα₁ j).le) (fun j ↦ (hα₂ j).le) hspan'
  have hAN := lago_asymptoticNormality hh hh_mono hh_deriv hB βStar N₁ N₂ htot α₁ α₂ hα₁ hα₂
    hRatio₁ hRatio₂ z₁ z₂ x₁ X₂ hX₂_meas hAdh₁ hAdh₂ hhAdh₁_cont hhAdh₂_cont x₂ hX₂_conv hspan
    ε₁ ε₂ hε₁_meas hε₂_meas ν₁ ν₂ hν₁_mean hν₂_mean σSq₁ σSq₂ hσSq₁ hσSq₂ hε₁_bdd hε₂_bdd
    Y₁ Y₂ hY₁_eq hY₂_eq hCI hCondLaw₁ hCondLaw₂ βHat hβHat_meas hβHat_mem hβHat_root
  have hβ_conv := lago_consistency_fullRank2 hh₁ hh_mono hh_deriv hB βStar N₁ N₂ htot α₁ α₂
    hα₁ hα₂ hRatio₁ hRatio₂ z₁ z₂ x₁ X₂ hX₂_meas hAdh₁ hAdh₂ hhAdh₁_cont hhAdh₂_cont x₂ hX₂_conv
    hspan ε₁ ε₂ hε₁_meas hε₂_meas ν₁ ν₂ hν₁_mean hν₂_mean hε₁_bdd hε₂_bdd Y₁ Y₂ hY₁_eq hY₂_eq
    hCI hCondLaw₁ hCondLaw₂ βHat hβHat_mem hβHat_root
  have hS_conv := tendsto_measureReal_lagoEstSandwichCov2_entry hh₁ βStar N₁ N₂ htot α₁ α₂ hα₁
    hα₂ hRatio₁ hRatio₂ z₁ z₂ x₁ X₂ hX₂_meas hAdh₁ hAdh₂ hhAdh₁_cont hhAdh₂_cont x₂ hX₂_conv
    ε₁ ε₂ hε₁_meas hε₂_meas ν₁ ν₂ σSq₁ σSq₂ hσSq₁ hσSq₂ hε₁_bdd hε₂_bdd Y₁ Y₂ hY₁_eq hY₂_eq
    hCI hCondLaw₁ hCondLaw₂ hJ_posDef βHat hβ_conv
  have hY₁_meas : ∀ n j i, Measurable (Y₁ n j i) := fun n j i ↦ by
    rw [show Y₁ n j i = _ from funext (hY₁_eq n j i)]; exact measurable_const.add (hε₁_meas n j i)
  have hY₂_meas : ∀ n j i, Measurable (Y₂ n j i) := fun n j i ↦ by
    rw [show Y₂ n j i = _ from funext (hY₂_eq n j i)]
    exact ((continuous_glmMean_left hh₁.continuous (z₂ j) βStar).measurable.comp
      ((hhAdh₂_cont j).measurable.comp ((measurable_pi_apply j).comp (hX₂_meas n)))).add
      (hε₂_meas n j i)
  have hSHat_meas : ∀ n, AEMeasurable (fun ω ↦ lagoEstSandwichCov2 h J₁ J₂ (N₁ n) (N₂ n)
      (fun j ↦ hAdh₁ j (x₁ j)) (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂
      (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) (βHat n ω)) (P n) := fun n ↦
    (measurable_lagoEstSandwichCov2 hh₁ (N₁ n) (N₂ n) x₁ (hX₂_meas n) hAdh₁ hAdh₂ hhAdh₂_cont
      z₁ z₂ (hY₁_meas n) (hY₂_meas n) (hβHat_meas n)).aemeasurable
  have hSHat_herm : ∀ n ω, (lagoEstSandwichCov2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
      (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)
      (βHat n ω)).IsHermitian := fun n ω ↦ isHermitian_lagoEstSandwichCov2 _ _ _ _ _ _ _ _ _ _
  have hn_pos : ∀ᶠ n in atTop, 0 < totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) :=
    (htot.eventually (Ioi_mem_atTop (0 : ℝ))).mono fun _ hpos ↦ Nat.cast_pos.mp hpos
  exact ⟨hS_posDef, hAN, hSHat_meas, hSHat_herm, hS_conv, hn_pos⟩

/-- **End-to-end asymptotic level `α` of the two-stage LAGO Wald test** under Assumptions 1–5
and $H_0 : \mathrm{treatmentCoeff}\;\beta^* = 0$ (using the empirical plug-in sandwich covariance
`lagoEstSandwichCov2`). -/
theorem lago_waldTest_asymptoticLevel
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {p q J₁ J₂ : ℕ} (hp : 1 ≤ p)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hh_mono : StrictMono h)
    (hh_deriv : ∀ t : ℝ, 0 < deriv h t) {B : Set (EuclideanSpace ℝ (ParamIdx p q))}
    (hB : IsCompact B) (βStar : EuclideanSpace ℝ (ParamIdx p q)) (hH0 : treatmentCoeff βStar = 0)
    (N₁ : ℕ → Fin J₁ → ℕ) (N₂ : ℕ → Fin J₂ → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) atTop atTop)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ) (hα₁ : ∀ j, 0 < α₁ j) (hα₂ : ∀ j, 0 < α₂ j)
    (hRatio₁ : ∀ j, Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      atTop (𝓝 (α₁ j)))
    (hRatio₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      atTop (𝓝 (α₂ j)))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p))
    (X₂ : ∀ n, Ω n → Fin J₂ → EuclideanSpace ℝ (Fin p)) (hX₂_meas : ∀ n, Measurable (X₂ n))
    (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh₁_cont : ∀ j, Continuous (hAdh₁ j)) (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j))
    (x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (hX₂_conv : ∀ j δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X₂ n ω j) (x₂ j)})
      atTop (𝓝 0))
    (hspan : Submodule.span ℝ ({designVec (hAdh₁ j (x₁ j)) (z₁ j) | (j : Fin J₁) (_ : 0 < α₁ j)}
      ∪ {designVec (hAdh₂ j (x₂ j)) (z₂ j) | (j : Fin J₂) (_ : 0 < α₂ j)}) = ⊤)
    (ε₁ : ∀ n j, Fin (N₁ n j) → Ω n → ℝ) (ε₂ : ∀ n j, Fin (N₂ n j) → Ω n → ℝ)
    (hε₁_meas : ∀ n j i, Measurable (ε₁ n j i)) (hε₂_meas : ∀ n j i, Measurable (ε₂ n j i))
    (ν₁ : Fin J₁ → Measure ℝ) (ν₂ : Fin J₂ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν₁ j)] [∀ j, IsProbabilityMeasure (ν₂ j)]
    (hν₁_mean : ∀ j, ∫ e, e ∂(ν₁ j) = 0) (hν₂_mean : ∀ j, ∫ e, e ∂(ν₂ j) = 0)
    (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ) (hσSq₁ : ∀ j, ∫ e, e ^ 2 ∂(ν₁ j) = σSq₁ j)
    (hσSq₂ : ∀ j, ∫ e, e ^ 2 ∂(ν₂ j) = σSq₂ j) (hσSq₁_pos : ∀ j, 0 < σSq₁ j)
    (hσSq₂_pos : ∀ j, 0 < σSq₂ j) {C_err : ℝ} (hε₁_bdd : ∀ n j i ω, |ε₁ n j i ω| ≤ C_err)
    (hε₂_bdd : ∀ n j i ω, |ε₂ n j i ω| ≤ C_err)
    (Y₁ : ∀ n j, Fin (N₁ n j) → Ω n → ℝ) (Y₂ : ∀ n j, Fin (N₂ n j) → Ω n → ℝ)
    (hY₁_eq : ∀ n j i ω, Y₁ n j i ω = glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω)
    (hY₂_eq : ∀ n j i ω, Y₂ n j i ω = glmMean h (hAdh₂ j (X₂ n ω j)) (z₂ j) βStar + ε₂ n j i ω)
    (hCI : ∀ n, CondIndep ((inferInstance : MeasurableSpace _).comap (X₂ n))
      (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
        fun r : Σ j, Fin (N₁ n j) ↦ Y₁ n r.1 r.2 ω)) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₂ j (X₂ n ω j)),
        fun r : Σ j, Fin (N₂ n j) ↦ Y₂ n r.1 r.2 ω)) inferInstance)
      (hX₂_meas n).comap_le (P n))
    (hCondLaw₁ : ∀ n (s : Set ((Σ j, Fin (N₁ n j)) → ℝ)), MeasurableSet s →
      (P n).real ((fun ω r ↦ ε₁ n r.1 r.2 ω) ⁻¹' s) = (Measure.pi fun r ↦ ν₁ r.1).real s)
    (hCondLaw₂ : ∀ n (s : Set ((Σ j, Fin (N₂ n j)) → ℝ)), MeasurableSet s →
      (P n)[s.indicator (fun _ ↦ 1) ∘ (fun ω r ↦ ε₂ n r.1 r.2 ω) | (inferInstance :
        MeasurableSpace _).comap (X₂ n)] =ᵐ[P n] fun _ ↦ (Measure.pi fun r ↦ ν₂ r.1).real s)
    (βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q)) (hβHat_meas : ∀ n, Measurable (βHat n))
    (hβHat_mem : ∀ n ω, βHat n ω ∈ B)
    (hβHat_root : ∀ n ω, lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
      (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)
      (βHat n ω) = 0) :
    Tendsto (fun n ↦ (P n).real {ω |
      (chiSquaredMeasure (p : ℝ)).quantile (1 - α) <
        lagoWaldStat (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n)) (βHat n ω)
          (lagoEstSandwichCov2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
            (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)
            (βHat n ω))})
      atTop (𝓝 α) := by
  obtain ⟨hS_posDef, hAN, hSHat_meas, _, hS_conv, _⟩ := twoStage_lago_endToEnd_data hh hh_mono
    hh_deriv hB htot hα₁ hα₂ hRatio₁ hRatio₂ hX₂_meas hhAdh₁_cont hhAdh₂_cont hX₂_conv hspan
    hε₁_meas hε₂_meas hν₁_mean hν₂_mean hσSq₁ hσSq₂ hσSq₁_pos hσSq₂_pos hε₁_bdd hε₂_bdd hY₁_eq
    hY₂_eq hCI hCondLaw₁ hCondLaw₂ hβHat_meas hβHat_mem hβHat_root
  simpa only [chiSquaredRejectSet_def] using
    tendsto_measureReal_lagoWaldStat_gt_quantile (Nat.pos_of_ne_zero (by omega)) hα0 hα1
      hS_posDef.posSemidef (posDef_treatmentSubmatrix hS_posDef) hH0 hAN HasLaw.id hSHat_meas
      hS_conv

/-- **End-to-end asymptotic `1 - α` pointwise coverage of `lagoMeanCI`** under two-stage LAGO
Assumptions 1–5 using the empirical sandwich covariance estimator `lagoEstSandwichCov2`. -/
theorem lago_meanCI_asymptoticCoverage
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {p q J₁ J₂ : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hh_mono : StrictMono h)
    (hh_deriv : ∀ t : ℝ, 0 < deriv h t) {B : Set (EuclideanSpace ℝ (ParamIdx p q))}
    (hB : IsCompact B) (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N₁ : ℕ → Fin J₁ → ℕ) (N₂ : ℕ → Fin J₂ → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) atTop atTop)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ) (hα₁ : ∀ j, 0 < α₁ j) (hα₂ : ∀ j, 0 < α₂ j)
    (hRatio₁ : ∀ j, Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      atTop (𝓝 (α₁ j)))
    (hRatio₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      atTop (𝓝 (α₂ j)))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p))
    (X₂ : ∀ n, Ω n → Fin J₂ → EuclideanSpace ℝ (Fin p)) (hX₂_meas : ∀ n, Measurable (X₂ n))
    (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh₁_cont : ∀ j, Continuous (hAdh₁ j)) (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j))
    (x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (hX₂_conv : ∀ j δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X₂ n ω j) (x₂ j)})
      atTop (𝓝 0))
    (hspan : Submodule.span ℝ ({designVec (hAdh₁ j (x₁ j)) (z₁ j) | (j : Fin J₁) (_ : 0 < α₁ j)}
      ∪ {designVec (hAdh₂ j (x₂ j)) (z₂ j) | (j : Fin J₂) (_ : 0 < α₂ j)}) = ⊤)
    (ε₁ : ∀ n j, Fin (N₁ n j) → Ω n → ℝ) (ε₂ : ∀ n j, Fin (N₂ n j) → Ω n → ℝ)
    (hε₁_meas : ∀ n j i, Measurable (ε₁ n j i)) (hε₂_meas : ∀ n j i, Measurable (ε₂ n j i))
    (ν₁ : Fin J₁ → Measure ℝ) (ν₂ : Fin J₂ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν₁ j)] [∀ j, IsProbabilityMeasure (ν₂ j)]
    (hν₁_mean : ∀ j, ∫ e, e ∂(ν₁ j) = 0) (hν₂_mean : ∀ j, ∫ e, e ∂(ν₂ j) = 0)
    (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ) (hσSq₁ : ∀ j, ∫ e, e ^ 2 ∂(ν₁ j) = σSq₁ j)
    (hσSq₂ : ∀ j, ∫ e, e ^ 2 ∂(ν₂ j) = σSq₂ j) (hσSq₁_pos : ∀ j, 0 < σSq₁ j)
    (hσSq₂_pos : ∀ j, 0 < σSq₂ j) {C_err : ℝ} (hε₁_bdd : ∀ n j i ω, |ε₁ n j i ω| ≤ C_err)
    (hε₂_bdd : ∀ n j i ω, |ε₂ n j i ω| ≤ C_err)
    (Y₁ : ∀ n j, Fin (N₁ n j) → Ω n → ℝ) (Y₂ : ∀ n j, Fin (N₂ n j) → Ω n → ℝ)
    (hY₁_eq : ∀ n j i ω, Y₁ n j i ω = glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω)
    (hY₂_eq : ∀ n j i ω, Y₂ n j i ω = glmMean h (hAdh₂ j (X₂ n ω j)) (z₂ j) βStar + ε₂ n j i ω)
    (hCI : ∀ n, CondIndep ((inferInstance : MeasurableSpace _).comap (X₂ n))
      (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
        fun r : Σ j, Fin (N₁ n j) ↦ Y₁ n r.1 r.2 ω)) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₂ j (X₂ n ω j)),
        fun r : Σ j, Fin (N₂ n j) ↦ Y₂ n r.1 r.2 ω)) inferInstance)
      (hX₂_meas n).comap_le (P n))
    (hCondLaw₁ : ∀ n (s : Set ((Σ j, Fin (N₁ n j)) → ℝ)), MeasurableSet s →
      (P n).real ((fun ω r ↦ ε₁ n r.1 r.2 ω) ⁻¹' s) = (Measure.pi fun r ↦ ν₁ r.1).real s)
    (hCondLaw₂ : ∀ n (s : Set ((Σ j, Fin (N₂ n j)) → ℝ)), MeasurableSet s →
      (P n)[s.indicator (fun _ ↦ 1) ∘ (fun ω r ↦ ε₂ n r.1 r.2 ω) | (inferInstance :
        MeasurableSpace _).comap (X₂ n)] =ᵐ[P n] fun _ ↦ (Measure.pi fun r ↦ ν₂ r.1).real s)
    (βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q)) (hβHat_meas : ∀ n, Measurable (βHat n))
    (hβHat_mem : ∀ n ω, βHat n ω ∈ B)
    (hβHat_root : ∀ n ω, lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
      (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)
      (βHat n ω) = 0)
    (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun n ↦ (P n).real {ω | glmMean h x zTilde βStar ∈
      lagoMeanCI h (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n)) α (βHat n ω)
        (lagoEstSandwichCov2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
          (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)
          (βHat n ω))
        x zTilde})
      atTop (𝓝 (1 - α)) := by
  obtain ⟨hS_posDef, hAN, hSHat_meas, _, hS_conv, hn_pos⟩ := twoStage_lago_endToEnd_data hh hh_mono
    hh_deriv hB htot hα₁ hα₂ hRatio₁ hRatio₂ hX₂_meas hhAdh₁_cont hhAdh₂_cont hX₂_conv hspan
    hε₁_meas hε₂_meas hν₁_mean hν₂_mean hσSq₁ hσSq₂ hσSq₁_pos hσSq₂_pos hε₁_bdd hε₂_bdd hY₁_eq
    hY₂_eq hCI hCondLaw₁ hCondLaw₂ hβHat_meas hβHat_mem hβHat_root
  exact tendsto_measureReal_mem_lagoMeanCI hα0 hα1 hh_mono hS_posDef hn_pos hAN HasLaw.id
    hSHat_meas hS_conv x zTilde

/-- **End-to-end asymptotic `1 - α` coverage of `lagoOptConfidenceSet` at binding optimal
interventions** under two-stage LAGO Assumptions 1–5. -/
theorem lago_optConfidenceSet_asymptoticCoverage_of_binding
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {p q J₁ J₂ : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hh_mono : StrictMono h)
    (hh_deriv : ∀ t : ℝ, 0 < deriv h t) {B : Set (EuclideanSpace ℝ (ParamIdx p q))}
    (hB : IsCompact B) (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N₁ : ℕ → Fin J₁ → ℕ) (N₂ : ℕ → Fin J₂ → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) atTop atTop)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ) (hα₁ : ∀ j, 0 < α₁ j) (hα₂ : ∀ j, 0 < α₂ j)
    (hRatio₁ : ∀ j, Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      atTop (𝓝 (α₁ j)))
    (hRatio₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      atTop (𝓝 (α₂ j)))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p))
    (X₂ : ∀ n, Ω n → Fin J₂ → EuclideanSpace ℝ (Fin p)) (hX₂_meas : ∀ n, Measurable (X₂ n))
    (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh₁_cont : ∀ j, Continuous (hAdh₁ j)) (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j))
    (x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (hX₂_conv : ∀ j δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X₂ n ω j) (x₂ j)})
      atTop (𝓝 0))
    (hspan : Submodule.span ℝ ({designVec (hAdh₁ j (x₁ j)) (z₁ j) | (j : Fin J₁) (_ : 0 < α₁ j)}
      ∪ {designVec (hAdh₂ j (x₂ j)) (z₂ j) | (j : Fin J₂) (_ : 0 < α₂ j)}) = ⊤)
    (ε₁ : ∀ n j, Fin (N₁ n j) → Ω n → ℝ) (ε₂ : ∀ n j, Fin (N₂ n j) → Ω n → ℝ)
    (hε₁_meas : ∀ n j i, Measurable (ε₁ n j i)) (hε₂_meas : ∀ n j i, Measurable (ε₂ n j i))
    (ν₁ : Fin J₁ → Measure ℝ) (ν₂ : Fin J₂ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν₁ j)] [∀ j, IsProbabilityMeasure (ν₂ j)]
    (hν₁_mean : ∀ j, ∫ e, e ∂(ν₁ j) = 0) (hν₂_mean : ∀ j, ∫ e, e ∂(ν₂ j) = 0)
    (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ) (hσSq₁ : ∀ j, ∫ e, e ^ 2 ∂(ν₁ j) = σSq₁ j)
    (hσSq₂ : ∀ j, ∫ e, e ^ 2 ∂(ν₂ j) = σSq₂ j) (hσSq₁_pos : ∀ j, 0 < σSq₁ j)
    (hσSq₂_pos : ∀ j, 0 < σSq₂ j) {C_err : ℝ} (hε₁_bdd : ∀ n j i ω, |ε₁ n j i ω| ≤ C_err)
    (hε₂_bdd : ∀ n j i ω, |ε₂ n j i ω| ≤ C_err)
    (Y₁ : ∀ n j, Fin (N₁ n j) → Ω n → ℝ) (Y₂ : ∀ n j, Fin (N₂ n j) → Ω n → ℝ)
    (hY₁_eq : ∀ n j i ω, Y₁ n j i ω = glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω)
    (hY₂_eq : ∀ n j i ω, Y₂ n j i ω = glmMean h (hAdh₂ j (X₂ n ω j)) (z₂ j) βStar + ε₂ n j i ω)
    (hCI : ∀ n, CondIndep ((inferInstance : MeasurableSpace _).comap (X₂ n))
      (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
        fun r : Σ j, Fin (N₁ n j) ↦ Y₁ n r.1 r.2 ω)) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₂ j (X₂ n ω j)),
        fun r : Σ j, Fin (N₂ n j) ↦ Y₂ n r.1 r.2 ω)) inferInstance)
      (hX₂_meas n).comap_le (P n))
    (hCondLaw₁ : ∀ n (s : Set ((Σ j, Fin (N₁ n j)) → ℝ)), MeasurableSet s →
      (P n).real ((fun ω r ↦ ε₁ n r.1 r.2 ω) ⁻¹' s) = (Measure.pi fun r ↦ ν₁ r.1).real s)
    (hCondLaw₂ : ∀ n (s : Set ((Σ j, Fin (N₂ n j)) → ℝ)), MeasurableSet s →
      (P n)[s.indicator (fun _ ↦ 1) ∘ (fun ω r ↦ ε₂ n r.1 r.2 ω) | (inferInstance :
        MeasurableSpace _).comap (X₂ n)] =ᵐ[P n] fun _ ↦ (Measure.pi fun r ↦ ν₂ r.1).real s)
    (βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q)) (hβHat_meas : ∀ n, Measurable (βHat n))
    (hβHat_mem : ∀ n ω, βHat n ω ∈ B)
    (hβHat_root : ∀ n ω, lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
      (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)
      (βHat n ω) = 0)
    (L U : Fin p → ℝ) (zTilde : EuclideanSpace ℝ (Fin q)) {θ : ℝ}
    (xOpt : EuclideanSpace ℝ (Fin p)) (hxOpt_box : xOpt ∈ boxSet L U)
    (hxOpt_bind : glmMean h xOpt zTilde βStar = θ) :
    Tendsto (fun n ↦ (P n).real {ω | xOpt ∈
      lagoOptConfidenceSet h L U (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n)) α θ (βHat n ω)
        (lagoEstSandwichCov2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
          (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)
          (βHat n ω))
        zTilde})
      atTop (𝓝 (1 - α)) := by
  obtain ⟨hS_posDef, hAN, hSHat_meas, _, hS_conv, hn_pos⟩ := twoStage_lago_endToEnd_data hh hh_mono
    hh_deriv hB htot hα₁ hα₂ hRatio₁ hRatio₂ hX₂_meas hhAdh₁_cont hhAdh₂_cont hX₂_conv hspan
    hε₁_meas hε₂_meas hν₁_mean hν₂_mean hσSq₁ hσSq₂ hσSq₁_pos hσSq₂_pos hε₁_bdd hε₂_bdd hY₁_eq
    hY₂_eq hCI hCondLaw₁ hCondLaw₂ hβHat_meas hβHat_mem hβHat_root
  exact tendsto_measureReal_mem_lagoOptConfidenceSet_of_glmMean_eq hα0 hα1 hh_mono hxOpt_box
    hxOpt_bind hS_posDef hn_pos hAN HasLaw.id hSHat_meas hS_conv

/-- **End-to-end unconditional asymptotic `≥ 1 - α / 2` coverage of `lagoOptUpperConfidenceSet`**
for every feasible intervention `xOpt ∈ feasibleSet h L U zTilde βStar θ` (whether the outcome
constraint binds or is slack) under two-stage LAGO Assumptions 1–5. -/
theorem lago_optUpperConfidenceSet_asymptoticCoverage
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {p q J₁ J₂ : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hh_mono : StrictMono h)
    (hh_deriv : ∀ t : ℝ, 0 < deriv h t) {B : Set (EuclideanSpace ℝ (ParamIdx p q))}
    (hB : IsCompact B) (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N₁ : ℕ → Fin J₁ → ℕ) (N₂ : ℕ → Fin J₂ → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) atTop atTop)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ) (hα₁ : ∀ j, 0 < α₁ j) (hα₂ : ∀ j, 0 < α₂ j)
    (hRatio₁ : ∀ j, Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      atTop (𝓝 (α₁ j)))
    (hRatio₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      atTop (𝓝 (α₂ j)))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p))
    (X₂ : ∀ n, Ω n → Fin J₂ → EuclideanSpace ℝ (Fin p)) (hX₂_meas : ∀ n, Measurable (X₂ n))
    (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh₁_cont : ∀ j, Continuous (hAdh₁ j)) (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j))
    (x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (hX₂_conv : ∀ j δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X₂ n ω j) (x₂ j)})
      atTop (𝓝 0))
    (hspan : Submodule.span ℝ ({designVec (hAdh₁ j (x₁ j)) (z₁ j) | (j : Fin J₁) (_ : 0 < α₁ j)}
      ∪ {designVec (hAdh₂ j (x₂ j)) (z₂ j) | (j : Fin J₂) (_ : 0 < α₂ j)}) = ⊤)
    (ε₁ : ∀ n j, Fin (N₁ n j) → Ω n → ℝ) (ε₂ : ∀ n j, Fin (N₂ n j) → Ω n → ℝ)
    (hε₁_meas : ∀ n j i, Measurable (ε₁ n j i)) (hε₂_meas : ∀ n j i, Measurable (ε₂ n j i))
    (ν₁ : Fin J₁ → Measure ℝ) (ν₂ : Fin J₂ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν₁ j)] [∀ j, IsProbabilityMeasure (ν₂ j)]
    (hν₁_mean : ∀ j, ∫ e, e ∂(ν₁ j) = 0) (hν₂_mean : ∀ j, ∫ e, e ∂(ν₂ j) = 0)
    (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ) (hσSq₁ : ∀ j, ∫ e, e ^ 2 ∂(ν₁ j) = σSq₁ j)
    (hσSq₂ : ∀ j, ∫ e, e ^ 2 ∂(ν₂ j) = σSq₂ j) (hσSq₁_pos : ∀ j, 0 < σSq₁ j)
    (hσSq₂_pos : ∀ j, 0 < σSq₂ j) {C_err : ℝ} (hε₁_bdd : ∀ n j i ω, |ε₁ n j i ω| ≤ C_err)
    (hε₂_bdd : ∀ n j i ω, |ε₂ n j i ω| ≤ C_err)
    (Y₁ : ∀ n j, Fin (N₁ n j) → Ω n → ℝ) (Y₂ : ∀ n j, Fin (N₂ n j) → Ω n → ℝ)
    (hY₁_eq : ∀ n j i ω, Y₁ n j i ω = glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω)
    (hY₂_eq : ∀ n j i ω, Y₂ n j i ω = glmMean h (hAdh₂ j (X₂ n ω j)) (z₂ j) βStar + ε₂ n j i ω)
    (hCI : ∀ n, CondIndep ((inferInstance : MeasurableSpace _).comap (X₂ n))
      (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
        fun r : Σ j, Fin (N₁ n j) ↦ Y₁ n r.1 r.2 ω)) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₂ j (X₂ n ω j)),
        fun r : Σ j, Fin (N₂ n j) ↦ Y₂ n r.1 r.2 ω)) inferInstance)
      (hX₂_meas n).comap_le (P n))
    (hCondLaw₁ : ∀ n (s : Set ((Σ j, Fin (N₁ n j)) → ℝ)), MeasurableSet s →
      (P n).real ((fun ω r ↦ ε₁ n r.1 r.2 ω) ⁻¹' s) = (Measure.pi fun r ↦ ν₁ r.1).real s)
    (hCondLaw₂ : ∀ n (s : Set ((Σ j, Fin (N₂ n j)) → ℝ)), MeasurableSet s →
      (P n)[s.indicator (fun _ ↦ 1) ∘ (fun ω r ↦ ε₂ n r.1 r.2 ω) | (inferInstance :
        MeasurableSpace _).comap (X₂ n)] =ᵐ[P n] fun _ ↦ (Measure.pi fun r ↦ ν₂ r.1).real s)
    (βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q)) (hβHat_meas : ∀ n, Measurable (βHat n))
    (hβHat_mem : ∀ n ω, βHat n ω ∈ B)
    (hβHat_root : ∀ n ω, lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
      (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)
      (βHat n ω) = 0)
    (L U : Fin p → ℝ) (zTilde : EuclideanSpace ℝ (Fin q)) {θ : ℝ}
    (xOpt : EuclideanSpace ℝ (Fin p)) (hxOpt_feas : xOpt ∈ feasibleSet h L U zTilde βStar θ) :
    1 - α / 2 ≤ Filter.liminf (fun n ↦ (P n).real {ω | xOpt ∈
      lagoOptUpperConfidenceSet h L U (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n)) α θ (βHat n ω)
        (lagoEstSandwichCov2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
          (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)
          (βHat n ω))
        zTilde})
      atTop := by
  obtain ⟨hS_posDef, hAN, hSHat_meas, _, hS_conv, hn_pos⟩ := twoStage_lago_endToEnd_data hh hh_mono
    hh_deriv hB htot hα₁ hα₂ hRatio₁ hRatio₂ hX₂_meas hhAdh₁_cont hhAdh₂_cont hX₂_conv hspan
    hε₁_meas hε₂_meas hν₁_mean hν₂_mean hσSq₁ hσSq₂ hσSq₁_pos hσSq₂_pos hε₁_bdd hε₂_bdd hY₁_eq
    hY₂_eq hCI hCondLaw₁ hCondLaw₂ hβHat_meas hβHat_mem hβHat_root
  exact le_liminf_measureReal_mem_lagoOptUpperConfidenceSet hα0 hα1 hh_mono hxOpt_feas
    hS_posDef hn_pos hAN HasLaw.id hSHat_meas hS_conv

/-- **End-to-end simultaneous asymptotic `≥ 1 - α` coverage of the Scheffé confidence band
`lagoMeanBand`** over all interventions `x` and center covariates `zTilde` under two-stage LAGO
Assumptions 1–5. -/
theorem lago_meanBand_asymptoticSimultaneousCoverage
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {p q J₁ J₂ : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hh_mono : StrictMono h)
    (hh_deriv : ∀ t : ℝ, 0 < deriv h t) {B : Set (EuclideanSpace ℝ (ParamIdx p q))}
    (hB : IsCompact B) (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (N₁ : ℕ → Fin J₁ → ℕ) (N₂ : ℕ → Fin J₂ → ℕ)
    (htot : Tendsto (fun n ↦ (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ)) atTop atTop)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ) (hα₁ : ∀ j, 0 < α₁ j) (hα₂ : ∀ j, 0 < α₂ j)
    (hRatio₁ : ∀ j, Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      atTop (𝓝 (α₁ j)))
    (hRatio₂ : ∀ j, Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n) : ℝ))
      atTop (𝓝 (α₂ j)))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (x₁ : Fin J₁ → EuclideanSpace ℝ (Fin p))
    (X₂ : ∀ n, Ω n → Fin J₂ → EuclideanSpace ℝ (Fin p)) (hX₂_meas : ∀ n, Measurable (X₂ n))
    (hAdh₁ : Fin J₁ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hAdh₂ : Fin J₂ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hhAdh₁_cont : ∀ j, Continuous (hAdh₁ j)) (hhAdh₂_cont : ∀ j, Continuous (hAdh₂ j))
    (x₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (hX₂_conv : ∀ j δ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (X₂ n ω j) (x₂ j)})
      atTop (𝓝 0))
    (hspan : Submodule.span ℝ ({designVec (hAdh₁ j (x₁ j)) (z₁ j) | (j : Fin J₁) (_ : 0 < α₁ j)}
      ∪ {designVec (hAdh₂ j (x₂ j)) (z₂ j) | (j : Fin J₂) (_ : 0 < α₂ j)}) = ⊤)
    (ε₁ : ∀ n j, Fin (N₁ n j) → Ω n → ℝ) (ε₂ : ∀ n j, Fin (N₂ n j) → Ω n → ℝ)
    (hε₁_meas : ∀ n j i, Measurable (ε₁ n j i)) (hε₂_meas : ∀ n j i, Measurable (ε₂ n j i))
    (ν₁ : Fin J₁ → Measure ℝ) (ν₂ : Fin J₂ → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν₁ j)] [∀ j, IsProbabilityMeasure (ν₂ j)]
    (hν₁_mean : ∀ j, ∫ e, e ∂(ν₁ j) = 0) (hν₂_mean : ∀ j, ∫ e, e ∂(ν₂ j) = 0)
    (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ) (hσSq₁ : ∀ j, ∫ e, e ^ 2 ∂(ν₁ j) = σSq₁ j)
    (hσSq₂ : ∀ j, ∫ e, e ^ 2 ∂(ν₂ j) = σSq₂ j) (hσSq₁_pos : ∀ j, 0 < σSq₁ j)
    (hσSq₂_pos : ∀ j, 0 < σSq₂ j) {C_err : ℝ} (hε₁_bdd : ∀ n j i ω, |ε₁ n j i ω| ≤ C_err)
    (hε₂_bdd : ∀ n j i ω, |ε₂ n j i ω| ≤ C_err)
    (Y₁ : ∀ n j, Fin (N₁ n j) → Ω n → ℝ) (Y₂ : ∀ n j, Fin (N₂ n j) → Ω n → ℝ)
    (hY₁_eq : ∀ n j i ω, Y₁ n j i ω = glmMean h (hAdh₁ j (x₁ j)) (z₁ j) βStar + ε₁ n j i ω)
    (hY₂_eq : ∀ n j i ω, Y₂ n j i ω = glmMean h (hAdh₂ j (X₂ n ω j)) (z₂ j) βStar + ε₂ n j i ω)
    (hCI : ∀ n, CondIndep ((inferInstance : MeasurableSpace _).comap (X₂ n))
      (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₁ j (x₁ j)),
        fun r : Σ j, Fin (N₁ n j) ↦ Y₁ n r.1 r.2 ω)) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ ((fun j ↦ hAdh₂ j (X₂ n ω j)),
        fun r : Σ j, Fin (N₂ n j) ↦ Y₂ n r.1 r.2 ω)) inferInstance)
      (hX₂_meas n).comap_le (P n))
    (hCondLaw₁ : ∀ n (s : Set ((Σ j, Fin (N₁ n j)) → ℝ)), MeasurableSet s →
      (P n).real ((fun ω r ↦ ε₁ n r.1 r.2 ω) ⁻¹' s) = (Measure.pi fun r ↦ ν₁ r.1).real s)
    (hCondLaw₂ : ∀ n (s : Set ((Σ j, Fin (N₂ n j)) → ℝ)), MeasurableSet s →
      (P n)[s.indicator (fun _ ↦ 1) ∘ (fun ω r ↦ ε₂ n r.1 r.2 ω) | (inferInstance :
        MeasurableSpace _).comap (X₂ n)] =ᵐ[P n] fun _ ↦ (Measure.pi fun r ↦ ν₂ r.1).real s)
    (βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx p q)) (hβHat_meas : ∀ n, Measurable (βHat n))
    (hβHat_mem : ∀ n ω, βHat n ω ∈ B)
    (hβHat_root : ∀ n ω, lagoEstEq2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
      (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)
      (βHat n ω) = 0) :
    1 - α ≤ Filter.liminf (fun n ↦ (P n).real {ω |
      ∀ (x : EuclideanSpace ℝ (Fin p)) (zTilde : EuclideanSpace ℝ (Fin q)),
        glmMean h x zTilde βStar ∈
          lagoMeanBand h (totalSampleSize2 J₁ J₂ (N₁ n) (N₂ n)) α (βHat n ω)
            (lagoEstSandwichCov2 h J₁ J₂ (N₁ n) (N₂ n) (fun j ↦ hAdh₁ j (x₁ j))
              (fun j ↦ hAdh₂ j (X₂ n ω j)) z₁ z₂ (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω)
              (βHat n ω))
            x zTilde})
      atTop := by
  obtain ⟨hS_posDef, hAN, hSHat_meas, hSHat_herm, hS_conv, hn_pos⟩ := twoStage_lago_endToEnd_data
    hh hh_mono hh_deriv hB htot hα₁ hα₂ hRatio₁ hRatio₂ hX₂_meas hhAdh₁_cont hhAdh₂_cont hX₂_conv
    hspan hε₁_meas hε₂_meas hν₁_mean hν₂_mean hσSq₁ hσSq₂ hσSq₁_pos hσSq₂_pos hε₁_bdd hε₂_bdd
    hY₁_eq hY₂_eq hCI hCondLaw₁ hCondLaw₂ hβHat_meas hβHat_mem hβHat_root
  exact le_liminf_measureReal_forall_mem_lagoMeanBand hα0 hα1 hh_mono hS_posDef hn_pos hAN
    HasLaw.id hSHat_meas (Eventually.of_forall hSHat_herm) hS_conv

end EndToEndInference

/-! ### 2. Concrete Non-Degenerate Adaptive Two-Stage LAGO Trial (Joint Non-Vacuity) -/

section ConcreteAdaptiveTrial

private abbrev TrialIdx (n : ℕ) : Type :=
  (Σ _ : Fin 3, Fin (n + 1)) ⊕ (Σ _ : Fin 1, Fin (n + 1))

private abbrev TrialOmega (n : ℕ) : Type := TrialIdx n → Bool

private def radVal (b : Bool) : ℝ := if b then 1 else -1

private lemma radVal_abs (b : Bool) : |radVal b| ≤ 1 := by
  cases b <;> simp [radVal]

private lemma measurable_radVal : Measurable radVal :=
  Measurable.of_discrete

private def νBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private def νRad : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

@[local instance]
private theorem instIsProbNuBool : IsProbabilityMeasure νBool :=
  ⟨by simp [νBool, ENNReal.inv_two_add_inv_two]⟩

@[local instance]
private theorem instIsProbNuRad : IsProbabilityMeasure νRad :=
  ⟨by simp [νRad, ENNReal.inv_two_add_inv_two]⟩

private lemma map_radVal_νBool : νBool.map radVal = νRad := by
  rw [νBool, Measure.map_add _ _ measurable_radVal,
    Measure.map_smul (1 / 2 : ℝ≥0∞) measurable_radVal.aemeasurable,
    Measure.map_smul (1 / 2 : ℝ≥0∞) measurable_radVal.aemeasurable,
    Measure.map_dirac, Measure.map_dirac]
  rfl

private lemma integral_νRad (f : ℝ → ℝ) : ∫ x, f x ∂νRad = (f (-1) + f 1) / 2 := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [νRad, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
  rw [hhalf, smul_eq_mul, smul_eq_mul]; ring

private lemma integral_νRad_id : ∫ x, x ∂νRad = 0 := by rw [integral_νRad]; norm_num
private lemma integral_νRad_sq : ∫ x, x ^ 2 ∂νRad = 1 := by rw [integral_νRad]; norm_num

private def trialP (n : ℕ) : Measure (TrialOmega n) :=
  Measure.pi (fun _ : TrialIdx n ↦ νBool)

@[local instance]
private theorem instIsProbTrialP (n : ℕ) : IsProbabilityMeasure (trialP n) := by
  dsimp [trialP]; infer_instance

private def unitVec1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)

private lemma norm_unitVec1 : ‖unitVec1‖ = 1 := by
  have hsq : ‖unitVec1‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [unitVec1]
  nlinarith [norm_nonneg unitVec1]

private def trialX1 : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![0, unitVec1, 0]
private def trialZ1 : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![0, 0, unitVec1]
private def trialX2Lim : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
private def trialZ2 : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0

private lemma trial_span_top :
    Submodule.span ℝ
      ({designVec (trialX1 j) (trialZ1 j) | (j : Fin 3) (_ : (0 : ℝ) < 1 / 4)} ∪
       {designVec (trialX2Lim j) (trialZ2 j) | (j : Fin 1) (_ : (0 : ℝ) < 1 / 4)}) = ⊤ := by
  rw [eq_top_iff]; intro v _
  let S := Submodule.span ℝ
    ({designVec (trialX1 j) (trialZ1 j) | (j : Fin 3) (_ : (0 : ℝ) < 1 / 4)} ∪
     {designVec (trialX2Lim j) (trialZ2 j) | (j : Fin 1) (_ : (0 : ℝ) < 1 / 4)})
  have hd0 : designVec (trialX1 0) (trialZ1 0) ∈ S :=
    Submodule.subset_span (Or.inl ⟨0, by norm_num, rfl⟩)
  have hd1 : designVec (trialX1 1) (trialZ1 1) ∈ S :=
    Submodule.subset_span (Or.inl ⟨1, by norm_num, rfl⟩)
  have hd2 : designVec (trialX1 2) (trialZ1 2) ∈ S :=
    Submodule.subset_span (Or.inl ⟨2, by norm_num, rfl⟩)
  have hv_eq : v =
      (v (Sum.inl ()) - v (Sum.inr (Sum.inl 0)) - v (Sum.inr (Sum.inr 0))) •
        designVec (trialX1 0) (trialZ1 0) +
      v (Sum.inr (Sum.inl 0)) • designVec (trialX1 1) (trialZ1 1) +
      v (Sum.inr (Sum.inr 0)) • designVec (trialX1 2) (trialZ1 2) := by
    ext idx; rcases idx with u | r | s
    · cases u; simp [trialX1, trialZ1, designVec_inl]; ring
    · fin_cases r; simp [trialX1, trialZ1, unitVec1, designVec_inr_inl]
    · fin_cases s; simp [trialX1, trialZ1, unitVec1, designVec_inr_inr]
  rw [hv_eq]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hd0)
    (Submodule.smul_mem _ _ hd1)) (Submodule.smul_mem _ _ hd2)

private def trialErr1 (n : ℕ) (j : Fin 3) (i : Fin (n + 1)) (ω : TrialOmega n) : ℝ :=
  radVal (ω (Sum.inl (Sigma.mk j i)))

private def trialErr2 (n : ℕ) (j : Fin 1) (i : Fin (n + 1)) (ω : TrialOmega n) : ℝ :=
  radVal (ω (Sum.inr (Sigma.mk j i)))

private def trialY1 (βStar : EuclideanSpace ℝ (ParamIdx 1 1))
    (n : ℕ) (j : Fin 3) (i : Fin (n + 1)) (ω : TrialOmega n) : ℝ :=
  glmMean id (trialX1 j) (trialZ1 j) βStar + trialErr1 n j i ω

private def trialX2 (βStar : EuclideanSpace ℝ (ParamIdx 1 1))
    (n : ℕ) (ω : TrialOmega n) (_ : Fin 1) : EuclideanSpace ℝ (Fin 1) :=
  ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
    (trialY1 βStar n 0 i ω - glmMean id (trialX1 0) (trialZ1 0) βStar)) • unitVec1

private def trialY2 (βStar : EuclideanSpace ℝ (ParamIdx 1 1))
    (n : ℕ) (j : Fin 1) (i : Fin (n + 1)) (ω : TrialOmega n) : ℝ :=
  glmMean id (trialX2 βStar n ω j) (trialZ2 j) βStar + trialErr2 n j i ω

private lemma trialX2_eq_mean_err (βStar : EuclideanSpace ℝ (ParamIdx 1 1))
    (n : ℕ) (ω : TrialOmega n) (j : Fin 1) :
    trialX2 βStar n ω j =
      ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), trialErr1 n 0 i ω) • unitVec1 := by
  simp [trialX2, trialY1]

private lemma norm_trialX2_le_one (βStar : EuclideanSpace ℝ (ParamIdx 1 1))
    (n : ℕ) (ω : TrialOmega n) (j : Fin 1) : ‖trialX2 βStar n ω j‖ ≤ 1 := by
  rw [trialX2_eq_mean_err, norm_smul, Real.norm_eq_abs, norm_unitVec1, mul_one, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (by positivity))]
  have hsum : |∑ i : Fin (n + 1), trialErr1 n 0 i ω| ≤ n + 1 :=
    (Finset.abs_sum_le_sum_abs _ Finset.univ).trans <|
      (Finset.sum_le_sum fun i _ ↦ radVal_abs (ω (Sum.inl (Sigma.mk 0 i)))).trans (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))

private lemma measurable_trialErr1 (n : ℕ) (j : Fin 3) (i : Fin (n + 1)) :
    Measurable (trialErr1 n j i) := Measurable.of_discrete

private lemma measurable_trialErr2 (n : ℕ) (j : Fin 1) (i : Fin (n + 1)) :
    Measurable (trialErr2 n j i) := Measurable.of_discrete

private lemma measurable_trialX2 (βStar : EuclideanSpace ℝ (ParamIdx 1 1)) (n : ℕ) :
    Measurable (trialX2 βStar n) := Measurable.of_discrete

private lemma map_trialErr1_eq_pi (n : ℕ) :
    (trialP n).map (fun ω (r : Σ _ : Fin 3, Fin (n + 1)) ↦ trialErr1 n r.1 r.2 ω) =
      Measure.pi (fun _ : Σ _ : Fin 3, Fin (n + 1) ↦ νRad) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  let f : TrialOmega n → (Σ _ : Fin 3, Fin (n + 1)) → ℝ := fun ω r ↦ trialErr1 n r.1 r.2 ω
  have hf : Measurable f := measurable_pi_iff.mpr fun r ↦ measurable_trialErr1 n r.1 r.2
  let t : TrialIdx n → Set Bool := Sum.elim (fun r ↦ radVal ⁻¹' s r) (fun _ ↦ Set.univ)
  have hpre : f ⁻¹' Set.univ.pi s = Set.univ.pi t := by ext ω; simp [f, t, trialErr1]
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), hpre, trialP, Measure.pi_pi,
    Fintype.prod_sum_type]
  simp only [t, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.prod_eq_one fun _ _ ↦ measure_univ, mul_one]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← map_radVal_νBool, Measure.map_apply measurable_radVal (hs r)]

private lemma map_trialErr2_eq_pi (n : ℕ) :
    (trialP n).map (fun ω (r : Σ _ : Fin 1, Fin (n + 1)) ↦ trialErr2 n r.1 r.2 ω) =
      Measure.pi (fun _ : Σ _ : Fin 1, Fin (n + 1) ↦ νRad) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  let f : TrialOmega n → (Σ _ : Fin 1, Fin (n + 1)) → ℝ := fun ω r ↦ trialErr2 n r.1 r.2 ω
  have hf : Measurable f := measurable_pi_iff.mpr fun r ↦ measurable_trialErr2 n r.1 r.2
  let t : TrialIdx n → Set Bool := Sum.elim (fun _ ↦ Set.univ) (fun r ↦ radVal ⁻¹' s r)
  have hpre : f ⁻¹' Set.univ.pi s = Set.univ.pi t := by ext ω; simp [f, t, trialErr2]
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), hpre, trialP, Measure.pi_pi,
    Fintype.prod_sum_type]
  simp only [t, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.prod_eq_one fun _ _ ↦ measure_univ, one_mul]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [← map_radVal_νBool, Measure.map_apply measurable_radVal (hs r)]

private lemma indep_stage1_stage2 (n : ℕ) :
    Indep
      (MeasurableSpace.comap (fun (ω : TrialOmega n) (r : Σ _ : Fin 3, Fin (n + 1)) ↦
        ω (Sum.inl r)) inferInstance)
      (MeasurableSpace.comap (fun (ω : TrialOmega n) (r : Σ _ : Fin 1, Fin (n + 1)) ↦
        ω (Sum.inr r)) inferInstance)
      (trialP n) := by
  have hi : iIndepFun (fun (idx : TrialIdx n) (ω : TrialOmega n) ↦ ω idx) (trialP n) :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hi' : iIndepFun
      ((fun (r : Σ _ : Fin 3, Fin (n + 1)) (ω : TrialOmega n) ↦ ω (Sum.inl r)) ⊕ᵥ
        (fun (r : Σ _ : Fin 1, Fin (n + 1)) (ω : TrialOmega n) ↦ ω (Sum.inr r)))
      (trialP n) :=
    hi.congr fun idx ↦ EventuallyEq.of_eq (by rcases idx with r | r <;> rfl)
  exact (IndepFun_iff_Indep _ _ _).mp <| hi'.indepFun_fun_sumElim
    (fun r ↦ measurable_pi_apply (Sum.inl r : TrialIdx n))
    (fun r ↦ measurable_pi_apply (Sum.inr r : TrialIdx n))

private lemma condIndep_of_le_indep {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m₁ m₂ mF mG mH : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hmFm₁ : mF ≤ m₁) (hmGm₁ : mG ≤ m₁) (hmHmG₂ : mH ≤ mG ⊔ m₂)
    (hIndep : Indep m₁ m₂ μ) :
    @CondIndep Ω mG mF mH mΩ inferInstance (hmGm₁.trans hm₁) μ inferInstance := by
  have hmG : mG ≤ mΩ := hmGm₁.trans hm₁
  have hmF : mF ≤ mΩ := hmFm₁.trans hm₁
  let p1 : Set (Set Ω) := {s | MeasurableSet[mF] s}
  let p2 : Set (Set Ω) :=
    {s : Set Ω | ∃ tG t₂, MeasurableSet[mG] tG ∧ MeasurableSet[m₂] t₂ ∧ s = tG ∩ t₂}
  have hp1 : IsPiSystem p1 := fun _ hs _ ht _ ↦ @MeasurableSet.inter Ω mF _ _ hs ht
  have hCIS : @CondIndepSets Ω mG mΩ inferInstance hmG p1 p2 μ inferInstance := by
    rw [@condIndepSets_iff Ω mG mΩ inferInstance hmG p1 p2 (fun _ hs ↦ hmF _ hs)
      (by rintro _ ⟨tG, t₂, htG, ht₂, rfl⟩; exact (hmG _ htG).inter (hm₂ _ ht₂)) μ inferInstance]
    rintro tF _ htF ⟨tG, t₂, htG, ht₂, rfl⟩
    let _ : SigmaFinite (μ.trim hmG) := inferInstance
    let _ : SigmaFinite (μ.trim hm₁) := inferInstance
    have h1₂ : Integrable (t₂.indicator fun _ ↦ (1 : ℝ)) μ :=
      Integrable.indicator (integrable_const 1) (hm₂ _ ht₂)
    have hconst₂ : μ[t₂.indicator fun _ ↦ (1 : ℝ) | m₁] =ᵐ[μ]
        fun _ ↦ ∫ ω, t₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
      condExp_indep_eq hm₂ hm₁ (stronglyMeasurable_const.indicator ht₂) hIndep.symm
    have hconstG₂ : μ[t₂.indicator fun _ ↦ (1 : ℝ) | mG] =ᵐ[μ]
        fun _ ↦ ∫ ω, t₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ :=
      condExp_indep_eq hm₂ hmG (stronglyMeasurable_const.indicator ht₂)
        (indep_of_indep_of_le_right hIndep.symm hmGm₁)
    have hmul : ∀ A B : Set Ω,
        (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) =
          A.indicator (fun _ ↦ (1 : ℝ)) * B.indicator (fun _ ↦ (1 : ℝ)) := fun A B ↦ by
      ext ω; by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]
    have hLHS_mul : (tF ∩ (tG ∩ t₂)).indicator (fun _ ↦ (1 : ℝ)) =
        (tF ∩ tG).indicator (fun _ ↦ (1 : ℝ)) * t₂.indicator (fun _ ↦ (1 : ℝ)) := by
      rw [← Set.inter_assoc, hmul]
    have hPull1 : μ[(tF ∩ (tG ∩ t₂)).indicator fun _ ↦ (1 : ℝ) | m₁] =ᵐ[μ]
        (tF ∩ tG).indicator (fun _ ↦ (1 : ℝ)) * μ[t₂.indicator fun _ ↦ (1 : ℝ) | m₁] := by
      rw [hLHS_mul]
      exact condExp_mul_of_stronglyMeasurable_left
        (stronglyMeasurable_const.indicator ((hmFm₁ _ htF).inter (hmGm₁ _ htG)))
        (hLHS_mul ▸ Integrable.indicator (integrable_const 1)
          ((hmF _ htF).inter ((hmG _ htG).inter (hm₂ _ ht₂)))) h1₂
    have hPull1' : μ[(tF ∩ (tG ∩ t₂)).indicator fun _ ↦ (1 : ℝ) | m₁] =ᵐ[μ]
        (∫ ω, t₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) •
          (tF ∩ tG).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hPull1, hconst₂] with ω h1 h2
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢; rw [h1, h2, mul_comm]
    have hStep1 := ((condExp_condExp_of_le hmGm₁ hm₁).symm).trans (condExp_congr_ae hPull1')
    have hStep2 : μ[(∫ ω, t₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) •
        (tF ∩ tG).indicator (fun _ ↦ (1 : ℝ)) | mG] =ᵐ[μ]
        (∫ ω, t₂.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) •
          μ[(tF ∩ tG).indicator (fun _ ↦ (1 : ℝ)) | mG] :=
      condExp_smul (μ := μ) _ _ mG
    have hPull : ∀ {mA : MeasurableSpace Ω} (hmA : mA ≤ mΩ) {tA : Set Ω}
        (htA : MeasurableSet[mA] tA),
        μ[(tG ∩ tA).indicator fun _ ↦ (1 : ℝ) | mG] =ᵐ[μ]
          tG.indicator (fun _ ↦ (1 : ℝ)) * μ[tA.indicator fun _ ↦ (1 : ℝ) | mG] := by
      intro mA hmA tA htA
      rw [hmul]
      exact condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.indicator htG)
        ((hmul tG tA) ▸ Integrable.indicator (integrable_const 1) ((hmG _ htG).inter (hmA _ htA)))
        (Integrable.indicator (integrable_const 1) (hmA _ htA))
    have hPullFG : μ[(tF ∩ tG).indicator fun _ ↦ (1 : ℝ) | mG] =ᵐ[μ]
        tG.indicator (fun _ ↦ (1 : ℝ)) * μ[tF.indicator fun _ ↦ (1 : ℝ) | mG] :=
      Set.inter_comm tF tG ▸ hPull hmF htF
    have hPullG₂ := hPull hm₂ ht₂
    filter_upwards [hStep1, hStep2, hPullFG, hPullG₂, hconstG₂] with ω hS1 hS2 hFG hG2 hcG2
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at hS1 hS2 hFG hG2 ⊢
    rw [hS1, hS2, hFG, hG2, hcG2]; ring
  exact @condIndep_of_condIndep_of_le_right Ω mG mF (mG ⊔ m₂) mH mΩ inferInstance hmG μ
    inferInstance (hCIS.condIndep hmF (sup_le hmG hm₂) hp1
      (MeasurableSpace.isPiSystem_inter_measurableSet mG m₂)
      (@MeasurableSpace.generateFrom_measurableSet Ω mF).symm
      (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet mG m₂)) hmHmG₂

private lemma trialX2_comap_le (βStar : EuclideanSpace ℝ (ParamIdx 1 1)) (n : ℕ) :
    (inferInstance : MeasurableSpace (Fin 1 → EuclideanSpace ℝ (Fin 1))).comap
        (trialX2 βStar n) ≤
      MeasurableSpace.comap (fun (ω : TrialOmega n) (r : Σ _ : Fin 3, Fin (n + 1)) ↦
        ω (Sum.inl r)) inferInstance := by
  let gX : ((Σ _ : Fin 3, Fin (n + 1)) → Bool) → (Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
    fun b _ ↦ ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), radVal (b (Sigma.mk 0 i))) • unitVec1
  have hcomp : trialX2 βStar n = gX ∘ fun (ω : TrialOmega n) (r : Σ _ : Fin 3, Fin (n + 1)) ↦
      ω (Sum.inl r) := by ext ω j k; simp [trialX2_eq_mean_err, trialErr1, gX]
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.of_discrete : Measurable gX).comap_le

private lemma trial_condIndep (βStar : EuclideanSpace ℝ (ParamIdx 1 1)) (n : ℕ) :
    CondIndep
      ((inferInstance : MeasurableSpace (Fin 1 → EuclideanSpace ℝ (Fin 1))).comap
        (trialX2 βStar n))
      (MeasurableSpace.comap (fun ω ↦ (trialX1,
        fun r : (Σ _ : Fin 3, Fin (n + 1)) ↦ trialY1 βStar n r.1 r.2 ω)) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (trialX2 βStar n ω,
        fun r : (Σ _ : Fin 1, Fin (n + 1)) ↦ trialY2 βStar n r.1 r.2 ω)) inferInstance)
      (measurable_trialX2 βStar n).comap_le (trialP n) := by
  let φ₁ : TrialOmega n → (Σ _ : Fin 3, Fin (n + 1)) → Bool := fun ω r ↦ ω (Sum.inl r)
  let φ₂ : TrialOmega n → (Σ _ : Fin 1, Fin (n + 1)) → Bool := fun ω r ↦ ω (Sum.inr r)
  have hφ₁ : Measurable φ₁ :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (Sum.inl r : TrialIdx n)
  have hφ₂ : Measurable φ₂ :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (Sum.inr r : TrialIdx n)
  have hmFm₁ : MeasurableSpace.comap (fun ω ↦ (trialX1,
      fun r : (Σ _ : Fin 3, Fin (n + 1)) ↦ trialY1 βStar n r.1 r.2 ω)) inferInstance ≤
      MeasurableSpace.comap φ₁ inferInstance := by
    let gY : ((Σ _ : Fin 3, Fin (n + 1)) → Bool) →
        (Fin 3 → EuclideanSpace ℝ (Fin 1)) × ((Σ _ : Fin 3, Fin (n + 1)) → ℝ) :=
      fun b ↦ (trialX1, fun r ↦ glmMean id (trialX1 r.1) (trialZ1 r.1) βStar + radVal (b r))
    rw [show (fun ω ↦ (trialX1,
        fun r : (Σ _ : Fin 3, Fin (n + 1)) ↦ trialY1 βStar n r.1 r.2 ω)) = gY ∘ φ₁ from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.of_discrete : Measurable gY).comap_le
  have hmHmG₂ : MeasurableSpace.comap (fun ω ↦ (trialX2 βStar n ω,
      fun r : (Σ _ : Fin 1, Fin (n + 1)) ↦ trialY2 βStar n r.1 r.2 ω)) inferInstance ≤
      (inferInstance : MeasurableSpace (Fin 1 → EuclideanSpace ℝ (Fin 1))).comap
        (trialX2 βStar n) ⊔ MeasurableSpace.comap φ₂ inferInstance := by
    let gH : (Fin 1 → EuclideanSpace ℝ (Fin 1)) × ((Σ _ : Fin 1, Fin (n + 1)) → Bool) →
        (Fin 1 → EuclideanSpace ℝ (Fin 1)) × ((Σ _ : Fin 1, Fin (n + 1)) → ℝ) :=
      fun p ↦ (p.1, fun r ↦ glmMean id (p.1 r.1) (trialZ2 r.1) βStar + radVal (p.2 r))
    have hgH : Measurable gH := continuous_fst.measurable.prodMk <| measurable_pi_iff.mpr fun r ↦
      ((continuous_glmMean_left continuous_id (trialZ2 r.1) βStar).measurable.comp
        ((measurable_pi_apply r.1).comp continuous_fst.measurable)).add
        (measurable_radVal.comp ((measurable_pi_apply r).comp continuous_snd.measurable))
    let mSup : MeasurableSpace (TrialOmega n) :=
      (inferInstance : MeasurableSpace (Fin 1 → EuclideanSpace ℝ (Fin 1))).comap
        (trialX2 βStar n) ⊔ MeasurableSpace.comap φ₂ inferInstance
    have hX_meas : @Measurable (TrialOmega n) (Fin 1 → EuclideanSpace ℝ (Fin 1)) mSup
        inferInstance (trialX2 βStar n) :=
      (measurable_iff_comap_le.mpr le_rfl).mono le_sup_left le_rfl
    have hφ₂_meas : @Measurable (TrialOmega n) ((Σ _ : Fin 1, Fin (n + 1)) → Bool) mSup
        inferInstance φ₂ :=
      (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
    have hpair : @Measurable (TrialOmega n)
        ((Fin 1 → EuclideanSpace ℝ (Fin 1)) × ((Σ _ : Fin 1, Fin (n + 1)) → Bool)) mSup
        inferInstance (fun ω ↦ (trialX2 βStar n ω, φ₂ ω)) :=
      Measurable.prodMk (m := mSup) hX_meas hφ₂_meas
    rw [show (fun ω ↦ (trialX2 βStar n ω,
        fun r : (Σ _ : Fin 1, Fin (n + 1)) ↦ trialY2 βStar n r.1 r.2 ω)) =
        gH ∘ fun ω ↦ (trialX2 βStar n ω, φ₂ ω) from rfl]
    exact Measurable.comap_le (hgH.comp hpair)
  exact condIndep_of_le_indep hφ₁.comap_le hφ₂.comap_le hmFm₁ (trialX2_comap_le βStar n) hmHmG₂
    (indep_stage1_stage2 n)

private lemma trial_condLaw2 (βStar : EuclideanSpace ℝ (ParamIdx 1 1)) (n : ℕ)
    (s : Set ((Σ _ : Fin 1, Fin (n + 1)) → ℝ)) (hs : MeasurableSet s) :
    (trialP n)[s.indicator (fun _ ↦ (1 : ℝ)) ∘
        (fun ω (r : Σ _ : Fin 1, Fin (n + 1)) ↦ trialErr2 n r.1 r.2 ω) |
        (inferInstance : MeasurableSpace (Fin 1 → EuclideanSpace ℝ (Fin 1))).comap
          (trialX2 βStar n)] =ᵐ[trialP n]
      fun _ ↦ (Measure.pi (fun _ : (Σ _ : Fin 1, Fin (n + 1)) ↦ νRad)).real s := by
  let φ₂ : TrialOmega n → (Σ _ : Fin 1, Fin (n + 1)) → Bool := fun ω r ↦ ω (Sum.inr r)
  have hφ₂ : Measurable φ₂ :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (Sum.inr r : TrialIdx n)
  let f₂ : TrialOmega n → (Σ _ : Fin 1, Fin (n + 1)) → ℝ := fun ω r ↦ trialErr2 n r.1 r.2 ω
  have hf₂_meas : Measurable f₂ := Measurable.of_discrete
  have hf₂_m₂ : @Measurable (TrialOmega n) ((Σ _ : Fin 1, Fin (n + 1)) → ℝ)
      (MeasurableSpace.comap φ₂ inferInstance) inferInstance f₂ :=
    (Measurable.of_discrete : Measurable (fun (b : (Σ _ : Fin 1, Fin (n + 1)) → Bool)
      (r : Σ _ : Fin 1, Fin (n + 1)) ↦ radVal (b r))).comp (measurable_iff_comap_le.mpr le_rfl)
  have hInd : Indep (MeasurableSpace.comap φ₂ inferInstance)
      ((inferInstance : MeasurableSpace (Fin 1 → EuclideanSpace ℝ (Fin 1))).comap
        (trialX2 βStar n)) (trialP n) :=
    indep_of_indep_of_le_right (indep_stage1_stage2 n).symm (trialX2_comap_le βStar n)
  have hSM : StronglyMeasurable[MeasurableSpace.comap φ₂ inferInstance]
      (s.indicator (fun _ ↦ (1 : ℝ)) ∘ f₂) :=
    (stronglyMeasurable_const.indicator hs).comp_measurable hf₂_m₂
  have hCE := condExp_indep_eq hφ₂.comap_le (measurable_trialX2 βStar n).comap_le hSM hInd
  refine hCE.trans (EventuallyEq.of_eq ?_)
  ext ω
  change (∫ ω', (f₂ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) ω' ∂(trialP n)) = _
  rw [integral_indicator (hf₂_meas hs), setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, Measure.real_def, ← map_trialErr2_eq_pi n]
  dsimp only [f₂]
  rw [Measure.map_apply (hf₂_meas : Measurable fun ω r ↦ trialErr2 n r.1 r.2 ω) hs]

private lemma trial_X2_conv (βStar : EuclideanSpace ℝ (ParamIdx 1 1)) :
    ∀ j δ, 0 < δ → Tendsto (fun n ↦ (trialP n).real {ω | δ ≤ dist (trialX2 βStar n ω j)
      (trialX2Lim j)}) atTop (𝓝 0) := by
  intro j δ hδ
  have hbound : ∀ n, (trialP n).real {ω | δ ≤ dist (trialX2 βStar n ω j) (trialX2Lim j)} ≤
      ((n + 1 : ℝ) * δ ^ 2)⁻¹ := by
    intro n
    let Z : Fin (n + 1) → TrialOmega n → ℝ := fun i ω ↦ trialErr1 n 0 i ω
    have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ measurable_trialErr1 n 0 i
    have hZ_memLp : ∀ i, MemLp (Z i) 2 (trialP n) := fun i ↦
      MemLp.of_bound (hZ_meas i).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact radVal_abs _)
    have hZ_map : ∀ i, (trialP n).map (Z i) = νRad := fun i ↦ by
      have hp := measurePreserving_eval (fun _ : TrialIdx n ↦ νBool)
        (Sum.inl (Sigma.mk 0 i) : TrialIdx n)
      dsimp only [trialP]
      rw [show Z i = radVal ∘ (fun ω : TrialOmega n ↦ ω (Sum.inl (Sigma.mk 0 i))) from rfl,
        ← Measure.map_map measurable_radVal (measurable_pi_apply _), hp.map_eq, map_radVal_νBool]
    have hZ_mean : ∀ i, (trialP n)[Z i] = 0 := fun i ↦ by
      have hInt := MeasureTheory.integral_map (hZ_meas i).aemeasurable
        continuous_id.aestronglyMeasurable (μ := trialP n)
      rw [hZ_map i] at hInt; simp only [id_eq] at hInt; rw [← hInt, integral_νRad_id]
    have hZ_sq : ∀ i, ∫ ω, Z i ω ^ 2 ∂(trialP n) = 1 := fun i ↦ by
      have hInt := MeasureTheory.integral_map (hZ_meas i).aemeasurable
        (continuous_pow 2).aestronglyMeasurable (μ := trialP n)
      rw [hZ_map i] at hInt; rw [← hInt, integral_νRad_sq]
    have hZ_indep : Pairwise fun i₁ i₂ ↦ Z i₁ ⟂ᵢ[trialP n] Z i₂ := fun i₁ i₂ hne ↦ by
      have hi : iIndepFun (fun (idx : TrialIdx n) (ω : TrialOmega n) ↦ ω idx) (trialP n) :=
        iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
      exact (hi.indepFun fun h ↦ hne (by cases h; rfl)).comp measurable_radVal measurable_radVal
    have hMSE : ∫ ω, (TauCeti.finiteMean ℝ (Z · ω) - 0) ^ 2 ∂(trialP n) = (n + 1 : ℝ)⁻¹ := by
      rw [TauCeti.integral_finiteMean_sub_sq hZ_memLp hZ_mean hZ_indep]
      simp only [sub_zero, hZ_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      field_simp
    let S_bar : TrialOmega n → ℝ := fun ω ↦ TauCeti.finiteMean ℝ (Z · ω)
    have hbdd : ∀ ω, |S_bar ω| ≤ 1 := fun ω ↦ by
      simp only [S_bar, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin,
        Nat.cast_add, Nat.cast_one, Z, trialErr1]
      have hinv_nn : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := by positivity
      rw [abs_mul, abs_of_nonneg hinv_nn]
      have hs : |∑ i : Fin (n + 1), radVal (ω (Sum.inl (Sigma.mk 0 i)))| ≤ n + 1 :=
        (Finset.abs_sum_le_sum_abs _ Finset.univ).trans <|
          (Finset.sum_le_sum fun i _ ↦ radVal_abs (ω (Sum.inl (Sigma.mk 0 i)))).trans (by simp)
      exact (mul_le_mul_of_nonneg_left hs hinv_nn).trans_eq (inv_mul_cancel₀ (by positivity))
    have hS_int : Integrable (fun ω ↦ ‖S_bar ω‖ ^ 2) (trialP n) :=
      Integrable.of_bound
        ((Measurable.of_discrete : Measurable S_bar).norm.pow_const 2).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
          nlinarith [sq_abs (S_bar ω), hbdd ω, abs_nonneg (S_bar ω)])
    have hCheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hS_int hδ
    have hEqSet : {ω | δ ≤ dist (trialX2 βStar n ω j) (trialX2Lim j)} = {ω | δ ≤ ‖S_bar ω‖} := by
      ext ω; dsimp only [Set.mem_ofPred_eq, S_bar, Z]
      rw [show trialX2Lim j = 0 from rfl, dist_zero_right, trialX2_eq_mean_err, norm_smul,
        Real.norm_eq_abs, norm_unitVec1, mul_one, Real.norm_eq_abs,
        TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul, Fintype.card_fin, Nat.cast_add,
        Nat.cast_one]
    rw [hEqSet, Measure.real_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hCheb).trans ?_
    rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg δ)),
      show ∫ ω, ‖S_bar ω‖ ^ 2 ∂(trialP n) = (n + 1 : ℝ)⁻¹ by
        simpa only [S_bar, Real.norm_eq_abs, sq_abs, sub_zero] using hMSE, div_eq_mul_inv, mul_inv]
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hbound <|
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
      (sq_pos_of_pos hδ)).inv_tendsto_atTop

private def trialM (n : ℕ) (X₂ : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    Matrix (ParamIdx 1 1) (ParamIdx 1 1) ℝ :=
  lagoEstJ2 id 3 1 (fun _ ↦ n + 1) (fun _ ↦ n + 1) trialX1 X₂ trialZ1 trialZ2 0

private def trialB (n : ℕ) (X₂ : Fin 1 → EuclideanSpace ℝ (Fin 1))
    (Y₁ : Fin 3 → Fin (n + 1) → ℝ) (Y₂ : Fin 1 → Fin (n + 1) → ℝ) :
    EuclideanSpace ℝ (ParamIdx 1 1) :=
  ((1 : ℝ) / (totalSampleSize2 3 1 (fun _ ↦ n + 1) (fun _ ↦ n + 1) : ℝ)) •
    ((∑ j : Fin 3, ∑ i : Fin (n + 1), Y₁ j i • designVec (trialX1 j) (trialZ1 j)) +
      ∑ j : Fin 1, ∑ i : Fin (n + 1), Y₂ j i • designVec (X₂ j) (trialZ2 j))

private def trialBetaHat (βStar : EuclideanSpace ℝ (ParamIdx 1 1))
    (n : ℕ) (ω : TrialOmega n) : EuclideanSpace ℝ (ParamIdx 1 1) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (trialM n (trialX2 βStar n ω))⁻¹
    (trialB n (trialX2 βStar n ω) (fun j i ↦ trialY1 βStar n j i ω)
      (fun j i ↦ trialY2 βStar n j i ω))

private lemma totalSampleSize2_trial (n : ℕ) :
    totalSampleSize2 3 1 (fun _ ↦ n + 1) (fun _ ↦ n + 1) = 4 * (n + 1) := by
  rw [totalSampleSize2_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

private lemma trial_ratio_eq (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) / (totalSampleSize2 3 1 (fun _ ↦ n + 1) (fun _ ↦ n + 1) : ℝ) =
      1 / 4 := by
  rw [totalSampleSize2_trial]; push_cast
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]

private lemma glmScoreFactor_id (a z : EuclideanSpace ℝ (Fin 1))
    (β : EuclideanSpace ℝ (ParamIdx 1 1)) : glmScoreFactor id a z β = designVec a z := by
  rw [glmScoreFactor_def, deriv_id', one_smul]

private lemma lagoEstEq2_trial_eq (n : ℕ) (X₂ : Fin 1 → EuclideanSpace ℝ (Fin 1))
    (Y₁ : Fin 3 → Fin (n + 1) → ℝ) (Y₂ : Fin 1 → Fin (n + 1) → ℝ)
    (β : EuclideanSpace ℝ (ParamIdx 1 1)) :
    lagoEstEq2 id 3 1 (fun _ ↦ n + 1) (fun _ ↦ n + 1) trialX1 X₂ trialZ1 trialZ2 Y₁ Y₂ β =
      trialB n X₂ Y₁ Y₂ - Matrix.toEuclideanCLM (𝕜 := ℝ) (trialM n X₂) β := by
  rw [lagoEstEq2_def, trialB, trialM, lagoEstJ2_def]
  simp only [glmObsScore_def, glmMean_def, id_eq, glmScoreFactor_id, sub_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hmap : ∀ (m : ℕ) (a z : Fin m → EuclideanSpace ℝ (Fin 1)),
      ((1 : ℝ) / (totalSampleSize2 3 1 (fun _ ↦ n + 1) (fun _ ↦ n + 1) : ℝ)) •
        ∑ j : Fin m, (n + 1) • (⟪designVec (a j) (z j), β⟫_ℝ • designVec (a j) (z j)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (∑ j : Fin m, (((n + 1 : ℕ) : ℝ) /
          (totalSampleSize2 3 1 (fun _ ↦ n + 1) (fun _ ↦ n + 1) : ℝ)) •
          outerProd (designVec (a j) (z j))) β := fun m a z ↦ by
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, toEuclideanCLM_outerProd,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  have hadd : ∀ a₁ b₁ a₂ b₂ : EuclideanSpace ℝ (ParamIdx 1 1),
      (a₁ - b₁) + (a₂ - b₂) = (a₁ + a₂) - (b₁ + b₂) := fun _ _ _ _ ↦ by abel
  simp only [hadd, smul_sub, smul_add, map_add, add_apply]
  congr 1; congr 1
  · exact hmap 3 trialX1 trialZ1
  · exact hmap 1 X₂ trialZ2

private lemma trialM_quad_lower (n : ℕ) (X₂ : Fin 1 → EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (ParamIdx 1 1)) :
    (1 / 20 : ℝ) * ‖w‖ ^ 2 ≤ ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (trialM n X₂) w⟫_ℝ := by
  have hquad : ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (trialM n X₂) w⟫_ℝ =
      (1 / 4 : ℝ) * (∑ j : Fin 3, ⟪designVec (trialX1 j) (trialZ1 j), w⟫_ℝ ^ 2) +
        (1 / 4 : ℝ) * (∑ j : Fin 1, ⟪designVec (X₂ j) (trialZ2 j), w⟫_ℝ ^ 2) := by
    simp only [trialM, lagoEstJ2_def, glmScoreFactor_id, trial_ratio_eq, map_add, map_sum,
      map_smul, add_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      toEuclideanCLM_outerProd, inner_add_right, inner_sum, real_inner_smul_right, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> rw [real_inner_comm w _, sq]
  have h2_nn : 0 ≤ (1 / 4 : ℝ) * (∑ j : Fin 1, ⟪designVec (X₂ j) (trialZ2 j), w⟫_ℝ ^ 2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hnorm_w : ‖w‖ ^ 2 = w (Sum.inl ()) ^ 2 + w (Sum.inr (Sum.inl 0)) ^ 2 +
      w (Sum.inr (Sum.inr 0)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hsum1 : ∑ j : Fin 3, ⟪designVec (trialX1 j) (trialZ1 j), w⟫_ℝ ^ 2 =
      w (Sum.inl ()) ^ 2 + (w (Sum.inl ()) + w (Sum.inr (Sum.inl 0))) ^ 2 +
        (w (Sum.inl ()) + w (Sum.inr (Sum.inr 0))) ^ 2 := by
    rw [Fin.sum_univ_three]
    simp [trialX1, trialZ1, PiLp.inner_apply, unitVec1]
  have hineq : ‖w‖ ^ 2 ≤ 5 * ∑ j : Fin 3, ⟪designVec (trialX1 j) (trialZ1 j), w⟫_ℝ ^ 2 := by
    rw [hnorm_w, hsum1]
    nlinarith [sq_nonneg (2 * w (Sum.inl ()) + w (Sum.inr (Sum.inl 0))),
      sq_nonneg (2 * w (Sum.inl ()) + w (Sum.inr (Sum.inr 0)))]
  linarith

private lemma posDef_trialM (n : ℕ) (X₂ : Fin 1 → EuclideanSpace ℝ (Fin 1)) :
    (trialM n X₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_lagoInfoJ2 id 3 1 _ _ trialX1 X₂ trialZ1 trialZ2 0) fun v hv ↦ ?_
  let w : EuclideanSpace ℝ (ParamIdx 1 1) := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun h0 ↦ hv (by ext i; simpa [w] using congr_arg (fun u ↦ u i) h0)
  have hquad := (mul_pos (by norm_num : (0 : ℝ) < 1 / 20)
    (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))).trans_le (trialM_quad_lower n X₂ w)
  have heq : ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (trialM n X₂) w⟫_ℝ =
      star v ⬝ᵥ (trialM n X₂) *ᵥ v := by rw [Matrix.inner_toEuclideanCLM]; simp [w, star_trivial]
  rwa [← heq]

private lemma norm_designVec_le_two {a z : EuclideanSpace ℝ (Fin 1)}
    (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1) : ‖designVec a z‖ ≤ 2 := by
  have hsq : ‖designVec a z‖ ^ 2 ≤ 4 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_unique]
    have ha' : (a 0) ^ 2 ≤ 1 := by
      have : ‖a‖ ^ 2 = (a 0) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg a]
    have hz' : (z 0) ^ 2 ≤ 1 := by
      have : ‖z‖ ^ 2 = (z 0) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg z]
    simp [designVec_inl, designVec_inr_inl, designVec_inr_inr]; linarith
  nlinarith [norm_nonneg (designVec a z)]

private lemma trialBetaHat_mem_closedBall (βStar : EuclideanSpace ℝ (ParamIdx 1 1))
    (n : ℕ) (ω : TrialOmega n) :
    trialBetaHat βStar n ω ∈ Metric.closedBall (0 : EuclideanSpace ℝ (ParamIdx 1 1))
      (40 * (2 * ‖βStar‖ + 1)) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  let M := trialM n (trialX2 βStar n ω)
  let b := trialB n (trialX2 βStar n ω) (fun j i ↦ trialY1 βStar n j i ω)
    (fun j i ↦ trialY2 βStar n j i ω)
  let w := trialBetaHat βStar n ω
  have hMw : Matrix.toEuclideanCLM (𝕜 := ℝ) M w = b :=
    Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
      (posDef_trialM n (trialX2 βStar n ω)).det_pos.ne' b
  have hlow : (1 / 20 : ℝ) * ‖w‖ ^ 2 ≤ ‖w‖ * ‖b‖ :=
    (trialM_quad_lower n (trialX2 βStar n ω) w).trans_eq (by rw [hMw]) |>.trans
      (real_inner_le_norm w b)
  have hw_le_b : ‖w‖ ≤ 20 * ‖b‖ := by
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; positivity
    · have : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0); nlinarith
  let C := 2 * (2 * ‖βStar‖ + 1)
  have hsum_bd : ∀ {m : ℕ} (a z : Fin m → EuclideanSpace ℝ (Fin 1))
      (err : Fin m → Fin (n + 1) → ℝ), (∀ j, ‖a j‖ ≤ 1) → (∀ j, ‖z j‖ ≤ 1) →
      (∀ j i, |err j i| ≤ 1) →
      ‖∑ j : Fin m, ∑ i : Fin (n + 1),
        (glmMean id (a j) (z j) βStar + err j i) • designVec (a j) (z j)‖ ≤
        (m : ℝ) * (n + 1) * C := fun {m} a z err ha hz herr ↦ by
    have hterm : ∀ j i,
        ‖(glmMean id (a j) (z j) βStar + err j i) • designVec (a j) (z j)‖ ≤ C := fun j i ↦ by
      have hd : ‖designVec (a j) (z j)‖ ≤ 2 := norm_designVec_le_two (ha j) (hz j)
      have hy : |glmMean id (a j) (z j) βStar + err j i| ≤ 2 * ‖βStar‖ + 1 := by
        rw [glmMean_def, id_eq]
        calc |⟪designVec (a j) (z j), βStar⟫_ℝ + err j i|
            ≤ ‖designVec (a j) (z j)‖ * ‖βStar‖ + 1 :=
              (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (herr j i))
          _ ≤ 2 * ‖βStar‖ + 1 := by nlinarith [hd, norm_nonneg βStar]
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hy hd (norm_nonneg _) (by positivity)).trans_eq (by dsimp [C]; ring)
    calc _ ≤ ∑ j : Fin m, ‖∑ i : Fin (n + 1),
          (glmMean id (a j) (z j) βStar + err j i) • designVec (a j) (z j)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin m, ∑ i : Fin (n + 1),
          ‖(glmMean id (a j) (z j) βStar + err j i) • designVec (a j) (z j)‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ ≤ ∑ _j : Fin m, ∑ _i : Fin (n + 1), C :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hterm j i
      _ = (m : ℝ) * (n + 1) * C := by simp [mul_assoc]
  have hsum1 := hsum_bd trialX1 trialZ1 (fun j i ↦ trialErr1 n j i ω)
    (fun j ↦ by fin_cases j <;> simp [trialX1, norm_unitVec1])
    (fun j ↦ by fin_cases j <;> simp [trialZ1, norm_unitVec1]) (fun _ _ ↦ radVal_abs _)
  have hsum2 := hsum_bd (trialX2 βStar n ω) trialZ2 (fun j i ↦ trialErr2 n j i ω)
    (norm_trialX2_le_one βStar n ω) (fun _ ↦ by simp [trialZ2]) (fun _ _ ↦ radVal_abs _)
  have hb_le : ‖b‖ ≤ C := by
    dsimp [b, trialB, trialY1, trialY2]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      show (totalSampleSize2 3 1 (fun _ ↦ n + 1) (fun _ ↦ n + 1) : ℝ) = 4 * (n + 1) by
        rw [totalSampleSize2_trial]; push_cast; ring]
    have hnorm_sum := (norm_add_le _ _).trans (add_le_add hsum1 hsum2)
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    calc (1 / (4 * (n + 1 : ℝ))) * _
        ≤ (1 / (4 * (n + 1 : ℝ))) * (3 * (n + 1) * C + 1 * (n + 1) * C) :=
          mul_le_mul_of_nonneg_left (by simpa using hnorm_sum) (by positivity)
      _ = C := by field_simp [hne]; ring
  exact hw_le_b.trans
    ((mul_le_mul_of_nonneg_left hb_le (by norm_num)).trans_eq (by dsimp [C]; ring))

private lemma measurable_trialBetaHat (βStar : EuclideanSpace ℝ (ParamIdx 1 1)) (n : ℕ) :
    Measurable (trialBetaHat βStar n) := Measurable.of_discrete

private lemma trial_adaptive_nonvacuity_bundle (βStar : EuclideanSpace ℝ (ParamIdx 1 1)) :
    let N₁ : ℕ → Fin 3 → ℕ := fun n _ ↦ n + 1
    let N₂ : ℕ → Fin 1 → ℕ := fun n _ ↦ n + 1
    let α₁ : Fin 3 → ℝ := fun _ ↦ 1 / 4
    let α₂ : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let σSq₁ : Fin 3 → ℝ := fun _ ↦ 1
    let σSq₂ : Fin 1 → ℝ := fun _ ↦ 1
    let X₂ := trialX2 βStar
    let Y₁ := trialY1 βStar
    let Y₂ := trialY2 βStar
    let βHat := trialBetaHat βStar
    (∀ n, (∃ ω₁ ω₂ : TrialOmega n, X₂ n ω₁ ≠ X₂ n ω₂) ∧
      0 < (trialP n).real {ω | X₂ n ω ≠ trialX2Lim}) ∧
    (∀ n ω, lagoEstEq2 id 3 1 (N₁ n) (N₂ n) trialX1 (X₂ n ω) trialZ1 trialZ2
      (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) (βHat n ω) = 0) ∧
    (∀ δ > 0, Tendsto (fun n ↦ (trialP n).real {ω | δ ≤ dist (βHat n ω) βStar}) atTop (𝓝 0)) ∧
    ((lagoSandwichCov2 id 3 1 α₁ α₂ σSq₁ σSq₂ trialX1 trialX2Lim trialZ1 trialZ2 βStar).PosDef ∧
      TendstoInDistribution
        (fun n ω ↦ Real.sqrt (totalSampleSize2 3 1 (N₁ n) (N₂ n) : ℝ) • (βHat n ω - βStar))
        atTop (id : EuclideanSpace ℝ (ParamIdx 1 1) → EuclideanSpace ℝ (ParamIdx 1 1))
        trialP (multivariateGaussian 0 (lagoSandwichCov2 id 3 1 α₁ α₂ σSq₁ σSq₂ trialX1
          trialX2Lim trialZ1 trialZ2 βStar))) ∧
    (∀ (r c : ParamIdx 1 1) (δ : ℝ), 0 < δ →
      Tendsto (fun n ↦ (trialP n).real {ω | δ ≤
        |lagoEstSandwichCov2 id 3 1 (N₁ n) (N₂ n) trialX1 (X₂ n ω) trialZ1 trialZ2
            (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) (βHat n ω) r c -
          lagoSandwichCov2 id 3 1 α₁ α₂ σSq₁ σSq₂ trialX1 trialX2Lim trialZ1 trialZ2 βStar r c|})
        atTop (𝓝 0)) := by
  let N₁ : ℕ → Fin 3 → ℕ := fun n _ ↦ n + 1
  let N₂ : ℕ → Fin 1 → ℕ := fun n _ ↦ n + 1
  let α₁ : Fin 3 → ℝ := fun _ ↦ 1 / 4
  let α₂ : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let σSq₁ : Fin 3 → ℝ := fun _ ↦ 1
  let σSq₂ : Fin 1 → ℝ := fun _ ↦ 1
  let ν₁ : Fin 3 → Measure ℝ := fun _ ↦ νRad
  let ν₂ : Fin 1 → Measure ℝ := fun _ ↦ νRad
  have htot : Tendsto (fun n ↦ (totalSampleSize2 3 1 (N₁ n) (N₂ n) : ℝ)) atTop atTop := by
    rw [show (fun n : ℕ ↦ (totalSampleSize2 3 1 (N₁ n) (N₂ n) : ℝ)) =
        fun n : ℕ ↦ 4 * ((n : ℝ) + 1) from funext fun n ↦ by
      rw [totalSampleSize2_trial]; push_cast; ring]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
  have hRatio₁ : ∀ j : Fin 3,
      Tendsto (fun n ↦ (N₁ n j : ℝ) / (totalSampleSize2 3 1 (N₁ n) (N₂ n) : ℝ))
        atTop (𝓝 (α₁ j)) := fun _ ↦ by simp_rw [N₁, N₂, trial_ratio_eq]; exact tendsto_const_nhds
  have hRatio₂ : ∀ j : Fin 1,
      Tendsto (fun n ↦ (N₂ n j : ℝ) / (totalSampleSize2 3 1 (N₁ n) (N₂ n) : ℝ))
        atTop (𝓝 (α₂ j)) := fun _ ↦ by simp_rw [N₁, N₂, trial_ratio_eq]; exact tendsto_const_nhds
  have hAdapt : ∀ n, (∃ ω₁ ω₂ : TrialOmega n, trialX2 βStar n ω₁ ≠ trialX2 βStar n ω₂) ∧
      0 < (trialP n).real {ω | trialX2 βStar n ω ≠ trialX2Lim} := fun n ↦ by
    let ωPos : TrialOmega n := fun _ ↦ true
    let ωNeg : TrialOmega n := fun _ ↦ false
    have hne0 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hX_pos : trialX2 βStar n ωPos 0 0 = 1 := by
      rw [trialX2_eq_mean_err]; simp [ωPos, trialErr1, radVal, unitVec1, inv_mul_cancel₀ hne0]
    have hX_neg : trialX2 βStar n ωNeg 0 0 = -1 := by
      rw [trialX2_eq_mean_err]; simp [ωNeg, trialErr1, radVal, unitVec1]; field_simp [hne0]; ring
    have hne : trialX2 βStar n ωPos ≠ trialX2 βStar n ωNeg := fun h ↦ by
      have := congr_arg (fun f ↦ f 0 0) h; linarith [hX_pos, hX_neg]
    have hmem : ωPos ∈ {ω | trialX2 βStar n ω ≠ trialX2Lim} := fun h ↦ by
      have := congr_arg (fun f ↦ f 0 0) h; simp [trialX2Lim] at this; linarith [hX_pos]
    have hs_pos : 0 < (trialP n).real {ωPos} := by
      have hpi : ({ωPos} : Set (TrialOmega n)) = Set.univ.pi (fun idx ↦ {ωPos idx}) := by
        ext ω; simp [funext_iff]
      have hmeas_pos : (trialP n) {ωPos} ≠ 0 := by
        rw [hpi, trialP, Measure.pi_pi]
        refine Finset.prod_ne_zero_iff.mpr fun idx _ ↦ ?_
        have : νBool {true} = (1 / 2 : ℝ≥0∞) := by
          simp [νBool, Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp [ωPos, this]
      exact ENNReal.toReal_pos hmeas_pos (measure_ne_top _ _)
    exact ⟨⟨ωPos, ωNeg, hne⟩, hs_pos.trans_le
      (measureReal_mono (Set.singleton_subset_iff.mpr hmem) (measure_ne_top (trialP n) _))⟩
  have hRoot : ∀ n ω, lagoEstEq2 id 3 1 (N₁ n) (N₂ n) trialX1
      (trialX2 βStar n ω) trialZ1 trialZ2 (fun j i ↦ trialY1 βStar n j i ω)
      (fun j i ↦ trialY2 βStar n j i ω) (trialBetaHat βStar n ω) = 0 := fun n ω ↦ by
    rw [lagoEstEq2_trial_eq]
    have hdet := (posDef_trialM n (trialX2 βStar n ω)).det_pos.ne'
    rw [trialBetaHat, Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet, sub_self]
  have hCondLaw₁ : ∀ n (s : Set ((Σ j : Fin 3, Fin (N₁ n j)) → ℝ)), MeasurableSet s →
      (trialP n).real ((fun ω (r : Σ j : Fin 3, Fin (N₁ n j)) ↦ trialErr1 n r.1 r.2 ω) ⁻¹' s) =
        (Measure.pi (fun r : (Σ j : Fin 3, Fin (N₁ n j)) ↦ ν₁ r.1)).real s := fun n s hs ↦ by
    have hf : Measurable (fun ω (r : Σ j : Fin 3, Fin (N₁ n j)) ↦ trialErr1 n r.1 r.2 ω) :=
      measurable_pi_iff.mpr fun r ↦ measurable_trialErr1 n r.1 r.2
    rw [Measure.real_def, Measure.real_def, ← map_trialErr1_eq_pi n, Measure.map_apply hf hs]
  have hspan' : Submodule.span ℝ ({designVec (trialX1 j) (trialZ1 j) |
      (j : Fin 3) (_ : 0 < α₁ j ∧ deriv id ⟪designVec (trialX1 j) (trialZ1 j), βStar⟫_ℝ ≠ 0)} ∪
    {designVec (trialX2Lim j) (trialZ2 j) |
      (j : Fin 1) (_ : 0 < α₂ j ∧
        deriv id ⟪designVec (trialX2Lim j) (trialZ2 j), βStar⟫_ℝ ≠ 0)}) = ⊤ := by
    convert trial_span_top using 2; ext x; simp [α₁, α₂, deriv_id']
  have hS_posDef := posDef_lagoSandwichCov2_of_fullRank (h := id) (J₁ := 3) (J₂ := 1)
    (α₁ := α₁) (α₂ := α₂) (σSq₁ := σSq₁) (σSq₂ := σSq₂)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) hspan'
  have hJ_posDef := posDef_lagoInfoJ2_of_fullRank (h := id) (J₁ := 3) (J₂ := 1)
    (α₁ := α₁) (α₂ := α₂) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hspan'
  have hCons := lago_consistency_fullRank2 (contDiff_id : ContDiff ℝ 1 id) strictMono_id
    (fun t ↦ by rw [deriv_id']; exact zero_lt_one)
    (isCompact_closedBall 0 (40 * (2 * ‖βStar‖ + 1))) βStar N₁ N₂ htot α₁ α₂
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hRatio₁ hRatio₂ trialZ1 trialZ2 trialX1
    (trialX2 βStar) (measurable_trialX2 βStar) (fun _ x ↦ x) (fun _ x ↦ x)
    (fun _ ↦ continuous_id) (fun _ ↦ continuous_id) trialX2Lim (trial_X2_conv βStar)
    trial_span_top trialErr1 trialErr2 measurable_trialErr1 measurable_trialErr2 ν₁ ν₂
    (fun _ ↦ integral_νRad_id) (fun _ ↦ integral_νRad_id) (C_err := 1)
    (fun _ _ _ ω ↦ radVal_abs _) (fun _ _ _ ω ↦ radVal_abs _) (trialY1 βStar) (trialY2 βStar)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (trial_condIndep βStar) hCondLaw₁
    (trial_condLaw2 βStar) (trialBetaHat βStar) (trialBetaHat_mem_closedBall βStar) hRoot
  have hAN := lago_asymptoticNormality (contDiff_id : ContDiff ℝ 2 id) strictMono_id
    (fun t ↦ by rw [deriv_id']; exact zero_lt_one)
    (isCompact_closedBall 0 (40 * (2 * ‖βStar‖ + 1))) βStar N₁ N₂ htot α₁ α₂
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hRatio₁ hRatio₂ trialZ1 trialZ2 trialX1
    (trialX2 βStar) (measurable_trialX2 βStar) (fun _ x ↦ x) (fun _ x ↦ x)
    (fun _ ↦ continuous_id) (fun _ ↦ continuous_id) trialX2Lim (trial_X2_conv βStar)
    trial_span_top trialErr1 trialErr2 measurable_trialErr1 measurable_trialErr2 ν₁ ν₂
    (fun _ ↦ integral_νRad_id) (fun _ ↦ integral_νRad_id) σSq₁ σSq₂
    (fun _ ↦ integral_νRad_sq) (fun _ ↦ integral_νRad_sq) (C_err := 1)
    (fun _ _ _ ω ↦ radVal_abs _) (fun _ _ _ ω ↦ radVal_abs _) (trialY1 βStar) (trialY2 βStar)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (trial_condIndep βStar) hCondLaw₁
    (trial_condLaw2 βStar) (trialBetaHat βStar) (measurable_trialBetaHat βStar)
    (trialBetaHat_mem_closedBall βStar) hRoot
  have hVar := tendsto_measureReal_lagoEstSandwichCov2_entry (contDiff_id : ContDiff ℝ 1 id) βStar
    N₁ N₂ htot α₁ α₂ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hRatio₁ hRatio₂ trialZ1 trialZ2
    trialX1 (trialX2 βStar) (measurable_trialX2 βStar) (fun _ x ↦ x) (fun _ x ↦ x)
    (fun _ ↦ continuous_id) (fun _ ↦ continuous_id) trialX2Lim (trial_X2_conv βStar)
    trialErr1 trialErr2 measurable_trialErr1 measurable_trialErr2 ν₁ ν₂ σSq₁ σSq₂
    (fun _ ↦ integral_νRad_sq) (fun _ ↦ integral_νRad_sq) (C_err := 1)
    (fun _ _ _ ω ↦ radVal_abs _) (fun _ _ _ ω ↦ radVal_abs _) (trialY1 βStar) (trialY2 βStar)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (trial_condIndep βStar) hCondLaw₁
    (trial_condLaw2 βStar) hJ_posDef (trialBetaHat βStar) hCons
  exact ⟨hAdapt, hRoot, hCons, ⟨hS_posDef, hAN⟩, hVar⟩

/-- **Joint non-vacuity witness on a concrete non-degenerate adaptive two-stage LAGO trial**:
all assumptions of consistency (`lago_consistency_fullRank2`), asymptotic normality
(`lago_asymptoticNormality`), and empirical sandwich variance consistency
(`tendsto_measureReal_lagoEstSandwichCov2_entry`) hold jointly for a concrete two-stage
identity-link trial (`p = 1`, `q = 1`, `J₁ = 3`, `J₂ = 1`) with non-null treatment effect
`treatmentCoeff βStar ≠ 0`, genuinely adaptive (non-constant, stage-1-dependent) stage-2
interventions `X₂`, positive probability of stage-2 adaptivity `X₂ n ω ≠ x₂`, exact compactly
bounded GEE solutions `βHat`, and positive-definite asymptotic sandwich covariance
`lagoSandwichCov2`. -/
theorem exists_nondegenerate_adaptive_lago_trial :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (βStar : EuclideanSpace ℝ (ParamIdx 1 1))
      (N₁ : ℕ → Fin 3 → ℕ) (N₂ : ℕ → Fin 1 → ℕ)
      (α₁ : Fin 3 → ℝ) (α₂ : Fin 1 → ℝ)
      (σSq₁ : Fin 3 → ℝ) (σSq₂ : Fin 1 → ℝ)
      (x₁ : Fin 3 → EuclideanSpace ℝ (Fin 1)) (x₂ : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (z₁ : Fin 3 → EuclideanSpace ℝ (Fin 1)) (z₂ : Fin 1 → EuclideanSpace ℝ (Fin 1))
      (X₂ : ∀ n, Ω n → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (Y₁ : ∀ n (j : Fin 3), Fin (N₁ n j) → Ω n → ℝ)
      (Y₂ : ∀ n (j : Fin 1), Fin (N₂ n j) → Ω n → ℝ)
      (βHat : ∀ n, Ω n → EuclideanSpace ℝ (ParamIdx 1 1)),
      treatmentCoeff βStar ≠ 0 ∧
      (∀ n, ∃ ω₁ ω₂ : Ω n, X₂ n ω₁ ≠ X₂ n ω₂) ∧
      (∀ n, 0 < (P n).real {ω | X₂ n ω ≠ x₂}) ∧
      (∀ n ω, lagoEstEq2 id 3 1 (N₁ n) (N₂ n) x₁ (X₂ n ω) z₁ z₂
        (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) (βHat n ω) = 0) ∧
      (∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ dist (βHat n ω) βStar}) atTop (𝓝 0)) ∧
      (lagoSandwichCov2 id 3 1 α₁ α₂ σSq₁ σSq₂ x₁ x₂ z₁ z₂ βStar).PosDef ∧
      TendstoInDistribution
        (fun n ω ↦ Real.sqrt (totalSampleSize2 3 1 (N₁ n) (N₂ n) : ℝ) • (βHat n ω - βStar))
        atTop (id : EuclideanSpace ℝ (ParamIdx 1 1) → EuclideanSpace ℝ (ParamIdx 1 1))
        P (multivariateGaussian 0 (lagoSandwichCov2 id 3 1 α₁ α₂ σSq₁ σSq₂ x₁ x₂ z₁ z₂ βStar)) ∧
      (∀ (r c : ParamIdx 1 1) (δ : ℝ), 0 < δ →
        Tendsto (fun n ↦ (P n).real {ω | δ ≤
          |lagoEstSandwichCov2 id 3 1 (N₁ n) (N₂ n) x₁ (X₂ n ω) z₁ z₂
              (fun j i ↦ Y₁ n j i ω) (fun j i ↦ Y₂ n j i ω) (βHat n ω) r c -
            lagoSandwichCov2 id 3 1 α₁ α₂ σSq₁ σSq₂ x₁ x₂ z₁ z₂ βStar r c|})
          atTop (𝓝 0)) := by
  let βStar : EuclideanSpace ℝ (ParamIdx 1 1) := mkParam 1 unitVec1 unitVec1
  have hβ1 : treatmentCoeff βStar ≠ 0 := fun h0 ↦ by
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [βStar, unitVec1] at hcoord
  obtain ⟨hAdapt, hRoot, hCons, ⟨hPosDef, hAN⟩, hVar⟩ := trial_adaptive_nonvacuity_bundle βStar
  refine ⟨TrialOmega, fun _ ↦ inferInstance, trialP, fun n ↦ inferInstance, βStar,
    fun n _ ↦ n + 1, fun n _ ↦ n + 1, fun _ ↦ 1 / 4, fun _ ↦ 1 / 4, fun _ ↦ 1, fun _ ↦ 1,
    trialX1, trialX2Lim, trialZ1, trialZ2,
    trialX2 βStar, trialY1 βStar, trialY2 βStar, trialBetaHat βStar,
    hβ1, fun n ↦ (hAdapt n).1, fun n ↦ (hAdapt n).2, hRoot, hCons, hPosDef, hAN, hVar⟩

end ConcreteAdaptiveTrial

end Papers.arxiv_2307_06552
