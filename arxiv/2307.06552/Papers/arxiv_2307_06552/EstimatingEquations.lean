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

public import Papers.arxiv_2307_06552.Setting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.MetricSpace.Basic

/-!
# LAGO K-Stage and 2-Stage Estimating Equations and Information Matrices

This module formalizes the $K$-stage and $2$-stage LAGO generalized estimating equations,
limiting estimating equations, sensitivity and score-covariance information matrices, empirical
plug-in variance-component estimators, and global identifiability results from Bing, Spiegelman,
Nevo, and Lok (`arXiv:2307.06552v1`):

1. **Sample Sizes & Stage Pairing**: `totalSampleSize`, `totalSampleSize2`, `pairStageCenter`,
   `pairStageObs`, and two-stage reduction identities.
2. **Estimating Equations & Information Matrices**: `lagoEstEq`, `lagoEstEq2`, `lagoLimitEq`,
   `lagoLimitEq2`, `lagoInfoJ`, `lagoInfoJ2`, `lagoMeatV`, `lagoMeatV2`, `lagoEstJ`, `lagoEstJ2`,
   `lagoEstV`, `lagoEstV2`, `lagoSandwichCov`, `lagoSandwichCov2`, `lagoEstSandwichCov`,
   `lagoEstSandwichCov2`.
3. **Zero, Derivative, Positivity & Global Identifiability**: `lagoLimitEq_self_eq_zero`,
   `hasFDerivAt_lagoLimitEq_self`, `isHermitian_lagoInfoJ`, `posSemidef_lagoInfoJ`,
   `posDef_lagoInfoJ_of_fullRank`, `posDef_lagoMeatV_of_fullRank`,
   `posDef_lagoSandwichCov_of_fullRank`, `lagoInfoJ_exp`, `lagoMeatV_exp`, `lagoEstJ_exp`,
   `lagoEstV_exp`, and global uniqueness of the population zero
   (`unique_zero_lagoLimitEq_of_fullRank`, `unique_zero_lagoLimitEq2_of_fullRank`).

## Main declarations

* `Papers.arxiv_2307_06552.totalSampleSize`, `Papers.arxiv_2307_06552.lagoEstEq`,
  `Papers.arxiv_2307_06552.lagoLimitEq`: $K$-stage and $2$-stage LAGO estimating equations.
* `Papers.arxiv_2307_06552.lagoInfoJ`, `Papers.arxiv_2307_06552.lagoMeatV`,
  `Papers.arxiv_2307_06552.lagoSandwichCov`, `Papers.arxiv_2307_06552.lagoEstJ`,
  `Papers.arxiv_2307_06552.lagoEstV`, `Papers.arxiv_2307_06552.lagoEstSandwichCov`: limiting
  bread, meat, and sandwich covariance matrices and empirical plug-in estimators.
* `Papers.arxiv_2307_06552.lagoLimitEq_self_eq_zero`,
  `Papers.arxiv_2307_06552.hasFDerivAt_lagoLimitEq_self`,
  `Papers.arxiv_2307_06552.posDef_lagoInfoJ_of_fullRank`,
  `Papers.arxiv_2307_06552.posDef_lagoMeatV_of_fullRank`,
  `Papers.arxiv_2307_06552.posDef_lagoSandwichCov_of_fullRank`,
  `Papers.arxiv_2307_06552.unique_zero_lagoLimitEq_of_fullRank`: exact Jacobian, positive
  definiteness, and global zero uniqueness under full-rank active design vectors.

## Source correspondence

From `main.tex` (`arXiv:2307.06552v1`):

* Section `\ref{est beta}`, eq. `(\ref{glm_EE})`, and Appendix `\ref{K>2}`, eq.
  `(\ref{k>3_glm_EE})`: `totalSampleSize`, `lagoEstEq`, `lagoEstEq2`.
* Section `\ref{GLM}`, eq. `(\ref{little_u_main_body})`, and Appendix `\ref{K>2}`, eq.
  `(\ref{k>3_little_u})`: `lagoLimitEq`, `lagoLimitEq2`, `lagoLimitEq_self_eq_zero`,
  `hasFDerivAt_lagoLimitEq_self`, `unique_zero_lagoLimitEq_of_fullRank`.
* Section `\ref{GLM}`, Theorem `\ref{AN_thm}`, and Appendix `\ref{an_appendix_generallink}`,
  eqs. `(\ref{estimator J})`--`(\ref{estimator V})`: `lagoInfoJ`, `lagoMeatV`, `lagoSandwichCov`,
  `lagoEstJ`, `lagoEstV`, `lagoEstSandwichCov`, `lagoInfoJ2`, `lagoMeatV2`, `lagoSandwichCov2`,
  `lagoEstJ2`, `lagoEstV2`, `lagoEstSandwichCov2`, `posDef_lagoInfoJ_of_fullRank`,
  `posDef_lagoMeatV_of_fullRank`, `posDef_lagoSandwichCov_of_fullRank`.
* Appendix `\ref{appendix_loglink}`: `lagoInfoJ_exp`, `lagoMeatV_exp`, `lagoEstJ_exp`,
  `lagoEstV_exp`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2307_06552

/-- Total sample size $n = \sum_{k=1}^K \sum_{j=1}^{J^{(k)}} n_j^{(k)}$ across all $K$
stages and centers. -/
def totalSampleSize {K : ℕ} (J : Fin K → ℕ) (n_jk : (k : Fin K) → Fin (J k) → ℕ) : ℕ :=
  ∑ k : Fin K, ∑ j : Fin (J k), n_jk k j

/-- Total sample size $n = \sum_{j=1}^{J^{(1)}} n_j^{(1)} + \sum_{j=1}^{J^{(2)}} n_j^{(2)}$
in a two-stage LAGO trial. -/
def totalSampleSize2 (J₁ J₂ : ℕ) (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ) : ℕ :=
  (∑ j : Fin J₁, n₁ j) + ∑ j : Fin J₂, n₂ j

/-- Pair two stage-specific center-indexed families into a 2-stage dependent family. -/
def pairStageCenter {α : Type*} {J₁ J₂ : ℕ} (f₁ : Fin J₁ → α) (f₂ : Fin J₂ → α) :
    (k : Fin 2) → Fin (![J₁, J₂] k) → α
  | ⟨0, _⟩ => f₁
  | ⟨1, _⟩ => f₂

/-- Pair two stage-specific participant-level outcome arrays into a 2-stage dependent array. -/
def pairStageObs {J₁ J₂ : ℕ} {n₁ : Fin J₁ → ℕ} {n₂ : Fin J₂ → ℕ}
    (Y₁ : (j : Fin J₁) → Fin (n₁ j) → ℝ)
    (Y₂ : (j : Fin J₂) → Fin (n₂ j) → ℝ) :
    (k : Fin 2) → (j : Fin (![J₁, J₂] k)) → Fin (pairStageCenter n₁ n₂ k j) → ℝ
  | ⟨0, _⟩ => Y₁
  | ⟨1, _⟩ => Y₂

@[simp]
theorem pairStageCenter_zero {α : Type*} {J₁ J₂ : ℕ} (f₁ : Fin J₁ → α) (f₂ : Fin J₂ → α) :
    pairStageCenter f₁ f₂ 0 = f₁ := rfl

@[simp]
theorem pairStageCenter_one {α : Type*} {J₁ J₂ : ℕ} (f₁ : Fin J₁ → α) (f₂ : Fin J₂ → α) :
    pairStageCenter f₁ f₂ 1 = f₂ := rfl

@[simp]
theorem pairStageObs_zero {J₁ J₂ : ℕ} {n₁ : Fin J₁ → ℕ} {n₂ : Fin J₂ → ℕ}
    (Y₁ : (j : Fin J₁) → Fin (n₁ j) → ℝ) (Y₂ : (j : Fin J₂) → Fin (n₂ j) → ℝ) :
    pairStageObs Y₁ Y₂ 0 = Y₁ := rfl

@[simp]
theorem pairStageObs_one {J₁ J₂ : ℕ} {n₁ : Fin J₁ → ℕ} {n₂ : Fin J₂ → ℕ}
    (Y₁ : (j : Fin J₁) → Fin (n₁ j) → ℝ) (Y₂ : (j : Fin J₂) → Fin (n₂ j) → ℝ) :
    pairStageObs Y₁ Y₂ 1 = Y₂ := rfl

@[simp]
theorem totalSampleSize_two (J₁ J₂ : ℕ) (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ) :
    totalSampleSize ![J₁, J₂] (pairStageCenter n₁ n₂) = totalSampleSize2 J₁ J₂ n₁ n₂ := by
  simp only [totalSampleSize, totalSampleSize2, Fin.sum_univ_two]
  rfl

/-- $K$-stage LAGO generalized estimating equation $\boldsymbol{U}_K^{(g)}(\boldsymbol{\beta})$
under an independence working correlation structure. -/
noncomputable def lagoEstEq {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ)
    (β : EuclideanSpace ℝ (ParamIdx p q)) :
    EuclideanSpace ℝ (ParamIdx p q) :=
  ((1 : ℝ) / (totalSampleSize J n_jk : ℝ)) •
    ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (n_jk k j),
      glmObsScore h (a k j) (z k j) (Y k j i) β

/-- Two-stage specialization $\boldsymbol{U}^{(g)}(\boldsymbol{\beta})$ of the LAGO
estimating equations. -/
noncomputable def lagoEstEq2 {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (Y₁ : (j : Fin J₁) → Fin (n₁ j) → ℝ) (Y₂ : (j : Fin J₂) → Fin (n₂ j) → ℝ)
    (β : EuclideanSpace ℝ (ParamIdx p q)) :
    EuclideanSpace ℝ (ParamIdx p q) :=
  ((1 : ℝ) / (totalSampleSize2 J₁ J₂ n₁ n₂ : ℝ)) •
    ((∑ j : Fin J₁, ∑ i : Fin (n₁ j), glmObsScore h (a₁ j) (z₁ j) (Y₁ j i) β) +
      ∑ j : Fin J₂, ∑ i : Fin (n₂ j), glmObsScore h (a₂ j) (z₂ j) (Y₂ j i) β)

@[simp]
theorem lagoEstEq_two {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (Y₁ : (j : Fin J₁) → Fin (n₁ j) → ℝ) (Y₂ : (j : Fin J₂) → Fin (n₂ j) → ℝ)
    (β : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstEq h ![J₁, J₂] (pairStageCenter n₁ n₂) (pairStageCenter a₁ a₂)
      (pairStageCenter z₁ z₂) (pairStageObs Y₁ Y₂) β =
      lagoEstEq2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ Y₁ Y₂ β := by
  simp only [lagoEstEq, lagoEstEq2, Fin.sum_univ_two, totalSampleSize_two]
  rfl

/-- $K$-stage limiting estimating equation $\boldsymbol{u}_K^{(g)}(\boldsymbol{\beta})$
evaluated under the limiting sample-size proportions $\alpha_{jk}$ and limiting interventions
$\boldsymbol{a}_j^{(k)}$. -/
noncomputable def lagoLimitEq {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar β : EuclideanSpace ℝ (ParamIdx p q)) :
    EuclideanSpace ℝ (ParamIdx p q) :=
  ∑ k : Fin K, ∑ j : Fin (J k),
    α k j • glmObsScore h (aLim k j) (z k j) (glmMean h (aLim k j) (z k j) βStar) β

/-- Two-stage specialization $\boldsymbol{u}^{(g)}(\boldsymbol{\beta})$ of the limiting
estimating equation. -/
noncomputable def lagoLimitEq2 {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar β : EuclideanSpace ℝ (ParamIdx p q)) :
    EuclideanSpace ℝ (ParamIdx p q) :=
  (∑ j : Fin J₁, α₁ j • glmObsScore h (a₁ j) (z₁ j) (glmMean h (a₁ j) (z₁ j) βStar) β) +
    ∑ j : Fin J₂, α₂ j • glmObsScore h (a₂ j) (z₂ j) (glmMean h (a₂ j) (z₂ j) βStar) β

@[simp]
theorem lagoLimitEq_two {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar β : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoLimitEq h ![J₁, J₂] (pairStageCenter α₁ α₂) (pairStageCenter a₁ a₂)
      (pairStageCenter z₁ z₂) βStar β =
      lagoLimitEq2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar β := by
  simp only [lagoLimitEq, lagoLimitEq2, Fin.sum_univ_two]
  rfl

/-- Continuity of `lagoLimitEq h J α aLim z βStar` in `β` when `h` is $C^1$. -/
theorem continuous_lagoLimitEq {K p q : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (J : Fin K → ℕ) (α : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    Continuous (lagoLimitEq h J α aLim z βStar) := by
  refine continuous_finsetSum Finset.univ fun k _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have h1 : Continuous (fun β ↦ glmMean h (aLim k j) (z k j) βStar -
      glmMean h (aLim k j) (z k j) β) :=
    continuous_const.sub (hh.continuous.comp (continuous_const.inner continuous_id))
  have h2 : Continuous (fun β ↦ glmScoreFactor h (aLim k j) (z k j) β) :=
    (hh.continuous_deriv_one.comp (continuous_const.inner continuous_id)).smul continuous_const
  exact (h1.smul h2).const_smul (α k j)

/-- $K$-stage limiting sensitivity (bread) information matrix $J_K(\boldsymbol{\beta}^*)$. -/
noncomputable def lagoInfoJ {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
  ∑ k : Fin K, ∑ j : Fin (J k),
    α k j • outerProd (glmScoreFactor h (aLim k j) (z k j) βStar)

/-- Two-stage specialization $J(\boldsymbol{\beta}^*)$ of the limiting sensitivity
information matrix. -/
noncomputable def lagoInfoJ2 {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
  (∑ j : Fin J₁, α₁ j • outerProd (glmScoreFactor h (a₁ j) (z₁ j) βStar)) +
    ∑ j : Fin J₂, α₂ j • outerProd (glmScoreFactor h (a₂ j) (z₂ j) βStar)

@[simp]
theorem lagoInfoJ_two {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoInfoJ h ![J₁, J₂] (pairStageCenter α₁ α₂) (pairStageCenter a₁ a₂)
      (pairStageCenter z₁ z₂) βStar =
      lagoInfoJ2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar := by
  simp only [lagoInfoJ, lagoInfoJ2, Fin.sum_univ_two]
  rfl

/-- $K$-stage limiting score covariance (meat) matrix $V_K(\boldsymbol{\beta}^*)$. -/
noncomputable def lagoMeatV {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (σSq : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
  ∑ k : Fin K, ∑ j : Fin (J k),
    (α k j * σSq k j) • outerProd (glmScoreFactor h (aLim k j) (z k j) βStar)

/-- Two-stage specialization $V(\boldsymbol{\beta}^*)$ of the limiting score covariance
matrix. -/
noncomputable def lagoMeatV2 {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
  (∑ j : Fin J₁, (α₁ j * σSq₁ j) • outerProd (glmScoreFactor h (a₁ j) (z₁ j) βStar)) +
    ∑ j : Fin J₂, (α₂ j * σSq₂ j) • outerProd (glmScoreFactor h (a₂ j) (z₂ j) βStar)

@[simp]
theorem lagoMeatV_two {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoMeatV h ![J₁, J₂] (pairStageCenter α₁ α₂) (pairStageCenter σSq₁ σSq₂)
      (pairStageCenter a₁ a₂) (pairStageCenter z₁ z₂) βStar =
      lagoMeatV2 h J₁ J₂ α₁ α₂ σSq₁ σSq₂ a₁ a₂ z₁ z₂ βStar := by
  simp only [lagoMeatV, lagoMeatV2, Fin.sum_univ_two]
  rfl

/-- Empirical plug-in estimator $\hat{J}_K(\hat{\boldsymbol{\beta}})$ of the sensitivity
matrix $J_K(\boldsymbol{\beta}^*)$. -/
noncomputable def lagoEstJ {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
  ∑ k : Fin K, ∑ j : Fin (J k),
    ((n_jk k j : ℝ) / (totalSampleSize J n_jk : ℝ)) •
      outerProd (glmScoreFactor h (a k j) (z k j) βHat)

/-- Two-stage specialization $\hat{J}(\hat{\boldsymbol{\beta}})$ of the empirical
sensitivity matrix estimator. -/
noncomputable def lagoEstJ2 {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
  (∑ j : Fin J₁, ((n₁ j : ℝ) / (totalSampleSize2 J₁ J₂ n₁ n₂ : ℝ)) •
      outerProd (glmScoreFactor h (a₁ j) (z₁ j) βHat)) +
    ∑ j : Fin J₂, ((n₂ j : ℝ) / (totalSampleSize2 J₁ J₂ n₁ n₂ : ℝ)) •
      outerProd (glmScoreFactor h (a₂ j) (z₂ j) βHat)

@[simp]
theorem lagoEstJ_two {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstJ h ![J₁, J₂] (pairStageCenter n₁ n₂) (pairStageCenter a₁ a₂)
      (pairStageCenter z₁ z₂) βHat =
      lagoEstJ2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ βHat := by
  simp only [lagoEstJ, lagoEstJ2, Fin.sum_univ_two, totalSampleSize_two]
  rfl

/-- Empirical plug-in sandwich meat estimator $\hat{V}_K(\hat{\boldsymbol{\beta}})$ of the
score covariance matrix $V_K(\boldsymbol{\beta}^*)$. -/
noncomputable def lagoEstV {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
  ((1 : ℝ) / (totalSampleSize J n_jk : ℝ)) •
    ∑ k : Fin K, ∑ j : Fin (J k),
      (∑ i : Fin (n_jk k j), (Y k j i - glmMean h (a k j) (z k j) βHat) ^ 2) •
        outerProd (glmScoreFactor h (a k j) (z k j) βHat)

/-- Two-stage specialization $\hat{V}(\hat{\boldsymbol{\beta}})$ of the empirical
sandwich meat estimator. -/
noncomputable def lagoEstV2 {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (Y₁ : (j : Fin J₁) → Fin (n₁ j) → ℝ) (Y₂ : (j : Fin J₂) → Fin (n₂ j) → ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
  ((1 : ℝ) / (totalSampleSize2 J₁ J₂ n₁ n₂ : ℝ)) •
    ((∑ j : Fin J₁,
        (∑ i : Fin (n₁ j), (Y₁ j i - glmMean h (a₁ j) (z₁ j) βHat) ^ 2) •
          outerProd (glmScoreFactor h (a₁ j) (z₁ j) βHat)) +
      ∑ j : Fin J₂,
        (∑ i : Fin (n₂ j), (Y₂ j i - glmMean h (a₂ j) (z₂ j) βHat) ^ 2) •
          outerProd (glmScoreFactor h (a₂ j) (z₂ j) βHat))

@[simp]
theorem lagoEstV_two {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (Y₁ : (j : Fin J₁) → Fin (n₁ j) → ℝ) (Y₂ : (j : Fin J₂) → Fin (n₂ j) → ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstV h ![J₁, J₂] (pairStageCenter n₁ n₂) (pairStageCenter a₁ a₂)
      (pairStageCenter z₁ z₂) (pairStageObs Y₁ Y₂) βHat =
      lagoEstV2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ Y₁ Y₂ βHat := by
  simp only [lagoEstV, lagoEstV2, Fin.sum_univ_two, totalSampleSize_two]
  rfl

/-- The limiting estimating equation vanishes at the true parameter $\boldsymbol{\beta}^*$:
$\boldsymbol{u}_K^{(g)}(\boldsymbol{\beta}^*) = 0$. -/
@[simp]
theorem lagoLimitEq_self_eq_zero {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoLimitEq h J α aLim z βStar βStar = 0 := by
  simp [lagoLimitEq, glmObsScore_def]

/-- The two-stage limiting estimating equation vanishes at $\boldsymbol{\beta}^*$. -/
@[simp]
theorem lagoLimitEq2_self_eq_zero {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoLimitEq2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar βStar = 0 := by
  rw [← lagoLimitEq_two, lagoLimitEq_self_eq_zero]

/-- Fréchet derivative of the $K$-stage limiting estimating equation
$\boldsymbol{u}_K^{(g)}(\boldsymbol{\beta})$ at $\boldsymbol{\beta} = \boldsymbol{\beta}^*$:
$D\boldsymbol{u}_K^{(g)}(\boldsymbol{\beta}^*) = -J_K(\boldsymbol{\beta}^*)$. -/
theorem hasFDerivAt_lagoLimitEq_self {K p q : ℕ} {h : ℝ → ℝ} (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) (hh : ContDiff ℝ 2 h) :
    HasFDerivAt (lagoLimitEq h J α aLim z βStar)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-lagoInfoJ h J α aLim z βStar)) βStar := by
  have houter := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hasFDerivAt_glmObsScore_self (aLim k j) (z k j) βStar hh).const_smul (α k j)
  have hmat : -lagoInfoJ h J α aLim z βStar =
      ∑ k : Fin K, ∑ j : Fin (J k),
        α k j • (-outerProd (glmScoreFactor h (aLim k j) (z k j) βStar)) := by
    simp only [lagoInfoJ, Finset.sum_neg_distrib, smul_neg]
  rw [hmat, map_sum]
  simp only [map_sum, map_smul]
  exact houter

/-- Fréchet derivative of the two-stage limiting estimating equation
$\boldsymbol{u}^{(g)}(\boldsymbol{\beta})$ at $\boldsymbol{\beta} = \boldsymbol{\beta}^*$:
$D\boldsymbol{u}^{(g)}(\boldsymbol{\beta}^*) = -J(\boldsymbol{\beta}^*)$. -/
theorem hasFDerivAt_lagoLimitEq2_self {p q : ℕ} {h : ℝ → ℝ} (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) (hh : ContDiff ℝ 2 h) :
    HasFDerivAt (lagoLimitEq2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-lagoInfoJ2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar))
      βStar := by
  have hgen := hasFDerivAt_lagoLimitEq_self ![J₁, J₂] (pairStageCenter α₁ α₂)
    (pairStageCenter a₁ a₂) (pairStageCenter z₁ z₂) βStar hh
  have hfun : lagoLimitEq h ![J₁, J₂] (pairStageCenter α₁ α₂)
      (pairStageCenter a₁ a₂) (pairStageCenter z₁ z₂) βStar =
      lagoLimitEq2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar :=
    funext fun β ↦ lagoLimitEq_two h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar β
  rw [hfun, lagoInfoJ_two] at hgen
  exact hgen

/-- The $K$-stage limiting sensitivity matrix $J_K(\boldsymbol{\beta}^*)$ is Hermitian
(symmetric). -/
theorem isHermitian_lagoInfoJ {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    (lagoInfoJ h J α aLim z βStar).IsHermitian := by
  simp only [Matrix.IsHermitian, ← Matrix.ext_iff, Matrix.conjTranspose_apply, lagoInfoJ,
    Matrix.sum_apply, Matrix.smul_apply, outerProd_apply, star_trivial, smul_eq_mul]
  intro r c
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- When $\alpha_{jk} \ge 0$ for all stages $k$ and centers $j$, the $K$-stage limiting
sensitivity matrix $J_K(\boldsymbol{\beta}^*)$ is positive semidefinite. -/
theorem posSemidef_lagoInfoJ {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) (hα : ∀ k j, 0 ≤ α k j) :
    (lagoInfoJ h J α aLim z βStar).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun k _ ↦
    Matrix.posSemidef_sum Finset.univ fun j _ ↦
      (posSemidef_outerProd _).smul (hα k j)

/-- The $K$-stage limiting score covariance matrix $V_K(\boldsymbol{\beta}^*)$ is
Hermitian (symmetric). -/
theorem isHermitian_lagoMeatV {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (σSq : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    (lagoMeatV h J α σSq aLim z βStar).IsHermitian :=
  isHermitian_lagoInfoJ h J (fun k j ↦ α k j * σSq k j) aLim z βStar

/-- When $\alpha_{jk} \ge 0$ and $\sigma_{jk}^2 \ge 0$, the $K$-stage limiting score
covariance matrix $V_K(\boldsymbol{\beta}^*)$ is positive semidefinite. -/
theorem posSemidef_lagoMeatV {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (σSq : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (hα : ∀ k j, 0 ≤ α k j) (hσ : ∀ k j, 0 ≤ σSq k j) :
    (lagoMeatV h J α σSq aLim z βStar).PosSemidef :=
  posSemidef_lagoInfoJ h J (fun k j ↦ α k j * σSq k j) aLim z βStar
    fun k j ↦ mul_nonneg (hα k j) (hσ k j)

/-- The empirical plug-in sensitivity matrix $\hat{J}_K(\hat{\boldsymbol{\beta}})$ is
positive semidefinite (and Hermitian). -/
theorem posSemidef_lagoEstJ {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    (lagoEstJ h J n_jk a z βHat).PosSemidef :=
  posSemidef_lagoInfoJ h J (fun k j ↦ (n_jk k j : ℝ) / (totalSampleSize J n_jk : ℝ)) a z βHat
    fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The empirical plug-in sandwich meat matrix $\hat{V}_K(\hat{\boldsymbol{\beta}})$ is
positive semidefinite (and Hermitian). -/
theorem posSemidef_lagoEstV {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    (lagoEstV h J n_jk a z Y βHat).PosSemidef := by
  refine (Matrix.posSemidef_sum Finset.univ fun k _ ↦
    Matrix.posSemidef_sum Finset.univ fun j _ ↦ ?_).smul
      (div_nonneg zero_le_one (Nat.cast_nonneg _))
  exact (posSemidef_outerProd _).smul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Two-stage specialization of `isHermitian_lagoInfoJ`. -/
theorem isHermitian_lagoInfoJ2 {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    (lagoInfoJ2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar).IsHermitian := by
  rw [← lagoInfoJ_two]
  exact isHermitian_lagoInfoJ h ![J₁, J₂] (pairStageCenter α₁ α₂) (pairStageCenter a₁ a₂)
    (pairStageCenter z₁ z₂) βStar

/-- Two-stage specialization of `posSemidef_lagoInfoJ`. -/
theorem posSemidef_lagoInfoJ2 {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (hα₁ : ∀ j, 0 ≤ α₁ j) (hα₂ : ∀ j, 0 ≤ α₂ j) :
    (lagoInfoJ2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar).PosSemidef := by
  rw [← lagoInfoJ_two]
  refine posSemidef_lagoInfoJ h ![J₁, J₂] (pairStageCenter α₁ α₂) (pairStageCenter a₁ a₂)
    (pairStageCenter z₁ z₂) βStar fun k j ↦ ?_
  fin_cases k
  · exact hα₁ j
  · exact hα₂ j

/-- Two-stage specialization of `isHermitian_lagoMeatV`. -/
theorem isHermitian_lagoMeatV2 {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    (lagoMeatV2 h J₁ J₂ α₁ α₂ σSq₁ σSq₂ a₁ a₂ z₁ z₂ βStar).IsHermitian := by
  rw [← lagoMeatV_two]
  exact isHermitian_lagoMeatV h ![J₁, J₂] (pairStageCenter α₁ α₂) (pairStageCenter σSq₁ σSq₂)
    (pairStageCenter a₁ a₂) (pairStageCenter z₁ z₂) βStar

/-- Two-stage specialization of `posSemidef_lagoMeatV`. -/
theorem posSemidef_lagoMeatV2 {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (hα₁ : ∀ j, 0 ≤ α₁ j) (hα₂ : ∀ j, 0 ≤ α₂ j)
    (hσ₁ : ∀ j, 0 ≤ σSq₁ j) (hσ₂ : ∀ j, 0 ≤ σSq₂ j) :
    (lagoMeatV2 h J₁ J₂ α₁ α₂ σSq₁ σSq₂ a₁ a₂ z₁ z₂ βStar).PosSemidef := by
  rw [← lagoMeatV_two]
  refine posSemidef_lagoMeatV h ![J₁, J₂] (pairStageCenter α₁ α₂) (pairStageCenter σSq₁ σSq₂)
    (pairStageCenter a₁ a₂) (pairStageCenter z₁ z₂) βStar
    (fun k j ↦ by
      fin_cases k
      · exact hα₁ j
      · exact hα₂ j)
    (fun k j ↦ by
      fin_cases k
      · exact hσ₁ j
      · exact hσ₂ j)

/-- Full-rank positive definiteness of the $K$-stage limiting sensitivity matrix
$J_K(\boldsymbol{\beta}^*)$: if $\alpha_{jk} \ge 0$ for all $(k, j)$ and the design vectors
$(1, \boldsymbol{a}_j^{(k)T}, \boldsymbol{z}_j^{(k)T})^T$ over active centers
($\alpha_{jk} > 0$ and $h'(\langle \cdot, \boldsymbol{\beta}^* \rangle) \neq 0$) span
$\mathbb{R}^{1 + p + q}$, then $J_K(\boldsymbol{\beta}^*)$ is positive definite. -/
theorem posDef_lagoInfoJ_of_fullRank {K p q : ℕ} {h : ℝ → ℝ} {J : Fin K → ℕ}
    {α : (k : Fin K) → Fin (J k) → ℝ}
    {aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p)}
    {z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q)}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    (hα : ∀ k j, 0 ≤ α k j)
    (hspan : Submodule.span ℝ {designVec (aLim k j) (z k j) |
      (k : Fin K) (j : Fin (J k))
      (_ : 0 < α k j ∧ deriv h ⟪designVec (aLim k j) (z k j), βStar⟫_ℝ ≠ 0)} = ⊤) :
    (lagoInfoJ h J α aLim z βStar).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_lagoInfoJ h J α aLim z βStar)
    fun v hv ↦ ?_
  let w : EuclideanSpace ℝ (ParamIdx p q) := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun h0 ↦ hv (by ext i; simpa [w] using congr_arg (fun u ↦ u i) h0)
  have hquad :
      star v ⬝ᵥ (lagoInfoJ h J α aLim z βStar) *ᵥ v =
      ∑ k : Fin K, ∑ j : Fin (J k),
        α k j * (deriv h ⟪designVec (aLim k j) (z k j), βStar⟫_ℝ *
          ⟪designVec (aLim k j) (z k j), w⟫_ℝ) ^ 2 := by
    simp only [lagoInfoJ, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_mulVec_outerProd]
    simp only [glmScoreFactor_def, real_inner_smul_left]
    rfl
  have hterm_nonneg : ∀ k : Fin K, ∀ j : Fin (J k),
      0 ≤ α k j * (deriv h ⟪designVec (aLim k j) (z k j), βStar⟫_ℝ *
        ⟪designVec (aLim k j) (z k j), w⟫_ℝ) ^ 2 := fun k j ↦
    mul_nonneg (hα k j) (sq_nonneg _)
  have hsum_nonneg : 0 ≤ star v ⬝ᵥ (lagoInfoJ h J α aLim z βStar) *ᵥ v := by
    rw [hquad]
    exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nonneg k j
  refine lt_of_le_of_ne hsum_nonneg fun hzero ↦ hw_ne ?_
  rw [hquad] at hzero
  have hzero_k := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm_nonneg k j).mp hzero.symm
  have hw_orth : ∀ u ∈ Submodule.span ℝ {designVec (aLim k j) (z k j) |
      (k : Fin K) (j : Fin (J k))
      (_ : 0 < α k j ∧ deriv h ⟪designVec (aLim k j) (z k j), βStar⟫_ℝ ≠ 0)},
      ⟪u, w⟫_ℝ = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨k, j, ⟨hα_pos, hd_ne⟩, rfl⟩
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm_nonneg k j').mp
        (hzero_k k (Finset.mem_univ k)) j (Finset.mem_univ j)
      rcases mul_eq_zero.mp hterm0 with hα0 | hsq0
      · exact (hα_pos.ne' hα0).elim
      · rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hsq0) with hd0 | hin0
        · exact (hd_ne hd0).elim
        · exact hin0
    | zero => simp
    | add _ _ _ _ hu₁ hu₂ => simp [inner_add_left, hu₁, hu₂]
    | smul _ _ _ hu => simp [real_inner_smul_left, hu]
  exact inner_self_eq_zero.mp (hw_orth w (by rw [hspan]; trivial))

/-- Full-rank positive definiteness of the $K$-stage limiting score covariance matrix
$V_K(\boldsymbol{\beta}^*)$ when $\sigma_{jk}^2 > 0$ for all $(k, j)$. -/
theorem posDef_lagoMeatV_of_fullRank {K p q : ℕ} {h : ℝ → ℝ} {J : Fin K → ℕ}
    {α : (k : Fin K) → Fin (J k) → ℝ}
    {σSq : (k : Fin K) → Fin (J k) → ℝ}
    {aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p)}
    {z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q)}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    (hα : ∀ k j, 0 ≤ α k j) (hσ : ∀ k j, 0 < σSq k j)
    (hspan : Submodule.span ℝ {designVec (aLim k j) (z k j) |
      (k : Fin K) (j : Fin (J k))
      (_ : 0 < α k j ∧ deriv h ⟪designVec (aLim k j) (z k j), βStar⟫_ℝ ≠ 0)} = ⊤) :
    (lagoMeatV h J α σSq aLim z βStar).PosDef := by
  have hα' : ∀ k j, 0 ≤ α k j * σSq k j := fun k j ↦ mul_nonneg (hα k j) (hσ k j).le
  have hset :
      {designVec (aLim k j) (z k j) | (k : Fin K) (j : Fin (J k))
        (_ : 0 < α k j * σSq k j ∧ deriv h ⟪designVec (aLim k j) (z k j), βStar⟫_ℝ ≠ 0)} =
      {designVec (aLim k j) (z k j) | (k : Fin K) (j : Fin (J k))
        (_ : 0 < α k j ∧ deriv h ⟪designVec (aLim k j) (z k j), βStar⟫_ℝ ≠ 0)} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun k ↦ exists_congr fun j ↦ ?_
    simp only [exists_prop, mul_pos_iff_of_pos_right (hσ k j)]
  rw [← hset] at hspan
  exact posDef_lagoInfoJ_of_fullRank hα' hspan

/-- Two-stage full-rank positive definiteness of $J(\boldsymbol{\beta}^*)$. -/
theorem posDef_lagoInfoJ2_of_fullRank {p q : ℕ} {h : ℝ → ℝ} {J₁ J₂ : ℕ}
    {α₁ : Fin J₁ → ℝ} {α₂ : Fin J₂ → ℝ}
    {a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)} {a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p)}
    {z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)} {z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q)}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    (hα₁ : ∀ j, 0 ≤ α₁ j) (hα₂ : ∀ j, 0 ≤ α₂ j)
    (hspan : Submodule.span ℝ ({designVec (a₁ j) (z₁ j) |
        (j : Fin J₁) (_ : 0 < α₁ j ∧ deriv h ⟪designVec (a₁ j) (z₁ j), βStar⟫_ℝ ≠ 0)} ∪
      {designVec (a₂ j) (z₂ j) |
        (j : Fin J₂) (_ : 0 < α₂ j ∧ deriv h ⟪designVec (a₂ j) (z₂ j), βStar⟫_ℝ ≠ 0)}) = ⊤) :
    (lagoInfoJ2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar).PosDef := by
  rw [← lagoInfoJ_two]
  refine posDef_lagoInfoJ_of_fullRank
    (fun k j ↦ by
      fin_cases k
      · exact hα₁ j
      · exact hα₂ j) ?_
  convert hspan using 2
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Fin.exists_fin_two]
  rfl

/-- Two-stage full-rank positive definiteness of $V(\boldsymbol{\beta}^*)$. -/
theorem posDef_lagoMeatV2_of_fullRank {p q : ℕ} {h : ℝ → ℝ} {J₁ J₂ : ℕ}
    {α₁ : Fin J₁ → ℝ} {α₂ : Fin J₂ → ℝ}
    {σSq₁ : Fin J₁ → ℝ} {σSq₂ : Fin J₂ → ℝ}
    {a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)} {a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p)}
    {z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)} {z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q)}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    (hα₁ : ∀ j, 0 ≤ α₁ j) (hα₂ : ∀ j, 0 ≤ α₂ j)
    (hσ₁ : ∀ j, 0 < σSq₁ j) (hσ₂ : ∀ j, 0 < σSq₂ j)
    (hspan : Submodule.span ℝ ({designVec (a₁ j) (z₁ j) |
        (j : Fin J₁) (_ : 0 < α₁ j ∧ deriv h ⟪designVec (a₁ j) (z₁ j), βStar⟫_ℝ ≠ 0)} ∪
      {designVec (a₂ j) (z₂ j) |
        (j : Fin J₂) (_ : 0 < α₂ j ∧ deriv h ⟪designVec (a₂ j) (z₂ j), βStar⟫_ℝ ≠ 0)}) = ⊤) :
    (lagoMeatV2 h J₁ J₂ α₁ α₂ σSq₁ σSq₂ a₁ a₂ z₁ z₂ βStar).PosDef := by
  rw [← lagoMeatV_two]
  refine posDef_lagoMeatV_of_fullRank
    (fun k j ↦ by
      fin_cases k
      · exact hα₁ j
      · exact hα₂ j)
    (fun k j ↦ by
      fin_cases k
      · exact hσ₁ j
      · exact hσ₂ j) ?_
  convert hspan using 2
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Fin.exists_fin_two]
  rfl

/-- Explicit log-link ($h = \exp$) formula for the $K$-stage sensitivity information matrix
$J_K(\boldsymbol{\beta}^*)$. -/
theorem lagoInfoJ_exp {K p q : ℕ} (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoInfoJ Real.exp J α aLim z βStar =
      ∑ k : Fin K, ∑ j : Fin (J k),
        (α k j * Real.exp (2 * ⟪designVec (aLim k j) (z k j), βStar⟫_ℝ)) •
          outerProd (designVec (aLim k j) (z k j)) := by
  simp only [lagoInfoJ, glmScoreFactor_exp]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext r c
  simp only [Matrix.smul_apply, smul_eq_mul, outerProd_apply, PiLp.smul_apply, two_mul,
    Real.exp_add]
  ring

/-- Global uniqueness of the zero $\boldsymbol{\beta}^*$ of the $K$-stage limiting estimating
equation $\boldsymbol{u}_K^{(g)}(\boldsymbol{\beta}) = 0$ when $h$ is strictly monotone with
strictly positive derivative everywhere, $\alpha_{jk} \ge 0$, and the active design vectors
$(1, \boldsymbol{a}_j^{(k)T}, \boldsymbol{z}_j^{(k)T})^T$ ($\alpha_{jk} > 0$) span
$\mathbb{R}^{1 + p + q}$. -/
theorem unique_zero_lagoLimitEq_of_fullRank {K p q : ℕ} {h : ℝ → ℝ} {J : Fin K → ℕ}
    {α : (k : Fin K) → Fin (J k) → ℝ}
    {aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p)}
    {z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q)}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    (hh_mono : StrictMono h) (hh_deriv : ∀ t : ℝ, 0 < deriv h t)
    (hα : ∀ k j, 0 ≤ α k j)
    (hspan : Submodule.span ℝ {designVec (aLim k j) (z k j) |
      (k : Fin K) (j : Fin (J k)) (_ : 0 < α k j)} = ⊤) :
    ∀ β : EuclideanSpace ℝ (ParamIdx p q),
      lagoLimitEq h J α aLim z βStar β = 0 → β = βStar := by
  intro β hzero
  have hinner0 : ⟪lagoLimitEq h J α aLim z βStar β, βStar - β⟫_ℝ = 0 := by
    rw [hzero, inner_zero_left]
  have hterm_id : ∀ k : Fin K, ∀ j : Fin (J k),
      ⟪α k j • glmObsScore h (aLim k j) (z k j) (glmMean h (aLim k j) (z k j) βStar) β,
        βStar - β⟫_ℝ =
      α k j * deriv h ⟪designVec (aLim k j) (z k j), β⟫_ℝ *
        ((h ⟪designVec (aLim k j) (z k j), βStar⟫_ℝ -
          h ⟪designVec (aLim k j) (z k j), β⟫_ℝ) *
         (⟪designVec (aLim k j) (z k j), βStar⟫_ℝ -
          ⟪designVec (aLim k j) (z k j), β⟫_ℝ)) := by
    intro k j
    simp only [glmObsScore_def, glmMean_def, glmScoreFactor_def, smul_smul, real_inner_smul_left,
      inner_sub_right]
    ring
  have hterm_nn : ∀ k : Fin K, ∀ j : Fin (J k),
      0 ≤ ⟪α k j • glmObsScore h (aLim k j) (z k j) (glmMean h (aLim k j) (z k j) βStar) β,
        βStar - β⟫_ℝ := by
    intro k j
    rw [hterm_id]
    refine mul_nonneg (mul_nonneg (hα k j) (hh_deriv _).le) ?_
    rcases le_total ⟪designVec (aLim k j) (z k j), β⟫_ℝ
        ⟪designVec (aLim k j) (z k j), βStar⟫_ℝ with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr (hh_mono.monotone hle)) (sub_nonneg.mpr hle)
    · have h1 : h ⟪designVec (aLim k j) (z k j), βStar⟫_ℝ -
          h ⟪designVec (aLim k j) (z k j), β⟫_ℝ ≤ 0 :=
        sub_nonpos.mpr (hh_mono.monotone hle)
      have h2 : ⟪designVec (aLim k j) (z k j), βStar⟫_ℝ -
          ⟪designVec (aLim k j) (z k j), β⟫_ℝ ≤ 0 :=
        sub_nonpos.mpr hle
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  rw [lagoLimitEq, sum_inner] at hinner0
  simp_rw [sum_inner] at hinner0
  have hzero_k := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm_nn k j).mp hinner0
  have horth : ∀ u ∈ Submodule.span ℝ {designVec (aLim k j) (z k j) |
      (k : Fin K) (j : Fin (J k)) (_ : 0 < α k j)},
      ⟪u, βStar - β⟫_ℝ = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨k, j, hα_pos, rfl⟩
      have htj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm_nn k j').mp
        (hzero_k k (Finset.mem_univ k)) j (Finset.mem_univ j)
      rw [hterm_id] at htj
      rcases mul_eq_zero.mp htj with hleft | hprod
      · exact False.elim ((mul_pos hα_pos (hh_deriv _)).ne' hleft)
      · rcases mul_eq_zero.mp hprod with hhdiff | hηdiff
        · have hinj := hh_mono.injective (sub_eq_zero.mp hhdiff)
          rw [inner_sub_right, hinj, sub_self]
        · rw [inner_sub_right, ← hηdiff]
    | zero => simp
    | add _ _ _ _ hu₁ hu₂ => simp [inner_add_left, hu₁, hu₂]
    | smul _ _ _ hu => simp [real_inner_smul_left, hu]
  have hdiff0 : βStar - β = 0 :=
    inner_self_eq_zero.mp (horth (βStar - β) (by rw [hspan]; trivial))
  exact (sub_eq_zero.mp hdiff0).symm

/-- Two-stage specialization of `unique_zero_lagoLimitEq_of_fullRank`. -/
theorem unique_zero_lagoLimitEq2_of_fullRank {p q : ℕ} {h : ℝ → ℝ} {J₁ J₂ : ℕ}
    {α₁ : Fin J₁ → ℝ} {α₂ : Fin J₂ → ℝ}
    {a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)} {a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p)}
    {z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)} {z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q)}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    (hh_mono : StrictMono h) (hh_deriv : ∀ t : ℝ, 0 < deriv h t)
    (hα₁ : ∀ j, 0 ≤ α₁ j) (hα₂ : ∀ j, 0 ≤ α₂ j)
    (hspan : Submodule.span ℝ ({designVec (a₁ j) (z₁ j) | (j : Fin J₁) (_ : 0 < α₁ j)} ∪
      {designVec (a₂ j) (z₂ j) | (j : Fin J₂) (_ : 0 < α₂ j)}) = ⊤) :
    ∀ β : EuclideanSpace ℝ (ParamIdx p q),
      lagoLimitEq2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar β = 0 → β = βStar := by
  intro β hzero
  rw [← lagoLimitEq_two] at hzero
  refine unique_zero_lagoLimitEq_of_fullRank hh_mono hh_deriv
    (fun k j ↦ by
      fin_cases k
      · exact hα₁ j
      · exact hα₂ j) ?_ β hzero
  convert hspan using 2
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Fin.exists_fin_two]
  rfl

/-! ### Unfolding API Lemmas, Sandwich Covariance Matrices, and Log-Link Specializations -/

/-- Unfolding lemma for `totalSampleSize`. -/
theorem totalSampleSize_def {K : ℕ} (J : Fin K → ℕ) (n_jk : (k : Fin K) → Fin (J k) → ℕ) :
    totalSampleSize J n_jk = ∑ k : Fin K, ∑ j : Fin (J k), n_jk k j := rfl

/-- Unfolding lemma for `totalSampleSize2`. -/
theorem totalSampleSize2_def (J₁ J₂ : ℕ) (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ) :
    totalSampleSize2 J₁ J₂ n₁ n₂ = (∑ j : Fin J₁, n₁ j) + ∑ j : Fin J₂, n₂ j := rfl

/-- Unfolding lemma for `lagoEstEq`. -/
theorem lagoEstEq_def {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ)
    (β : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstEq h J n_jk a z Y β =
      ((1 : ℝ) / (totalSampleSize J n_jk : ℝ)) •
        ∑ k : Fin K, ∑ j : Fin (J k), ∑ i : Fin (n_jk k j),
          glmObsScore h (a k j) (z k j) (Y k j i) β := rfl

/-- Unfolding lemma for `lagoEstEq2`. -/
theorem lagoEstEq2_def {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (Y₁ : (j : Fin J₁) → Fin (n₁ j) → ℝ) (Y₂ : (j : Fin J₂) → Fin (n₂ j) → ℝ)
    (β : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstEq2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ Y₁ Y₂ β =
      ((1 : ℝ) / (totalSampleSize2 J₁ J₂ n₁ n₂ : ℝ)) •
        ((∑ j : Fin J₁, ∑ i : Fin (n₁ j), glmObsScore h (a₁ j) (z₁ j) (Y₁ j i) β) +
          ∑ j : Fin J₂, ∑ i : Fin (n₂ j), glmObsScore h (a₂ j) (z₂ j) (Y₂ j i) β) := rfl

/-- Unfolding lemma for `lagoLimitEq`. -/
theorem lagoLimitEq_def {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar β : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoLimitEq h J α aLim z βStar β =
      ∑ k : Fin K, ∑ j : Fin (J k),
        α k j • glmObsScore h (aLim k j) (z k j) (glmMean h (aLim k j) (z k j) βStar) β := rfl

/-- Unfolding lemma for `lagoLimitEq2`. -/
theorem lagoLimitEq2_def {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar β : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoLimitEq2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar β =
      (∑ j : Fin J₁, α₁ j • glmObsScore h (a₁ j) (z₁ j) (glmMean h (a₁ j) (z₁ j) βStar) β) +
        ∑ j : Fin J₂,
          α₂ j • glmObsScore h (a₂ j) (z₂ j) (glmMean h (a₂ j) (z₂ j) βStar) β := rfl

/-- Unfolding lemma for `lagoInfoJ`. -/
theorem lagoInfoJ_def {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoInfoJ h J α aLim z βStar =
      ∑ k : Fin K, ∑ j : Fin (J k),
        α k j • outerProd (glmScoreFactor h (aLim k j) (z k j) βStar) := rfl

/-- Unfolding lemma for `lagoInfoJ2`. -/
theorem lagoInfoJ2_def {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoInfoJ2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar =
      (∑ j : Fin J₁, α₁ j • outerProd (glmScoreFactor h (a₁ j) (z₁ j) βStar)) +
        ∑ j : Fin J₂, α₂ j • outerProd (glmScoreFactor h (a₂ j) (z₂ j) βStar) := rfl

/-- Unfolding lemma for `lagoMeatV`. -/
theorem lagoMeatV_def {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (σSq : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoMeatV h J α σSq aLim z βStar =
      ∑ k : Fin K, ∑ j : Fin (J k),
        (α k j * σSq k j) • outerProd (glmScoreFactor h (aLim k j) (z k j) βStar) := rfl

/-- Unfolding lemma for `lagoMeatV2`. -/
theorem lagoMeatV2_def {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoMeatV2 h J₁ J₂ α₁ α₂ σSq₁ σSq₂ a₁ a₂ z₁ z₂ βStar =
      (∑ j : Fin J₁, (α₁ j * σSq₁ j) • outerProd (glmScoreFactor h (a₁ j) (z₁ j) βStar)) +
        ∑ j : Fin J₂, (α₂ j * σSq₂ j) • outerProd (glmScoreFactor h (a₂ j) (z₂ j) βStar) := rfl

/-- Unfolding lemma for `lagoEstJ`. -/
theorem lagoEstJ_def {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstJ h J n_jk a z βHat =
      ∑ k : Fin K, ∑ j : Fin (J k),
        ((n_jk k j : ℝ) / (totalSampleSize J n_jk : ℝ)) •
          outerProd (glmScoreFactor h (a k j) (z k j) βHat) := rfl

/-- Unfolding lemma for `lagoEstJ2`. -/
theorem lagoEstJ2_def {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstJ2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ βHat =
      (∑ j : Fin J₁, ((n₁ j : ℝ) / (totalSampleSize2 J₁ J₂ n₁ n₂ : ℝ)) •
          outerProd (glmScoreFactor h (a₁ j) (z₁ j) βHat)) +
        ∑ j : Fin J₂, ((n₂ j : ℝ) / (totalSampleSize2 J₁ J₂ n₁ n₂ : ℝ)) •
          outerProd (glmScoreFactor h (a₂ j) (z₂ j) βHat) := rfl

/-- Unfolding lemma for `lagoEstV`. -/
theorem lagoEstV_def {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstV h J n_jk a z Y βHat =
      ((1 : ℝ) / (totalSampleSize J n_jk : ℝ)) •
        ∑ k : Fin K, ∑ j : Fin (J k),
          (∑ i : Fin (n_jk k j), (Y k j i - glmMean h (a k j) (z k j) βHat) ^ 2) •
            outerProd (glmScoreFactor h (a k j) (z k j) βHat) := rfl

/-- Unfolding lemma for `lagoEstV2`. -/
theorem lagoEstV2_def {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (Y₁ : (j : Fin J₁) → Fin (n₁ j) → ℝ) (Y₂ : (j : Fin J₂) → Fin (n₂ j) → ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstV2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ Y₁ Y₂ βHat =
      ((1 : ℝ) / (totalSampleSize2 J₁ J₂ n₁ n₂ : ℝ)) •
        ((∑ j : Fin J₁,
            (∑ i : Fin (n₁ j), (Y₁ j i - glmMean h (a₁ j) (z₁ j) βHat) ^ 2) •
              outerProd (glmScoreFactor h (a₁ j) (z₁ j) βHat)) +
          ∑ j : Fin J₂,
            (∑ i : Fin (n₂ j), (Y₂ j i - glmMean h (a₂ j) (z₂ j) βHat) ^ 2) •
              outerProd (glmScoreFactor h (a₂ j) (z₂ j) βHat)) := rfl

/-- Explicit log-link ($h = \exp$) formula for the $K$-stage score covariance matrix
$V_K(\boldsymbol{\beta}^*)$. -/
theorem lagoMeatV_exp {K p q : ℕ} (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (σSq : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoMeatV Real.exp J α σSq aLim z βStar =
      ∑ k : Fin K, ∑ j : Fin (J k),
        (α k j * σSq k j * Real.exp (2 * ⟪designVec (aLim k j) (z k j), βStar⟫_ℝ)) •
          outerProd (designVec (aLim k j) (z k j)) := by
  simpa only [lagoMeatV_def, lagoInfoJ_def, mul_assoc] using
    lagoInfoJ_exp J (fun k j ↦ α k j * σSq k j) aLim z βStar

/-- Explicit log-link ($h = \exp$) formula for the empirical sensitivity matrix
$\hat{J}_K(\hat{\boldsymbol{\beta}})$. -/
theorem lagoEstJ_exp {K p q : ℕ} (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstJ Real.exp J n_jk a z βHat =
      ∑ k : Fin K, ∑ j : Fin (J k),
        (((n_jk k j : ℝ) / (totalSampleSize J n_jk : ℝ)) *
          Real.exp (2 * ⟪designVec (a k j) (z k j), βHat⟫_ℝ)) •
          outerProd (designVec (a k j) (z k j)) := by
  simpa only [lagoEstJ_def, lagoInfoJ_def] using
    lagoInfoJ_exp J (fun k j ↦ (n_jk k j : ℝ) / (totalSampleSize J n_jk : ℝ)) a z βHat

/-- Explicit log-link ($h = \exp$) formula for the empirical sandwich meat matrix
$\hat{V}_K(\hat{\boldsymbol{\beta}})$. -/
theorem lagoEstV_exp {K p q : ℕ} (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstV Real.exp J n_jk a z Y βHat =
      ((1 : ℝ) / (totalSampleSize J n_jk : ℝ)) •
        ∑ k : Fin K, ∑ j : Fin (J k),
          ((∑ i : Fin (n_jk k j),
              (Y k j i - Real.exp ⟪designVec (a k j) (z k j), βHat⟫_ℝ) ^ 2) *
            Real.exp (2 * ⟪designVec (a k j) (z k j), βHat⟫_ℝ)) •
            outerProd (designVec (a k j) (z k j)) := by
  rw [lagoEstV_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext r c
  simp only [glmMean_def, glmScoreFactor_exp, Matrix.smul_apply, smul_eq_mul, outerProd_apply,
    PiLp.smul_apply, two_mul, Real.exp_add]
  ring

/-- $K$-stage limiting asymptotic sandwich covariance matrix
$\Sigma_K(\boldsymbol{\beta}^*) =
J_K(\boldsymbol{\beta}^*)^{-1} V_K(\boldsymbol{\beta}^*) J_K(\boldsymbol{\beta}^*)^{-1}$. -/
noncomputable def lagoSandwichCov {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (σSq : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
  (lagoInfoJ h J α aLim z βStar)⁻¹ * lagoMeatV h J α σSq aLim z βStar *
    (lagoInfoJ h J α aLim z βStar)⁻¹

/-- Unfolding lemma for `lagoSandwichCov`. -/
theorem lagoSandwichCov_def {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (σSq : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoSandwichCov h J α σSq aLim z βStar =
      (lagoInfoJ h J α aLim z βStar)⁻¹ * lagoMeatV h J α σSq aLim z βStar *
        (lagoInfoJ h J α aLim z βStar)⁻¹ := rfl

/-- Two-stage specialization $\Sigma(\boldsymbol{\beta}^*) =
J(\boldsymbol{\beta}^*)^{-1} V(\boldsymbol{\beta}^*) J(\boldsymbol{\beta}^*)^{-1}$ of the
limiting sandwich covariance matrix. -/
noncomputable def lagoSandwichCov2 {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
  (lagoInfoJ2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar)⁻¹ *
    lagoMeatV2 h J₁ J₂ α₁ α₂ σSq₁ σSq₂ a₁ a₂ z₁ z₂ βStar *
    (lagoInfoJ2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar)⁻¹

/-- Unfolding lemma for `lagoSandwichCov2`. -/
theorem lagoSandwichCov2_def {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoSandwichCov2 h J₁ J₂ α₁ α₂ σSq₁ σSq₂ a₁ a₂ z₁ z₂ βStar =
      (lagoInfoJ2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar)⁻¹ *
        lagoMeatV2 h J₁ J₂ α₁ α₂ σSq₁ σSq₂ a₁ a₂ z₁ z₂ βStar *
        (lagoInfoJ2 h J₁ J₂ α₁ α₂ a₁ a₂ z₁ z₂ βStar)⁻¹ := rfl

@[simp]
theorem lagoSandwichCov_two {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (α₁ : Fin J₁ → ℝ) (α₂ : Fin J₂ → ℝ)
    (σSq₁ : Fin J₁ → ℝ) (σSq₂ : Fin J₂ → ℝ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoSandwichCov h ![J₁, J₂] (pairStageCenter α₁ α₂) (pairStageCenter σSq₁ σSq₂)
      (pairStageCenter a₁ a₂) (pairStageCenter z₁ z₂) βStar =
      lagoSandwichCov2 h J₁ J₂ α₁ α₂ σSq₁ σSq₂ a₁ a₂ z₁ z₂ βStar := by
  simp only [lagoSandwichCov_def, lagoSandwichCov2_def, lagoInfoJ_two, lagoMeatV_two]

/-- Empirical plug-in sandwich covariance estimator
$\hat{\Sigma}_K(\hat{\boldsymbol{\beta}}) =
\hat{J}_K(\hat{\boldsymbol{\beta}})^{-1} \hat{V}_K(\hat{\boldsymbol{\beta}})
\hat{J}_K(\hat{\boldsymbol{\beta}})^{-1}$. -/
noncomputable def lagoEstSandwichCov {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
  (lagoEstJ h J n_jk a z βHat)⁻¹ * lagoEstV h J n_jk a z Y βHat *
    (lagoEstJ h J n_jk a z βHat)⁻¹

/-- Unfolding lemma for `lagoEstSandwichCov`. -/
theorem lagoEstSandwichCov_def {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstSandwichCov h J n_jk a z Y βHat =
      (lagoEstJ h J n_jk a z βHat)⁻¹ * lagoEstV h J n_jk a z Y βHat *
        (lagoEstJ h J n_jk a z βHat)⁻¹ := rfl

/-- Two-stage specialization $\hat{\Sigma}(\hat{\boldsymbol{\beta}}) =
\hat{J}(\hat{\boldsymbol{\beta}})^{-1} \hat{V}(\hat{\boldsymbol{\beta}})
\hat{J}(\hat{\boldsymbol{\beta}})^{-1}$ of the empirical sandwich covariance estimator. -/
noncomputable def lagoEstSandwichCov2 {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (Y₁ : (j : Fin J₁) → Fin (n₁ j) → ℝ) (Y₂ : (j : Fin J₂) → Fin (n₂ j) → ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    Matrix (ParamIdx p q) (ParamIdx p q) ℝ :=
  (lagoEstJ2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ βHat)⁻¹ *
    lagoEstV2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ Y₁ Y₂ βHat *
    (lagoEstJ2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ βHat)⁻¹

/-- Unfolding lemma for `lagoEstSandwichCov2`. -/
theorem lagoEstSandwichCov2_def {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (Y₁ : (j : Fin J₁) → Fin (n₁ j) → ℝ) (Y₂ : (j : Fin J₂) → Fin (n₂ j) → ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstSandwichCov2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ Y₁ Y₂ βHat =
      (lagoEstJ2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ βHat)⁻¹ *
        lagoEstV2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ Y₁ Y₂ βHat *
        (lagoEstJ2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ βHat)⁻¹ := rfl

@[simp]
theorem lagoEstSandwichCov_two {p q : ℕ} (h : ℝ → ℝ) (J₁ J₂ : ℕ)
    (n₁ : Fin J₁ → ℕ) (n₂ : Fin J₂ → ℕ)
    (a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)) (a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p))
    (z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)) (z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q))
    (Y₁ : (j : Fin J₁) → Fin (n₁ j) → ℝ) (Y₂ : (j : Fin J₂) → Fin (n₂ j) → ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    lagoEstSandwichCov h ![J₁, J₂] (pairStageCenter n₁ n₂) (pairStageCenter a₁ a₂)
      (pairStageCenter z₁ z₂) (pairStageObs Y₁ Y₂) βHat =
      lagoEstSandwichCov2 h J₁ J₂ n₁ n₂ a₁ a₂ z₁ z₂ Y₁ Y₂ βHat := by
  simp only [lagoEstSandwichCov_def, lagoEstSandwichCov2_def, lagoEstJ_two, lagoEstV_two]

private theorem isHermitian_inv_mul_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {JMat VMat : Matrix ι ι ℝ} (hJ : JMat.IsHermitian) (hV : VMat.IsHermitian) :
    (JMat⁻¹ * VMat * JMat⁻¹).IsHermitian := by
  let B : Matrix ι ι ℝ := JMat⁻¹
  have hB : Bᴴ = B := hJ.inv.eq
  change (B * VMat * B).IsHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB, hV.eq,
    Matrix.mul_assoc]

private theorem posSemidef_inv_mul_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {JMat VMat : Matrix ι ι ℝ} (hJ : JMat.IsHermitian) (hV : VMat.PosSemidef) :
    (JMat⁻¹ * VMat * JMat⁻¹).PosSemidef := by
  let B : Matrix ι ι ℝ := JMat⁻¹
  have hB : Bᴴ = B := hJ.inv.eq
  have hpsd : (B * VMat * Bᴴ).PosSemidef := hV.mul_mul_conjTranspose_same B
  rwa [hB] at hpsd

private theorem posDef_inv_mul_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {JMat VMat : Matrix ι ι ℝ} (hJ : JMat.PosDef) (hV : VMat.PosDef) :
    (JMat⁻¹ * VMat * JMat⁻¹).PosDef := by
  let B : Matrix ι ι ℝ := JMat⁻¹
  have hB : Bᴴ = B := hJ.isHermitian.inv.eq
  have hpd : (B * VMat * Bᴴ).PosDef := by
    refine hV.mul_mul_conjTranspose_same fun v₁ v₂ hv ↦ ?_
    have hdet : IsUnit JMat.det := (Matrix.isUnit_iff_isUnit_det JMat).mp hJ.isUnit
    have hmul : B * JMat = 1 := Matrix.nonsing_inv_mul JMat hdet
    have hv' := congr_arg (fun u ↦ u ᵥ* JMat) hv
    simpa only [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one] using hv'
  rwa [hB] at hpd

/-- Positive semidefiniteness of the limiting sandwich covariance matrix `lagoSandwichCov`. -/
theorem posSemidef_lagoSandwichCov {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (σSq : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q))
    (hα : ∀ k j, 0 ≤ α k j) (hσ : ∀ k j, 0 ≤ σSq k j) :
    (lagoSandwichCov h J α σSq aLim z βStar).PosSemidef :=
  posSemidef_inv_mul_mul_inv (isHermitian_lagoInfoJ h J α aLim z βStar)
    (posSemidef_lagoMeatV h J α σSq aLim z βStar hα hσ)

/-- Hermitian symmetry of the limiting sandwich covariance matrix `lagoSandwichCov`. -/
theorem isHermitian_lagoSandwichCov {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (α : (k : Fin K) → Fin (J k) → ℝ)
    (σSq : (k : Fin K) → Fin (J k) → ℝ)
    (aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (βStar : EuclideanSpace ℝ (ParamIdx p q)) :
    (lagoSandwichCov h J α σSq aLim z βStar).IsHermitian :=
  isHermitian_inv_mul_mul_inv (isHermitian_lagoInfoJ h J α aLim z βStar)
    (isHermitian_lagoMeatV h J α σSq aLim z βStar)

/-- Positive semidefiniteness of the empirical sandwich covariance estimator
`lagoEstSandwichCov`. -/
theorem posSemidef_lagoEstSandwichCov {K p q : ℕ} (h : ℝ → ℝ) (J : Fin K → ℕ)
    (n_jk : (k : Fin K) → Fin (J k) → ℕ)
    (a : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p))
    (z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q))
    (Y : (k : Fin K) → (j : Fin (J k)) → Fin (n_jk k j) → ℝ)
    (βHat : EuclideanSpace ℝ (ParamIdx p q)) :
    (lagoEstSandwichCov h J n_jk a z Y βHat).PosSemidef :=
  posSemidef_inv_mul_mul_inv (posSemidef_lagoEstJ h J n_jk a z βHat).isHermitian
    (posSemidef_lagoEstV h J n_jk a z Y βHat)

/-- Full-rank positive definiteness of the $K$-stage limiting sandwich covariance matrix
$\Sigma_K(\boldsymbol{\beta}^*)$. -/
theorem posDef_lagoSandwichCov_of_fullRank {K p q : ℕ} {h : ℝ → ℝ} {J : Fin K → ℕ}
    {α : (k : Fin K) → Fin (J k) → ℝ}
    {σSq : (k : Fin K) → Fin (J k) → ℝ}
    {aLim : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin p)}
    {z : (k : Fin K) → Fin (J k) → EuclideanSpace ℝ (Fin q)}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    (hα : ∀ k j, 0 ≤ α k j) (hσ : ∀ k j, 0 < σSq k j)
    (hspan : Submodule.span ℝ {designVec (aLim k j) (z k j) |
      (k : Fin K) (j : Fin (J k))
      (_ : 0 < α k j ∧ deriv h ⟪designVec (aLim k j) (z k j), βStar⟫_ℝ ≠ 0)} = ⊤) :
    (lagoSandwichCov h J α σSq aLim z βStar).PosDef :=
  posDef_inv_mul_mul_inv (posDef_lagoInfoJ_of_fullRank hα hspan)
    (posDef_lagoMeatV_of_fullRank hα hσ hspan)

/-- Two-stage full-rank positive definiteness of $\Sigma(\boldsymbol{\beta}^*)$. -/
theorem posDef_lagoSandwichCov2_of_fullRank {p q : ℕ} {h : ℝ → ℝ} {J₁ J₂ : ℕ}
    {α₁ : Fin J₁ → ℝ} {α₂ : Fin J₂ → ℝ}
    {σSq₁ : Fin J₁ → ℝ} {σSq₂ : Fin J₂ → ℝ}
    {a₁ : Fin J₁ → EuclideanSpace ℝ (Fin p)} {a₂ : Fin J₂ → EuclideanSpace ℝ (Fin p)}
    {z₁ : Fin J₁ → EuclideanSpace ℝ (Fin q)} {z₂ : Fin J₂ → EuclideanSpace ℝ (Fin q)}
    {βStar : EuclideanSpace ℝ (ParamIdx p q)}
    (hα₁ : ∀ j, 0 ≤ α₁ j) (hα₂ : ∀ j, 0 ≤ α₂ j)
    (hσ₁ : ∀ j, 0 < σSq₁ j) (hσ₂ : ∀ j, 0 < σSq₂ j)
    (hspan : Submodule.span ℝ ({designVec (a₁ j) (z₁ j) |
        (j : Fin J₁) (_ : 0 < α₁ j ∧ deriv h ⟪designVec (a₁ j) (z₁ j), βStar⟫_ℝ ≠ 0)} ∪
      {designVec (a₂ j) (z₂ j) |
        (j : Fin J₂) (_ : 0 < α₂ j ∧ deriv h ⟪designVec (a₂ j) (z₂ j), βStar⟫_ℝ ≠ 0)}) = ⊤) :
    (lagoSandwichCov2 h J₁ J₂ α₁ α₂ σSq₁ σSq₂ a₁ a₂ z₁ z₂ βStar).PosDef := by
  rw [← lagoSandwichCov_two]
  refine posDef_lagoSandwichCov_of_fullRank
    (fun k j ↦ by
      fin_cases k
      · exact hα₁ j
      · exact hα₂ j)
    (fun k j ↦ by
      fin_cases k
      · exact hσ₁ j
      · exact hσ₂ j) ?_
  convert hspan using 2
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Fin.exists_fin_two]
  rfl

end Papers.arxiv_2307_06552
