module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yevhen Zolotavkin, Yurii Baryshev, Vitalii
   Lukichov, Jannik Mähn, Stefan Köpsell, "Improving unlinkability in C-ITS: a methodology for
   optimal obfuscation", arXiv:2301.04130 (v1), https://arxiv.org/abs/2301.04130, DOI:
   https://doi.org/10.6084/m9.figshare.21830418. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04130.WorstCasePrior

import Mathlib.Analysis.Convex.Deriv

/-!
# Optimal Observable States and Segment Distortion Geometry

Formalizes the first half of Section 4.3 of
Zolotavkin, Baryshev, Lukichov, Mähn, and Köpsell (`arXiv:2301.04130v1`), establishing:
- pure-state observation marginals and posteriors (`pureObsRoseReal`, `pureObsBlueReal`,
  `pureObsMarginalReal`, `purePosteriorRoseReal`, `purePosteriorBlueReal`);
- expected single-step distortion $\mathbb{E}[D_i]$ (`condStateDistortion`,
  `expectedStepDistortion`, `expectedStepDistortion_eq_joint`);
- line-segment parameterization $\mathbf{y}(\lambda) = \tilde{\mathbf{X}}_{i,\mathcal{R}} +
  \lambda (\tilde{\mathbf{X}}_{i,\mathcal{B}} - \tilde{\mathbf{X}}_{i,\mathcal{R}})$
  (`segmentObsState`), orthogonal-projection distortion reduction onto the segment
  (`exists_segmentObsState_sqErrorDist_le`), and exact squared-error distances;
- Lemma `\ref{lmm:lmbd}` and Corollary `\ref{cor:lmbd_01}`: minimum conditional distortion
  $\Delta_i^2 p_j (1 - p_j) \le \Delta_i^2 / 4$ achieved uniquely at $\lambda_j = 1 - p_j$
  (`segmentCondDistortion_ge`, `segmentCondDistortion_eq_iff`, `minCondDistortion_le_quarter`,
  `generalCondDistortion_ge`).

## Main declarations

- `pureObsRoseReal`, `pureObsBlueReal`, `pureObsMarginalReal`,
  `purePosteriorRoseReal`, `purePosteriorBlueReal`
- `condStateDistortion`, `expectedStepDistortion`, `expectedStepDistortion_eq_joint`
- `segmentObsState`, `norm_sub_segmentObsState_fst`, `norm_sub_segmentObsState_snd`,
  `optObsPoint1`, `optObsPoint2`, `exists_segmentObsState_sqErrorDist_le`,
  `sqErrorDist_labelledState_rose_segmentObsState`, `sqErrorDist_labelledState_blue_segmentObsState`
- `segmentCondDistortion`, `segmentCondDistortion_ge`, `segmentCondDistortion_eq_iff`,
  `minCondDistortion_le_quarter`, `generalCondDistortion_ge`

## Source correspondence

In `Main.tex` (`arXiv:2301.04130v1`, Section 4.3):
- `\label{eqn:dist_01}`, `\label{eqn:dist_02}`: `condStateDistortion`, `expectedStepDistortion`,
  `expectedStepDistortion_eq_joint`.
- `\label{fig:obser_st}`, `\label{eqn:lmbd_01}`: `segmentObsState`,
  `norm_sub_segmentObsState_fst`, `norm_sub_segmentObsState_snd`, `optObsPoint1`,
  `optObsPoint2`, `exists_segmentObsState_sqErrorDist_le`.
- `\label{lmm:lmbd}`, `\label{cor:lmbd_01}`: `segmentCondDistortion_ge`,
  `segmentCondDistortion_eq_iff`, `minCondDistortion_le_quarter`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_04130

/-! ### 1. Pure-State Probabilities and Distortion (`eqn:dist_01`, `eqn:dist_02`) -/

section StepDistortion

variable {Y E : Type*}

/-- Joint probability $\Pr(\ell_i = \mathcal{R}, \mathbf{Y}_i = y \mid \tilde{\mathbf{X}}_i = x)$
from a known degenerate hidden state $x = (x^A, x^B)$. -/
def pureObsRoseReal (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) : ℝ :=
  (emit (labelledState .rose x) y).toReal * φ

/-- Joint probability $\Pr(\ell_i = \mathcal{B}, \mathbf{Y}_i = y \mid \tilde{\mathbf{X}}_i = x)$
from a known degenerate hidden state $x = (x^A, x^B)$. -/
def pureObsBlueReal (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) : ℝ :=
  (emit (labelledState .blue x) y).toReal * (1 - φ)

/-- Marginal observation probability $\Pr(\mathbf{Y}_i = y \mid \tilde{\mathbf{X}}_i = x)$. -/
def pureObsMarginalReal (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) : ℝ :=
  pureObsRoseReal x φ emit y + pureObsBlueReal x φ emit y

/-- Bayes posterior $\Pr(\ell_i = \mathcal{R} \mid \mathbf{Y}_i = y, \tilde{\mathbf{X}}_i = x)$. -/
def purePosteriorRoseReal (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) : ℝ :=
  pureObsRoseReal x φ emit y / pureObsMarginalReal x φ emit y

/-- Bayes posterior $\Pr(\ell_i = \mathcal{B} \mid \mathbf{Y}_i = y, \tilde{\mathbf{X}}_i = x)$. -/
def purePosteriorBlueReal (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) : ℝ :=
  pureObsBlueReal x φ emit y / pureObsMarginalReal x φ emit y

lemma pureObsRoseReal_def (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) :
    pureObsRoseReal x φ emit y = (emit (labelledState .rose x) y).toReal * φ := by
  unfold pureObsRoseReal; rfl

lemma pureObsBlueReal_def (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) :
    pureObsBlueReal x φ emit y = (emit (labelledState .blue x) y).toReal * (1 - φ) := by
  unfold pureObsBlueReal; rfl

lemma pureObsMarginalReal_def (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) :
    pureObsMarginalReal x φ emit y =
      pureObsRoseReal x φ emit y + pureObsBlueReal x φ emit y := by
  unfold pureObsMarginalReal; rfl

lemma purePosteriorRoseReal_def (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) :
    purePosteriorRoseReal x φ emit y =
      pureObsRoseReal x φ emit y / pureObsMarginalReal x φ emit y := by
  unfold purePosteriorRoseReal; rfl

lemma purePosteriorBlueReal_def (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) :
    purePosteriorBlueReal x φ emit y =
      pureObsBlueReal x φ emit y / pureObsMarginalReal x φ emit y := by
  unfold purePosteriorBlueReal; rfl

lemma pureObsRoseReal_eq_jointLabelObsReal (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) :
    pureObsRoseReal x φ emit y =
      jointLabelObsReal (fun _ : Unit ↦ x) φ (PMF.pure ()) emit .rose y := by
  simp [pureObsRoseReal_def, jointLabelObsReal_rose, mul_comm]

lemma pureObsBlueReal_eq_jointLabelObsReal (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) :
    pureObsBlueReal x φ emit y =
      jointLabelObsReal (fun _ : Unit ↦ x) φ (PMF.pure ()) emit .blue y := by
  simp [pureObsBlueReal_def, jointLabelObsReal_blue, mul_comm]

lemma pureObsMarginalReal_eq (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) :
    pureObsMarginalReal x φ emit y =
      obsMarginalReal (fun _ : Unit ↦ x) φ (PMF.pure ()) emit y := by
  rw [pureObsMarginalReal_def, obsMarginalReal_eq_add, pureObsRoseReal_eq_jointLabelObsReal,
    pureObsBlueReal_eq_jointLabelObsReal]

lemma purePosteriorRoseReal_eq (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) :
    purePosteriorRoseReal x φ emit y =
      posteriorRoseReal (fun _ : Unit ↦ x) φ (PMF.pure ()) emit y := by
  rw [purePosteriorRoseReal_def, posteriorRoseReal_eq_div, pureObsRoseReal_eq_jointLabelObsReal,
    pureObsMarginalReal_eq]

lemma purePosteriorBlueReal_eq (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) (y : Y) :
    purePosteriorBlueReal x φ emit y =
      posteriorBlueReal (fun _ : Unit ↦ x) φ (PMF.pure ()) emit y := by
  rw [purePosteriorBlueReal_def, posteriorBlueReal_eq_div, pureObsBlueReal_eq_jointLabelObsReal,
    pureObsMarginalReal_eq]

lemma pureObsRoseReal_nonneg (x : E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (emit : E × E → PMF Y) (y : Y) :
    0 ≤ pureObsRoseReal x φ emit y := by
  rw [pureObsRoseReal_def]
  exact mul_nonneg ENNReal.toReal_nonneg hφ0

lemma pureObsBlueReal_nonneg (x : E × E) {φ : ℝ} (hφ1 : φ ≤ 1) (emit : E × E → PMF Y) (y : Y) :
    0 ≤ pureObsBlueReal x φ emit y := by
  rw [pureObsBlueReal_def]
  exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hφ1)

lemma pureObsMarginalReal_nonneg (x : E × E) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (emit : E × E → PMF Y) (y : Y) :
    0 ≤ pureObsMarginalReal x φ emit y := by
  rw [pureObsMarginalReal_def]
  exact add_nonneg (pureObsRoseReal_nonneg x hφ0 emit y) (pureObsBlueReal_nonneg x hφ1 emit y)

lemma sum_pureObsMarginalReal [Fintype Y] (x : E × E) (φ : ℝ) (emit : E × E → PMF Y) :
    ∑ y : Y, pureObsMarginalReal x φ emit y = 1 := by
  have hemit : ∀ u : E × E, ∑ y : Y, (emit u y).toReal = 1 := fun u ↦ by
    rw [← ENNReal.toReal_sum (fun y _ ↦ (emit u).apply_ne_top y)]
    have hsum : (∑' y : Y, emit u y) = 1 := (emit u).tsum_coe
    rw [tsum_eq_sum (fun y hy ↦ absurd (Finset.mem_univ y) hy)] at hsum
    rw [hsum, ENNReal.toReal_one]
  simp only [pureObsMarginalReal_def, pureObsRoseReal_def, pureObsBlueReal_def,
    Finset.sum_add_distrib, ← Finset.sum_mul, hemit, one_mul]
  ring

lemma sum_pureObsMarginalReal_mul_posteriorRose [Fintype Y] (x : E × E) {φ : ℝ} (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ 1) (emit : E × E → PMF Y) :
    ∑ y : Y, pureObsMarginalReal x φ emit y * purePosteriorRoseReal x φ emit y = φ := by
  have hemit : ∑ y : Y, (emit (labelledState .rose x) y).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun y _ ↦ (emit _).apply_ne_top y)]
    have hsum : (∑' y : Y, emit (labelledState .rose x) y) = 1 := (emit _).tsum_coe
    rw [tsum_eq_sum (fun y hy ↦ absurd (Finset.mem_univ y) hy)] at hsum
    rw [hsum, ENNReal.toReal_one]
  have hterm : ∀ y : Y,
      pureObsMarginalReal x φ emit y * purePosteriorRoseReal x φ emit y =
        pureObsRoseReal x φ emit y := by
    intro y
    by_cases hs : pureObsMarginalReal x φ emit y = 0
    · have ha : pureObsRoseReal x φ emit y = 0 := le_antisymm
        (hs ▸ pureObsMarginalReal_def x φ emit y ▸
          le_add_of_nonneg_right (pureObsBlueReal_nonneg x hφ1 emit y))
        (pureObsRoseReal_nonneg x hφ0 emit y)
      simp [hs, ha]
    · rw [purePosteriorRoseReal_def, mul_div_cancel₀ _ hs]
  simp_rw [hterm, pureObsRoseReal_def, ← Finset.sum_mul, hemit, one_mul]

/-- Conditional expected distortion $D_{i,j}$ given observation $y \in Y$, matching
Eq. `(eqn:dist_01)`:
$$D_{i,j} = \Pr(\ell_i = \mathcal{R} \mid \mathbf{Y}_i = y)\,
d(\tilde{\mathbf{X}}_{i,\mathcal{R}}, y) + \Pr(\ell_i = \mathcal{B} \mid \mathbf{Y}_i = y)\,
d(\tilde{\mathbf{X}}_{i,\mathcal{B}}, y).$$ -/
def condStateDistortion (dist : E × E → Y → ℝ) (x : E × E) (φ : ℝ) (emit : E × E → PMF Y)
    (y : Y) : ℝ :=
  purePosteriorRoseReal x φ emit y * dist (labelledState .rose x) y +
    purePosteriorBlueReal x φ emit y * dist (labelledState .blue x) y

lemma condStateDistortion_def (dist : E × E → Y → ℝ) (x : E × E) (φ : ℝ) (emit : E × E → PMF Y)
    (y : Y) :
    condStateDistortion dist x φ emit y =
      purePosteriorRoseReal x φ emit y * dist (labelledState .rose x) y +
        purePosteriorBlueReal x φ emit y * dist (labelledState .blue x) y := by
  unfold condStateDistortion; rfl

/-- Total expected single-step distortion $\mathbb{E}[D_i]$ over all observations $y \in Y$,
matching Eq. `(eqn:dist_02)`. -/
def expectedStepDistortion [Fintype Y] (dist : E × E → Y → ℝ) (x : E × E) (φ : ℝ)
    (emit : E × E → PMF Y) : ℝ :=
  ∑ y : Y, pureObsMarginalReal x φ emit y * condStateDistortion dist x φ emit y

lemma expectedStepDistortion_def [Fintype Y] (dist : E × E → Y → ℝ) (x : E × E) (φ : ℝ)
    (emit : E × E → PMF Y) :
    expectedStepDistortion dist x φ emit =
      ∑ y : Y, pureObsMarginalReal x φ emit y * condStateDistortion dist x φ emit y := by
  unfold expectedStepDistortion; rfl

/-- Law of total expectation expressing `expectedStepDistortion` directly as a sum over joint
$(\ell, y)$ probabilities. -/
theorem expectedStepDistortion_eq_joint [Fintype Y] (dist : E × E → Y → ℝ) (x : E × E) {φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (emit : E × E → PMF Y) :
    expectedStepDistortion dist x φ emit =
      ∑ y : Y, (pureObsRoseReal x φ emit y * dist (labelledState .rose x) y +
        pureObsBlueReal x φ emit y * dist (labelledState .blue x) y) := by
  rw [expectedStepDistortion_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hs : pureObsMarginalReal x φ emit y = 0
  · have ha : pureObsRoseReal x φ emit y = 0 := le_antisymm
      (hs ▸ pureObsMarginalReal_def x φ emit y ▸
        le_add_of_nonneg_right (pureObsBlueReal_nonneg x hφ1 emit y))
      (pureObsRoseReal_nonneg x hφ0 emit y)
    have hb : pureObsBlueReal x φ emit y = 0 := by
      linarith [pureObsMarginalReal_def x φ emit y]
    simp [hs, ha, hb]
  · rw [condStateDistortion_def, purePosteriorRoseReal_def, purePosteriorBlueReal_def, mul_add]
    congr 1 <;>
      · rw [← mul_assoc, mul_div_cancel₀ _ hs]

end StepDistortion

/-! ### 2. Segment Parameterization (`eqn:lmbd_01`, `fig:obser_st`) and Lemma `lmm:lmbd` -/

section SegmentGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Point on the line segment connecting $\tilde{\mathbf{X}}_{i,\mathcal{R}} = (x^A, x^B)$ and
$\tilde{\mathbf{X}}_{i,\mathcal{B}} = (x^B, x^A)$, matching Eq. `(eqn:lmbd_01)`:
$$\mathbf{y}(\lambda) = \tilde{\mathbf{X}}_{i,\mathcal{R}} +
\lambda (\tilde{\mathbf{X}}_{i,\mathcal{B}} - \tilde{\mathbf{X}}_{i,\mathcal{R}}).$$ -/
def segmentObsState (x : E × E) (lam : ℝ) : E × E :=
  labelledState .rose x + lam • (labelledState .blue x - labelledState .rose x)

lemma segmentObsState_def (x : E × E) (lam : ℝ) :
    segmentObsState x lam =
      labelledState .rose x + lam • (labelledState .blue x - labelledState .rose x) := by
  unfold segmentObsState; rfl

@[simp] lemma segmentObsState_zero (x : E × E) :
    segmentObsState x 0 = labelledState .rose x := by
  simp [segmentObsState_def]

@[simp] lemma segmentObsState_one (x : E × E) :
    segmentObsState x 1 = labelledState .blue x := by
  simp [segmentObsState_def]

lemma segmentObsState_fst (x : E × E) (lam : ℝ) :
    (segmentObsState x lam).1 = (1 - lam) • x.1 + lam • x.2 := by
  simp only [segmentObsState_def, labelledState_rose, labelledState_blue, Prod.fst_add,
    Prod.smul_fst, Prod.fst_sub]
  module

lemma segmentObsState_snd (x : E × E) (lam : ℝ) :
    (segmentObsState x lam).2 = (1 - lam) • x.2 + lam • x.1 := by
  simp only [segmentObsState_def, labelledState_rose, labelledState_blue, Prod.snd_add,
    Prod.smul_snd, Prod.snd_sub]
  module

/-- Distance from $x^A$ to the first coordinate of $\mathbf{y}(\lambda)$ along the segment
$[x^A, x^B]$ equals $|\lambda| \|x^A - x^B\|$, matching Fig. `\ref{fig:obser_st}`. -/
lemma norm_sub_segmentObsState_fst (x : E × E) (lam : ℝ) :
    ‖x.1 - (segmentObsState x lam).1‖ = |lam| * ‖x.1 - x.2‖ := by
  have h : x.1 - (segmentObsState x lam).1 = lam • (x.1 - x.2) := by
    rw [segmentObsState_fst]
    module
  rw [h, norm_smul, Real.norm_eq_abs]

/-- Distance from the first coordinate of $\mathbf{y}(\lambda)$ to $x^B$ along the segment
$[x^A, x^B]$ equals $|1 - \lambda| \|x^A - x^B\|$, matching Fig. `\ref{fig:obser_st}`. -/
lemma norm_sub_segmentObsState_snd (x : E × E) (lam : ℝ) :
    ‖(segmentObsState x lam).1 - x.2‖ = |1 - lam| * ‖x.1 - x.2‖ := by
  have h : (segmentObsState x lam).1 - x.2 = (1 - lam) • (x.1 - x.2) := by
    rw [segmentObsState_fst]
    module
  rw [h, norm_smul, Real.norm_eq_abs]

/-- First canonical observable state $\mathbf{y}_1^{(i)} = (\hat{y}^{(i)}, \check{y}^{(i)})$
from Fig. `\ref{fig:obser_st}` with $\lambda_1 = 1 - \nu$. -/
def optObsPoint1 (x : E × E) (ν : ℝ) : E × E :=
  segmentObsState x (1 - ν)

/-- Second canonical observable state $\mathbf{y}_2^{(i)} = (\check{y}^{(i)}, \hat{y}^{(i)})$
from Fig. `\ref{fig:obser_st}` with $\lambda_2 = \nu = 1 - \lambda_1$. -/
def optObsPoint2 (x : E × E) (ν : ℝ) : E × E :=
  segmentObsState x ν

lemma optObsPoint1_def (x : E × E) (ν : ℝ) :
    optObsPoint1 x ν = segmentObsState x (1 - ν) := by
  unfold optObsPoint1; rfl

lemma optObsPoint2_def (x : E × E) (ν : ℝ) :
    optObsPoint2 x ν = segmentObsState x ν := by
  unfold optObsPoint2; rfl

lemma optObsPoint2_eq_labelledState_blue (x : E × E) (ν : ℝ) :
    optObsPoint2 x ν = labelledState .blue (optObsPoint1 x ν) := by
  ext <;> simp [optObsPoint1_def, optObsPoint2_def, segmentObsState_fst, segmentObsState_snd,
    add_comm]

/-- Squared-error distance from $\tilde{\mathbf{X}}_{i,\mathcal{R}}$ to $\mathbf{y}(\lambda)$
equals $\lambda^2 \Delta_i^2$. -/
theorem sqErrorDist_labelledState_rose_segmentObsState (x : E × E) (lam : ℝ) :
    sqErrorDist (labelledState .rose x) (segmentObsState x lam) =
      lam ^ 2 * sqErrorDist (labelledState .rose x) (labelledState .blue x) := by
  have h1 : x.1 - (segmentObsState x lam).1 = -(lam • (x.2 - x.1)) := by
    simp [segmentObsState_def]
  have h2 : x.2 - (segmentObsState x lam).2 = -(lam • (x.1 - x.2)) := by
    simp [segmentObsState_def]
  rw [sqErrorDist_labelledState, sqErrorDist_def, labelledState_rose, h1, h2, norm_neg, norm_neg,
    norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, norm_sub_rev x.2 x.1]
  ring

/-- Squared-error distance from $\tilde{\mathbf{X}}_{i,\mathcal{B}}$ to $\mathbf{y}(\lambda)$
equals $(1 - \lambda)^2 \Delta_i^2$. -/
theorem sqErrorDist_labelledState_blue_segmentObsState (x : E × E) (lam : ℝ) :
    sqErrorDist (labelledState .blue x) (segmentObsState x lam) =
      (1 - lam) ^ 2 * sqErrorDist (labelledState .rose x) (labelledState .blue x) := by
  have h1 : x.2 - (segmentObsState x lam).1 = (1 - lam) • (x.2 - x.1) := by
    rw [segmentObsState_fst]
    module
  have h2 : x.1 - (segmentObsState x lam).2 = (1 - lam) • (x.1 - x.2) := by
    rw [segmentObsState_snd]
    module
  rw [sqErrorDist_labelledState, sqErrorDist_def, labelledState_blue, h1, h2, norm_smul,
    norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, norm_sub_rev x.2 x.1]
  ring

/-- Conditional squared-error distortion along the segment $[\tilde{\mathbf{X}}_{i,\mathcal{R}},
\tilde{\mathbf{X}}_{i,\mathcal{B}}]$:
$$D(\lambda, p, \Delta^2) = p \Delta^2 \lambda^2 + (1 - p)\Delta^2 (1 - \lambda)^2.$$ -/
def segmentCondDistortion (p Δsq lam : ℝ) : ℝ :=
  p * Δsq * lam ^ 2 + (1 - p) * Δsq * (1 - lam) ^ 2

lemma segmentCondDistortion_def (p Δsq lam : ℝ) :
    segmentCondDistortion p Δsq lam =
      p * Δsq * lam ^ 2 + (1 - p) * Δsq * (1 - lam) ^ 2 := by
  unfold segmentCondDistortion; rfl

lemma segmentCondDistortion_eq_sqErrorDist (x : E × E) (p lam : ℝ) :
    p * sqErrorDist (labelledState .rose x) (segmentObsState x lam) +
      (1 - p) * sqErrorDist (labelledState .blue x) (segmentObsState x lam) =
    segmentCondDistortion p (sqErrorDist (labelledState .rose x) (labelledState .blue x)) lam := by
  rw [sqErrorDist_labelledState_rose_segmentObsState,
    sqErrorDist_labelledState_blue_segmentObsState, segmentCondDistortion_def]
  ring

/-- Completing-the-square identity for `segmentCondDistortion`:
$$p \Delta^2 \lambda^2 + (1 - p)\Delta^2 (1 - \lambda)^2 =
\Delta^2 \bigl((\lambda - (1 - p))^2 + p(1 - p)\bigr).$$ -/
lemma segmentCondDistortion_eq_sq (p Δsq lam : ℝ) :
    segmentCondDistortion p Δsq lam = Δsq * ((lam - (1 - p)) ^ 2 + p * (1 - p)) := by
  rw [segmentCondDistortion_def]
  ring

/-- **Lemma `lmm:lmbd` (lower bound)**: for any $\Delta^2 \ge 0$ and any $\lambda \in \mathbb{R}$,
$$D_{i,j}(\lambda) \ge \Delta_i^2 p_j (1 - p_j).$$ -/
theorem segmentCondDistortion_ge {p Δsq : ℝ} (hΔ : 0 ≤ Δsq) (lam : ℝ) :
    Δsq * (p * (1 - p)) ≤ segmentCondDistortion p Δsq lam := by
  rw [segmentCondDistortion_eq_sq]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hΔ

/-- **Lemma `lmm:lmbd` (unique minimizer)**: when $\Delta^2 > 0$, $D_{i,j}(\lambda)$ attains its
minimum $\Delta_i^2 p_j (1 - p_j)$ if and only if $\lambda = 1 - p_j$. -/
theorem segmentCondDistortion_eq_iff {p Δsq lam : ℝ} (hΔ : 0 < Δsq) :
    segmentCondDistortion p Δsq lam = Δsq * (p * (1 - p)) ↔ lam = 1 - p := by
  rw [segmentCondDistortion_eq_sq]
  constructor
  · intro h
    have hsq : (lam - (1 - p)) ^ 2 + p * (1 - p) = p * (1 - p) :=
      mul_left_cancel₀ hΔ.ne' h
    have hzero : lam - (1 - p) = 0 := sq_eq_zero_iff.mp (by linarith)
    exact sub_eq_zero.mp hzero
  · intro h
    rw [h]
    ring

/-- **Corollary `cor:lmbd_01`**: the minimum distortion $\Delta_i^2 p_j (1 - p_j)$ is at most
$\Delta_i^2 / 4$. -/
theorem minCondDistortion_le_quarter {Δsq : ℝ} (hΔ : 0 ≤ Δsq) (p : ℝ) :
    Δsq * (p * (1 - p)) ≤ Δsq / 4 := by
  have hp : p * (1 - p) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (p - 1 / 2)]
  calc Δsq * (p * (1 - p)) ≤ Δsq * (1 / 4) := mul_le_mul_of_nonneg_left hp hΔ
    _ = Δsq / 4 := by ring

end SegmentGeometry

section InnerProductProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Triangle / orthogonal-projection property (`eqn:lmbd_01`)**: in an inner product space,
clamping the orthogonal projection of any observation $y \in E \times E$ onto the line segment
$[\tilde{\mathbf{X}}_{i,\mathcal{R}}, \tilde{\mathbf{X}}_{i,\mathcal{B}}]$ yields a point
$\mathbf{y}(\lambda)$ ($\lambda \in [0, 1]$) that simultaneously does not increase the
squared-error distance to either labelled state. -/
theorem exists_segmentObsState_sqErrorDist_le (x y : E × E) :
    ∃ lam ∈ Icc (0 : ℝ) 1,
      sqErrorDist (labelledState .rose x) (segmentObsState x lam) ≤
        sqErrorDist (labelledState .rose x) y ∧
      sqErrorDist (labelledState .blue x) (segmentObsState x lam) ≤
        sqErrorDist (labelledState .blue x) y := by
  let u := labelledState .rose x
  let v := labelledState .blue x
  let d := v - u
  let Δsq := sqErrorDist u v
  by_cases hΔ0 : Δsq = 0
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · simp only [segmentObsState_zero, sqErrorDist_self]
      exact sqErrorDist_nonneg u y
    · have hu_eq_v : u = v := by
        have h1 : ‖u.1 - v.1‖ ^ 2 = 0 := by
          linarith [sqErrorDist_def u v, sq_nonneg ‖u.1 - v.1‖, sq_nonneg ‖u.2 - v.2‖]
        have h2 : ‖u.2 - v.2‖ ^ 2 = 0 := by
          linarith [sqErrorDist_def u v, sq_nonneg ‖u.1 - v.1‖, sq_nonneg ‖u.2 - v.2‖]
        ext
        · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
        · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))
      change sqErrorDist v (segmentObsState x 0) ≤ sqErrorDist v y
      rw [segmentObsState_zero, ← hu_eq_v, sqErrorDist_self]
      exact sqErrorDist_nonneg u y
  · have hΔpos : 0 < Δsq := lt_of_le_of_ne (sqErrorDist_nonneg u v) (Ne.symm hΔ0)
    let ip : ℝ := ⟪y.1 - u.1, d.1⟫ + ⟪y.2 - u.2, d.2⟫
    let lam : ℝ := max 0 (min 1 (ip / Δsq))
    have hlam0 : 0 ≤ lam := le_max_left 0 _
    have hlam1 : lam ≤ 1 := max_le zero_le_one (min_le_left 1 _)
    have hpyth_u : ∀ t : ℝ,
        sqErrorDist u y - sqErrorDist u (segmentObsState x t) =
          sqErrorDist (segmentObsState x t) y + 2 * t * (ip - t * Δsq) := by
      intro t
      have h1 : (segmentObsState x t).1 - y.1 = (u.1 - y.1) + t • d.1 := by
        simp only [segmentObsState_def, u, d, Prod.fst_add, Prod.smul_fst]; abel
      have h2 : (segmentObsState x t).2 - y.2 = (u.2 - y.2) + t • d.2 := by
        simp only [segmentObsState_def, u, d, Prod.snd_add, Prod.smul_snd]; abel
      have hsub1 : ⟪u.1 - y.1, d.1⟫ = -⟪y.1 - u.1, d.1⟫ := by
        rw [← inner_neg_left, neg_sub]
      have hsub2 : ⟪u.2 - y.2, d.2⟫ = -⟪y.2 - u.2, d.2⟫ := by
        rw [← inner_neg_left, neg_sub]
      rw [sqErrorDist_labelledState_rose_segmentObsState, sqErrorDist_def u y,
        sqErrorDist_def (segmentObsState x t) y,
        sqErrorDist_def (labelledState .rose x) (labelledState .blue x),
        h1, h2, norm_add_sq_real, norm_add_sq_real, inner_smul_right, inner_smul_right,
        hsub1, hsub2, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      have hd1 : ‖d.1‖ ^ 2 = ‖u.1 - v.1‖ ^ 2 := by
        simp only [d, Prod.fst_sub, norm_sub_rev]
      have hd2 : ‖d.2‖ ^ 2 = ‖u.2 - v.2‖ ^ 2 := by
        simp only [d, Prod.snd_sub, norm_sub_rev]
      rw [hd1, hd2]
      dsimp only [Δsq, ip]
      rw [sqErrorDist_def]
      ring
    have hpyth_v : ∀ t : ℝ,
        sqErrorDist v y - sqErrorDist v (segmentObsState x t) =
          sqErrorDist (segmentObsState x t) y + 2 * (1 - t) * (t * Δsq - ip) := by
      intro t
      have h1 : (segmentObsState x t).1 - y.1 = (v.1 - y.1) - (1 - t) • d.1 := by
        simp only [segmentObsState_def, u, v, d, Prod.fst_add, Prod.smul_fst, Prod.fst_sub,
          sub_smul, one_smul]
        abel
      have h2 : (segmentObsState x t).2 - y.2 = (v.2 - y.2) - (1 - t) • d.2 := by
        simp only [segmentObsState_def, u, v, d, Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
          sub_smul, one_smul]
        abel
      have hv1 : ⟪v.1 - y.1, d.1⟫ = ‖d.1‖ ^ 2 - ⟪y.1 - u.1, d.1⟫ := by
        have hv_eq : v.1 - y.1 = d.1 - (y.1 - u.1) := by dsimp [d]; abel
        rw [hv_eq, inner_sub_left, real_inner_self_eq_norm_sq]
      have hv2 : ⟪v.2 - y.2, d.2⟫ = ‖d.2‖ ^ 2 - ⟪y.2 - u.2, d.2⟫ := by
        have hv_eq : v.2 - y.2 = d.2 - (y.2 - u.2) := by dsimp [d]; abel
        rw [hv_eq, inner_sub_left, real_inner_self_eq_norm_sq]
      have hn1 : ‖(v.1 - y.1) - (1 - t) • d.1‖ ^ 2 =
          ‖v.1 - y.1‖ ^ 2 - 2 * (1 - t) * ⟪v.1 - y.1, d.1⟫ + (1 - t) ^ 2 * ‖d.1‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hn2 : ‖(v.2 - y.2) - (1 - t) • d.2‖ ^ 2 =
          ‖v.2 - y.2‖ ^ 2 - 2 * (1 - t) * ⟪v.2 - y.2, d.2⟫ + (1 - t) ^ 2 * ‖d.2‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [sqErrorDist_labelledState_blue_segmentObsState, sqErrorDist_def v y,
        sqErrorDist_def (segmentObsState x t) y,
        sqErrorDist_def (labelledState .rose x) (labelledState .blue x),
        h1, h2, hn1, hn2, hv1, hv2]
      have hd1 : ‖d.1‖ ^ 2 = ‖u.1 - v.1‖ ^ 2 := by
        simp only [d, Prod.fst_sub, norm_sub_rev]
      have hd2 : ‖d.2‖ ^ 2 = ‖u.2 - v.2‖ ^ 2 := by
        simp only [d, Prod.snd_sub, norm_sub_rev]
      rw [hd1, hd2]
      dsimp only [Δsq, ip]
      rw [sqErrorDist_def]
      ring
    refine ⟨lam, ⟨hlam0, hlam1⟩, ?_, ?_⟩
    · have hterm : 0 ≤ 2 * lam * (ip - lam * Δsq) := by
        rcases le_or_gt (ip / Δsq) 0 with hle0 | hgt0
        · have hlam_eq : lam = 0 := max_eq_left (le_trans (min_le_right 1 _) hle0)
          simp [hlam_eq]
        · rcases le_or_gt (ip / Δsq) 1 with hle1 | hgt1
          · have hlam_eq : lam = ip / Δsq :=
              (max_eq_right (le_min zero_le_one hgt0.le)).trans (min_eq_right hle1)
            have hip : ip - lam * Δsq = 0 := by rw [hlam_eq, div_mul_cancel₀ _ hΔ0]; ring
            simp [hip]
          · have hlam_eq : lam = 1 := by
              have : min 1 (ip / Δsq) = 1 := min_eq_left hgt1.le
              simp [lam, this]
            have hip : Δsq < ip := (one_lt_div hΔpos).mp hgt1
            rw [hlam_eq]
            linarith
      have hpos : 0 ≤ sqErrorDist u y - sqErrorDist u (segmentObsState x lam) := by
        rw [hpyth_u]
        exact add_nonneg (sqErrorDist_nonneg _ _) hterm
      linarith
    · have hterm : 0 ≤ 2 * (1 - lam) * (lam * Δsq - ip) := by
        rcases le_or_gt (ip / Δsq) 0 with hle0 | hgt0
        · have hlam_eq : lam = 0 := max_eq_left (le_trans (min_le_right 1 _) hle0)
          have hip : ip ≤ 0 := (div_nonpos_iff.mp hle0).elim
            (fun h ↦ absurd h.2 (not_le.mpr hΔpos)) (fun h ↦ h.1)
          rw [hlam_eq]
          linarith
        · rcases le_or_gt (ip / Δsq) 1 with hle1 | hgt1
          · have hlam_eq : lam = ip / Δsq :=
              (max_eq_right (le_min zero_le_one hgt0.le)).trans (min_eq_right hle1)
            have hip : lam * Δsq - ip = 0 := by rw [hlam_eq, div_mul_cancel₀ _ hΔ0]; ring
            simp [hip]
          · have hlam_eq : lam = 1 := by
              have : min 1 (ip / Δsq) = 1 := min_eq_left hgt1.le
              simp [lam, this]
            simp [hlam_eq]
      have hpos : 0 ≤ sqErrorDist v y - sqErrorDist v (segmentObsState x lam) := by
        rw [hpyth_v]
        exact add_nonneg (sqErrorDist_nonneg _ _) hterm
      linarith

/-- General lower bound on conditional squared-error distortion for an arbitrary observation point
$y \in E \times E$ in an inner product space. -/
theorem generalCondDistortion_ge (x y : E × E) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    sqErrorDist (labelledState .rose x) (labelledState .blue x) * (p * (1 - p)) ≤
      p * sqErrorDist (labelledState .rose x) y +
        (1 - p) * sqErrorDist (labelledState .blue x) y := by
  obtain ⟨lam, _, hrose, hblue⟩ := exists_segmentObsState_sqErrorDist_le x y
  have h1 := segmentCondDistortion_ge
    (sqErrorDist_nonneg (labelledState .rose x) (labelledState .blue x)) lam (p := p)
  rw [← segmentCondDistortion_eq_sqErrorDist] at h1
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hrose hp0)
    (mul_le_mul_of_nonneg_left hblue (sub_nonneg.mpr hp1)))

end InnerProductProjection

end Papers.arxiv_2301_04130
