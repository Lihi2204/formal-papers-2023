/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Ding, "f-Betas and Portfolio
   Optimization with f-Divergence induced Risk Measures", arXiv:2302.00452 (v3),
   https://arxiv.org/abs/2302.00452. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.DivergenceDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Multi-Scenario $f$-Divergence Induced Portfolio Optimization and $f$-Beta Definitions

This module formalizes Section 3 and the multi-scenario and single-path $f$-Beta definitions of
Section 4 and Section 5 of Rui Ding, *"f-Betas and Portfolio Optimization with f-Divergence induced
Risk Measures"* (`arXiv:2302.00452v3`).

## Main declarations

* `Papers.arxiv_2302_00452.portfolioReturn`, `portfolioLoss`, `expectedAssetReturn`,
  `expectedPortfolioReturn`, `expectedPortfolioLoss`: multi-scenario portfolio return and loss
  accounting over $S$ paths and $T$ periods for $I$ securities (`main_revised.tex` L213--L231).
* `Papers.arxiv_2302_00452.multiPathPerturbSet`, `multiPathNominalDist`,
  `mem_multiPathPerturbSet_iff_fDivProbBall`: exact multi-scenario perturbation ambiguity set
  $\mathcal{Q}_{\phi,\delta}$ from Theorem 1 (`L293`) and its exact measure-scaling bijection
  $w_{st} = p_s q_{st}$ onto `ProbabilityTheory.fDivProbBall (multiPathNominalDist p T) φ δ` on
  `Fin S × Fin T`.
* `Papers.arxiv_2302_00452.multiPathFDivRisk`, `multiPathFDivRisk_eq_supEnvelope`,
  `exists_isMaxOn_multiPathPerturbSet`, `convexOn_multiPathPortfolioRisk`: primal and dual
  representations, compact attainment, and convexity in portfolio weights $x$ of
  $\rho_{\phi,\delta}(l(x))$.
* `Papers.arxiv_2302_00452.fdrMinFeasible`, `IsFDRMinOptimal`, `fdrMaxFeasible`,
  `IsFDRMaxOptimal`, `isFDRMinOptimal_iff_isFDRMaxOptimal`: risk-minimization problem \eqref{fdrmin}
  and return-maximization problem \eqref{fdrmax}, together with efficient-frontier equivalence for
  $\bar{r} > 0, v > 0$ and a concrete $v = 0$ counterexample when negative-return zero-risk
  portfolios exist.
* `Papers.arxiv_2302_00452.fBeta` (\eqref{beta}, \eqref{fbeta2}), `singlePathFBeta`
  (\eqref{fbeta_3}), `hellingerHalfGen`, and `hellingerBeta` (\eqref{hbeta}).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Optimization Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_00452

/-! ### Section 3: Portfolio return, loss, and expected return accounting -/

/-- Portfolio return $r_{st}(x) = \sum_{i=1}^I r_{st}^i x^i$ on scenario $s$ at period $t$. -/
def portfolioReturn {S T I : ℕ} (r : Fin S → Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) (s : Fin S) (t : Fin T) : ℝ :=
  ∑ i : Fin I, r s t i * x.ofLp i

/-- Definitional equality for `portfolioReturn`. -/
lemma portfolioReturn_def {S T I : ℕ} (r : Fin S → Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) (s : Fin S) (t : Fin T) :
    portfolioReturn r x s t = ∑ i : Fin I, r s t i * x.ofLp i := by rfl

/-- Pointwise evaluation of `portfolioReturn`. -/
@[simp, grind =]
lemma portfolioReturn_apply {S T I : ℕ} (r : Fin S → Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) (s : Fin S) (t : Fin T) :
    portfolioReturn r x s t = ∑ i : Fin I, r s t i * x.ofLp i := by rfl

/-- Individual asset loss $l_{st}^i = -r_{st}^i$. -/
def assetLoss {S T I : ℕ} (r : Fin S → Fin T → Fin I → ℝ)
    (s : Fin S) (t : Fin T) (i : Fin I) : ℝ :=
  -r s t i

/-- Pointwise evaluation of `assetLoss`. -/
@[simp, grind =]
lemma assetLoss_apply {S T I : ℕ} (r : Fin S → Fin T → Fin I → ℝ)
    (s : Fin S) (t : Fin T) (i : Fin I) :
    assetLoss r s t i = -r s t i := by rfl

/-- Portfolio loss $l_{st}(x) = -r_{st}(x) = \sum_{i=1}^I l_{st}^i x^i$ on scenario $s$ at period
$t$. -/
def portfolioLoss {S T I : ℕ} (r : Fin S → Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) (s : Fin S) (t : Fin T) : ℝ :=
  -portfolioReturn r x s t

/-- Definitional equality for `portfolioLoss`. -/
lemma portfolioLoss_def {S T I : ℕ} (r : Fin S → Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) (s : Fin S) (t : Fin T) :
    portfolioLoss r x s t = -portfolioReturn r x s t := by rfl

/-- Portfolio loss expands as $\sum_i l_{st}^i x^i$. -/
theorem portfolioLoss_eq_sum_assetLoss {S T I : ℕ} (r : Fin S → Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) (s : Fin S) (t : Fin T) :
    portfolioLoss r x s t = ∑ i : Fin I, assetLoss r s t i * x.ofLp i := by
  simp [portfolioLoss_def, portfolioReturn_apply, ← Finset.sum_neg_distrib]

/-- Linearity of `portfolioReturn` in portfolio weights `x`. -/
lemma portfolioReturn_zero {S T I : ℕ} (r : Fin S → Fin T → Fin I → ℝ) (s : Fin S) (t : Fin T) :
    portfolioReturn r 0 s t = 0 := by
  simp [portfolioReturn_apply]

/-- Linearity of `portfolioLoss` at zero weights. -/
@[simp]
lemma portfolioLoss_zero {S T I : ℕ} (r : Fin S → Fin T → Fin I → ℝ) (s : Fin S) (t : Fin T) :
    portfolioLoss r 0 s t = 0 := by
  simp [portfolioLoss_def]

/-- Additivity of `portfolioReturn` in portfolio weights. -/
lemma portfolioReturn_add {S T I : ℕ} (r : Fin S → Fin T → Fin I → ℝ)
    (x y : EuclideanSpace ℝ (Fin I)) (s : Fin S) (t : Fin T) :
    portfolioReturn r (x + y) s t = portfolioReturn r x s t + portfolioReturn r y s t := by
  simp only [portfolioReturn_apply, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `portfolioReturn` in portfolio weights. -/
lemma portfolioReturn_smul {S T I : ℕ} (r : Fin S → Fin T → Fin I → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin I)) (s : Fin S) (t : Fin T) :
    portfolioReturn r (c • x) s t = c * portfolioReturn r x s t := by
  simp only [portfolioReturn_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Additivity of `portfolioLoss` in portfolio weights. -/
lemma portfolioLoss_add {S T I : ℕ} (r : Fin S → Fin T → Fin I → ℝ)
    (x y : EuclideanSpace ℝ (Fin I)) (s : Fin S) (t : Fin T) :
    portfolioLoss r (x + y) s t = portfolioLoss r x s t + portfolioLoss r y s t := by
  simp only [portfolioLoss_def, portfolioReturn_add]; ring

/-- Scalar homogeneity of `portfolioLoss` in portfolio weights. -/
lemma portfolioLoss_smul {S T I : ℕ} (r : Fin S → Fin T → Fin I → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin I)) (s : Fin S) (t : Fin T) :
    portfolioLoss r (c • x) s t = c * portfolioLoss r x s t := by
  simp only [portfolioLoss_def, portfolioReturn_smul]; ring

/-- Expected return $\frac{1}{T}\sum_{s=1}^S p_s \sum_{t=1}^T r_{st}^i$ of asset $i$ across
scenarios and periods. -/
noncomputable def expectedAssetReturn {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (i : Fin I) : ℝ :=
  (T : ℝ)⁻¹ * ∑ s : Fin S, p s * ∑ t : Fin T, r s t i

/-- Definitional equality for `expectedAssetReturn`. -/
lemma expectedAssetReturn_def {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (i : Fin I) :
    expectedAssetReturn p r i = (T : ℝ)⁻¹ * ∑ s : Fin S, p s * ∑ t : Fin T, r s t i := by rfl

/-- Expected return $\frac{1}{T}\sum_{s=1}^S p_s \sum_{t=1}^T r_{st}(x)$ of portfolio $x$. -/
noncomputable def expectedPortfolioReturn {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (x : EuclideanSpace ℝ (Fin I)) : ℝ :=
  (T : ℝ)⁻¹ * ∑ s : Fin S, p s * ∑ t : Fin T, portfolioReturn r x s t

/-- Definitional equality for `expectedPortfolioReturn`. -/
lemma expectedPortfolioReturn_def {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (x : EuclideanSpace ℝ (Fin I)) :
    expectedPortfolioReturn p r x =
      (T : ℝ)⁻¹ * ∑ s : Fin S, p s * ∑ t : Fin T, portfolioReturn r x s t := by rfl

/-- Expected loss $\frac{1}{T}\sum_{s=1}^S p_s \sum_{t=1}^T l_{st}(x) = -\mathrm{E}[r(x)]$ of
portfolio $x$. -/
noncomputable def expectedPortfolioLoss {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (x : EuclideanSpace ℝ (Fin I)) : ℝ :=
  (T : ℝ)⁻¹ * ∑ s : Fin S, p s * ∑ t : Fin T, portfolioLoss r x s t

/-- `expectedPortfolioLoss` is the negation of `expectedPortfolioReturn`. -/
@[simp]
theorem expectedPortfolioLoss_eq_neg_return {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (x : EuclideanSpace ℝ (Fin I)) :
    expectedPortfolioLoss p r x = -expectedPortfolioReturn p r x := by
  simp only [expectedPortfolioLoss, expectedPortfolioReturn_def, portfolioLoss_def,
    Finset.sum_neg_distrib, mul_neg]

/-- `expectedPortfolioReturn` is the Euclidean inner product of `expectedAssetReturn` with `x`. -/
theorem expectedPortfolioReturn_eq_sum_mul {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (x : EuclideanSpace ℝ (Fin I)) :
    expectedPortfolioReturn p r x = ∑ i : Fin I, expectedAssetReturn p r i * x.ofLp i := by
  simp only [expectedPortfolioReturn_def, expectedAssetReturn_def, portfolioReturn_apply]
  calc (T : ℝ)⁻¹ * ∑ s : Fin S, p s * ∑ t : Fin T, ∑ i : Fin I, r s t i * x.ofLp i
      = ∑ s : Fin S, ∑ t : Fin T, ∑ i : Fin I, (T : ℝ)⁻¹ * (p s * r s t i) * x.ofLp i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin I, ∑ s : Fin S, ∑ t : Fin T, (T : ℝ)⁻¹ * (p s * r s t i) * x.ofLp i := by
        calc ∑ s : Fin S, ∑ t : Fin T, ∑ i : Fin I, (T : ℝ)⁻¹ * (p s * r s t i) * x.ofLp i
            = ∑ s : Fin S, ∑ i : Fin I, ∑ t : Fin T, (T : ℝ)⁻¹ * (p s * r s t i) * x.ofLp i :=
              Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
          _ = ∑ i : Fin I, ∑ s : Fin S, ∑ t : Fin T, (T : ℝ)⁻¹ * (p s * r s t i) * x.ofLp i :=
              Finset.sum_comm
    _ = ∑ i : Fin I, ((T : ℝ)⁻¹ * ∑ s : Fin S, p s * ∑ t : Fin T, r s t i) * x.ofLp i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]

/-- `expectedPortfolioReturn` vanishes at `0`. -/
@[simp]
lemma expectedPortfolioReturn_zero {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) : expectedPortfolioReturn p r 0 = 0 := by
  simp [expectedPortfolioReturn_eq_sum_mul]

/-- Additivity of `expectedPortfolioReturn`. -/
lemma expectedPortfolioReturn_add {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (x y : EuclideanSpace ℝ (Fin I)) :
    expectedPortfolioReturn p r (x + y) =
      expectedPortfolioReturn p r x + expectedPortfolioReturn p r y := by
  simp only [expectedPortfolioReturn_eq_sum_mul, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `expectedPortfolioReturn`. -/
lemma expectedPortfolioReturn_smul {S T I : ℕ} (p : Fin S → ℝ)
    (r : Fin S → Fin T → Fin I → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin I)) :
    expectedPortfolioReturn p r (c • x) = c * expectedPortfolioReturn p r x := by
  simp only [expectedPortfolioReturn_eq_sum_mul, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Multi-scenario perturbation set $\mathcal{Q}_{\phi,\delta}$ and product nominal measure -/

/-- Product nominal probability distribution $(s, t) \mapsto p_s / T$ on `Fin S × Fin T`
representing scenario weights $p_s$ combined with empirical uniform period weights $\bar{p}_t =
1/T$. -/
noncomputable def multiPathNominalDist {S : ℕ} (p : Fin S → ℝ) (T : ℕ) :
    Fin S × Fin T → ℝ :=
  fun st ↦ p st.1 * (T : ℝ)⁻¹

/-- Coordinate evaluation of `multiPathNominalDist`. -/
@[simp, grind =]
lemma multiPathNominalDist_apply {S : ℕ} (p : Fin S → ℝ) (T : ℕ) (st : Fin S × Fin T) :
    multiPathNominalDist p T st = p st.1 * (T : ℝ)⁻¹ := by rfl

/-- `multiPathNominalDist p T` is a probability distribution on `Fin S × Fin T` whenever `p` is a
probability distribution and `0 < T`. -/
theorem isProbDist_multiPathNominalDist {S T : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) : IsProbDist (multiPathNominalDist p T) := by
  rw [isProbDist_iff]
  refine ⟨fun st ↦ mul_nonneg (hp.nonneg st.1) (by positivity), ?_⟩
  rw [Fintype.sum_prod_type]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hinner (s : Fin S) : ∑ _t : Fin T, multiPathNominalDist p T (s, _t) = p s := by
    simp only [multiPathNominalDist_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hT_ne]
  simp_rw [hinner]
  exact hp.sum_eq_one

/-- Multi-scenario feasible perturbation set $\mathcal{Q}_{\phi,\delta}$: nonnegative
scenario-period weights $q : \mathrm{Fin}\,S \to \mathrm{Fin}\,T \to \mathbb{R}$ (with $q_{st} = 0$
on null scenarios $p_s = 0$ so the joint measure $w_{st} = p_s q_{st}$ is normalized) satisfying
$\sum_{s,t} p_s q_{st} = 1$ and
$\sum_{s : p_s \ne 0} p_s \frac{1}{T}\sum_t \phi(T q_{st}) \le \delta$. -/
def multiPathPerturbSet {S T : ℕ} (p : Fin S → ℝ) (φ : ℝ → EReal) (δ : ℝ) :
    Set (Fin S → Fin T → ℝ) :=
  {q | (∀ s t, 0 ≤ q s t) ∧
    (∀ s t, p s = 0 → q s t = 0) ∧
    (∑ s : Fin S, ∑ t : Fin T, p s * q s t = 1) ∧
    (∑ s : Fin S, if p s = 0 then (0 : EReal)
      else (p s : EReal) * discreteFDiv φ (q s) (uniformDist (Fin T))) ≤ (δ : EReal)}

/-- Membership characterization for `multiPathPerturbSet`. -/
@[simp, grind =]
lemma mem_multiPathPerturbSet_iff {S T : ℕ} {p : Fin S → ℝ} {φ : ℝ → EReal} {δ : ℝ}
    {q : Fin S → Fin T → ℝ} :
    q ∈ multiPathPerturbSet p φ δ ↔
      (∀ s t, 0 ≤ q s t) ∧
      (∀ s t, p s = 0 → q s t = 0) ∧
      (∑ s : Fin S, ∑ t : Fin T, p s * q s t = 1) ∧
      (∑ s : Fin S, if p s = 0 then (0 : EReal)
        else (p s : EReal) * discreteFDiv φ (q s) (uniformDist (Fin T))) ≤ (δ : EReal) := by
  rfl

/-- Joint probability vector $w_{st} = p_s q_{st}$ on `Fin S × Fin T` induced by a multi-scenario
perturbation `q`. -/
def toJointDist {S T : ℕ} (p : Fin S → ℝ) (q : Fin S → Fin T → ℝ) : Fin S × Fin T → ℝ :=
  fun st ↦ p st.1 * q st.1 st.2

/-- Inverse recovery of scenario-period perturbation $q_{st} = w_{st} / p_s$ (`0` if $p_s = 0$)
from a joint distribution $w$ on `Fin S × Fin T`. -/
noncomputable def ofJointDist {S T : ℕ} (p : Fin S → ℝ) (w : Fin S × Fin T → ℝ) :
    Fin S → Fin T → ℝ :=
  fun s t ↦ if p s = 0 then 0 else w (s, t) / p s

@[simp]
lemma toJointDist_ofJointDist {S T : ℕ} {p : Fin S → ℝ} {w : Fin S × Fin T → ℝ}
    (hac : ∀ st : Fin S × Fin T, multiPathNominalDist p T st = 0 → w st = 0) :
    toJointDist p (ofJointDist p w) = w := by
  ext ⟨s, t⟩
  simp only [toJointDist, ofJointDist]
  by_cases hp0 : p s = 0
  · simp only [hp0, ↓reduceIte, zero_mul]
    exact (hac (s, t) (by simp [hp0])).symm
  · simp only [hp0, ↓reduceIte]
    exact mul_div_cancel₀ _ hp0

@[simp]
lemma ofJointDist_toJointDist {S T : ℕ} {p : Fin S → ℝ} {q : Fin S → Fin T → ℝ}
    (hac : ∀ s t, p s = 0 → q s t = 0) :
    ofJointDist p (toJointDist p q) = q := by
  ext s t
  simp only [ofJointDist, toJointDist]
  by_cases hp0 : p s = 0
  · simp [hp0, hac s t hp0]
  · simp only [hp0, ↓reduceIte]
    exact mul_div_cancel_left₀ (q s t) hp0

private lemma coe_mul_finset_sum_of_pos {ι : Type*} (s : Finset ι) {c : ℝ} (hc : 0 < c)
    (f : ι → EReal) :
    (c : EReal) * (∑ i ∈ s, f i) = ∑ i ∈ s, (c : EReal) * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
    rw [Finset.sum_insert hau, Finset.sum_insert hau,
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc.le) (EReal.coe_ne_top c), ih]

/-- **Exact Algebraic Identification of Multi-Path Perturbation Balls**: for any scenario
distribution `p`, `0 < T`, and generator `φ`, a multi-scenario weight family `q` with `q_{st} = 0`
on null scenarios belongs to `multiPathPerturbSet p φ δ` if and only if its joint distribution
`toJointDist p q` belongs to `fDivProbBall (multiPathNominalDist p T) φ δ`. -/
theorem mem_multiPathPerturbSet_iff_fDivProbBall {S T : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) (φ : ℝ → EReal) {δ : ℝ} {q : Fin S → Fin T → ℝ} :
    q ∈ multiPathPerturbSet p φ δ ↔
      (∀ s t, p s = 0 → q s t = 0) ∧
        toJointDist p q ∈ fDivProbBall (multiPathNominalDist p T) φ δ := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hunif_pos : ∀ t : Fin T, 0 < uniformDist (Fin T) t := fun _ ↦ by
    rw [uniformDist_apply, Fintype.card_fin]
    positivity
  have hdiv_eq (hq_ac : ∀ s t, p s = 0 → q s t = 0) :
      (∑ s : Fin S, if p s = 0 then (0 : EReal)
        else (p s : EReal) * discreteFDiv φ (q s) (uniformDist (Fin T))) =
      discreteFDiv φ (toJointDist p q) (multiPathNominalDist p T) := by
    have hj_ac :
        ∀ st : Fin S × Fin T, multiPathNominalDist p T st = 0 → toJointDist p q st = 0 := by
      intro ⟨s, t⟩ h0
      simp only [multiPathNominalDist_apply, mul_eq_zero, inv_eq_zero, hT_ne, or_false] at h0
      simp [toJointDist, h0]
    rw [discreteFDiv_of_ac φ hj_ac, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hp0 : p s = 0
    · simp [hp0, multiPathNominalDist_apply]
    · have hp_pos : 0 < p s := lt_of_le_of_ne (hp.nonneg s) (Ne.symm hp0)
      have hnom_ne (t : Fin T) : multiPathNominalDist p T (s, t) ≠ 0 := by
        simp [multiPathNominalDist_apply, hp0, hT_ne]
      simp only [hp0, ↓reduceIte, discreteFDiv_of_pos φ (q s) hunif_pos]
      rw [coe_mul_finset_sum_of_pos Finset.univ hp_pos]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [ite_eq_right (hnom_ne t)]
      simp only [uniformDist_apply, Fintype.card_fin, multiPathNominalDist_apply,
        toJointDist, ← mul_assoc, ← EReal.coe_mul]
      have h1 : p s * (T : ℝ)⁻¹ = p s * (T : ℝ)⁻¹ := rfl
      have h2 : q s t / (T : ℝ)⁻¹ = p s * q s t / (p s * (T : ℝ)⁻¹) := by
        field_simp [hp0, hT_ne]
      rw [h2]
  simp only [multiPathPerturbSet, Set.mem_ofPred_eq, mem_fDivProbBall_iff]
  refine ⟨fun ⟨hq_nn, hq_ac, hq_sum, hq_div⟩ ↦ ⟨hq_ac, ?_, ?_, ?_⟩,
    fun ⟨hq_ac, hw_prob, _, hw_div⟩ ↦ ⟨fun s t ↦ ?_, hq_ac, ?_, ?_⟩⟩
  · rw [isProbDist_iff, Fintype.sum_prod_type]
    exact ⟨fun st ↦ mul_nonneg (hp.nonneg st.1) (hq_nn st.1 st.2), hq_sum⟩
  · intro ⟨s, t⟩ h0
    simp only [multiPathNominalDist_apply, mul_eq_zero, inv_eq_zero, hT_ne, or_false] at h0
    simp [toJointDist, h0]
  · rwa [← hdiv_eq hq_ac]
  · by_cases hp0 : p s = 0
    · simp [hq_ac s t hp0]
    · have hp_pos : 0 < p s := lt_of_le_of_ne (hp.nonneg s) (Ne.symm hp0)
      exact nonneg_of_mul_nonneg_right (hw_prob.nonneg (s, t)) hp_pos
  · simpa only [Fintype.sum_prod_type, toJointDist] using hw_prob.sum_eq_one
  · rwa [hdiv_eq hq_ac]

/-- Nonemptiness of `multiPathPerturbSet p φ δ` at the uniform per-period perturbation
`q s t = (if p s = 0 then 0 else T⁻¹)`. -/
theorem nonempty_multiPathPerturbSet {S T : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p) (hT : 0 < T)
    {φ : ℝ → EReal} (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    (multiPathPerturbSet (T := T) p φ δ).Nonempty := by
  have hnom := isProbDist_multiPathNominalDist hp hT
  have hw := mem_fDivProbBall_self hnom h1 hδ
  refine ⟨ofJointDist p (multiPathNominalDist p T), ?_⟩
  rw [mem_multiPathPerturbSet_iff_fDivProbBall hp hT φ]
  refine ⟨fun s t hp0 ↦ by simp [ofJointDist, hp0], ?_⟩
  rwa [toJointDist_ofJointDist (fun _ h ↦ h)]

/-- Convexity of `multiPathPerturbSet p φ δ`. -/
theorem convex_multiPathPerturbSet {S T : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p) (hT : 0 < T)
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hbot : ∀ z, φ z ≠ ⊥) (δ : ℝ) :
    Convex ℝ (multiPathPerturbSet (T := T) p φ δ) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rw [mem_multiPathPerturbSet_iff_fDivProbBall hp hT φ] at hq₁ hq₂ ⊢
  refine ⟨fun s t hp0 ↦ by simp [hq₁.1 s t hp0, hq₂.1 s t hp0], ?_⟩
  have hlin : toJointDist p (a • q₁ + b • q₂) = a • toJointDist p q₁ + b • toJointDist p q₂ := by
    ext ⟨s, t⟩; simp [toJointDist]; ring
  rw [hlin]
  exact convex_fDivProbBall (isProbDist_multiPathNominalDist hp hT) hconv hbot δ
    hq₁.2 hq₂.2 ha hb hab

/-- Compactness of `multiPathPerturbSet p φ δ` as the continuous image of the compact simplex ball
`fDivProbBall (multiPathNominalDist p T) φ δ` under `ofJointDist p`. -/
theorem isCompact_multiPathPerturbSet {S T : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p) (hT : 0 < T)
    {φ : ℝ → EReal} (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥) (δ : ℝ) :
    IsCompact (multiPathPerturbSet (T := T) p φ δ) := by
  have hcomp := isCompact_fDivProbBall (isProbDist_multiPathNominalDist hp hT) hlsc hbot δ
  have hcont : Continuous (ofJointDist p : (Fin S × Fin T → ℝ) → Fin S → Fin T → ℝ) := by
    refine continuous_pi fun s ↦ continuous_pi fun t ↦ ?_
    by_cases hp0 : p s = 0
    · simp only [ofJointDist, hp0, ↓reduceIte]; exact continuous_const
    · simp only [ofJointDist, hp0, ↓reduceIte]; fun_prop
  have himg : ofJointDist p '' fDivProbBall (multiPathNominalDist p T) φ δ =
      multiPathPerturbSet p φ δ := by
    ext q
    simp only [Set.mem_image]
    refine ⟨?_, fun hq ↦ ?_⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_fDivProbBall_iff] at hw
      rw [mem_multiPathPerturbSet_iff_fDivProbBall hp hT φ]
      exact ⟨fun s t hp0 ↦ by simp [ofJointDist, hp0],
        by rw [toJointDist_ofJointDist hw.2.1, mem_fDivProbBall_iff]; exact hw⟩
    · rw [mem_multiPathPerturbSet_iff_fDivProbBall hp hT φ] at hq
      exact ⟨toJointDist p q, hq.2, ofJointDist_toJointDist hq.1⟩
  rw [← himg]
  exact hcomp.image hcont

/-! ### Multi-scenario $f$-divergence induced risk measure and portfolio problems -/

/-- Multi-scenario $f$-divergence induced risk $\rho_{\phi,\delta}(L)$ of a scenario-period loss
array $L : \mathrm{Fin}\,S \to \mathrm{Fin}\,T \to \mathbb{R}$, defined on the canonical finite
probability measure `(isProbDist_multiPathNominalDist hp hT).toPMF.toMeasure`. -/
noncomputable def multiPathFDivRisk {S T : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p) (hT : 0 < T)
    (φ : ℝ → EReal) (δ : ℝ) (L : Fin S → Fin T → ℝ) : ℝ :=
  (fDivRisk (isProbDist_multiPathNominalDist hp hT).toPMF.toMeasure φ δ
    (fun st : Fin S × Fin T ↦ L st.1 st.2)).toReal

/-- Definitional equality for `multiPathFDivRisk`. -/
lemma multiPathFDivRisk_def {S T : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p) (hT : 0 < T)
    (φ : ℝ → EReal) (δ : ℝ) (L : Fin S → Fin T → ℝ) :
    multiPathFDivRisk hp hT φ δ L =
      (fDivRisk (isProbDist_multiPathNominalDist hp hT).toPMF.toMeasure φ δ
        (fun st : Fin S × Fin T ↦ L st.1 st.2)).toReal := by rfl

/-- Dual `supEnvelope` representation of `multiPathFDivRisk` over `multiPathPerturbSet p φ δ`:
$\rho_{\phi,\delta}(L) = \sup_{q \in \mathcal{Q}_{\phi,\delta}} \sum_{s,t} p_s q_{st} L_{st}$. -/
theorem multiPathFDivRisk_eq_supEnvelope {S T : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p) (hT : 0 < T)
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (L : Fin S → Fin T → ℝ) :
    multiPathFDivRisk hp hT φ δ L =
      supEnvelope (multiPathPerturbSet p φ δ)
        (fun q (_ : Unit) ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * L s t) () := by
  unfold multiPathFDivRisk
  rw [fDivRisk_toMeasure_eq_supEnvelope (isProbDist_multiPathNominalDist hp hT)
    hconv hlsc hbot hneg h1 hδ]
  simp only [supEnvelope_def]
  congr 1
  ext val
  simp only [Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_fDivProbBall_iff] at hw
    refine ⟨ofJointDist p w, ?_, ?_⟩
    · rw [mem_multiPathPerturbSet_iff_fDivProbBall hp hT φ]
      exact ⟨fun s t hp0 ↦ by simp [ofJointDist, hp0],
        by rw [toJointDist_ofJointDist hw.2.1, mem_fDivProbBall_iff]; exact hw⟩
    · have hj := toJointDist_ofJointDist hw.2.1
      calc ∑ s : Fin S, ∑ t : Fin T, p s * ofJointDist p w s t * L s t
          = ∑ st : Fin S × Fin T, toJointDist p (ofJointDist p w) st * L st.1 st.2 := by
            rw [Fintype.sum_prod_type]; rfl
        _ = ∑ st : Fin S × Fin T, w st * L st.1 st.2 := by rw [hj]
  · rintro ⟨q, hq, rfl⟩
    rw [mem_multiPathPerturbSet_iff_fDivProbBall hp hT φ] at hq
    refine ⟨toJointDist p q, hq.2, ?_⟩
    rw [Fintype.sum_prod_type]; rfl

/-- Attainment of `multiPathFDivRisk` at an optimal perturbation $q^\star \in
\mathcal{Q}_{\phi,\delta}$. -/
theorem exists_isMaxOn_multiPathPerturbSet {S T : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (L : Fin S → Fin T → ℝ) :
    ∃ qStar ∈ multiPathPerturbSet p φ δ,
      IsMaxOn (fun q : Fin S → Fin T → ℝ ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * L s t)
        (multiPathPerturbSet p φ δ) qStar ∧
      multiPathFDivRisk hp hT φ δ L = ∑ s : Fin S, ∑ t : Fin T, p s * qStar s t * L s t := by
  have hne := nonempty_multiPathPerturbSet (T := T) hp hT h1 hδ
  have hcomp := isCompact_multiPathPerturbSet (T := T) hp hT hlsc hbot δ
  have hcont : ContinuousOn
      (fun q : Fin S → Fin T → ℝ ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * L s t)
      (multiPathPerturbSet p φ δ) :=
    (by fun_prop : Continuous
      (fun q : Fin S → Fin T → ℝ ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * L s t)).continuousOn
  obtain ⟨qStar, hqStar, heq⟩ := exists_mem_supEnvelope_eq hne hcomp
    (Φ := fun q (_ : Unit) ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * L s t) (x := ()) hcont
  have hact : qStar ∈ activeSupSet (multiPathPerturbSet p φ δ)
      (fun q (_ : Unit) ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * L s t) () :=
    mem_activeSupSet_iff.mpr ⟨hqStar, heq⟩
  refine ⟨qStar, hqStar, ((mem_activeSupSet_iff_isMaxOn hne hcomp hcont).mp hact).2, ?_⟩
  rw [multiPathFDivRisk_eq_supEnvelope hp hT hconv hlsc hbot hneg h1 hδ L, ← heq]

/-- Portfolio risk objective $x \mapsto \rho_{\phi,\delta}(l(x))$ on `EuclideanSpace ℝ (Fin I)`. -/
noncomputable def multiPathPortfolioRisk {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) (φ : ℝ → EReal) (δ : ℝ) (r : Fin S → Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) : ℝ :=
  multiPathFDivRisk hp hT φ δ (portfolioLoss r x)

/-- Definitional equality for `multiPathPortfolioRisk`. -/
lemma multiPathPortfolioRisk_def {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) (φ : ℝ → EReal) (δ : ℝ) (r : Fin S → Fin T → Fin I → ℝ)
    (x : EuclideanSpace ℝ (Fin I)) :
    multiPathPortfolioRisk hp hT φ δ r x = multiPathFDivRisk hp hT φ δ (portfolioLoss r x) := by
  rfl

/-- `multiPathPortfolioRisk` as `Optimization.supEnvelope` of linear portfolio-loss functionals over
`multiPathPerturbSet p φ δ`. -/
theorem multiPathPortfolioRisk_eq_supEnvelope {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin S → Fin T → Fin I → ℝ) (x : EuclideanSpace ℝ (Fin I)) :
    multiPathPortfolioRisk hp hT φ δ r x =
      supEnvelope (multiPathPerturbSet p φ δ)
        (fun q y ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r y s t) x := by
  unfold multiPathPortfolioRisk
  rw [multiPathFDivRisk_eq_supEnvelope hp hT hconv hlsc hbot hneg h1 hδ (portfolioLoss r x)]
  simp only [supEnvelope_def]

/-- Positive homogeneity of `multiPathPortfolioRisk` for `0 ≤ c`. -/
theorem multiPathPortfolioRisk_smul_of_nonneg {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin S → Fin T → Fin I → ℝ) {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin I)) :
    multiPathPortfolioRisk hp hT φ δ r (c • x) = c * multiPathPortfolioRisk hp hT φ δ r x := by
  obtain ⟨q₁, hq₁, hmax₁, heq₁⟩ := exists_isMaxOn_multiPathPerturbSet hp hT hconv hlsc hbot hneg h1
    hδ (portfolioLoss r (c • x))
  obtain ⟨q₂, hq₂, hmax₂, heq₂⟩ := exists_isMaxOn_multiPathPerturbSet hp hT hconv hlsc hbot hneg h1
    hδ (portfolioLoss r x)
  change multiPathFDivRisk hp hT φ δ (portfolioLoss r (c • x)) =
    c * multiPathFDivRisk hp hT φ δ (portfolioLoss r x)
  rw [heq₁, heq₂]
  have hscale (q : Fin S → Fin T → ℝ) :
      (∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r (c • x) s t) =
      c * ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r x s t := by
    simp only [portfolioLoss_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  refine le_antisymm ?_ ?_
  · rw [hscale q₁]
    exact mul_le_mul_of_nonneg_left (hmax₂ hq₁) hc
  · rw [← hscale q₂]
    exact hmax₁ hq₂

/-- `multiPathPortfolioRisk` vanishes at the zero portfolio `0`. -/
@[simp]
theorem multiPathPortfolioRisk_zero {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin S → Fin T → Fin I → ℝ) :
    multiPathPortfolioRisk hp hT φ δ r 0 = 0 := by
  simpa using multiPathPortfolioRisk_smul_of_nonneg hp hT hconv hlsc hbot hneg h1 hδ r le_rfl
    (0 : EuclideanSpace ℝ (Fin I))

/-- Convexity of `multiPathPortfolioRisk` on `EuclideanSpace ℝ (Fin I)`. -/
theorem convexOn_multiPathPortfolioRisk {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin S → Fin T → Fin I → ℝ) :
    ConvexOn ℝ Set.univ (multiPathPortfolioRisk hp hT φ δ r) := by
  have heq : multiPathPortfolioRisk hp hT φ δ r =
      supEnvelope (multiPathPerturbSet p φ δ)
        (fun q y ↦ ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r y s t) :=
    funext (multiPathPortfolioRisk_eq_supEnvelope hp hT hconv hlsc hbot hneg h1 hδ r)
  rw [heq]
  refine convexOn_supEnvelope convex_univ (nonempty_multiPathPerturbSet (T := T) hp hT h1 hδ)
    (isCompact_multiPathPerturbSet (T := T) hp hT hlsc hbot δ) (fun q _ ↦ ?_) (fun x _ ↦ ?_)
  · refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by
      rw [portfolioLoss_add, portfolioLoss_smul, portfolioLoss_smul]; ring
  · exact (by fun_prop : Continuous
      (fun q : Fin S → Fin T → ℝ ↦
        ∑ s : Fin S, ∑ t : Fin T, p s * q s t * portfolioLoss r x s t)).continuousOn

/-- Feasible set $\{x : \frac{1}{T}\sum_s p_s \sum_t l_{st}(x) \le -\bar{r}\}$ of the portfolio
risk-minimization problem. -/
def fdrMinFeasible {S T I : ℕ} (p : Fin S → ℝ) (r : Fin S → Fin T → Fin I → ℝ) (rBar : ℝ) :
    Set (EuclideanSpace ℝ (Fin I)) :=
  {x | expectedPortfolioLoss p r x ≤ -rBar}

/-- Membership characterization for `fdrMinFeasible` via `expectedPortfolioReturn ≥ rBar`. -/
@[simp, grind =]
lemma mem_fdrMinFeasible_iff {S T I : ℕ} {p : Fin S → ℝ} {r : Fin S → Fin T → Fin I → ℝ}
    {rBar : ℝ} {x : EuclideanSpace ℝ (Fin I)} :
    x ∈ fdrMinFeasible p r rBar ↔ rBar ≤ expectedPortfolioReturn p r x := by
  simp [fdrMinFeasible, expectedPortfolioLoss_eq_neg_return]

/-- Optimality predicate for the $\rho_{\phi,\delta}$ portfolio risk-minimization problem. -/
def IsFDRMinOptimal {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p) (hT : 0 < T)
    (φ : ℝ → EReal) (δ : ℝ) (r : Fin S → Fin T → Fin I → ℝ) (rBar : ℝ)
    (xStar : EuclideanSpace ℝ (Fin I)) : Prop :=
  xStar ∈ fdrMinFeasible p r rBar ∧
    IsMinOn (multiPathPortfolioRisk hp hT φ δ r) (fdrMinFeasible p r rBar) xStar

/-- Unfolding equivalence for `IsFDRMinOptimal`. -/
@[simp, grind =]
lemma isFDRMinOptimal_iff {S T I : ℕ} {p : Fin S → ℝ} {hp : IsProbDist p} {hT : 0 < T}
    {φ : ℝ → EReal} {δ : ℝ} {r : Fin S → Fin T → Fin I → ℝ} {rBar : ℝ}
    {xStar : EuclideanSpace ℝ (Fin I)} :
    IsFDRMinOptimal hp hT φ δ r rBar xStar ↔
      xStar ∈ fdrMinFeasible p r rBar ∧
        IsMinOn (multiPathPortfolioRisk hp hT φ δ r) (fdrMinFeasible p r rBar) xStar := by rfl

/-- Feasible set $\{x : \rho_{\phi,\delta}(l(x)) \le v\}$ of the portfolio return-maximization
problem. -/
def fdrMaxFeasible {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p) (hT : 0 < T)
    (φ : ℝ → EReal) (δ : ℝ) (r : Fin S → Fin T → Fin I → ℝ) (v : ℝ) :
    Set (EuclideanSpace ℝ (Fin I)) :=
  {x | multiPathPortfolioRisk hp hT φ δ r x ≤ v}

/-- Membership characterization for `fdrMaxFeasible`. -/
@[simp, grind =]
lemma mem_fdrMaxFeasible_iff {S T I : ℕ} {p : Fin S → ℝ} {hp : IsProbDist p} {hT : 0 < T}
    {φ : ℝ → EReal} {δ : ℝ} {r : Fin S → Fin T → Fin I → ℝ} {v : ℝ}
    {x : EuclideanSpace ℝ (Fin I)} :
    x ∈ fdrMaxFeasible hp hT φ δ r v ↔ multiPathPortfolioRisk hp hT φ δ r x ≤ v := by rfl

/-- Optimality predicate for the $\rho_{\phi,\delta}$ portfolio return-maximization problem
($\max_x -\frac{1}{T}\sum_s p_s \sum_t l_{st}(x)$ subject to $\rho_{\phi,\delta}(l(x)) \le v$). -/
def IsFDRMaxOptimal {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p) (hT : 0 < T)
    (φ : ℝ → EReal) (δ : ℝ) (r : Fin S → Fin T → Fin I → ℝ) (v : ℝ)
    (xStar : EuclideanSpace ℝ (Fin I)) : Prop :=
  xStar ∈ fdrMaxFeasible hp hT φ δ r v ∧
    IsMaxOn (fun x ↦ -expectedPortfolioLoss p r x) (fdrMaxFeasible hp hT φ δ r v) xStar

/-- Unfolding equivalence for `IsFDRMaxOptimal`. -/
@[simp, grind =]
lemma isFDRMaxOptimal_iff {S T I : ℕ} {p : Fin S → ℝ} {hp : IsProbDist p} {hT : 0 < T}
    {φ : ℝ → EReal} {δ : ℝ} {r : Fin S → Fin T → Fin I → ℝ} {v : ℝ}
    {xStar : EuclideanSpace ℝ (Fin I)} :
    IsFDRMaxOptimal hp hT φ δ r v xStar ↔
      xStar ∈ fdrMaxFeasible hp hT φ δ r v ∧
        IsMaxOn (fun x ↦ -expectedPortfolioLoss p r x) (fdrMaxFeasible hp hT φ δ r v) xStar := by
  rfl

/-- **Efficient Frontier Equivalence**: when target return $\bar{r} > 0$ and risk budget $v > 0$
satisfy $v = \rho_{\phi,\delta}(l(x^\star))$ and $\bar{r} = \mathrm{E}[r(x^\star)]$, $x^\star$
solves the risk-minimization problem at $\bar{r}$ if and only if $x^\star$ solves the
return-maximization problem at $v$. -/
theorem isFDRMinOptimal_iff_isFDRMaxOptimal {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p)
    (hT : 0 < T) {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (r : Fin S → Fin T → Fin I → ℝ) {rBar v : ℝ} (hrBar : 0 < rBar) (hv : 0 < v)
    {xStar : EuclideanSpace ℝ (Fin I)}
    (hret : expectedPortfolioReturn p r xStar = rBar)
    (hrisk : multiPathPortfolioRisk hp hT φ δ r xStar = v) :
    IsFDRMinOptimal hp hT φ δ r rBar xStar ↔ IsFDRMaxOptimal hp hT φ δ r v xStar := by
  refine ⟨fun ⟨_, hmin⟩ ↦ ⟨by simp [hrisk], fun x hx ↦ ?_⟩,
    fun ⟨_, hmax⟩ ↦ ⟨by simp [hret], fun x hx ↦ ?_⟩⟩
  · change -expectedPortfolioLoss p r x ≤ -expectedPortfolioLoss p r xStar
    simp only [expectedPortfolioLoss_eq_neg_return, neg_neg, hret]
    by_contra hlt_not
    have hlt : rBar < expectedPortfolioReturn p r x := not_le.mp hlt_not
    set c := rBar / expectedPortfolioReturn p r x
    have hrx_pos : 0 < expectedPortfolioReturn p r x := hrBar.trans hlt
    have hc_pos : 0 < c := div_pos hrBar hrx_pos
    have hc_lt_one : c < 1 := (div_lt_one hrx_pos).mpr hlt
    have hc_feas : c • x ∈ fdrMinFeasible p r rBar := by
      rw [mem_fdrMinFeasible_iff, expectedPortfolioReturn_smul]
      exact le_of_eq (div_mul_cancel₀ rBar hrx_pos.ne').symm
    have hmin_le : v ≤ multiPathPortfolioRisk hp hT φ δ r (c • x) := by
      rw [← hrisk]; exact hmin hc_feas
    rw [multiPathPortfolioRisk_smul_of_nonneg hp hT hconv hlsc hbot hneg h1 hδ r hc_pos.le]
      at hmin_le
    have hx_le : multiPathPortfolioRisk hp hT φ δ r x ≤ v := hx
    have hcx_lt : c * multiPathPortfolioRisk hp hT φ δ r x < v := by
      rcases lt_or_ge (multiPathPortfolioRisk hp hT φ δ r x) 0 with hneg_x | hnn_x
      · linarith [mul_neg_of_pos_of_neg hc_pos hneg_x]
      · nlinarith
    linarith
  · change multiPathPortfolioRisk hp hT φ δ r xStar ≤ multiPathPortfolioRisk hp hT φ δ r x
    rw [hrisk]
    by_contra hlt_not
    have hlt : multiPathPortfolioRisk hp hT φ δ r x < v := not_le.mp hlt_not
    rw [mem_fdrMinFeasible_iff] at hx
    rcases lt_or_ge (multiPathPortfolioRisk hp hT φ δ r x) 0 with hneg_x | hnn_x
    · set c : ℝ := 2
      have hc_feas : c • x ∈ fdrMaxFeasible hp hT φ δ r v := by
        rw [mem_fdrMaxFeasible_iff,
          multiPathPortfolioRisk_smul_of_nonneg hp hT hconv hlsc hbot hneg h1 hδ r
            (by norm_num : (0 : ℝ) ≤ c)]
        dsimp [c]; linarith
      have hmax_ge : -expectedPortfolioLoss p r (c • x) ≤ -expectedPortfolioLoss p r xStar :=
        hmax hc_feas
      simp only [expectedPortfolioLoss_eq_neg_return, neg_neg, expectedPortfolioReturn_smul,
        hret, c] at hmax_ge
      linarith
    · rcases hnn_x.eq_or_lt with h0_x | hpos_x
      · set c : ℝ := 2
        have hc_feas : c • x ∈ fdrMaxFeasible hp hT φ δ r v := by
          rw [mem_fdrMaxFeasible_iff,
            multiPathPortfolioRisk_smul_of_nonneg hp hT hconv hlsc hbot hneg h1 hδ r
              (by norm_num : (0 : ℝ) ≤ c), ← h0_x, mul_zero]
          exact hv.le
        have hmax_ge : -expectedPortfolioLoss p r (c • x) ≤ -expectedPortfolioLoss p r xStar :=
          hmax hc_feas
        simp only [expectedPortfolioLoss_eq_neg_return, neg_neg, expectedPortfolioReturn_smul,
          hret, c] at hmax_ge
        linarith
      · set c := v / multiPathPortfolioRisk hp hT φ δ r x
        have hc_gt_one : 1 < c := (one_lt_div hpos_x).mpr hlt
        have hc_pos : 0 < c := zero_lt_one.trans hc_gt_one
        have hc_feas : c • x ∈ fdrMaxFeasible hp hT φ δ r v := by
          rw [mem_fdrMaxFeasible_iff,
            multiPathPortfolioRisk_smul_of_nonneg hp hT hconv hlsc hbot hneg h1 hδ r hc_pos.le]
          exact le_of_eq (div_mul_cancel₀ v hpos_x.ne')
        have hmax_ge : -expectedPortfolioLoss p r (c • x) ≤ -expectedPortfolioLoss p r xStar :=
          hmax hc_feas
        simp only [expectedPortfolioLoss_eq_neg_return, neg_neg, expectedPortfolioReturn_smul,
          hret] at hmax_ge
        nlinarith

/-- Lower semicontinuity of `[0, ∞)`-restricted `EReal` extensions of continuous functions. -/
lemma lowerSemicontinuous_of_nonneg_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    LowerSemicontinuous (fun z : ℝ ↦ if z < 0 then ⊤ else ((g z : ℝ) : EReal)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a; induction a with
  | top => simp [Set.preimage]
  | bot =>
    have heq : (fun z : ℝ ↦ if z < 0 then (⊤ : EReal) else (g z : EReal)) ⁻¹' Set.Iic ⊥ = ∅ := by
      ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      by_cases hz : z < 0 <;> simp [hz]
    rw [heq]; exact isClosed_empty
  | coe y =>
    have heq : (fun z : ℝ ↦ if z < 0 then (⊤ : EReal) else (g z : EReal)) ⁻¹' Set.Iic (y : EReal) =
        Set.Ici (0 : ℝ) ∩ {z : ℝ | g z ≤ y} := by
      ext z
      change (if z < 0 then (⊤ : EReal) else (g z : EReal)) ≤ (y : EReal) ↔ 0 ≤ z ∧ g z ≤ y
      by_cases hz : z < 0 <;> simp [hz, not_le_of_gt, not_lt.mp]
    rw [heq]; exact isClosed_Ici.inter (isClosed_le hg continuous_const)

/-- Total-variation generator $\phi_{\mathrm{TV}}(z) = |z - 1| / 2$ for $z \ge 0$. -/
noncomputable def tvPhi (z : ℝ) : EReal :=
  if z < 0 then ⊤ else ((|z - 1| / 2 : ℝ) : EReal)

/-- Definitional equality for `tvPhi`. -/
lemma tvPhi_def : tvPhi = fun z : ℝ ↦ if z < 0 then ⊤ else ((|z - 1| / 2 : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `tvPhi`. -/
@[simp, grind =] lemma tvPhi_apply (z : ℝ) :
    tvPhi z = if z < 0 then ⊤ else ((|z - 1| / 2 : ℝ) : EReal) := by rfl

/-- Regularity hypotheses (`Convex`, `LowerSemicontinuous`, `≠ ⊥`, `⊤` on `z < 0`, `tvPhi 1 = 0`)
for the total-variation generator `tvPhi`. -/
lemma tvPhi_reg : Convex ℝ {p : ℝ × ℝ | tvPhi p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous tvPhi ∧
    (∀ z, tvPhi z ≠ ⊥) ∧ (∀ z < 0, tvPhi z = ⊤) ∧ tvPhi 1 = 0 := by
  refine ⟨fun ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab ↦ ?_,
    lowerSemicontinuous_of_nonneg_continuous (by fun_prop),
    fun z ↦ by by_cases hz : z < 0 <;> simp [tvPhi, hz],
    fun z hz ↦ by simp [tvPhi, hz], by simp [tvPhi]⟩
  change tvPhi (a * x₁ + b * x₂) ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
  change tvPhi x₁ ≤ (y₁ : EReal) at h₁; change tvPhi x₂ ≤ (y₂ : EReal) at h₂
  have hx₁ : 0 ≤ x₁ := by by_contra hlt; simp [tvPhi, not_le.mp hlt] at h₁
  have hx₂ : 0 ≤ x₂ := by by_contra hlt; simp [tvPhi, not_le.mp hlt] at h₂
  simp only [tvPhi, not_lt.mpr hx₁, not_lt.mpr hx₂,
    not_lt.mpr (by positivity : 0 ≤ a * x₁ + b * x₂), ↓reduceIte, EReal.coe_le_coe_iff]
    at h₁ h₂ ⊢
  have hs : a * x₁ + b * x₂ - 1 = a * (x₁ - 1) + b * (x₂ - 1) := by linear_combination hab
  have habs := hs ▸ abs_add_le (a * (x₁ - 1)) (b * (x₂ - 1))
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at habs; nlinarith

/-- **Zero-Budget Boundary Counterexample**: the positivity requirement $\bar{r} > 0, v > 0$ in
`isFDRMinOptimal_iff_isFDRMaxOptimal` is sharp. On a 1-asset, 1-scenario, 2-period market with
returns $r = (-1, 2)$, uniform scenario weight $p_0 = 1$, total-variation generator
$\phi(z) = |z - 1|/2$ (`z ≥ 0`), and radius $\delta = 1/6$, every long portfolio $x \ge 0$ has
positive expected return $x / 2$ and worst-case risk $0$ (attained at $q^\star = (2/3, 1/3)$ where
$\frac{2}{3}(1) + \frac{1}{3}(-2) = 0$), while every short portfolio $x < 0$ has negative expected
return $x / 2 < 0$. Consequently, at $\bar{r} = 1$ and $v = 0$, $x^\star = 2$ solves the
risk-minimization problem (`IsFDRMinOptimal`), whereas the return-maximization problem at $v = 0$
has no maximizer (`¬ IsFDRMaxOptimal ... xStar`) because scaling $c x^\star$ for $c > 1$ keeps risk
$0 \le v$ while sending expected return $c \to +\infty$. -/
theorem fdrMin_not_fdrMax_at_zero_budget :
    let hp := isProbDist_uniformDist (Fin 1)
    let hT : 0 < 2 := by decide
    let φ : ℝ → EReal := fun z ↦ if z < 0 then ⊤ else ((|z - 1| / 2 : ℝ) : EReal)
    let r : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ t _ ↦ if t = 0 then -1 else 2
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    expectedPortfolioReturn (uniformDist (Fin 1)) r xStar = 1 ∧
      multiPathPortfolioRisk hp hT φ (1 / 6) r xStar = 0 ∧
      IsFDRMinOptimal hp hT φ (1 / 6) r 1 xStar ∧
      ¬ IsFDRMaxOptimal hp hT φ (1 / 6) r 0 xStar := by
  intro hp hT φ r xStar
  have hφ_eq : φ = tvPhi := rfl
  rcases tvPhi_reg with ⟨hconv, hlsc, hbot, hneg, h1⟩
  rw [← hφ_eq] at hconv hlsc hbot hneg h1
  have hret_val (x : EuclideanSpace ℝ (Fin 1)) :
      expectedPortfolioReturn (uniformDist (Fin 1)) r x = x.ofLp 0 / 2 := by
    simp only [expectedPortfolioReturn_def, portfolioReturn_apply, Fin.sum_univ_one,
      Fin.sum_univ_two, uniformDist_apply, Fintype.card_fin]
    dsimp [r]; ring
  have hret_star : expectedPortfolioReturn (uniformDist (Fin 1)) r xStar = 1 := by
    rw [hret_val]; dsimp [xStar]; norm_num
  have hq0_mem : (fun (_ : Fin 1) (t : Fin 2) ↦ if t = 0 then (2 / 3 : ℝ) else 1 / 3) ∈
      multiPathPerturbSet (uniformDist (Fin 1)) φ (1 / 6) := by
    refine ⟨fun _ t ↦ by fin_cases t <;> norm_num,
      fun s _ hp0 ↦ by simp [uniformDist_apply] at hp0,
      by simp [Fin.sum_univ_two, uniformDist_apply]; norm_num, ?_⟩
    rw [Fin.sum_univ_one]
    have hp1 : uniformDist (Fin 1) 0 = 1 := by simp [uniformDist_apply]
    rw [hp1]
    simp only [one_ne_zero, ↓reduceIte, EReal.coe_one, one_mul]
    rw [discreteFDiv_of_pos φ _ (fun _ ↦ by simp [uniformDist_apply]), Fin.sum_univ_two]
    have hu2 : uniformDist (Fin 2) 0 = 1 / 2 ∧ uniformDist (Fin 2) 1 = 1 / 2 := by
      simp [uniformDist_apply]
    rw [hu2.1, hu2.2]
    simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, φ]
    norm_num [← EReal.coe_mul, ← EReal.coe_add]
  have hrisk_nonneg (x : EuclideanSpace ℝ (Fin 1)) :
      0 ≤ multiPathPortfolioRisk hp hT φ (1 / 6) r x := by
    obtain ⟨qM, hqM, hmaxM, heqM⟩ := exists_isMaxOn_multiPathPerturbSet hp hT hconv hlsc hbot hneg
      h1 (by norm_num : (0 : ℝ) ≤ 1 / 6) (portfolioLoss r x)
    change 0 ≤ multiPathFDivRisk hp hT φ (1 / 6) (portfolioLoss r x)
    rw [heqM]
    have hleM : (∑ s : Fin 1, ∑ t : Fin 2, uniformDist (Fin 1) s *
          (if t = 0 then (2 / 3 : ℝ) else 1 / 3) * portfolioLoss r x s t) ≤
        ∑ s : Fin 1, ∑ t : Fin 2, uniformDist (Fin 1) s * qM s t * portfolioLoss r x s t :=
      hmaxM hq0_mem
    have h0_eval : (∑ s : Fin 1, ∑ t : Fin 2, uniformDist (Fin 1) s *
        (if t = 0 then (2 / 3 : ℝ) else 1 / 3) * portfolioLoss r x s t) = 0 := by
      simp only [Fin.sum_univ_one, Fin.sum_univ_two, uniformDist_apply, Fintype.card_fin,
        portfolioLoss_def, portfolioReturn_apply]
      dsimp [r]; ring
    linarith
  have hrisk_unit : multiPathPortfolioRisk hp hT φ (1 / 6) r
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) = 0 := by
    refine le_antisymm ?_ (hrisk_nonneg _)
    obtain ⟨qM, hqM, _, heqM⟩ := exists_isMaxOn_multiPathPerturbSet hp hT hconv hlsc hbot hneg
      h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      (portfolioLoss r (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))))
    change multiPathFDivRisk hp hT φ (1 / 6)
      (portfolioLoss r (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))) ≤ 0
    rw [heqM]
    rcases hqM with ⟨hq_nn, _, hq_sum, hq_div⟩
    rw [Fin.sum_univ_one, Fin.sum_univ_two] at hq_sum ⊢
    rw [Fin.sum_univ_one] at hq_div
    have hp1 : uniformDist (Fin 1) 0 = 1 := by simp [uniformDist_apply]
    rw [hp1] at hq_sum hq_div ⊢
    simp only [one_ne_zero, ↓reduceIte, EReal.coe_one, one_mul] at hq_div
    rw [discreteFDiv_of_pos φ _ (fun _ ↦ by simp [uniformDist_apply]), Fin.sum_univ_two]
      at hq_div
    have hu2 : uniformDist (Fin 2) 0 = 1 / 2 ∧ uniformDist (Fin 2) 1 = 1 / 2 := by
      simp [uniformDist_apply]
    rw [hu2.1, hu2.2] at hq_div
    have hnn0 : ¬ qM 0 0 / (1 / 2) < 0 := not_lt.mpr (div_nonneg (hq_nn 0 0) (by norm_num))
    have hnn1 : ¬ qM 0 1 / (1 / 2) < 0 := not_lt.mpr (div_nonneg (hq_nn 0 1) (by norm_num))
    simp only [φ, hnn0, hnn1, ↓reduceIte, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hq_div
    have hd0 : qM 0 0 / (1 / 2) - 1 = 2 * qM 0 0 - 1 := by ring
    have hd1 : qM 0 1 / (1 / 2) - 1 = 2 * qM 0 1 - 1 := by ring
    rw [hd0, hd1] at hq_div
    have hsum1 : qM 0 0 + qM 0 1 = 1 := by linarith
    have habs0 : qM 0 0 - 1 / 2 ≤ |2 * qM 0 0 - 1| / 2 := by
      have h := le_abs_self (2 * qM 0 0 - 1); linarith
    have habs1 : 1 / 2 - qM 0 1 ≤ |2 * qM 0 1 - 1| / 2 := by
      have h := neg_le_abs (2 * qM 0 1 - 1); linarith
    have hq0_le : qM 0 0 ≤ 2 / 3 := by linarith
    simp only [portfolioLoss_def, portfolioReturn_apply, Fin.sum_univ_one]
    dsimp [r]
    linarith
  have hrisk_star : multiPathPortfolioRisk hp hT φ (1 / 6) r xStar = 0 := by
    have hx_eq : xStar = (2 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext i; fin_cases i; simp [xStar]
    rw [hx_eq, multiPathPortfolioRisk_smul_of_nonneg hp hT hconv hlsc hbot hneg h1
      (by norm_num) r (by norm_num) _, hrisk_unit, mul_zero]
  refine ⟨hret_star, hrisk_star, ⟨by simp [hret_star], fun x _ ↦ ?_⟩, fun ⟨_, hmax⟩ ↦ ?_⟩
  · change multiPathPortfolioRisk hp hT φ (1 / 6) r xStar ≤
      multiPathPortfolioRisk hp hT φ (1 / 6) r x
    rw [hrisk_star]; exact hrisk_nonneg x
  · have h2_feas : (2 : ℝ) • xStar ∈ fdrMaxFeasible hp hT φ (1 / 6) r 0 := by
      rw [mem_fdrMaxFeasible_iff, multiPathPortfolioRisk_smul_of_nonneg hp hT hconv hlsc hbot
        hneg h1 (by norm_num) r (by norm_num) xStar, hrisk_star, mul_zero]
    have hle : -expectedPortfolioLoss (uniformDist (Fin 1)) r ((2 : ℝ) • xStar) ≤
        -expectedPortfolioLoss (uniformDist (Fin 1)) r xStar := hmax h2_feas
    simp only [expectedPortfolioLoss_eq_neg_return, neg_neg, expectedPortfolioReturn_smul,
      hret_star] at hle
    linarith

/-! ### Section 4 & 5: $f$-Beta, Single-Path $f$-Beta, and Hellinger-Beta Definitions -/

/-- Multi-scenario **$f$-Beta** $\beta_{\phi,\delta}^i =
\frac{\sum_{s=1}^S \sum_{t=1}^T p_s q_{st}^\star l_{st}^i}{\rho_{\phi,\delta}(l^M)}$ of security
$i$ under an optimal perturbation $q^\star$ and market risk $\rho_{\phi,\delta}(l^M)$. -/
noncomputable def fBeta {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p) (hT : 0 < T)
    (φ : ℝ → EReal) (δ : ℝ) (r : Fin S → Fin T → Fin I → ℝ)
    (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin S → Fin T → ℝ) (i : Fin I) : ℝ :=
  (∑ s : Fin S, ∑ t : Fin T, p s * qStar s t * assetLoss r s t i) /
    multiPathPortfolioRisk hp hT φ δ r xStar

/-- Definitional equality for `fBeta`. -/
lemma fBeta_def {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p) (hT : 0 < T)
    (φ : ℝ → EReal) (δ : ℝ) (r : Fin S → Fin T → Fin I → ℝ)
    (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin S → Fin T → ℝ) (i : Fin I) :
    fBeta hp hT φ δ r xStar qStar i =
      (∑ s : Fin S, ∑ t : Fin T, p s * qStar s t * assetLoss r s t i) /
        multiPathPortfolioRisk hp hT φ δ r xStar := by rfl

/-- Portfolio-weighted sum of `fBeta` equals `1` whenever `qStar` attains the market risk
$\rho_{\phi,\delta}(l^M) \ne 0$. -/
theorem sum_mul_fBeta_eq_one {S T I : ℕ} {p : Fin S → ℝ} (hp : IsProbDist p) (hT : 0 < T)
    (φ : ℝ → EReal) (δ : ℝ) (r : Fin S → Fin T → Fin I → ℝ)
    (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin S → Fin T → ℝ)
    (hatt : multiPathPortfolioRisk hp hT φ δ r xStar =
      ∑ s : Fin S, ∑ t : Fin T, p s * qStar s t * portfolioLoss r xStar s t)
    (hnz : multiPathPortfolioRisk hp hT φ δ r xStar ≠ 0) :
    ∑ i : Fin I, xStar.ofLp i * fBeta hp hT φ δ r xStar qStar i = 1 := by
  simp only [fBeta_def, mul_div_assoc', ← Finset.sum_div]
  have hnum : (∑ i : Fin I, xStar.ofLp i *
      ∑ s : Fin S, ∑ t : Fin T, p s * qStar s t * assetLoss r s t i) =
      multiPathPortfolioRisk hp hT φ δ r xStar := by
    rw [hatt]
    calc ∑ i : Fin I, xStar.ofLp i *
            ∑ s : Fin S, ∑ t : Fin T, p s * qStar s t * assetLoss r s t i
        = ∑ i : Fin I, ∑ s : Fin S, ∑ t : Fin T,
            xStar.ofLp i * (p s * qStar s t * assetLoss r s t i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
      _ = ∑ s : Fin S, ∑ t : Fin T, ∑ i : Fin I,
            xStar.ofLp i * (p s * qStar s t * assetLoss r s t i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      _ = ∑ s : Fin S, ∑ t : Fin T, p s * qStar s t * portfolioLoss r xStar s t := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          rw [portfolioLoss_eq_sum_assetLoss, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnum, div_self hnz]

/-- Single-path empirical risk $\rho_{\phi,\delta}(L)$ under the uniform distribution $\bar{p}_t =
1/T$ on `Fin T`. -/
noncomputable def singlePathFDivRisk {T : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (L : Fin T → ℝ) : ℝ :=
  (fDivRisk (isProbDist_uniformDist (Fin T)).toPMF.toMeasure φ δ L).toReal

/-- Definitional equality for `singlePathFDivRisk`. -/
lemma singlePathFDivRisk_def {T : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ) (L : Fin T → ℝ) :
    singlePathFDivRisk φ δ L =
      (fDivRisk (isProbDist_uniformDist (Fin T)).toPMF.toMeasure φ δ L).toReal := by
  rfl

/-- Single-path **$f$-Beta** $\beta_{\phi,\delta}^i = \frac{\sum_{t=1}^T q_t^\star l_t^i}
{\rho_{\phi,\delta}(l^M)}$. -/
noncomputable def singlePathFBeta {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ)
    (i : Fin I) : ℝ :=
  (∑ t : Fin T, qStar t * (-r t i)) /
    singlePathFDivRisk φ δ (fun t ↦ -∑ j : Fin I, r t j * xStar.ofLp j)

/-- Definitional equality for `singlePathFBeta`. -/
lemma singlePathFBeta_def {T I : ℕ} [NeZero T] (φ : ℝ → EReal) (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ)
    (i : Fin I) :
    singlePathFBeta φ δ r xStar qStar i =
      (∑ t : Fin T, qStar t * (-r t i)) /
        singlePathFDivRisk φ δ (fun t ↦ -∑ j : Fin I, r t j * xStar.ofLp j) := by rfl

/-- Half-normalized squared Hellinger generator $\phi_{H^2}(u) = \frac{1}{2}(\sqrt{u} - 1)^2$ on
$[0, \infty)$ (`⊤` on $(-\infty, 0)$). -/
noncomputable def hellingerHalfGen (u : ℝ) : EReal :=
  if u < 0 then ⊤ else (((Real.sqrt u - 1) ^ 2 / 2 : ℝ) : EReal)

/-- Definitional equality for `hellingerHalfGen`. -/
lemma hellingerHalfGen_def (u : ℝ) :
    hellingerHalfGen u = if u < 0 then ⊤ else (((Real.sqrt u - 1) ^ 2 / 2 : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `hellingerHalfGen`. -/
@[simp, grind =]
lemma hellingerHalfGen_apply (u : ℝ) :
    hellingerHalfGen u = if u < 0 then ⊤ else (((Real.sqrt u - 1) ^ 2 / 2 : ℝ) : EReal) := by rfl

/-- Regularity hypotheses (`Convex`, `LowerSemicontinuous`, `≠ ⊥`, `⊤` on `z < 0`,
`hellingerHalfGen 1 = 0`) for the half-normalized squared Hellinger generator
`hellingerHalfGen`. -/
lemma hellingerHalfGen_reg :
    Convex ℝ {p : ℝ × ℝ | hellingerHalfGen p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous hellingerHalfGen ∧
      (∀ z, hellingerHalfGen z ≠ ⊥) ∧
      (∀ z < 0, hellingerHalfGen z = ⊤) ∧
      hellingerHalfGen 1 = 0 := by
  refine ⟨?_, ?_, fun z ↦ by by_cases hz : z < 0 <;> simp [hellingerHalfGen_apply, hz],
    fun z hz ↦ by simp [hellingerHalfGen_apply, hz], by simp [hellingerHalfGen_apply]⟩
  · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ a b ha hb hab
    change hellingerHalfGen (a * x₁ + b * x₂) ≤ ((a * y₁ + b * y₂ : ℝ) : EReal)
    change hellingerHalfGen x₁ ≤ (y₁ : EReal) at h₁
    change hellingerHalfGen x₂ ≤ (y₂ : EReal) at h₂
    have hx₁ : 0 ≤ x₁ := by
      by_contra hlt; simp [hellingerHalfGen_apply, not_le.mp hlt] at h₁
    have hx₂ : 0 ≤ x₂ := by
      by_contra hlt; simp [hellingerHalfGen_apply, not_le.mp hlt] at h₂
    have hx_comb : 0 ≤ a * x₁ + b * x₂ := by positivity
    simp only [hellingerHalfGen_apply, not_lt.mpr hx₁, not_lt.mpr hx₂, not_lt.mpr hx_comb,
      ↓reduceIte, EReal.coe_le_coe_iff] at h₁ h₂ ⊢
    have hsqrt_conc : a * Real.sqrt x₁ + b * Real.sqrt x₂ ≤ Real.sqrt (a * x₁ + b * x₂) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hdiff : (a + b) * (a * Real.sqrt x₁ ^ 2 + b * Real.sqrt x₂ ^ 2) -
          (a * Real.sqrt x₁ + b * Real.sqrt x₂) ^ 2 =
          a * b * (Real.sqrt x₁ - Real.sqrt x₂) ^ 2 := by ring
      rw [Real.sq_sqrt hx₁, Real.sq_sqrt hx₂, hab, one_mul] at hdiff
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.sqrt x₁ - Real.sqrt x₂))]
    nlinarith [Real.sq_sqrt hx_comb, Real.sq_sqrt hx₁, Real.sq_sqrt hx₂,
      mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  · rw [show hellingerHalfGen =
        fun z ↦ if z < 0 then ⊤ else (((Real.sqrt z - 1) ^ 2 / 2 : ℝ) : EReal)
      from funext hellingerHalfGen_apply]
    exact lowerSemicontinuous_of_nonneg_continuous (by fun_prop)

/-- Single-path **Hellinger-Beta** $\beta_{H^2,\delta}^i = \frac{\sum_{t=1}^T q_t^\star l_t^i}
{\rho_{H^2,\delta}(l^M)}$ induced by `hellingerHalfGen`. -/
noncomputable def hellingerBeta {T I : ℕ} [NeZero T] (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ)
    (i : Fin I) : ℝ :=
  singlePathFBeta hellingerHalfGen δ r xStar qStar i

/-- Definitional equality for `hellingerBeta`. -/
lemma hellingerBeta_def {T I : ℕ} [NeZero T] (δ : ℝ)
    (r : Fin T → Fin I → ℝ) (xStar : EuclideanSpace ℝ (Fin I)) (qStar : Fin T → ℝ)
    (i : Fin I) :
    hellingerBeta δ r xStar qStar i = singlePathFBeta hellingerHalfGen δ r xStar qStar i := by rfl

/-- Dual `supEnvelope` representation of `singlePathFDivRisk` over
`fDivProbBall (uniformDist (Fin T)) φ δ`. -/
theorem singlePathFDivRisk_eq_supEnvelope {T : ℕ} [NeZero T]
    {φ : ℝ → EReal} (hconv : Convex ℝ {r : ℝ × ℝ | φ r.1 ≤ (r.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) (hbot : ∀ z, φ z ≠ ⊥)
    (hneg : ∀ z < 0, φ z = ⊤) (h1 : φ 1 = 0) {δ : ℝ} (hδ : 0 ≤ δ) (L : Fin T → ℝ) :
    singlePathFDivRisk φ δ L =
      supEnvelope (fDivProbBall (uniformDist (Fin T)) φ δ)
        (fun q (_ : Unit) ↦ ∑ t : Fin T, q t * L t) () := by
  rw [singlePathFDivRisk_def]
  exact fDivRisk_toMeasure_eq_supEnvelope (isProbDist_uniformDist (Fin T))
    hconv hlsc hbot hneg h1 hδ L

section
open scoped RealInnerProductSpace

/-- Inner product of `WithLp.toLp 2 d` on the left with `x : EuclideanSpace ℝ (Fin I)`. -/
lemma inner_toLp_eq_sum {I : ℕ} (d : Fin I → ℝ) (x : EuclideanSpace ℝ (Fin I)) :
    ⟪WithLp.toLp 2 d, x⟫ = ∑ i : Fin I, d i * x.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change x.ofLp i * d i = d i * x.ofLp i; exact mul_comm _ _

end

/-- Closed-form characterization of `discreteFDiv tvPhi q (uniformDist (Fin 3)) ≤ δ`. -/
lemma tvPhi_fin3_fdiv_le_iff {q : Fin 3 → ℝ} {δ : ℝ} (hq_nn : ∀ t : Fin 3, 0 ≤ q t) :
    discreteFDiv tvPhi q (uniformDist (Fin 3)) ≤ (δ : EReal) ↔
      (|3 * q 0 - 1| + |3 * q 1 - 1| + |3 * q 2 - 1|) / 6 ≤ δ := by
  rw [discreteFDiv_of_pos tvPhi q (fun _ ↦ by simp [uniformDist_apply]), Fin.sum_univ_three]
  have hu3 : uniformDist (Fin 3) 0 = 1 / 3 ∧ uniformDist (Fin 3) 1 = 1 / 3 ∧
      uniformDist (Fin 3) 2 = 1 / 3 := by simp [uniformDist_apply]
  have hnn (t : Fin 3) : ¬ q t / (1 / 3) < 0 := not_lt.mpr (div_nonneg (hq_nn t) (by norm_num))
  rw [hu3.1, hu3.2.1, hu3.2.2]
  simp only [tvPhi, hnn 0, hnn 1, hnn 2, ↓reduceIte, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff, show ∀ z : ℝ, z / (1 / 3) - 1 = 3 * z - 1 from fun z ↦ by ring]
  constructor <;> intro h <;> linarith

/-- Membership criterion for the 3-period total-variation probability ball. -/
lemma tvPhi_fin3_mem {q : Fin 3 → ℝ} {δ : ℝ}
    (hq_nn : ∀ t : Fin 3, 0 ≤ q t) (hq_sum : q 0 + q 1 + q 2 = 1)
    (hdiv : (|3 * q 0 - 1| + |3 * q 1 - 1| + |3 * q 2 - 1|) / 6 ≤ δ) :
    q ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi δ := by
  rw [mem_fDivProbBall_iff, isProbDist_iff, Fin.sum_univ_three]
  exact ⟨⟨hq_nn, hq_sum⟩, fun t hp0 ↦ by simp [uniformDist_apply] at hp0,
    (tvPhi_fin3_fdiv_le_iff hq_nn).mpr hdiv⟩

/-- Upper bound `q 2 ≤ 1 / 3 + δ` for distributions in the 3-period total-variation ball. -/
lemma tvPhi_fin3_q2_le {δ : ℝ} {q : Fin 3 → ℝ}
    (hq : q ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi δ) :
    q 2 ≤ 1 / 3 + δ := by
  rw [mem_fDivProbBall_iff, isProbDist_iff, Fin.sum_univ_three] at hq
  rcases hq with ⟨⟨hq_nn, hq_sum⟩, _, hq_div⟩
  have hdiv := (tvPhi_fin3_fdiv_le_iff hq_nn).mp hq_div
  linarith [neg_le_abs (3 * q 0 - 1), neg_le_abs (3 * q 1 - 1), le_abs_self (3 * q 2 - 1)]

/-- Lower bound on `singlePathFDivRisk tvPhi δ L` by any distribution in the TV ball. -/
lemma fin3_le_singlePathFDivRisk_tvPhi {δ : ℝ} (hδ : 0 ≤ δ) (L : Fin 3 → ℝ)
    {q : Fin 3 → ℝ} (hq : q ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi δ) :
    ∑ t : Fin 3, q t * L t ≤ singlePathFDivRisk tvPhi δ L := by
  rw [singlePathFDivRisk_eq_supEnvelope tvPhi_reg.1 tvPhi_reg.2.1 tvPhi_reg.2.2.1
    tvPhi_reg.2.2.2.1 tvPhi_reg.2.2.2.2 hδ]
  exact le_supEnvelope
    (isCompact_fDivProbBall (isProbDist_uniformDist (Fin 3)) tvPhi_reg.2.1 tvPhi_reg.2.2.1 δ)
    (Φ := fun q (_ : Unit) ↦ ∑ t : Fin 3, q t * L t) (x := ())
    (by fun_prop : Continuous fun q : Fin 3 → ℝ ↦ ∑ t : Fin 3, q t * L t).continuousOn hq

/-- Exact evaluation of `singlePathFDivRisk tvPhi δ L` when an upper bound is attained in the
3-period total-variation ball. -/
lemma fin3_tvPhi_risk_eq_of_attained {δ b : ℝ} (hδ : 0 ≤ δ) (L qStar : Fin 3 → ℝ)
    (hq : qStar ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi δ)
    (hatt : ∑ t : Fin 3, qStar t * L t = b)
    (hub : ∀ q ∈ fDivProbBall (uniformDist (Fin 3)) tvPhi δ, ∑ t : Fin 3, q t * L t ≤ b) :
    singlePathFDivRisk tvPhi δ L = b := by
  have hp3 := isProbDist_uniformDist (Fin 3)
  refine le_antisymm ?_ (by linarith [fin3_le_singlePathFDivRisk_tvPhi hδ L hq])
  rw [singlePathFDivRisk_eq_supEnvelope tvPhi_reg.1 tvPhi_reg.2.1 tvPhi_reg.2.2.1
    tvPhi_reg.2.2.2.1 tvPhi_reg.2.2.2.2 hδ]
  exact (supEnvelope_le_iff (nonempty_fDivProbBall hp3 tvPhi_reg.2.2.2.2 hδ)
    (isCompact_fDivProbBall hp3 tvPhi_reg.2.1 tvPhi_reg.2.2.1 δ)
    (by fun_prop : Continuous fun q : Fin 3 → ℝ ↦ ∑ t : Fin 3, q t * L t).continuousOn).mpr hub

end Papers.arxiv_2302_00452
