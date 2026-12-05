module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Greenstein, Nadav Hallak, "An Augmented
   Lagrangian Approach to Composite Problems with a Random Linear Operator", arXiv:2305.01055 (v2),
   https://arxiv.org/abs/2305.01055. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2305_01055.Algorithms
public import Papers.arxiv_2305_01055.BoundedHessian
public import Papers.arxiv_2305_01055.Subgaussian
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Independence.InfinitePi

/-!
# Errata Counterexamples and Stochastic Composite Optimization Witness

This module formalizes explicit counterexamples for statement discrepancies (both `v2` repairs
and historical `v1` items) in `arXiv:2305.01055v2` alongside a two-dimensional stochastic
composite optimization model on an
infinite-product Rademacher probability space satisfying all standing, analytical, variational,
and algorithmic assumptions simultaneously under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2305.01055».rademacherSeqMeasure`, `Papers.«arxiv-2305.01055».witnessScale`,
  `Papers.«arxiv-2305.01055».witnessMSeq`, `Papers.«arxiv-2305.01055».witnessM0`:
  infinite-product Rademacher law on `ℕ → ℝ` and i.i.d. random matrix sequence on
  `Matrix (Fin 2) (Fin 2) ℝ` with unit expectation, positive entrywise variance `1 / 4`,
  full-rank Gram expectation, bounded second moments, and sub-Gaussian entries.
- `Papers.«arxiv-2305.01055».erratum_subgaussian_unscaled_tail_counterexample`: counterexample to
  the unscaled sub-Gaussian tail inequality $\mathbb{P}(|X| \ge t) \le \exp(-t^2 / K_1)$ omitting
  the prefactor `2`.
- `Papers.«arxiv-2305.01055».staleXSubproblemObj`,
  `Papers.«arxiv-2305.01055».erratum_stale_matrix_counterexample`: stale-matrix primal subproblem
  objective using $\bar{M}^t$ in the linear coupling term and disproof of both the Augmented
  Lagrangian difference identity and the primal stationarity identity.
- `Papers.«arxiv-2305.01055».apoBoundedUnsquared`,
  `Papers.«arxiv-2305.01055».erratum_unsquared_empiricalLipschitz_counterexample`: unsquared
  bounded-Hessian adaptive penalty oracle (`24 γ` / `96 γ`) and disproofs of the unsquared
  secant-norm inequalities, the unsquared running-supremum identity, and negativity of the
  telescoping descent constant.
- `Papers.«arxiv-2305.01055».witnessH`, `Papers.«arxiv-2305.01055».witnessP`,
  `Papers.«arxiv-2305.01055».witnessX`, `Papers.«arxiv-2305.01055».witnessY`,
  `Papers.«arxiv-2305.01055».witnessZ`, `Papers.«arxiv-2305.01055».witnessBetaBH`,
  `Papers.«arxiv-2305.01055».witnessBetaGen`, `Papers.«arxiv-2305.01055».witness_joint_nonvacuity`:
  non-stationary 2D stochastic composite optimization model instantiating both
  `IsBoundedHessianISADRun` and `IsGeneralISADRun`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2305.01055v2`) and `README.md#formalization-notes`:
- Stale matrix $\bar{M}^t$ vs $\bar{M}^{t+1}$ in `\eqref{g_function_defin}` and
  `\label{lem:x_update_simplification}` (`v2` repair): `staleXSubproblemObj`,
  `erratum_stale_matrix_counterexample`.
- Historical `v1` counterexamples (already resolved/removed in `v2`):
  `erratum_subgaussian_unscaled_tail_counterexample`, `apoBoundedUnsquared`,
  `erratum_unsquared_empiricalLipschitz_counterexample`.
- Standing assumptions `\label{assum:1}`, `\label{corollary:1}`, `\label{assum:2}`,
  `\label{assum:4}`, `\label{bounded_hessian_assumption}`: `witness_joint_nonvacuity`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_01055

/-! ### 1. Infinite-Product Rademacher Probability Space and Stochastic Matrix Model -/

/-- Infinite-product symmetric Rademacher probability measure on sample paths `ℕ → ℝ`. -/
def rademacherSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

theorem rademacherSeqMeasure_def :
    rademacherSeqMeasure =
      Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure := by rfl

/-- `rademacherSeqMeasure` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureRademacherSeqMeasure :
    IsProbabilityMeasure rademacherSeqMeasure := by
  rw [rademacherSeqMeasure_def]
  infer_instance

/-- Clamped scalar factor $1 + \frac{1}{2}\max(-1, \min(1, r)) \in [\frac{1}{2}, \frac{3}{2}]$,
equal to $1 + \frac{1}{2}r$ on $\{-1, 1\}$. -/
def witnessScale (r : ℝ) : ℝ :=
  1 + (1 / 2 : ℝ) * max (-1) (min 1 r)

theorem witnessScale_def (r : ℝ) :
    witnessScale r = 1 + (1 / 2 : ℝ) * max (-1) (min 1 r) := by rfl

@[simp, grind =]
theorem witnessScale_apply (r : ℝ) :
    witnessScale r = 1 + (1 / 2 : ℝ) * max (-1) (min 1 r) := by rfl

private lemma measurable_witnessScale : Measurable witnessScale :=
  measurable_const.add (measurable_const.mul (measurable_const.max (measurable_const.min
    measurable_id)))

private lemma witnessScale_bounds (r : ℝ) :
    (1 / 2 : ℝ) ≤ witnessScale r ∧ witnessScale r ≤ 3 / 2 := by
  have hlo : (-1 : ℝ) ≤ max (-1) (min 1 r) := le_max_left _ _
  have hhi : max (-1) (min 1 r) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  rw [witnessScale_apply]
  exact ⟨by linarith, by linarith⟩

/-- Independent, identically distributed $2 \times 2$ random matrix sequence
$M^k(\omega) = \mathrm{witnessScale}(\omega_k) I_2$ on `ℕ → ℝ`. -/
def witnessMSeq (k : ℕ) (ω : ℕ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  witnessScale (ω k) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem witnessMSeq_def (k : ℕ) (ω : ℕ → ℝ) :
    witnessMSeq k ω = witnessScale (ω k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

@[simp, grind =]
theorem witnessMSeq_apply (k : ℕ) (ω : ℕ → ℝ) (i j : Fin 2) :
    witnessMSeq k ω i j = witnessScale (ω k) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by rfl

/-- Reference random matrix $M^0 = \mathrm{witnessMSeq}\,0$ sharing the common law of `witnessMSeq`.
-/
def witnessM0 (ω : ℕ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  witnessMSeq 0 ω

theorem witnessM0_def : witnessM0 = witnessMSeq 0 := by rfl

@[simp, grind =]
theorem witnessM0_apply (ω : ℕ → ℝ) (i j : Fin 2) :
    witnessM0 ω i j = witnessMSeq 0 ω i j := by rfl

private lemma gramMinEig_smul_one {n : ℕ} [NeZero n] (c : ℝ) :
    gramMinEig (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = c ^ 2 := by
  obtain ⟨u, hu, heq⟩ := exists_unit_norm_sq_eq_gramMinEig (c • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin u = u :=
    WithLp.ofLp_injective 2 (one_mulVec u.ofLp)
  rw [← heq, map_smul, LinearMap.smul_apply, hone, norm_smul, Real.norm_eq_abs, hu, mul_one,
    sq_abs]

@[simp]
private lemma gramMinEig_one {n : ℕ} [NeZero n] :
    gramMinEig (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simpa using gramMinEig_smul_one (n := n) 1

private lemma measurable_smul_one_matrix (n : ℕ) :
    Measurable fun c : ℝ ↦ c • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  Measurable.of_eval fun _i ↦ Measurable.of_eval fun _j ↦
    measurable_id.mul measurable_const

private lemma measurable_witnessMSeq (k : ℕ) : Measurable (witnessMSeq k) := by
  have heq : witnessMSeq k =
      (fun c : ℝ ↦ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∘ witnessScale ∘
        fun ω : ℕ → ℝ ↦ ω k := rfl
  rw [heq]
  exact (measurable_smul_one_matrix 2).comp
    (measurable_witnessScale.comp (measurable_pi_apply k))

private lemma map_coord_eq_rademacherMeasure (k : ℕ) :
    rademacherSeqMeasure.map (fun ω : ℕ → ℝ ↦ ω k) = TauCeti.Probability.rademacherMeasure := by
  rw [rademacherSeqMeasure_def]
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k

private lemma integral_coord_comp (k : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ ω, g (ω k) ∂rademacherSeqMeasure) =
      ∫ r, g r ∂TauCeti.Probability.rademacherMeasure := by
  rw [← map_coord_eq_rademacherMeasure k,
    integral_map (measurable_pi_apply k).aemeasurable hg.aestronglyMeasurable]

/-- Mutual independence of the random matrix sequence `witnessMSeq` under `rademacherSeqMeasure`. -/
theorem iIndepFun_witnessMSeq :
    ProbabilityTheory.iIndepFun witnessMSeq rademacherSeqMeasure := by
  rw [rademacherSeqMeasure_def]
  have heval := TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  exact heval.comp (fun _ r ↦ witnessScale r • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    fun _ ↦ (measurable_smul_one_matrix 2).comp measurable_witnessScale

/-- Pairwise independence of `witnessMSeq` under `rademacherSeqMeasure`. -/
theorem pairwise_indepFun_witnessMSeq :
    Pairwise fun k l ↦
      ProbabilityTheory.IndepFun (witnessMSeq k) (witnessMSeq l) rademacherSeqMeasure :=
  fun _ _ hkl ↦ iIndepFun_witnessMSeq.indepFun hkl

/-- Identical distribution of every sample `witnessMSeq k` with `witnessM0`. -/
theorem identDistrib_witnessMSeq (k : ℕ) :
    ProbabilityTheory.IdentDistrib (witnessMSeq k) witnessM0
      rademacherSeqMeasure rademacherSeqMeasure := by
  rw [rademacherSeqMeasure_def, witnessM0_def]
  have hid := MeasureTheory.Measure.identDistrib_eval_infinitePi
    TauCeti.Probability.rademacherMeasure k 0
  exact hid.comp ((measurable_smul_one_matrix 2).comp measurable_witnessScale)

/-- Sub-Gaussian entry bound `HasSubgaussianEntries` for `witnessMSeq`. -/
theorem hasSubgaussianEntries_witnessMSeq :
    HasSubgaussianEntries rademacherSeqMeasure witnessMSeq := by
  rw [hasSubgaussianEntries_iff]
  intro k i j
  have hmeas : AEStronglyMeasurable (fun ω : ℕ → ℝ ↦ witnessMSeq k ω i j) rademacherSeqMeasure :=
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_witnessMSeq k)))
      |>.aestronglyMeasurable
  refine isSubgaussianRV_of_ae_abs_le hmeas (by norm_num : (0 : ℝ) ≤ 3 / 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨hlo, hhi⟩ := witnessScale_bounds (ω k)
  change |witnessScale (ω k) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 3 / 2
  rw [Matrix.one_apply]
  split_ifs
  · rw [mul_one, abs_of_nonneg (by linarith)]
    exact hhi
  · norm_num

/-- Exact unit expectation $\mathbb{E}[\mathrm{witnessM0}] = I_2$. -/
theorem expectedMatrix_witnessM0 :
    expectedMatrix rademacherSeqMeasure witnessM0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [expectedMatrix_apply]
  change (∫ ω, witnessScale (ω 0) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j ∂rademacherSeqMeasure) =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq, mul_one]
    rw [integral_coord_comp 0 measurable_witnessScale,
      TauCeti.Probability.integral_rademacherMeasure]
    norm_num [witnessScale_apply]
  · simp [Matrix.one_apply_ne hij]

/-- Full-rank expectation (`σ = 1 > 0`) and surjective bounded-variance properties of `witnessM0`.
-/
theorem hasFullRank_and_surjectiveBoundedVar_witnessM0 :
    gramMinEig (expectedMatrix rademacherSeqMeasure witnessM0) = 1 ∧
      HasFullRankExpectation rademacherSeqMeasure witnessM0 ∧
      HasSurjectiveBoundedVar rademacherSeqMeasure witnessM0 := by
  have hexp := expectedMatrix_witnessM0
  have hgram : gramMinEig (expectedMatrix rademacherSeqMeasure witnessM0) = 1 := by
    rw [hexp, gramMinEig_one]
  refine ⟨hgram, ?_, ?_⟩
  · rw [hasFullRankExpectation_iff, hgram]; exact zero_lt_one
  · rw [hasSurjectiveBoundedVar_iff, hexp]
    refine ⟨fun v ↦ ⟨v, WithLp.ofLp_injective 2 (one_mulVec v.ofLp)⟩, fun i j ↦ ?_⟩
    rw [witnessM0_def]
    exact ((hasSubgaussianEntries_iff.mp hasSubgaussianEntries_witnessMSeq) 0 i j).memLp_two

/-- Strictly positive entrywise variance $\mathrm{Var}(M^0_{0,0}) = 1 / 4 > 0$, confirming that the
matrix model is genuinely stochastic rather than deterministic. -/
theorem variance_witnessM0_entry_eq :
    ProbabilityTheory.variance (fun ω ↦ witnessM0 ω 0 0) rademacherSeqMeasure = 1 / 4 ∧
      0 < ProbabilityTheory.variance (fun ω ↦ witnessM0 ω 0 0) rademacherSeqMeasure := by
  have hlp : MemLp (fun ω ↦ witnessM0 ω 0 0) 2 rademacherSeqMeasure :=
    (hasSurjectiveBoundedVar_iff.mp hasFullRank_and_surjectiveBoundedVar_witnessM0.2.2).2 0 0
  have hmean : ∫ ω, witnessM0 ω 0 0 ∂rademacherSeqMeasure = 1 := by
    rw [← expectedMatrix_apply, expectedMatrix_witnessM0, Matrix.one_apply_eq]
  have hsq : ∫ ω, (witnessM0 ω 0 0) ^ 2 ∂rademacherSeqMeasure = 5 / 4 := by
    have heq : (fun ω : ℕ → ℝ ↦ (witnessM0 ω 0 0) ^ 2) =
        fun ω : ℕ → ℝ ↦ witnessScale (ω 0) ^ 2 := by
      ext ω
      change (witnessScale (ω 0) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 = _
      rw [Matrix.one_apply_eq, mul_one]
    rw [heq, integral_coord_comp 0 (measurable_witnessScale.pow_const 2),
      TauCeti.Probability.integral_rademacherMeasure]
    norm_num [witnessScale_apply]
  have hvar : ProbabilityTheory.variance (fun ω ↦ witnessM0 ω 0 0) rademacherSeqMeasure = 1 / 4 :=
    by
      rw [ProbabilityTheory.variance_eq_sub hlp]
      change (∫ ω, (witnessM0 ω 0 0) ^ 2 ∂rademacherSeqMeasure) -
        (∫ ω, witnessM0 ω 0 0 ∂rademacherSeqMeasure) ^ 2 = 1 / 4
      rw [hsq, hmean]; norm_num
  exact ⟨hvar, by rw [hvar]; norm_num⟩

/-! ### 2. Discrepancy 1: Sub-Gaussian Tail Prefactor `2` -/

/-- Counterexample showing that the prefactor `2` cannot be omitted in the sub-Gaussian tail bound:
the coordinate Rademacher random variable $X(\omega) = \omega_0$ on
`(ℕ → ℝ, rademacherSeqMeasure)` satisfies `IsSubgaussianRV`, has mean `0` and variance `1 > 0`, yet
violates $\mathbb{P}(|X| \ge t) \le \exp(-t^2 / K_1)$ for every $K_1 > 0$. -/
theorem erratum_subgaussian_unscaled_tail_counterexample :
    let X : (ℕ → ℝ) → ℝ := fun ω ↦ ω 0
    IsSubgaussianRV rademacherSeqMeasure X ∧
      ∫ ω, X ω ∂rademacherSeqMeasure = 0 ∧
      0 < ProbabilityTheory.variance X rademacherSeqMeasure ∧
      ¬ ∃ K₁ > (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
        rademacherSeqMeasure.real {ω | t ≤ |X ω|} ≤ Real.exp (-t ^ 2 / K₁) := by
  intro X
  have hmap : rademacherSeqMeasure.map X = TauCeti.Probability.rademacherMeasure :=
    map_coord_eq_rademacherMeasure 0
  have hae : ∀ᵐ ω ∂rademacherSeqMeasure, X ω = 1 ∨ X ω = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hmap
  have hsubG : IsSubgaussianRV rademacherSeqMeasure X :=
    isSubgaussianRV_of_ae_abs_le (measurable_pi_apply 0).aestronglyMeasurable zero_le_one
      (hae.mono fun _ hω ↦ by rcases hω with h | h <;> simp [h])
  have hmean : ∫ ω, X ω ∂rademacherSeqMeasure = 0 := by
    rw [integral_coord_comp 0 (g := fun r ↦ r) measurable_id,
      TauCeti.Probability.integral_id_rademacherMeasure]
  have hvar : 0 < ProbabilityTheory.variance X rademacherSeqMeasure := by
    have hsq : ∫ ω, X ω ^ 2 ∂rademacherSeqMeasure = 1 := by
      rw [integral_coord_comp 0 (g := fun r ↦ r ^ 2) (measurable_id.pow_const 2),
        TauCeti.Probability.integral_pow_rademacherMeasure 2]
      norm_num
    rw [ProbabilityTheory.variance_eq_sub hsubG.memLp_two]
    change 0 < (∫ ω, X ω ^ 2 ∂rademacherSeqMeasure) - (∫ ω, X ω ∂rademacherSeqMeasure) ^ 2
    rw [hsq, hmean]; norm_num
  refine ⟨hsubG, hmean, hvar, ?_⟩
  rintro ⟨K₁, hK₁, htail⟩
  refine rademacher_not_unscaled_subgaussian_tail ⟨K₁, hK₁, fun t ht ↦ ?_⟩
  have hmeas_set : MeasurableSet {x : ℝ | t ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have heq : TauCeti.Probability.rademacherMeasure.real {x : ℝ | t ≤ |x|} =
      rademacherSeqMeasure.real {ω | t ≤ |X ω|} := by
    rw [measureReal_def, measureReal_def, ← hmap,
      Measure.map_apply (f := X) (measurable_pi_apply 0) hmeas_set]
    rfl
  rw [heq]
  exact htail t ht

/-! ### 3. Discrepancy 2: Stale Matrix $\bar{M}^t$ vs Current Matrix $\bar{M}^{t+1}$ -/

/-- Stale-matrix primal subproblem objective placing $\bar{M}^t$ in the linear coupling term
$-\langle z_t, \bar{M}^t x \rangle$ while placing $\bar{M}^{t+1}$ in the quadratic penalty term
$\frac{\beta_t}{2}\|\bar{M}^{t+1} x - y_{t+1}\|^2$. -/
def staleXSubproblemObj {n : ℕ} (h φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (MBarCurr MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  h x - ⟪zCurr, MBarCurr.toEuclideanLin x⟫_ℝ +
    (βCurr / 2) * ‖MBarNext.toEuclideanLin x - yNext‖ ^ 2 + bregmanDivergence φ x xCurr

theorem staleXSubproblemObj_def {n : ℕ} (h φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (MBarCurr MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    staleXSubproblemObj h φ MBarCurr MBarNext yNext zCurr xCurr βCurr x =
      h x - ⟪zCurr, MBarCurr.toEuclideanLin x⟫_ℝ +
        (βCurr / 2) * ‖MBarNext.toEuclideanLin x - yNext‖ ^ 2 +
        bregmanDivergence φ x xCurr := by rfl

/-- Exact difference between `staleXSubproblemObj` and `xSubproblemObj`:
$g_{\mathrm{stale}}^{t+1}(x) - g^{t+1}(x) = \langle z_t, (\bar{M}^{t+1} - \bar{M}^t) x \rangle$. -/
theorem staleXSubproblemObj_sub_xSubproblemObj {n : ℕ} (h φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (MBarCurr MBarNext : Matrix (Fin n) (Fin n) ℝ)
    (yNext zCurr xCurr : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    staleXSubproblemObj h φ MBarCurr MBarNext yNext zCurr xCurr βCurr x -
        xSubproblemObj h φ MBarNext yNext zCurr xCurr βCurr x =
      ⟪zCurr, (MBarNext - MBarCurr).toEuclideanLin x⟫_ℝ := by
  rw [staleXSubproblemObj_def, xSubproblemObj_def, map_sub, LinearMap.sub_apply, inner_sub_right]
  ring

/-- Smooth quadratic objective $h(x) = \frac{1}{2}\|x\|^2$ on $\mathbb{R}^2$. -/
def witnessH (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem witnessH_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessH x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

@[simp, grind =]
theorem witnessH_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessH x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Nonsmooth proper lower-semicontinuous penalty $P(y) = 2\|y\|$ on $\mathbb{R}^2$. -/
def witnessP (y : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((2 * ‖y‖ : ℝ) : EReal)

theorem witnessP_def (y : EuclideanSpace ℝ (Fin 2)) :
    witnessP y = ((2 * ‖y‖ : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem witnessP_apply (y : EuclideanSpace ℝ (Fin 2)) :
    witnessP y = ((2 * ‖y‖ : ℝ) : EReal) := by rfl

/-- Smoothness $h \in C^2(\mathbb{R}^2)$ of `witnessH`. -/
theorem contDiff_witnessH : ContDiff ℝ 2 witnessH := by
  rw [funext witnessH_def]
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

private lemma hasGradientAt_witnessH (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt witnessH x x := by
  rw [funext witnessH_def]
  simpa using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 x

@[simp]
private lemma gradient_witnessH (x : EuclideanSpace ℝ (Fin 2)) :
    gradient witnessH x = x :=
  (hasGradientAt_witnessH x).gradient

/-- Bounded-Hessian bound $-I_2 \preceq \nabla^2 h(x) \preceq I_2$ for `witnessH` with $\gamma = 1$.
-/
theorem hasBoundedHessian_witnessH : HasBoundedHessian 1 witnessH := by
  have hquad : witnessH = quadraticObj ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := by
    ext x
    have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x = x :=
      WithLp.ofLp_injective 2 (one_mulVec x.ofLp)
    rw [witnessH_apply, quadraticObj_apply, map_smul, LinearMap.smul_apply, hone,
      inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_left, add_zero, add_zero]
  have hhess : ∀ x, Optimization.hessianMatrix witnessH x = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro x
    rw [hquad, hessianMatrix_quadraticObj, Matrix.transpose_smul, Matrix.transpose_one, ← add_smul]
    norm_num
  rw [hasBoundedHessian_iff]
  intro x
  rw [hhess x, one_smul, sub_self]
  have h12 : (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h12]
  exact ⟨(Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).posSemidef.smul (by norm_num),
    Matrix.PosSemidef.zero⟩

/-- Vanishing of the bounded-Hessian proximal generator `boundedHessianPhi 1 witnessH = 0`. -/
@[simp]
theorem boundedHessianPhi_witnessH :
    boundedHessianPhi 1 witnessH = 0 := by
  ext x; simp [boundedHessianPhi_apply, witnessH_apply]

/-- Properness, lower semicontinuity, and non-differentiability at the origin of `witnessP`. -/
theorem isProper_and_lsc_witnessP :
    IsProperEReal witnessP ∧ LowerSemicontinuous witnessP ∧
      ¬ DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * ‖y‖) 0 := by
  have hlsc : LowerSemicontinuous witnessP := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    change IsOpen {y : EuclideanSpace ℝ (Fin 2) | a < witnessP y}
    induction a using EReal.rec with
    | bot =>
      have heq : {y : EuclideanSpace ℝ (Fin 2) | ⊥ < witnessP y} = Set.univ := by
        ext y; simp only [Set.mem_ofPred_eq, witnessP_apply, EReal.bot_lt_coe, Set.mem_univ]
      rw [heq]; exact isOpen_univ
    | coe r =>
      have heq : {y : EuclideanSpace ℝ (Fin 2) | (r : EReal) < witnessP y} =
          {y : EuclideanSpace ℝ (Fin 2) | r < 2 * ‖y‖} := by
        ext y; simp only [Set.mem_ofPred_eq, witnessP_apply, EReal.coe_lt_coe_iff]
      rw [heq]; exact isOpen_lt continuous_const (continuous_const.mul continuous_norm)
    | top =>
      have heq : {y : EuclideanSpace ℝ (Fin 2) | ⊤ < witnessP y} = ∅ := by
        ext y; simp
      rw [heq]; exact isOpen_empty
  refine ⟨isProperEReal_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, hlsc, ?_⟩
  intro hdiff
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ t • e₀) 0 :=
    differentiableAt_id.smul_const e₀
  have h0 : (0 : ℝ) • e₀ = 0 := zero_smul ℝ e₀
  rw [← h0] at hdiff
  have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 2 : ℝ) * (2 * ‖t • e₀‖)) 0 :=
    (hdiff.comp 0 hline).const_mul (1 / 2 : ℝ)
  have habs : (fun t : ℝ ↦ (1 / 2 : ℝ) * (2 * ‖t • e₀‖)) = abs := by
    ext t; simp [e₀, norm_smul, Real.norm_eq_abs]
  rw [habs] at hcomp
  exact not_differentiableAt_abs_zero hcomp

/-- Counterexample showing that using the stale matrix $\bar{M}^t$ instead of $\bar{M}^{t+1}$ in the
linear coupling term of the $x$-subproblem breaks both the Augmented Lagrangian difference identity
and the primal stationarity relation: along a realization of `witnessMSeq` under
`samplingSchedule true 1 1` with `MBar 1 ≠ MBar 2`, `yNext = 0` minimizes the `y`-subproblem and
`xNext` is the unique global minimizer and critical point of `staleXSubproblemObj`, yet the
Augmented Lagrangian difference identity fails between `xNext` and `xCurr` and
$\nabla h(x_{t+1}) - (\bar{M}^{t+1})^T z_{t+1} \ne -\nabla \phi(x_{t+1}) + \nabla \phi(x_t)$. -/
theorem erratum_stale_matrix_counterexample :
    let ωStar : ℕ → ℝ := fun k ↦ if k = 1 then -1 else 1
    let θ := samplingSchedule true 1 1
    let MBarCurr := sampleMeanMatrix (fun k ↦ witnessMSeq k ωStar) θ 1
    let MBarNext := sampleMeanMatrix (fun k ↦ witnessMSeq k ωStar) θ 2
    let φ := boundedHessianPhi 1 witnessH
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let xCurr : EuclideanSpace ℝ (Fin 2) := 0
    let yNext : EuclideanSpace ℝ (Fin 2) := 0
    let zCurr : EuclideanSpace ℝ (Fin 2) := e₀
    let βCurr : ℝ := 1
    let gStale := staleXSubproblemObj witnessH φ MBarCurr MBarNext yNext zCurr xCurr βCurr
    let xNext : EuclideanSpace ℝ (Fin 2) := (8 / 41 : ℝ) • e₀
    let zNext : EuclideanSpace ℝ (Fin 2) := zCurr - βCurr • (MBarNext.toEuclideanLin xNext - yNext)
    ContDiff ℝ 2 witnessH ∧ HasBoundedHessian 1 witnessH ∧
      IsProperEReal witnessP ∧ LowerSemicontinuous witnessP ∧
      HasFullRankExpectation rademacherSeqMeasure witnessM0 ∧
      HasSurjectiveBoundedVar rademacherSeqMeasure witnessM0 ∧
      MBarCurr ≠ MBarNext ∧
      IsMinOn (fun y ↦ witnessP y +
        ((⟪zCurr, y⟫_ℝ + (βCurr / 2) * ‖MBarNext.toEuclideanLin xCurr - y‖ ^ 2 : ℝ) : EReal))
        Set.univ yNext ∧
      IsMinOn gStale Set.univ xNext ∧
      criticalSetReal gStale = {xNext} ∧
      (augLagrangianSmoothPart witnessH βCurr MBarNext xNext yNext zCurr -
          augLagrangianSmoothPart witnessH βCurr MBarNext xCurr yNext zCurr) +
        (bregmanDivergence φ xNext xCurr - bregmanDivergence φ xCurr xCurr) ≠
        gStale xNext - gStale xCurr ∧
      gradient witnessH xNext - MBarNextᵀ.toEuclideanLin zNext ≠
        -gradient φ xNext + gradient φ xCurr := by
  intro ωStar θ MBarCurr MBarNext φ e₀ xCurr yNext zCurr βCurr gStale xNext zNext
  have hθ1 : θ 1 = 1 := by simp [θ, samplingSchedule_def]
  have hθ2 : θ 2 = 4 := by norm_num [θ, samplingSchedule_def]
  have hMCurr : MBarCurr = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp only [MBarCurr]
    rw [sampleMeanMatrix_def, hθ1, Finset.Icc_self, Finset.sum_singleton, witnessMSeq_def]
    norm_num [ωStar, witnessScale_apply]
  have hMNext : MBarNext = (5 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    dsimp only [MBarNext]
    rw [sampleMeanMatrix_def, hθ2]
    have hIcc : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
    rw [hIcc]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sum_apply, witnessMSeq_apply, smul_eq_mul]
    norm_num [ωStar, witnessScale_apply]
    ring
  have hMne : MBarCurr ≠ MBarNext := by
    intro heq
    have h00 := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) heq
    rw [hMCurr, hMNext] at h00
    norm_num at h00
  have hone_lin : ∀ v : EuclideanSpace ℝ (Fin 2),
      (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v :=
    fun v ↦ WithLp.ofLp_injective 2 (one_mulVec v.ofLp)
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hy_min : IsMinOn (fun y ↦ witnessP y +
      ((⟪zCurr, y⟫_ℝ + (βCurr / 2) * ‖MBarNext.toEuclideanLin xCurr - y‖ ^ 2 : ℝ) : EReal))
      Set.univ yNext := by
    rw [isMinOn_iff]
    intro y _
    dsimp only [yNext, xCurr, zCurr, βCurr]
    rw [witnessP_apply, witnessP_apply, map_zero, zero_sub, norm_neg, norm_zero, mul_zero,
      inner_zero_right]
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hcs : -‖y‖ ≤ ⟪e₀, y⟫_ℝ := by
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm e₀ y)
      simpa [he0_norm] using h1
    nlinarith [norm_nonneg y, sq_nonneg ‖y‖]
  have hφ0 : φ = 0 := boundedHessianPhi_witnessH
  have hbreg0 : ∀ u v : EuclideanSpace ℝ (Fin 2),
      bregmanDivergence (0 : EuclideanSpace ℝ (Fin 2) → ℝ) u v = 0 := by
    intro u v; rw [bregmanDivergence_def]; simp
  have hgStale_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      gStale x = (41 / 32 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ⟪e₀, x⟫_ℝ := by
    intro x
    dsimp only [gStale, xCurr, yNext, zCurr, βCurr]
    rw [staleXSubproblemObj_def, hφ0, hbreg0, witnessH_apply, hMCurr, hMNext,
      sub_zero, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hone_lin,
      inner_smul_right, norm_smul, Real.norm_eq_abs]
    norm_num
    ring
  have hgStale_sq : ∀ x : EuclideanSpace ℝ (Fin 2),
      gStale x - gStale xNext = (41 / 32 : ℝ) * ‖x - xNext‖ ^ 2 := by
    intro x
    dsimp only [xNext]
    rw [hgStale_eq x, hgStale_eq ((8 / 41 : ℝ) • e₀), norm_sub_sq_real, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, he0_norm,
      real_inner_comm x e₀]
    norm_num
    ring
  have hx_min : IsMinOn gStale Set.univ xNext := by
    rw [isMinOn_iff]
    intro x _
    have h := hgStale_sq x
    nlinarith [sq_nonneg ‖x - xNext‖]
  have hgStale_grad : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt gStale ((41 / 16 : ℝ) • (x - xNext)) x := by
    intro x
    have h1 : HasGradientAt
        (fun u : EuclideanSpace ℝ (Fin 2) ↦ (41 / 16 : ℝ) / 2 * ‖u‖ ^ 2 + 0)
        ((41 / 16 : ℝ) • x) x :=
      TauCeti.hasGradientAt_mul_norm_sq_add (41 / 16 : ℝ) 0 x
    rw [hasGradientAt_iff_hasFDerivAt] at h1 ⊢
    have h2 : HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪(1 / 2 : ℝ) • e₀, u⟫_ℝ)
        (innerSL ℝ ((1 / 2 : ℝ) • e₀)) x :=
      (innerSL ℝ ((1 / 2 : ℝ) • e₀)).hasFDerivAt
    have hsub := (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
      change gStale u = (41 / 16 : ℝ) / 2 * ‖u‖ ^ 2 + 0 - ⟪(1 / 2 : ℝ) • e₀, u⟫_ℝ
      rw [hgStale_eq u, inner_smul_left, RCLike.conj_to_real]
      ring)
    refine hsub.congr_fderiv ?_
    ext v
    change ⟪(41 / 16 : ℝ) • x, v⟫_ℝ - ⟪(1 / 2 : ℝ) • e₀, v⟫_ℝ =
      ⟪(41 / 16 : ℝ) • (x - xNext), v⟫_ℝ
    dsimp only [xNext]
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have hgStale_cd : ContDiff ℝ 1 gStale := by
    rw [funext hgStale_eq]
    exact (contDiff_const.mul (contDiff_norm_sq ℝ)).sub
      (contDiff_const.mul (innerSL ℝ e₀).contDiff)
  have hcrit : criticalSetReal gStale = {xNext} := by
    ext x
    rw [mem_criticalSetReal_iff_gradient_eq_zero hgStale_cd.contDiffAt,
      (hgStale_grad x).gradient, Set.mem_singleton_iff, smul_eq_zero]
    constructor
    · rintro (hnum | hsub)
      · norm_num at hnum
      · exact sub_eq_zero.mp hsub
    · rintro rfl; simp
  have hfail_diff :
      (augLagrangianSmoothPart witnessH βCurr MBarNext xNext yNext zCurr -
          augLagrangianSmoothPart witnessH βCurr MBarNext xCurr yNext zCurr) +
        (bregmanDivergence φ xNext xCurr - bregmanDivergence φ xCurr xCurr) ≠
        gStale xNext - gStale xCurr := by
    rw [augLagrangianSmoothPart_sub_add_bregman_eq_xSubproblemObj_sub]
    intro heq
    have h1 := staleXSubproblemObj_sub_xSubproblemObj witnessH φ MBarCurr MBarNext yNext zCurr
      xCurr βCurr xNext
    have h2 := staleXSubproblemObj_sub_xSubproblemObj witnessH φ MBarCurr MBarNext yNext zCurr
      xCurr βCurr xCurr
    change gStale xNext - _ = _ at h1
    change gStale xCurr - _ = _ at h2
    have hdiff : ⟪zCurr, (MBarNext - MBarCurr).toEuclideanLin xNext⟫_ℝ -
        ⟪zCurr, (MBarNext - MBarCurr).toEuclideanLin xCurr⟫_ℝ = 0 := by
      linarith
    dsimp only [xCurr, zCurr, xNext] at hdiff
    rw [map_zero, inner_zero_right, sub_zero, map_smul, hMNext, hMCurr, ← sub_smul, map_smul,
      LinearMap.smul_apply, hone_lin, smul_smul, inner_smul_right, real_inner_self_eq_norm_sq,
      he0_norm] at hdiff
    norm_num at hdiff
  have hfail_lem4 :
      gradient witnessH xNext - MBarNextᵀ.toEuclideanLin zNext ≠
        -gradient φ xNext + gradient φ xCurr := by
    have hgrad0 : gradient (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = 0 := by
      ext u i
      rw [show gradient (0 : EuclideanSpace ℝ (Fin 2) → ℝ) u = 0 from
        (hasGradientAt_const u (0 : ℝ)).gradient]
      rfl
    rw [gradient_witnessH, hφ0, hgrad0]
    dsimp only [zNext, zCurr, βCurr, yNext, xNext]
    rw [hMNext, Matrix.transpose_smul, Matrix.transpose_one, sub_zero, one_smul, map_smul,
      LinearMap.smul_apply, hone_lin, map_smul, LinearMap.smul_apply, hone_lin, smul_sub,
      smul_smul, smul_smul]
    rw [← sub_smul, ← sub_smul, Pi.zero_apply, Pi.zero_apply, neg_zero, add_zero]
    intro heq
    have hnorm := congr_arg norm heq
    rw [norm_smul, Real.norm_eq_abs, he0_norm, norm_zero] at hnorm
    norm_num at hnorm
  exact ⟨contDiff_witnessH, hasBoundedHessian_witnessH, isProper_and_lsc_witnessP.1,
    isProper_and_lsc_witnessP.2.1, hasFullRank_and_surjectiveBoundedVar_witnessM0.2.1,
    hasFullRank_and_surjectiveBoundedVar_witnessM0.2.2, hMne, hy_min, hx_min, hcrit,
    hfail_diff, hfail_lem4⟩

/-! ### 4. Discrepancy 3: Unsquared vs Squared Empirical Lipschitz Constants -/

/-- Unsquared Bounded-Hessian Adaptive Penalty Oracle using threshold constants $24\gamma$ and
$96\gamma$ derived from the unsquared sum $L^e_{\nabla h + \nabla \phi} + L^e_{\nabla \phi} \le
3\gamma$. -/
def apoBoundedUnsquared {n : ℕ} [NeZero n] (β : ℝ) (MBar : Matrix (Fin n) (Fin n) ℝ)
    (γ ε : ℝ) : ℝ :=
  let σTilde := gramMinEig MBar
  if σTilde = 0 then β
  else if ((1 + 0.5 * ε) * (24 * γ)) / (σTilde * β) < σTilde * β + γ ∧
      σTilde * β + γ < ((1 + 2 * ε) * (24 * γ)) / (σTilde * β) then β
  else (-γ + Real.sqrt (γ ^ 2 + (1 + ε) * 96 * γ)) / (2 * σTilde)

theorem apoBoundedUnsquared_def {n : ℕ} [NeZero n] (β : ℝ) (MBar : Matrix (Fin n) (Fin n) ℝ)
    (γ ε : ℝ) :
    apoBoundedUnsquared β MBar γ ε =
      (let σTilde := gramMinEig MBar
       if σTilde = 0 then β
       else if ((1 + 0.5 * ε) * (24 * γ)) / (σTilde * β) < σTilde * β + γ ∧
           σTilde * β + γ < ((1 + 2 * ε) * (24 * γ)) / (σTilde * β) then β
       else (-γ + Real.sqrt (γ ^ 2 + (1 + ε) * 96 * γ)) / (2 * σTilde)) := by rfl

private lemma empiricalLipschitz_scale_single_step {n : ℕ} (c : ℝ) (hc : 0 ≤ c)
    {e : EuclideanSpace ℝ (Fin n)} (he : e ≠ 0) :
    let x : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦ if t = 0 then e else 0
    empiricalLipschitz (fun u : EuclideanSpace ℝ (Fin n) ↦ c • u) x = c := by
  intro x
  have h10 : x 1 ≠ x 0 := by
    dsimp only [x]; simp [he.symm]
  have hbound : eEmpiricalLipschitz (fun u : EuclideanSpace ℝ (Fin n) ↦ c • u) x ≤
      ENNReal.ofReal c ∧
      empiricalLipschitz (fun u : EuclideanSpace ℝ (Fin n) ↦ c • u) x ≤ c :=
    eEmpiricalLipschitz_le_of_bound hc fun t ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]
  refine le_antisymm hbound.2 ?_
  have hpos : 0 < ‖x 1 - x 0‖ := norm_sub_pos_iff.mpr h10
  have hsec := norm_sub_le_empiricalLipschitz_mul (fun u : EuclideanSpace ℝ (Fin n) ↦ c • u)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound.1) 0
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc] at hsec
  exact le_of_mul_le_mul_right hsec hpos

private lemma unsquared_rho_le_modulus {n : ℕ} [NeZero n] {γ βCurr : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 2 h) (hγ : 0 ≤ γ) (hβ : 0 ≤ βCurr)
    (yNext zCurr xCurr xNext : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (hmin : IsMinOn (xSubproblemObj h (boundedHessianPhi γ h) 1 yNext zCurr xCurr βCurr)
      Set.univ xNext)
    (hne : xNext ≠ xCurr)
    (hdec : xSubproblemObj h (boundedHessianPhi γ h) 1 yNext zCurr xCurr βCurr xNext -
      xSubproblemObj h (boundedHessianPhi γ h) 1 yNext zCurr xCurr βCurr xCurr ≤
      -(ρ / 2) * ‖xNext - xCurr‖ ^ 2) :
    ρ ≤ γ + βCurr := by
  let Iₙ : Matrix (Fin n) (Fin n) ℝ := 1
  let g := xSubproblemObj h (boundedHessianPhi γ h) Iₙ yNext zCurr xCurr βCurr
  have hh_diff : DifferentiableAt ℝ h xCurr := hh.differentiable (by norm_num) xCurr
  have hcrit_x : xNext ∈ criticalSetReal g :=
    (mem_criticalSetReal_xSubproblemObj_boundedHessianPhi_iff_isMinOn Iₙ yNext zCurr xCurr xNext
      hh_diff hγ hβ).mpr hmin
  have hcd_g : ContDiff ℝ 1 g := by
    have hmin_eq := xSubproblemObj_boundedHessianPhi_quadratic_eq (γ := γ) Iₙ yNext zCurr xCurr
      βCurr hh_diff
    dsimp only [g]
    rw [funext hmin_eq]
    let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (boundedHessianXUpdateMatrix βCurr γ Iₙ)
    exact ((contDiff_const.mul (contDiff_id.inner ℝ L.contDiff)).add
      (innerSL ℝ _).contDiff).add contDiff_const
  have hgrad0 : gradient g xNext = 0 :=
    (mem_criticalSetReal_iff_gradient_eq_zero hcd_g.contDiffAt).mp hcrit_x
  have hsc := strongConvexOn_xSubproblemObj_boundedHessianPhi (γ := γ) Iₙ yNext zCurr xCurr
    hh_diff hγ hβ
  have hhi := (hsc.2.2.2.1 xNext xCurr).2
  change g xCurr - g xNext - ⟪gradient g xNext, xCurr - xNext⟫_ℝ ≤
    ((γ + βCurr * gramMaxEig Iₙ) / 2) * ‖xCurr - xNext‖ ^ 2 at hhi
  have hmax1 : gramMaxEig Iₙ = 1 := by
    obtain ⟨u, hu, _⟩ := exists_unit_norm_sq_eq_gramMinEig Iₙ
    have hone : Iₙ.toEuclideanLin u = u := WithLp.ofLp_injective 2 (one_mulVec u.ofLp)
    have hsand := (gramMinEig_mul_norm_sq_le Iₙ u).2
    rw [hone, hu, one_pow, mul_one] at hsand
    have hle1 : gramMaxEig Iₙ ≤ 1 := by
      rw [gramMaxEig_eq_norm_sq]
      have hop : ‖Iₙ‖ ≤ 1 := by simp [Iₙ]
      nlinarith [norm_nonneg Iₙ]
    linarith
  rw [hgrad0, inner_zero_left, sub_zero, hmax1, mul_one, norm_sub_rev xCurr xNext] at hhi
  change g xNext - g xCurr ≤ -(ρ / 2) * ‖xNext - xCurr‖ ^ 2 at hdec
  have hnsq_pos : 0 < ‖xNext - xCurr‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hcomb : (ρ / 2) * ‖xNext - xCurr‖ ^ 2 ≤ ((γ + βCurr) / 2) * ‖xNext - xCurr‖ ^ 2 := by
    linarith
  linarith [le_of_mul_le_mul_right hcomb hnsq_pos]

/-- Counterexample showing that unsquared empirical Lipschitz constants fail on $\mathbb{R}^2$ with
$\gamma = 10$, $h(x) = -5\|x\|^2$, and $\phi = \mathrm{boundedHessianPhi}\,10\,h$:
1. the unsquared secant bounds $\|\nabla \phi(x_1) - \nabla \phi(x_0)\|^2 \le
   L^e_{\nabla \phi}(x)\|x_1 - x_0\|^2$ and $\|(\nabla h + \nabla \phi)(x_1) -
   (\nabla h + \nabla \phi)(x_0)\|^2 \le L^e_{\nabla h + \nabla \phi}(x)\|x_1 - x_0\|^2$ both fail
   (`400 > 20` and `100 > 10`);
2. the unsquared supremum identity $\sup_t \xi_t = L^e_{\nabla \phi}(x)$ fails (`400 ≠ 20`);
3. with $M \equiv I_2$ ($\sigma = 1$), $\epsilon = 1$, and $\beta_0 = 1000$, `apoBoundedUnsquared`
   resets and stabilizes at $\beta_1 = (-10 + \sqrt{2020}) / 2$, every valid decrease modulus on
   non-stationary steps satisfies $\rho \le \gamma + \beta_1$, yet
   $\gamma + \beta_1 < \frac{8}{\beta_1 \sigma}(L^e_{\nabla h + \nabla \phi}(x)^2 +
   L^e_{\nabla \phi}(x)^2)$, making the telescoping constant
   $C_1 = -\frac{1}{2}(\rho - \frac{8(\mu + \nu)}{\sigma \beta_1})$ strictly positive. -/
theorem erratum_unsquared_empiricalLipschitz_counterexample :
    let γ : ℝ := 10
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ -(γ / 2) * ‖u‖ ^ 2
    let φ := boundedHessianPhi γ h
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then e₀ else 0
    let ξ : ℕ → ℝ := Nat.rec 0 fun t ξCurr ↦
      (generalAPO h φ I₂ 0 0 (x t) (x (t + 1)) 1 0 ξCurr 1).2.2
    let βSeq : ℕ → ℝ := Nat.rec 1000 fun _ βCurr ↦ apoBoundedUnsquared βCurr I₂ γ 1
    let μSq := empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x ^ 2
    let νSq := empiricalLipschitz (gradient φ) x ^ 2
    ContDiff ℝ 2 h ∧ HasBoundedHessian γ h ∧
      IsBoundedTrajectory x (fun _ ↦ 0) (fun _ ↦ 0) ∧
      empiricalLipschitz (gradient φ) x = 20 ∧
      empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x = 10 ∧
      ¬ (‖gradient φ (x 1) - gradient φ (x 0)‖ ^ 2 ≤
          empiricalLipschitz (gradient φ) x * ‖x 1 - x 0‖ ^ 2) ∧
      ¬ (‖(gradient h (x 1) + gradient φ (x 1)) - (gradient h (x 0) + gradient φ (x 0))‖ ^ 2 ≤
          empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x * ‖x 1 - x 0‖ ^ 2) ∧
      (⨆ t : ℕ, ξ t) = 400 ∧
      (⨆ t : ℕ, ξ t) ≠ empiricalLipschitz (gradient φ) x ∧
      (∀ k ≥ 1, βSeq k = βSeq 1) ∧
      (∀ (yNext zCurr xCurr xNext : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ),
        IsMinOn (xSubproblemObj h φ I₂ yNext zCurr xCurr (βSeq 1)) Set.univ xNext →
        xNext ≠ xCurr →
        xSubproblemObj h φ I₂ yNext zCurr xCurr (βSeq 1) xNext -
          xSubproblemObj h φ I₂ yNext zCurr xCurr (βSeq 1) xCurr ≤
          -(ρ / 2) * ‖xNext - xCurr‖ ^ 2 →
        ρ ≤ γ + βSeq 1) ∧
      γ + βSeq 1 < (8 / (βSeq 1 * gramMinEig I₂)) * (μSq + νSq) ∧
      (∀ ρ ≤ γ + βSeq 1,
        0 < -(1 / 2 : ℝ) * (ρ - (8 * (μSq + νSq)) / (gramMinEig I₂ * βSeq 1))) := by
  intro γ I₂ h φ e₀ x ξ βSeq μSq νSq
  have hh_cd : ContDiff ℝ 2 h := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hh_grad : ∀ u : EuclideanSpace ℝ (Fin 2), gradient h u = (-10 : ℝ) • u := fun u ↦ by
    have hg : HasGradientAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (-10 / 2 : ℝ) * ‖v‖ ^ 2 + 0)
        ((-10 : ℝ) • u) u := by
      simpa using TauCeti.hasGradientAt_mul_norm_sq_add (-10 : ℝ) 0 u
    exact (hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by dsimp [h, γ]; ring))
      |>.gradient
  have hφ_grad : gradient φ = fun u : EuclideanSpace ℝ (Fin 2) ↦ (20 : ℝ) • u := by
    funext u
    have hd : DifferentiableAt ℝ h u := hh_cd.differentiable (by norm_num) u
    rw [gradient_boundedHessianPhi_eq γ hd, hh_grad u]
    dsimp only [γ]
    rw [← sub_smul]
    norm_num
  have hsum_grad : (fun u ↦ gradient h u + gradient φ u) =
      fun u : EuclideanSpace ℝ (Fin 2) ↦ (10 : ℝ) • u := by
    funext u
    have hφu := congr_fun hφ_grad u
    rw [hh_grad u, hφu, ← add_smul]
    norm_num
  have hh_bh : HasBoundedHessian γ h := by
    have hquad : h = quadraticObj ((-5 : ℝ) • I₂) 0 0 := by
      ext u
      have hone : I₂.toEuclideanLin u = u := WithLp.ofLp_injective 2 (one_mulVec u.ofLp)
      rw [quadraticObj_apply, map_smul, LinearMap.smul_apply, hone, inner_smul_right,
        real_inner_self_eq_norm_sq, inner_zero_left, add_zero, add_zero]
      dsimp only [h, γ]; ring
    rw [hasBoundedHessian_iff]
    intro u
    rw [hquad, hessianMatrix_quadraticObj, Matrix.transpose_smul, Matrix.transpose_one]
    have h1 : ((-5 : ℝ) • I₂ + (-5 : ℝ) • I₂) + γ • I₂ = 0 := by
      ext i j
      simp only [I₂, γ, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
      ring
    have h2 : γ • I₂ - ((-5 : ℝ) • I₂ + (-5 : ℝ) • I₂) = (20 : ℝ) • I₂ := by
      ext i j
      simp only [I₂, γ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h1, h2]
    exact ⟨Matrix.PosSemidef.zero,
      (Matrix.PosDef.one : I₂.PosDef).posSemidef.smul (by norm_num)⟩
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he0_ne : e₀ ≠ 0 := by intro h0; simp [h0] at he0_norm
  have hbdd : IsBoundedTrajectory x (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [isBoundedTrajectory_iff_exists_bound]
    refine ⟨1, zero_lt_one, fun t ↦ ?_⟩
    dsimp only [x]
    split_ifs <;> simp [he0_norm]
  have hlip_φ : empiricalLipschitz (gradient φ) x = 20 := by
    rw [hφ_grad]; exact empiricalLipschitz_scale_single_step 20 (by norm_num) he0_ne
  have hlip_sum : empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x = 10 := by
    rw [hsum_grad]; exact empiricalLipschitz_scale_single_step 10 (by norm_num) he0_ne
  have hfail_eq3 : ¬ (‖gradient φ (x 1) - gradient φ (x 0)‖ ^ 2 ≤
      empiricalLipschitz (gradient φ) x * ‖x 1 - x 0‖ ^ 2) := by
    rw [hlip_φ, hφ_grad]
    dsimp only [x]
    simp only [↓reduceIte, one_ne_zero, smul_zero, zero_sub, norm_neg, he0_norm]
    rw [norm_smul, Real.norm_eq_abs, he0_norm]
    norm_num
  have hfail_eq4 : ¬ (‖(gradient h (x 1) + gradient φ (x 1)) -
      (gradient h (x 0) + gradient φ (x 0))‖ ^ 2 ≤
      empiricalLipschitz (fun u ↦ gradient h u + gradient φ u) x * ‖x 1 - x 0‖ ^ 2) := by
    rw [hlip_sum]
    change ¬ (‖(fun u ↦ gradient h u + gradient φ u) (x 1) -
        (fun u ↦ gradient h u + gradient φ u) (x 0)‖ ^ 2 ≤ 10 * ‖x 1 - x 0‖ ^ 2)
    rw [hsum_grad]
    dsimp only [x]
    simp only [↓reduceIte, one_ne_zero, smul_zero, zero_sub, norm_neg, he0_norm]
    rw [norm_smul, Real.norm_eq_abs, he0_norm]
    norm_num
  have hI2_eig : gramMinEig I₂ = 1 := gramMinEig_one
  have hξ1 : ξ 1 = 400 := by
    change (generalAPO h φ I₂ 0 0 (x 0) (x 1) 1 0 0 1).2.2 = 400
    have hx10 : x 1 ≠ x 0 := by dsimp [x]; simp [he0_ne.symm]
    have hgrad_diff : ‖gradient φ (x 1) - gradient φ (x 0)‖ ^ 2 / ‖x 1 - x 0‖ ^ 2 = 400 := by
      rw [hφ_grad]; dsimp only [x]
      simp only [↓reduceIte, one_ne_zero, smul_zero, zero_sub, norm_neg, he0_norm]
      rw [norm_smul, Real.norm_eq_abs, he0_norm]
      norm_num
    rw [generalAPO_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hx10]
    dsimp only
    rw [hI2_eig, hgrad_diff]
    split_ifs <;> norm_num
  have hξ_succ : ∀ t : ℕ, ξ (t + 1) = 400 := by
    intro t
    induction t with
    | zero => exact hξ1
    | succ t ih =>
      change (generalAPO h φ I₂ 0 0 (x (t + 1)) (x (t + 2)) 1 0 (ξ (t + 1)) 1).2.2 = 400
      have hxeq : x (t + 2) = x (t + 1) := rfl
      rw [generalAPO_def, ite_eq_left_iff.mpr fun hne ↦ absurd hxeq hne, ih]
  have hξ_sup : (⨆ t : ℕ, ξ t) = 400 := by
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun t ↦ ?_) (fun w hw ↦ ⟨1, ?_⟩)
    · cases t with
      | zero => change (0 : ℝ) ≤ 400; norm_num
      | succ t => rw [hξ_succ t]
    · rwa [hξ1]
  have hβ1_eq : βSeq 1 = (-10 + Real.sqrt 2020) / 2 := by
    change apoBoundedUnsquared 1000 I₂ γ 1 = (-10 + Real.sqrt 2020) / 2
    rw [apoBoundedUnsquared_def]
    dsimp only [γ]
    rw [hI2_eig]
    norm_num
  have hsqrt_bounds : 44 < Real.sqrt 2020 ∧ Real.sqrt 2020 < 45 := by
    constructor
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 44)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 45)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hβ1_bounds : 17 < βSeq 1 ∧ βSeq 1 < 17.5 := by
    rw [hβ1_eq]
    exact ⟨by linarith [hsqrt_bounds.1], by linarith [hsqrt_bounds.2]⟩
  have hβ1_prod : βSeq 1 * (βSeq 1 + 10) = 480 := by
    rw [hβ1_eq]
    have hsq : (Real.sqrt 2020) ^ 2 = 2020 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hβ_step : apoBoundedUnsquared (βSeq 1) I₂ γ 1 = βSeq 1 := by
    rw [apoBoundedUnsquared_def]
    dsimp only [γ]
    rw [hI2_eig]
    have hpos : 0 < 1 * βSeq 1 := by linarith [hβ1_bounds.1]
    have hwin : ((1 + 0.5 * 1) * (24 * 10)) / (1 * βSeq 1) < 1 * βSeq 1 + 10 ∧
        1 * βSeq 1 + 10 < ((1 + 2 * 1) * (24 * 10)) / (1 * βSeq 1) := by
      refine ⟨(div_lt_iff₀ hpos).mpr ?_, (lt_div_iff₀ hpos).mpr ?_⟩ <;> nlinarith [hβ1_prod]
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 one_ne_zero,
      ite_eq_left_iff.mpr fun hnot ↦ absurd hwin hnot]
  have hβ_stab : ∀ k ≥ 1, βSeq k = βSeq 1 := by
    have hind : ∀ j : ℕ, βSeq (1 + j) = βSeq 1 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        change apoBoundedUnsquared (βSeq (1 + j)) I₂ γ 1 = βSeq 1
        rw [ih, hβ_step]
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hind j
  have hρ_upper : ∀ (yNext zCurr xCurr xNext : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ),
      IsMinOn (xSubproblemObj h φ I₂ yNext zCurr xCurr (βSeq 1)) Set.univ xNext →
      xNext ≠ xCurr →
      xSubproblemObj h φ I₂ yNext zCurr xCurr (βSeq 1) xNext -
        xSubproblemObj h φ I₂ yNext zCurr xCurr (βSeq 1) xCurr ≤
        -(ρ / 2) * ‖xNext - xCurr‖ ^ 2 →
      ρ ≤ γ + βSeq 1 := fun yNext zCurr xCurr xNext ρ ↦
    unsquared_rho_le_modulus hh_cd (by dsimp [γ]; norm_num) (by linarith [hβ1_bounds.1])
      yNext zCurr xCurr xNext ρ
  have hthresh_fail :
      γ + βSeq 1 < (8 / (βSeq 1 * gramMinEig I₂)) * (μSq + νSq) := by
    rw [hI2_eig, mul_one]
    dsimp only [μSq, νSq, γ]
    rw [hlip_sum, hlip_φ]
    have hβ1_pos : 0 < βSeq 1 := by linarith [hβ1_bounds.1]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hβ1_pos]
    nlinarith [hβ1_bounds.2]
  refine ⟨hh_cd, hh_bh, hbdd, hlip_φ, hlip_sum, hfail_eq3, hfail_eq4, hξ_sup,
    by rw [hξ_sup, hlip_φ]; norm_num, hβ_stab, hρ_upper, hthresh_fail, fun ρ hρ ↦ ?_⟩
  rw [hI2_eig, one_mul]
  rw [hI2_eig, mul_one, div_mul_eq_mul_div] at hthresh_fail
  linarith

/-! ### 5. Stochastic Composite Optimization Witness in Dimension Two -/

/-- Non-stationary primal trajectory $x_0 = e_0$, $x_t = 0$ for $t \ge 1$ on $\mathbb{R}^2$. -/
def witnessX (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if t = 0 then EuclideanSpace.single 0 1 else 0
theorem witnessX_def (t : ℕ) :
    witnessX t = if t = 0 then EuclideanSpace.single 0 1 else 0 := by rfl
@[simp] theorem witnessX_zero : witnessX 0 = EuclideanSpace.single 0 1 := by rfl
@[simp] theorem witnessX_succ (t : ℕ) : witnessX (t + 1) = 0 := by rfl

/-- Auxiliary variable trajectory $y_t = 0$ on $\mathbb{R}^2$. -/
def witnessY (_t : ℕ) : EuclideanSpace ℝ (Fin 2) := 0
theorem witnessY_def (t : ℕ) : witnessY t = 0 := by rfl
@[simp] theorem witnessY_apply (t : ℕ) : witnessY t = 0 := by rfl

/-- Dual multiplier trajectory $z_t = 0$ on $\mathbb{R}^2$. -/
def witnessZ (_t : ℕ) : EuclideanSpace ℝ (Fin 2) := 0
theorem witnessZ_def (t : ℕ) : witnessZ t = 0 := by rfl
@[simp] theorem witnessZ_apply (t : ℕ) : witnessZ t = 0 := by rfl

/-- Bounded-Hessian adaptive penalty sequence generated from $\beta_0 = 1$, $\gamma = 1$,
$\epsilon = 1$ along `sampleMeanMatrix (fun k ↦ witnessMSeq k ω) θ`. -/
def witnessBetaBH (θ : ℕ → ℕ) (ω : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 =>
    apoBounded (witnessBetaBH θ ω t)
      (sampleMeanMatrix (fun k ↦ witnessMSeq k ω) θ (t + 1)) 1 1
theorem witnessBetaBH_zero (θ : ℕ → ℕ) (ω : ℕ → ℝ) : witnessBetaBH θ ω 0 = 1 := by rfl
theorem witnessBetaBH_succ (θ : ℕ → ℕ) (ω : ℕ → ℝ) (t : ℕ) :
    witnessBetaBH θ ω (t + 1) =
      apoBounded (witnessBetaBH θ ω t)
        (sampleMeanMatrix (fun k ↦ witnessMSeq k ω) θ (t + 1)) 1 1 := by rfl

/-- Recursive triple sequence $(\beta_t, \zeta_t, \xi_t)$ generated by `generalAPO` with
$\phi = 0$, $\epsilon = 1$, and initial state $(1, 0, 0)$. -/
def witnessGenAPOTriple (θ : ℕ → ℕ) (ω : ℕ → ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 0, 0)
  | t + 1 =>
    let cur := witnessGenAPOTriple θ ω t
    generalAPO witnessH 0 (sampleMeanMatrix (fun k ↦ witnessMSeq k ω) θ (t + 1))
      (witnessY (t + 1)) (witnessZ t) (witnessX t) (witnessX (t + 1))
      cur.1 cur.2.1 cur.2.2 1
theorem witnessGenAPOTriple_zero (θ : ℕ → ℕ) (ω : ℕ → ℝ) :
    witnessGenAPOTriple θ ω 0 = (1, 0, 0) := by rfl
theorem witnessGenAPOTriple_succ (θ : ℕ → ℕ) (ω : ℕ → ℝ) (t : ℕ) :
    witnessGenAPOTriple θ ω (t + 1) =
      generalAPO witnessH 0 (sampleMeanMatrix (fun k ↦ witnessMSeq k ω) θ (t + 1))
        (witnessY (t + 1)) (witnessZ t) (witnessX t) (witnessX (t + 1))
        (witnessGenAPOTriple θ ω t).1 (witnessGenAPOTriple θ ω t).2.1
        (witnessGenAPOTriple θ ω t).2.2 1 := by rfl

/-- General-case adaptive penalty sequence $\beta_t$ generated by `generalAPO` with $\phi = 0$,
$\epsilon = 1$, and initial state $(\beta_0, \zeta_0, \xi_0) = (1, 0, 0)$. -/
def witnessBetaGen (θ : ℕ → ℕ) (ω : ℕ → ℝ) (t : ℕ) : ℝ := (witnessGenAPOTriple θ ω t).1
theorem witnessBetaGen_def (θ : ℕ → ℕ) (ω : ℕ → ℝ) (t : ℕ) :
    witnessBetaGen θ ω t = (witnessGenAPOTriple θ ω t).1 := by rfl

/-- General-case running secant sequence $\zeta_t$ generated by `generalAPO`. -/
def witnessZetaGen (θ : ℕ → ℕ) (ω : ℕ → ℝ) (t : ℕ) : ℝ := (witnessGenAPOTriple θ ω t).2.1
theorem witnessZetaGen_def (θ : ℕ → ℕ) (ω : ℕ → ℝ) (t : ℕ) :
    witnessZetaGen θ ω t = (witnessGenAPOTriple θ ω t).2.1 := by rfl

/-- General-case running secant sequence $\xi_t$ generated by `generalAPO`. -/
def witnessXiGen (θ : ℕ → ℕ) (ω : ℕ → ℝ) (t : ℕ) : ℝ := (witnessGenAPOTriple θ ω t).2.2
theorem witnessXiGen_def (θ : ℕ → ℕ) (ω : ℕ → ℝ) (t : ℕ) :
    witnessXiGen θ ω t = (witnessGenAPOTriple θ ω t).2.2 := by rfl

private lemma sampleMeanMatrix_witnessMSeq_eq (θ : ℕ → ℕ) (ω : ℕ → ℝ) (t : ℕ) :
    ∃ c : ℝ, sampleMeanMatrix (fun k ↦ witnessMSeq k ω) θ t =
        c • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (0 < θ t → (1 / 2 : ℝ) ≤ c ∧ c ≤ 3 / 2) := by
  let c : ℝ := ((θ t : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 (θ t), witnessScale (ω k)
  refine ⟨c, ?_, fun hpos ↦ ?_⟩
  · rw [sampleMeanMatrix_def]
    simp_rw [witnessMSeq_def, ← Finset.sum_smul, smul_smul]
    rfl
  · have hcard : ((Finset.Icc 1 (θ t)).card : ℝ) = (θ t : ℝ) := by
      rw [Nat.card_Icc]; simp
    have hposR : (0 : ℝ) < (θ t : ℝ) := Nat.cast_pos.mpr hpos
    have hlo_sum : (θ t : ℝ) * (1 / 2 : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 (θ t), witnessScale (ω k) := by
      calc (θ t : ℝ) * (1 / 2 : ℝ)
          = ∑ _k ∈ Finset.Icc 1 (θ t), (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ k ∈ Finset.Icc 1 (θ t), witnessScale (ω k) :=
          Finset.sum_le_sum fun k _ ↦ (witnessScale_bounds (ω k)).1
    have hhi_sum : ∑ k ∈ Finset.Icc 1 (θ t), witnessScale (ω k) ≤
        (θ t : ℝ) * (3 / 2 : ℝ) := by
      calc ∑ k ∈ Finset.Icc 1 (θ t), witnessScale (ω k)
          ≤ ∑ _k ∈ Finset.Icc 1 (θ t), (3 / 2 : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ (witnessScale_bounds (ω k)).2
        _ = (θ t : ℝ) * (3 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    dsimp only [c]
    exact ⟨by
        have := mul_le_mul_of_nonneg_left hlo_sum (inv_pos.mpr hposR).le
        rwa [inv_mul_cancel_left₀ hposR.ne'] at this,
      by
        have := mul_le_mul_of_nonneg_left hhi_sum (inv_pos.mpr hposR).le
        rwa [inv_mul_cancel_left₀ hposR.ne'] at this⟩

private lemma witness_y_isMinOn {θ : ℕ → ℕ} (hθ : ∀ t ≥ 1, 0 < θ t) (ω : ℕ → ℝ)
    {β : ℕ → ℝ} (hβ0 : β 0 = 1) (hβ_pos : ∀ t, 0 < β t) (t : ℕ) :
    IsMinOn (fun y' ↦ witnessP y' +
      ((⟪witnessZ t, y'⟫_ℝ +
        (β t / 2) * ‖(sampleMeanMatrix (fun k ↦ witnessMSeq k ω) θ (t + 1)).toEuclideanLin
          (witnessX t) - y'‖ ^ 2 : ℝ) : EReal)) Set.univ (witnessY (t + 1)) := by
  rw [isMinOn_iff]
  intro y' _
  simp only [witnessY_apply, witnessZ_apply, inner_zero_left, zero_add, witnessP_apply,
    ← EReal.coe_add, EReal.coe_le_coe_iff, norm_zero, mul_zero, sub_zero]
  cases t with
  | zero =>
    rw [hβ0, witnessX_zero]
    obtain ⟨c, hM, hc⟩ := sampleMeanMatrix_witnessMSeq_eq θ ω 1
    obtain ⟨hclo, hchi⟩ := hc (hθ 1 le_rfl)
    rw [hM]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u : EuclideanSpace ℝ (Fin 2) :=
      (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin e₀
    change (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ 2 * ‖y'‖ + (1 / 2 : ℝ) * ‖u - y'‖ ^ 2
    have hu_norm : ‖u‖ = c := by
      dsimp only [u]
      have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin e₀ = e₀ :=
        WithLp.ofLp_injective 2 (one_mulVec e₀.ofLp)
      have he0 : ‖e₀‖ = 1 := by simp [e₀]
      rw [map_smul, LinearMap.smul_apply, hone, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), he0, mul_one]
    have hcs : ⟪u, y'⟫_ℝ ≤ (3 / 2 : ℝ) * ‖y'‖ := by
      refine (real_inner_le_norm u y').trans ?_
      rw [hu_norm]
      exact mul_le_mul_of_nonneg_right hchi (norm_nonneg y')
    rw [norm_sub_sq_real u y']
    nlinarith [norm_nonneg y', sq_nonneg ‖y'‖]
  | succ k =>
    simp only [witnessX_succ, map_zero, zero_sub, norm_neg, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    have hβk : 0 < β (k + 1) := hβ_pos (k + 1)
    positivity

private lemma witness_x_bh_isMinOn (MBarNext : Matrix (Fin 2) (Fin 2) ℝ) {βCurr : ℝ}
    (hβ : 0 < βCurr) (t : ℕ) :
    IsMinOn (fun x' ↦ -⟪witnessZ t, MBarNext.toEuclideanLin x'⟫_ℝ +
      (βCurr / 2) * ‖MBarNext.toEuclideanLin x' - witnessY (t + 1)‖ ^ 2 +
      (1 / 2) * ‖x' - witnessX t‖ ^ 2 + ⟪gradient witnessH (witnessX t), x' - witnessX t⟫_ℝ)
      Set.univ (witnessX (t + 1)) := by
  rw [isMinOn_iff]
  intro x' _
  simp only [witnessX_succ, witnessY_apply, witnessZ_apply, gradient_witnessH]
  have hid : ∀ v : EuclideanSpace ℝ (Fin 2),
      -⟪(0 : EuclideanSpace ℝ (Fin 2)), MBarNext.toEuclideanLin v⟫_ℝ +
        (βCurr / 2) * ‖MBarNext.toEuclideanLin v - 0‖ ^ 2 +
        (1 / 2) * ‖v - witnessX t‖ ^ 2 + ⟪witnessX t, v - witnessX t⟫_ℝ =
      (βCurr / 2) * ‖MBarNext.toEuclideanLin v‖ ^ 2 +
        (1 / 2) * ‖v‖ ^ 2 - (1 / 2) * ‖witnessX t‖ ^ 2 := fun v ↦ by
    rw [inner_zero_left, neg_zero, zero_add, sub_zero, norm_sub_sq_real v (witnessX t),
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (witnessX t) v]
    ring
  rw [hid 0, hid x', map_zero, norm_zero]
  have h1 : 0 ≤ (βCurr / 2) * ‖MBarNext.toEuclideanLin x'‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * ‖x'‖ ^ 2 := by positivity
  linarith

/-- Pathwise execution of both `IsBoundedHessianISADRun` and `IsGeneralISADRun` on the 2D model
`(witnessH, witnessP, witnessX, witnessY, witnessZ)` for every sample path `ω : ℕ → ℝ` and every
schedule `θ` with `∀ t ≥ 1, 0 < θ t`. -/
theorem witness_runs_for_all_paths {θ : ℕ → ℕ} (hθ : ∀ t ≥ 1, 0 < θ t) (ω : ℕ → ℝ) :
    let MBar := fun t ↦ sampleMeanMatrix (fun k ↦ witnessMSeq k ω) θ t
    witnessX 1 ≠ witnessX 0 ∧
      IsBoundedTrajectory witnessX witnessY witnessZ ∧
      IsBoundedHessianISADRun witnessH witnessP 1 1 MBar (witnessBetaBH θ ω)
        witnessX witnessY witnessZ ∧
      IsGeneralISADRun witnessH witnessP 0 1 MBar
        (witnessBetaGen θ ω) (witnessZetaGen θ ω) (witnessXiGen θ ω)
        witnessX witnessY witnessZ := by
  intro MBar
  have hx10 : witnessX 1 ≠ witnessX 0 := by
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    simp [witnessX_def] at h0
  have hbdd : IsBoundedTrajectory witnessX witnessY witnessZ := by
    rw [isBoundedTrajectory_iff_exists_bound]
    refine ⟨1, zero_lt_one, fun t ↦ ?_⟩
    rw [witnessX_def, witnessY_apply, witnessZ_apply]
    split_ifs <;> simp
  have hβBH_pos : ∀ t, 0 < witnessBetaBH θ ω t := by
    intro t
    induction t with
    | zero => rw [witnessBetaBH_zero]; exact zero_lt_one
    | succ t ih =>
      rw [witnessBetaBH_succ]
      exact apoBounded_pos (MBar (t + 1)) ih zero_lt_one zero_lt_one
  have hrunBH : IsBoundedHessianISADRun witnessH witnessP 1 1 MBar (witnessBetaBH θ ω)
      witnessX witnessY witnessZ := by
    rw [isBoundedHessianISADRun_def]
    refine ⟨by rw [witnessBetaBH_zero]; exact zero_lt_one, fun t ↦ ?_⟩
    refine ⟨EReal.coe_ne_top _, witness_y_isMinOn hθ ω (witnessBetaBH_zero θ ω) hβBH_pos t,
      witness_x_bh_isMinOn (MBar (t + 1)) (hβBH_pos t) t, ?_, witnessBetaBH_succ θ ω t⟩
    simp
  have hβGen_pos : ∀ t, 0 < witnessBetaGen θ ω t := by
    intro t
    induction t with
    | zero => rw [witnessBetaGen_def, witnessGenAPOTriple_zero]; exact zero_lt_one
    | succ t ih =>
      rw [witnessBetaGen_def, witnessGenAPOTriple_succ]
      rw [witnessBetaGen_def] at ih
      rw [generalAPO_def]
      dsimp only
      split_ifs <;> linarith
  have hrunGen : IsGeneralISADRun witnessH witnessP 0 1 MBar
      (witnessBetaGen θ ω) (witnessZetaGen θ ω) (witnessXiGen θ ω)
      witnessX witnessY witnessZ := by
    rw [isGeneralISADRun_def]
    refine ⟨hβGen_pos 0, rfl, rfl, fun t ↦ ⟨?_, rfl⟩⟩
    rw [isMetaISADStep_def]
    refine ⟨hβGen_pos t, EReal.coe_ne_top _, witness_y_isMinOn hθ ω rfl hβGen_pos t, ?_, by simp⟩
    have hh_diff : DifferentiableAt ℝ witnessH (witnessX t) :=
      (hasGradientAt_witnessH (witnessX t)).differentiableAt
    rw [← boundedHessianPhi_witnessH,
      mem_criticalSetReal_xSubproblemObj_boundedHessianPhi_iff_isMinOn (MBar (t + 1))
        (witnessY (t + 1)) (witnessZ t) (witnessX t) (witnessX (t + 1)) hh_diff zero_le_one
        (hβGen_pos t).le,
      isMinOn_xSubproblemObj_boundedHessianPhi_iff _ _ _ _ _ _ hh_diff]
    exact witness_x_bh_isMinOn (MBar (t + 1)) (hβGen_pos t) t
  exact ⟨hx10, hbdd, hrunBH, hrunGen⟩

/-- Joint stochastic, analytical, variational, and algorithmic properties of the 2D model on
`EuclideanSpace ℝ (Fin 2)` and `(ℕ → ℝ, rademacherSeqMeasure)`: establishes i.i.d. independence,
strictly positive matrix variance, full-rank and surjective bounded-variance expectation,
sub-Gaussian entries, $C^2$ bounded-Hessian smoothness of `witnessH`, proper lower semicontinuity
and non-differentiability at `0` of `witnessP`, and non-stationary bounded `ISAD` runs under both
`samplingSchedule true 1 1` and `samplingSchedule false 1 1` for every sample path `ω : ℕ → ℝ`. -/
theorem witness_joint_nonvacuity :
    ProbabilityTheory.iIndepFun witnessMSeq rademacherSeqMeasure ∧
      (∀ k : ℕ, ProbabilityTheory.IdentDistrib (witnessMSeq k) witnessM0
        rademacherSeqMeasure rademacherSeqMeasure) ∧
      expectedMatrix rademacherSeqMeasure witnessM0 = 1 ∧
      HasFullRankExpectation rademacherSeqMeasure witnessM0 ∧
      HasSurjectiveBoundedVar rademacherSeqMeasure witnessM0 ∧
      HasSubgaussianEntries rademacherSeqMeasure witnessMSeq ∧
      0 < ProbabilityTheory.variance (fun ω ↦ witnessM0 ω 0 0) rademacherSeqMeasure ∧
      ContDiff ℝ 2 witnessH ∧ HasBoundedHessian 1 witnessH ∧
      ContDiff ℝ 2 (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
      ConvexOn ℝ Set.univ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
      IsProperEReal witnessP ∧ LowerSemicontinuous witnessP ∧
      ¬ DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * ‖y‖) 0 ∧
      witnessX 1 ≠ witnessX 0 ∧
      IsBoundedTrajectory witnessX witnessY witnessZ ∧
      Filter.Tendsto (fun t ↦ (witnessX t, witnessY t, witnessZ t)) Filter.atTop (nhds (0, 0, 0)) ∧
      (∀ subG : Bool, ∀ ω : ℕ → ℝ,
        let θ := samplingSchedule subG 1 1
        let MBar := fun t ↦ sampleMeanMatrix (fun k ↦ witnessMSeq k ω) θ t
        IsBoundedHessianISADRun witnessH witnessP 1 1 MBar (witnessBetaBH θ ω)
          witnessX witnessY witnessZ ∧
        IsGeneralISADRun witnessH witnessP 0 1 MBar
          (witnessBetaGen θ ω) (witnessZetaGen θ ω) (witnessXiGen θ ω)
          witnessX witnessY witnessZ) := by
  have htend : Filter.Tendsto (fun t ↦ (witnessX t, witnessY t, witnessZ t))
      Filter.atTop (nhds (0, 0, 0)) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      dsimp only
      rw [Nat.add_comm 1 k, witnessX_succ, witnessY_apply, witnessZ_apply]⟩)
  have hsched : ∀ subG : Bool, ∀ t ≥ 1, 0 < samplingSchedule subG 1 1 t := by
    intro subG t ht
    rw [samplingSchedule_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega), one_mul]
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
  obtain ⟨hx10, hbdd, -, -⟩ := witness_runs_for_all_paths (hsched true) (fun _ ↦ 1)
  refine ⟨iIndepFun_witnessMSeq, identDistrib_witnessMSeq, expectedMatrix_witnessM0,
    hasFullRank_and_surjectiveBoundedVar_witnessM0.2.1,
    hasFullRank_and_surjectiveBoundedVar_witnessM0.2.2,
    hasSubgaussianEntries_witnessMSeq, variance_witnessM0_entry_eq.2,
    contDiff_witnessH, hasBoundedHessian_witnessH, contDiff_const, convexOn_const 0 convex_univ,
    isProper_and_lsc_witnessP.1, isProper_and_lsc_witnessP.2.1,
    isProper_and_lsc_witnessP.2.2, hx10, hbdd, htend, fun subG ω ↦ ?_⟩
  obtain ⟨-, -, hBH, hGen⟩ := witness_runs_for_all_paths (hsched subG) ω
  exact ⟨hBH, hGen⟩

end Papers.arxiv_2305_01055
