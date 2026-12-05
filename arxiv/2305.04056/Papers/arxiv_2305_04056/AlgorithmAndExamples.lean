module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Fatehi, Y. N. Kyrychko, K. B. Blyuss, "A
   new approach to simulating stochastic delayed systems", arXiv:2305.04056 (v1),
   https://arxiv.org/abs/2305.04056v1, DOI: https://doi.org/10.1016/j.mbs.2020.108327. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04056.Defs
public import Papers.arxiv_2305_04056.SamplePathEquivalence
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue

/-!
# Algorithmic SDDE Reduction, Remark 1, and Examples 1 & 2

Formalization of Sections 3 and 4 of `arXiv:2305.04056v1` inside
`namespace Papers.arxiv_2305_04056` under standard Lean axioms:

1. **Section 3 Algorithm (`Table 1`, `Remark 1`)**: `reactionTableStateChanges`,
   `reactionTableRates`, `noChangeProb`, `table1_probs_sum_eq_one`,
   `table1_expectedStep_eq_reactionDrift`, `table1_cov_eq_reactionDiffMatrix_mul_transpose`,
   `table1_discrete_cov_eq`, `algorithm_sdde_equivalence`, `drift_perm_invariant`,
   `cov_perm_invariant`, `drift_merge_same_vector`, `cov_merge_same_vector`, and
   `remark1_normal_scaling_discrepancy`.
2. **Section 4.1 Example 1**: `ex1Network`, `ex1_drift_eq_mu`, `ex1_ddeRhs`, `ex1_steadyState_E1`,
   `ex1_steadyState_E2`, `ex1_steadyState_E2_feasible_iff`, `charPolyE1`,
   `ex1_E1_stable_all_delays`, `ex1_E1_unstable_all_delays`, `ex1Sigma`, `ex1MatrixQ`,
   `ex1_diff_cov_eq_sigma`, `ex1MatrixQ_mul_transpose_eq_sigma`, `ex1_samplePathEquivalence`,
   and `ex1Fig1Params`.
3. **Section 4.2 Example 2**: `ex2Network`, `ex2_drift_eq_mu`, `ex2_ddeRhs`,
   `ex2_steadyState_trivial`, `ex2_steadyState_nontrivial_iff`, `ex2_literal_steadyState_false`,
   `ex2Sigma`, `ex2MatrixQ`, `ex2_diff_cov_eq_sigma`, `ex2MatrixQ_mul_transpose_eq_sigma`,
   `ex2_samplePathEquivalence`, and `ex2Fig2Params`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04056

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

/-! ### Private Helpers -/

private def posClamp {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ max (y i) 0

private lemma posClamp_nonneg {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    0 ≤ posClamp y i := le_max_right _ _

private lemma posClamp_eq_self {N : ℕ} {y : EuclideanSpace ℝ (Fin N)} (hy : ∀ i, 0 ≤ y i) :
    posClamp y = y := by ext i; simp [posClamp, max_eq_left (hy i)]

private lemma delayedEval_nonneg {N q : ℕ} {Ω : Type*} (τ : Fin q → ℝ≥0)
    {φ : ℝ → EuclideanSpace ℝ (Fin N)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    (hY : ∀ t ω i, 0 ≤ Y t ω i) (hφ : ∀ u ≤ 0, ∀ i, 0 ≤ φ u i)
    (t : ℝ≥0) (ω : Ω) (k : Fin q) (i : Fin N) :
    0 ≤ delayedEval τ φ Y t ω k i := by
  by_cases hk : τ k ≤ t
  · rw [delayedEval_of_le τ φ Y hk]; exact hY (t - τ k) ω i
  · push Not at hk; rw [delayedEval_of_lt τ φ Y hk]
    exact hφ ((t : ℝ) - (τ k : ℝ)) (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hk.le)) i

private lemma continuous_posClamp {N : ℕ} :
    Continuous (posClamp : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp (continuous_pi fun i ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp continuous_id).max continuous_const)

private lemma continuous_posClamp_coord {N : ℕ} (i : Fin N) :
    Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ posClamp y i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp continuous_posClamp

private lemma continuous_posClamp_curr {N q : ℕ} (i : Fin N) :
    Continuous (fun p :
        EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦
      posClamp p.1 i) :=
  (continuous_posClamp_coord i).comp continuous_fst

private lemma continuous_posClamp_delayed {N q : ℕ} (j : Fin q) (i : Fin N) :
    Continuous (fun p :
        EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦
      posClamp (p.2.1 j) i) :=
  (continuous_posClamp_coord i).comp
    ((continuous_apply j).comp (continuous_fst.comp continuous_snd))

private lemma posClamp_delayedEval {N q : ℕ} {Ω : Type*} (τ : Fin q → ℝ≥0)
    {φ : ℝ → EuclideanSpace ℝ (Fin N)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)}
    (hY : ∀ t ω i, 0 ≤ Y t ω i) (hφ : ∀ u ≤ 0, ∀ i, 0 ≤ φ u i) (s : ℝ≥0) (ω : Ω) :
    (fun j ↦ posClamp (delayedEval τ φ Y s ω j)) = delayedEval τ φ Y s ω :=
  funext fun j ↦ posClamp_eq_self (delayedEval_nonneg τ hY hφ s ω j)

private lemma submatrix_finCast_mul_transpose {n k₁ k₂ : ℕ} (M : Matrix (Fin n) (Fin k₁) ℝ)
    (h : k₂ = k₁) :
    M.submatrix id (Fin.cast h) * (M.submatrix id (Fin.cast h))ᵀ = M * Mᵀ := by
  subst h; ext r s; simp [Matrix.mul_apply]

private lemma isItoSDDESolution_congr_diff {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {τ : Fin q → ℝ≥0}
    {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G₁ G₂ : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hG : ∀ s ω, G₁ (Y s ω) (delayedEval τ φ Y s ω) s = G₂ (Y s ω) (delayedEval τ φ Y s ω) s)
    (h : IsItoSDDESolution hB τ φ f G₁ Y T) : IsItoSDDESolution hB τ φ f G₂ Y T := by
  rcases (isItoSDDESolution_iff ..).mp h with ⟨h1, h2, h3, h4, h5, h6⟩
  rw [isItoSDDESolution_iff]
  refine ⟨h1, h2, h3, fun i k ↦ ?_, h5, fun i ↦ ?_⟩
  · simpa only [show (fun s ω ↦ G₂ (Y s ω) (delayedEval τ φ Y s ω) s i k) =
      fun s ω ↦ G₁ (Y s ω) (delayedEval τ φ Y s ω) s i k from
      funext fun s ↦ funext fun ω ↦ congrArg (· i k) (hG s ω).symm] using h4 i k
  · simpa only [show (fun k s ω' ↦ G₂ (Y s ω') (delayedEval τ φ Y s ω') s i k) =
      fun k s ω' ↦ G₁ (Y s ω') (delayedEval τ φ Y s ω') s i k from
      funext fun k ↦ funext fun s ↦ funext fun ω' ↦ congrArg (· i k) (hG s ω').symm] using h6 i

/-! ### 1. Section 3 Algorithm (`Table 1`, `Remark 1`) -/

section Section3Algorithm

/-- State-change vectors `(ΔY)_i` for rows `1..2m - m₂` of Table 1. -/
def reactionTableStateChanges {N m : ℕ} (net : DelayedReactionNetwork N m) :
    Fin (2 * m - net.m₂) → EuclideanSpace ℝ (Fin N) := fun i ↦
  if h1 : i.1 < net.m₁ then
    intVecToEuclidean (net.v ⟨i.1, lt_of_lt_of_le h1 (net.hm₁₂.trans net.hm₂m)⟩)
  else if h2 : i.1 < net.m₂ then
    intVecToEuclidean (net.v ⟨i.1, lt_of_lt_of_le h2 net.hm₂m⟩)
  else if h3 : i.1 < m then intVecToEuclidean (net.vR ⟨i.1, h3⟩)
  else intVecToEuclidean (net.vP ⟨i.1 - m + net.m₂, by have := i.2; have := net.hm₂m; omega⟩)

/-- Unfolding identity for `reactionTableStateChanges`. -/
theorem reactionTableStateChanges_def {N m : ℕ} (net : DelayedReactionNetwork N m) :
    reactionTableStateChanges net = fun i ↦
      if h1 : i.1 < net.m₁ then
        intVecToEuclidean (net.v ⟨i.1, lt_of_lt_of_le h1 (net.hm₁₂.trans net.hm₂m)⟩)
      else if h2 : i.1 < net.m₂ then
        intVecToEuclidean (net.v ⟨i.1, lt_of_lt_of_le h2 net.hm₂m⟩)
      else if h3 : i.1 < m then intVecToEuclidean (net.vR ⟨i.1, h3⟩)
      else intVecToEuclidean
        (net.vP ⟨i.1 - m + net.m₂, by have := i.2; have := net.hm₂m; omega⟩) := by rfl

/-- First block (`j < m₁`) of `reactionTableStateChanges`. -/
theorem reactionTableStateChanges_block₁ {N m : ℕ} (net : DelayedReactionNetwork N m)
    (j : Fin m) (hj : j.1 < net.m₁) :
    reactionTableStateChanges net ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩ =
      intVecToEuclidean (net.v j) := by
  rw [reactionTableStateChanges_def]; dsimp only; exact dite_eq_left hj

/-- Second block (`m₁ ≤ j < m₂`) of `reactionTableStateChanges`. -/
theorem reactionTableStateChanges_block₂ {N m : ℕ} (net : DelayedReactionNetwork N m)
    (j : Fin m) (hj₁ : net.m₁ ≤ j.1) (hj₂ : j.1 < net.m₂) :
    reactionTableStateChanges net ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩ =
      intVecToEuclidean (net.v j) := by
  rw [reactionTableStateChanges_def]; dsimp only
  rw [dite_eq_right (not_lt.mpr hj₁), dite_eq_left hj₂]

/-- Third block (`m₂ ≤ j < m`, reactant initiation) of `reactionTableStateChanges`. -/
theorem reactionTableStateChanges_block₃ {N m : ℕ} (net : DelayedReactionNetwork N m)
    (j : Fin m) (hj : net.m₂ ≤ j.1) :
    reactionTableStateChanges net ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩ =
      intVecToEuclidean (net.vR j) := by
  rw [reactionTableStateChanges_def]; dsimp only
  rw [dite_eq_right (not_lt.mpr (net.hm₁₂.trans hj)), dite_eq_right (not_lt.mpr hj),
    dite_eq_left j.2]

/-- Fourth block (`m₂ ≤ j < m`, product completion) of `reactionTableStateChanges`. -/
theorem reactionTableStateChanges_block₄ {N m : ℕ} (net : DelayedReactionNetwork N m)
    (j : Fin m) (hj : net.m₂ ≤ j.1) :
    reactionTableStateChanges net ⟨j.1 - net.m₂ + m, by have := j.2; omega⟩ =
      intVecToEuclidean (net.vP j) := by
  have hm₁₂ := net.hm₁₂; have hm₂ := net.hm₂m
  rw [reactionTableStateChanges_def]; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  exact congrArg (fun k ↦ intVecToEuclidean (net.vP k)) (Fin.ext (by dsimp only; omega))

/-- Transition rate coefficients `P_i` for rows `1..2m - m₂` of Table 1. -/
def reactionTableRates {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) :
    Fin (2 * m - net.m₂) → ℝ := fun i ↦
  if h1 : i.1 < net.m₁ then
    net.propensity ⟨i.1, lt_of_lt_of_le h1 (net.hm₁₂.trans net.hm₂m)⟩ y
  else if h2 : i.1 < net.m₂ then
    net.propensity ⟨i.1, lt_of_lt_of_le h2 net.hm₂m⟩ (yDelayed ⟨i.1, lt_of_lt_of_le h2 net.hm₂m⟩)
  else if h3 : i.1 < m then net.propensity ⟨i.1, h3⟩ y
  else let k : Fin m := ⟨i.1 - m + net.m₂, by have := i.2; have := net.hm₂m; omega⟩
    net.propensity k (yDelayed k)

/-- Unfolding identity for `reactionTableRates`. -/
theorem reactionTableRates_def {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) :
    reactionTableRates net y yDelayed = fun i ↦
      if h1 : i.1 < net.m₁ then
        net.propensity ⟨i.1, lt_of_lt_of_le h1 (net.hm₁₂.trans net.hm₂m)⟩ y
      else if h2 : i.1 < net.m₂ then
        net.propensity ⟨i.1, lt_of_lt_of_le h2 net.hm₂m⟩
          (yDelayed ⟨i.1, lt_of_lt_of_le h2 net.hm₂m⟩)
      else if h3 : i.1 < m then net.propensity ⟨i.1, h3⟩ y
      else let k : Fin m := ⟨i.1 - m + net.m₂, by have := i.2; have := net.hm₂m; omega⟩
        net.propensity k (yDelayed k) := by rfl

/-- First block (`j < m₁`) of `reactionTableRates`. -/
theorem reactionTableRates_block₁ {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N))
    (j : Fin m) (hj : j.1 < net.m₁) :
    reactionTableRates net y yDelayed ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩ =
      net.propensity j y := by rw [reactionTableRates_def]; dsimp only; exact dite_eq_left hj

/-- Second block (`m₁ ≤ j < m₂`) of `reactionTableRates`. -/
theorem reactionTableRates_block₂ {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N))
    (j : Fin m) (hj₁ : net.m₁ ≤ j.1) (hj₂ : j.1 < net.m₂) :
    reactionTableRates net y yDelayed ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩ =
      net.propensity j (yDelayed j) := by
  rw [reactionTableRates_def]; dsimp only; rw [dite_eq_right (not_lt.mpr hj₁), dite_eq_left hj₂]

/-- Third block (`m₂ ≤ j < m`) of `reactionTableRates`. -/
theorem reactionTableRates_block₃ {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N))
    (j : Fin m) (hj : net.m₂ ≤ j.1) :
    reactionTableRates net y yDelayed ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩ =
      net.propensity j y := by
  rw [reactionTableRates_def]; dsimp only
  rw [dite_eq_right (not_lt.mpr (net.hm₁₂.trans hj)), dite_eq_right (not_lt.mpr hj),
    dite_eq_left j.2]

/-- Fourth block (`m₂ ≤ j < m`) of `reactionTableRates`. -/
theorem reactionTableRates_block₄ {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N))
    (j : Fin m) (hj : net.m₂ ≤ j.1) :
    reactionTableRates net y yDelayed ⟨j.1 - net.m₂ + m, by have := j.2; omega⟩ =
      net.propensity j (yDelayed j) := by
  have hm₁₂ := net.hm₁₂; have hm₂ := net.hm₂m
  rw [reactionTableRates_def]; dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  exact congrArg (fun k ↦ net.propensity k (yDelayed k)) (Fin.ext (by dsimp only; omega))

/-- Probability `1 - ∑_{i=1}^{2m-m₂} P_i Δt` of no state change in row `2m - m₂ + 1` of Table 1. -/
def noChangeProb {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) : ℝ :=
  1 - (∑ i : Fin (2 * m - net.m₂), reactionTableRates net y yDelayed i) * Δt

/-- Unfolding identity for `noChangeProb`. -/
theorem noChangeProb_def {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) :
    noChangeProb net y yDelayed Δt =
      1 - (∑ i : Fin (2 * m - net.m₂), reactionTableRates net y yDelayed i) * Δt := by rfl

/-- Full `2m - m₂ + 1` state-change vector list for Table 1, appending `0` at row `2m - m₂ + 1`. -/
def reactionTableFullStateChanges {N m : ℕ} (net : DelayedReactionNetwork N m) :
    Fin (2 * m - net.m₂ + 1) → EuclideanSpace ℝ (Fin N) :=
  Fin.snoc (reactionTableStateChanges net) 0

/-- Unfolding identity for `reactionTableFullStateChanges`. -/
theorem reactionTableFullStateChanges_def {N m : ℕ} (net : DelayedReactionNetwork N m) :
    reactionTableFullStateChanges net = Fin.snoc (reactionTableStateChanges net) 0 := by rfl

/-- Evaluating `reactionTableFullStateChanges` on the first `2m - m₂` rows. -/
@[simp] theorem reactionTableFullStateChanges_castSucc {N m : ℕ} (net : DelayedReactionNetwork N m)
    (i : Fin (2 * m - net.m₂)) :
    reactionTableFullStateChanges net i.castSucc = reactionTableStateChanges net i := by
  rw [reactionTableFullStateChanges_def, Fin.snoc_castSucc]

/-- Evaluating `reactionTableFullStateChanges` on row `2m - m₂ + 1` yields `0`. -/
@[simp] theorem reactionTableFullStateChanges_last {N m : ℕ} (net : DelayedReactionNetwork N m) :
    reactionTableFullStateChanges net (Fin.last (2 * m - net.m₂)) = 0 := by
  rw [reactionTableFullStateChanges_def, Fin.snoc_last]

/-- Full `2m - m₂ + 1` probability list for Table 1 over time step `Δt`. -/
def reactionTableFullProbs {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N))
    (Δt : ℝ) : Fin (2 * m - net.m₂ + 1) → ℝ :=
  Fin.snoc (fun i ↦ reactionTableRates net y yDelayed i * Δt) (noChangeProb net y yDelayed Δt)

/-- Unfolding identity for `reactionTableFullProbs`. -/
theorem reactionTableFullProbs_def {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) :
    reactionTableFullProbs net y yDelayed Δt =
      Fin.snoc (fun i ↦ reactionTableRates net y yDelayed i * Δt)
        (noChangeProb net y yDelayed Δt) := by rfl

/-- Evaluating `reactionTableFullProbs` on the first `2m - m₂` rows. -/
@[simp] theorem reactionTableFullProbs_castSucc {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N))
    (Δt : ℝ) (i : Fin (2 * m - net.m₂)) :
    reactionTableFullProbs net y yDelayed Δt i.castSucc =
      reactionTableRates net y yDelayed i * Δt := by
  rw [reactionTableFullProbs_def, Fin.snoc_castSucc]

/-- Evaluating `reactionTableFullProbs` on the no-change row `2m - m₂ + 1`. -/
@[simp] theorem reactionTableFullProbs_last {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) :
    reactionTableFullProbs net y yDelayed Δt (Fin.last (2 * m - net.m₂)) =
      noChangeProb net y yDelayed Δt := by rw [reactionTableFullProbs_def, Fin.snoc_last]

/-- Sum of all `2m - m₂ + 1` Table 1 transition probabilities equals `1`. -/
theorem table1_probs_sum_eq_one {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) :
    ∑ i : Fin (2 * m - net.m₂ + 1), reactionTableFullProbs net y yDelayed Δt i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [reactionTableFullProbs_castSucc, reactionTableFullProbs_last, noChangeProb_def,
    ← Finset.sum_mul]
  ring

/-- Nonnegativity of all `2m - m₂ + 1` Table 1 probabilities when propensities are nonnegative
and `(∑ i, P_i) * Δt ≤ 1` with `0 ≤ Δt`. -/
theorem table1_probs_nonneg {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) (Δt : ℝ)
    (hΔt : 0 ≤ Δt) (hy : ∀ j, 0 ≤ net.propensity j y)
    (hyD : ∀ j, 0 ≤ net.propensity j (yDelayed j))
    (hle : (∑ i : Fin (2 * m - net.m₂), reactionTableRates net y yDelayed i) * Δt ≤ 1) :
    ∀ i : Fin (2 * m - net.m₂ + 1), 0 ≤ reactionTableFullProbs net y yDelayed Δt i := by
  intro i; induction i using Fin.lastCases with
  | last => rw [reactionTableFullProbs_last, noChangeProb_def]; linarith
  | cast j =>
    rw [reactionTableFullProbs_castSucc]; refine mul_nonneg ?_ hΔt
    rw [reactionTableRates_def]; dsimp only
    split_ifs <;> [exact hy _; exact hyD _; exact hy _; exact hyD _]

/-- Drift vector `μ = ∑ i, P_i (ΔY)_i` defined from a finite table of rates and state changes. -/
def tableDrift {N : ℕ} {ι : Type*} [Fintype ι]
    (rates : ι → ℝ) (steps : ι → EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ∑ i : ι, rates i • steps i

/-- Unfolding identity for `tableDrift`. -/
theorem tableDrift_def {N : ℕ} {ι : Type*} [Fintype ι]
    (rates : ι → ℝ) (steps : ι → EuclideanSpace ℝ (Fin N)) :
    tableDrift rates steps = ∑ i : ι, rates i • steps i := by rfl

/-- Coordinate evaluation of `tableDrift`. -/
@[simp] theorem tableDrift_apply {N : ℕ} {ι : Type*} [Fintype ι]
    (rates : ι → ℝ) (steps : ι → EuclideanSpace ℝ (Fin N)) (r : Fin N) :
    tableDrift rates steps r = ∑ i : ι, rates i * steps i r := by
  rw [tableDrift_def]; simp [smul_eq_mul]

/-- Covariance-rate matrix `Σ_{rs} = ∑ i, P_i (ΔY)_{i,r} (ΔY)_{i,s}` from a finite table. -/
def tableCov {N : ℕ} {ι : Type*} [Fintype ι]
    (rates : ι → ℝ) (steps : ι → EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r s ↦ ∑ i : ι, rates i * steps i r * steps i s

/-- Unfolding identity for `tableCov`. -/
theorem tableCov_def {N : ℕ} {ι : Type*} [Fintype ι]
    (rates : ι → ℝ) (steps : ι → EuclideanSpace ℝ (Fin N)) :
    tableCov rates steps = Matrix.of fun r s ↦ ∑ i : ι, rates i * steps i r * steps i s := by rfl

/-- Entrywise evaluation of `tableCov`. -/
@[simp] theorem tableCov_apply {N : ℕ} {ι : Type*} [Fintype ι]
    (rates : ι → ℝ) (steps : ι → EuclideanSpace ℝ (Fin N)) (r s : Fin N) :
    tableCov rates steps r s = ∑ i : ι, rates i * steps i r * steps i s := by
  rw [tableCov_def, Matrix.of_apply]

private lemma sum_fin_table_partition {N m : ℕ} (net : DelayedReactionNetwork N m)
    (g : Fin (2 * m - net.m₂) → ℝ) :
    ∑ c : Fin (2 * m - net.m₂), g c =
      (∑ j : Fin m with j.1 < net.m₁, g ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩) +
      (∑ j : Fin m with net.m₁ ≤ j.1 ∧ j.1 < net.m₂,
        g ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩) +
      (∑ j : Fin m with net.m₂ ≤ j.1, g ⟨j.1, by have := j.2; have := net.hm₂m; omega⟩) +
      (∑ j : Fin m with net.m₂ ≤ j.1,
        if h : net.m₂ ≤ j.1 then g ⟨j.1 - net.m₂ + m, by have := j.2; omega⟩ else 0) := by
  have hm₁₂ := net.hm₁₂; have hm₂m := net.hm₂m
  let g' (j : Fin m) : ℝ := g ⟨j.1, by have := j.2; omega⟩
  have hltm : (∑ c : Fin (2 * m - net.m₂) with c.1 < m, g c) = ∑ j : Fin m, g' j :=
    Finset.sum_bij (fun c hc ↦ ⟨c.1, (Finset.mem_filter.mp hc).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j _ ↦ ⟨⟨j.1, by have := j.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩) fun _ _ ↦ rfl
  have h4 : (∑ c : Fin (2 * m - net.m₂) with ¬ c.1 < m, g c) = ∑ j : Fin m with net.m₂ ≤ j.1,
      if h : net.m₂ ≤ j.1 then g ⟨j.1 - net.m₂ + m, by have := j.2; omega⟩ else 0 :=
    Finset.sum_bij (fun c hc ↦ ⟨c.1 - m + net.m₂, by
        have := (Finset.mem_filter.mp hc).2; have := c.2; omega⟩) (fun _ _ ↦ by simp)
      (fun c₁ hc₁ c₂ hc₂ h ↦ Fin.ext (by
        have := (Finset.mem_filter.mp hc₁).2; have := (Finset.mem_filter.mp hc₂).2
        have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ ⟨⟨j.1 - net.m₂ + m, by have := (Finset.mem_filter.mp hj).2; have := j.2; omega⟩,
        by simp, Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
      fun c hc ↦ by
        have := (Finset.mem_filter.mp hc).2
        rw [dite_eq_left (by omega : net.m₂ ≤ c.1 - m + net.m₂)]
        exact congrArg g (Fin.ext (by dsimp; omega))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ c.1 < m) g, hltm, h4,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j.1 < net.m₂) g',
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun j : Fin m ↦ j.1 < net.m₂)
      (fun j ↦ j.1 < net.m₁) g',
    show (Finset.univ.filter fun j : Fin m ↦ j.1 < net.m₂).filter (fun j ↦ j.1 < net.m₁) =
      Finset.univ.filter fun j : Fin m ↦ j.1 < net.m₁ from by ext j; simp; omega,
    show (Finset.univ.filter fun j : Fin m ↦ j.1 < net.m₂).filter (fun j ↦ ¬ j.1 < net.m₁) =
      Finset.univ.filter fun j : Fin m ↦ net.m₁ ≤ j.1 ∧ j.1 < net.m₂ from by ext j; simp; omega,
    show Finset.univ.filter (fun j : Fin m ↦ ¬ j.1 < net.m₂) =
      Finset.univ.filter fun j : Fin m ↦ net.m₂ ≤ j.1 from by ext j; simp]

/-- The expected step rate vector from Table 1 equals `reactionDrift net y yDelayed`. -/
theorem table1_expectedStep_eq_reactionDrift {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) :
    tableDrift (reactionTableRates net y yDelayed) (reactionTableStateChanges net) =
      reactionDrift net y yDelayed := by
  ext r; rw [tableDrift_apply, reactionDrift_apply, sum_fin_table_partition net]
  have add4 {a b c d a' b' c' d' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
      a + b + c + d = a' + b' + c' + d' := by rw [ha, hb, hc, hd]
  refine add4 ?_ ?_ ?_ ?_ <;> refine Finset.sum_congr rfl fun j hj ↦ ?_
  · have h := (Finset.mem_filter.mp hj).2
    rw [reactionTableRates_block₁ _ _ _ j h, reactionTableStateChanges_block₁ _ j h,
      intVecToEuclidean_apply, mul_comm]
  · have h := (Finset.mem_filter.mp hj).2
    rw [reactionTableRates_block₂ _ _ _ j h.1 h.2, reactionTableStateChanges_block₂ _ j h.1 h.2,
      intVecToEuclidean_apply, mul_comm]
  · have h := (Finset.mem_filter.mp hj).2
    rw [reactionTableRates_block₃ _ _ _ j h, reactionTableStateChanges_block₃ _ j h,
      intVecToEuclidean_apply, mul_comm]
  · have h := (Finset.mem_filter.mp hj).2
    rw [dite_eq_left h, reactionTableRates_block₄ _ _ _ j h,
      reactionTableStateChanges_block₄ _ j h, intVecToEuclidean_apply, mul_comm]

/-- Full discrete expected step over Table 1 (`2m - m₂ + 1` rows) equals `Δt • μ`. -/
theorem table1_full_expectedStep_eq_smul_reactionDrift {N m : ℕ}
    (net : DelayedReactionNetwork N m) (y : EuclideanSpace ℝ (Fin N))
    (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) (Δt : ℝ) :
    tableDrift (reactionTableFullProbs net y yDelayed Δt) (reactionTableFullStateChanges net) =
      Δt • reactionDrift net y yDelayed := by
  ext r; rw [tableDrift_apply, Fin.sum_univ_castSucc]
  simp only [reactionTableFullProbs_castSucc, reactionTableFullProbs_last,
    reactionTableFullStateChanges_castSucc, reactionTableFullStateChanges_last,
    PiLp.zero_apply, mul_zero, add_zero, PiLp.smul_apply, smul_eq_mul]
  rw [← table1_expectedStep_eq_reactionDrift, tableDrift_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The Table 1 covariance matrix `Σ` matches `H * Hᵀ` where `H = reactionDiffMatrix net y yDelayed`
whenever all current and delayed propensities are nonnegative. -/
theorem table1_cov_eq_reactionDiffMatrix_mul_transpose {N m : ℕ}
    (net : DelayedReactionNetwork N m) (y : EuclideanSpace ℝ (Fin N))
    (yDelayed : Fin m → EuclideanSpace ℝ (Fin N))
    (hy : ∀ j, 0 ≤ net.propensity j y) (hyD : ∀ j, 0 ≤ net.propensity j (yDelayed j)) :
    tableCov (reactionTableRates net y yDelayed) (reactionTableStateChanges net) =
      reactionDiffMatrix net y yDelayed * (reactionDiffMatrix net y yDelayed)ᵀ := by
  ext r s
  rw [tableCov_apply, reactionDiffMatrix_mul_transpose net y yDelayed hy hyD r s,
    sum_fin_table_partition net]
  have add4 {a b c d a' b' c' d' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d') :
      a + b + c + d = a' + b' + c' + d' := by rw [ha, hb, hc, hd]
  refine add4 ?_ ?_ ?_ ?_ <;> refine Finset.sum_congr rfl fun j hj ↦ ?_
  · have h := (Finset.mem_filter.mp hj).2
    rw [reactionTableRates_block₁ _ _ _ j h, reactionTableStateChanges_block₁ _ j h,
      intVecToEuclidean_apply, intVecToEuclidean_apply]; ring
  · have h := (Finset.mem_filter.mp hj).2
    rw [reactionTableRates_block₂ _ _ _ j h.1 h.2, reactionTableStateChanges_block₂ _ j h.1 h.2,
      intVecToEuclidean_apply, intVecToEuclidean_apply]; ring
  · have h := (Finset.mem_filter.mp hj).2
    rw [reactionTableRates_block₃ _ _ _ j h, reactionTableStateChanges_block₃ _ j h,
      intVecToEuclidean_apply, intVecToEuclidean_apply]; ring
  · have h := (Finset.mem_filter.mp hj).2
    rw [dite_eq_left h, reactionTableRates_block₄ _ _ _ j h,
      reactionTableStateChanges_block₄ _ j h, intVecToEuclidean_apply,
      intVecToEuclidean_apply]; ring

/-- Exact discrete covariance expansion for Table 1 (`paper.tex:277-279`):
`cov(ΔY)_{rs} = Σ_{rs} Δt - μ_r μ_s (Δt)²`. -/
theorem table1_discrete_cov_eq {N m : ℕ} (net : DelayedReactionNetwork N m)
    (y : EuclideanSpace ℝ (Fin N)) (yDelayed : Fin m → EuclideanSpace ℝ (Fin N)) (Δt : ℝ)
    (r s : Fin N) :
    let p := reactionTableFullProbs net y yDelayed Δt
    let dv := reactionTableFullStateChanges net
    let eStep := tableDrift p dv
    (∑ i : Fin (2 * m - net.m₂ + 1), p i * (dv i r - eStep r) * (dv i s - eStep s)) =
      tableCov (reactionTableRates net y yDelayed) (reactionTableStateChanges net) r s * Δt -
        reactionDrift net y yDelayed r * reactionDrift net y yDelayed s * Δt ^ 2 := by
  dsimp only; let p := reactionTableFullProbs net y yDelayed Δt
  let dv := reactionTableFullStateChanges net
  have hsum : ∑ i, p i = 1 := table1_probs_sum_eq_one net y yDelayed Δt
  have he : tableDrift p dv = Δt • reactionDrift net y yDelayed :=
    table1_full_expectedStep_eq_smul_reactionDrift net y yDelayed Δt
  have hcov : (∑ i, p i * dv i r * dv i s) =
      tableCov (reactionTableRates net y yDelayed) (reactionTableStateChanges net) r s * Δt := by
    rw [Fin.sum_univ_castSucc]
    simp only [p, dv, reactionTableFullProbs_castSucc, reactionTableFullProbs_last,
      reactionTableFullStateChanges_castSucc, reactionTableFullStateChanges_last,
      PiLp.zero_apply, mul_zero, add_zero, tableCov_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1r : (∑ i, p i * dv i r) = Δt * reactionDrift net y yDelayed r := by
    rw [← tableDrift_apply, he, PiLp.smul_apply, smul_eq_mul]
  have h1s : (∑ i, p i * dv i s) = Δt * reactionDrift net y yDelayed s := by
    rw [← tableDrift_apply, he, PiLp.smul_apply, smul_eq_mul]
  change (∑ i, p i * (dv i r - tableDrift p dv r) * (dv i s - tableDrift p dv s)) = _
  simp_rw [show ∀ i, p i * (dv i r - tableDrift p dv r) * (dv i s - tableDrift p dv s) =
    p i * dv i r * dv i s - (p i * dv i r) * tableDrift p dv s -
      (p i * dv i s) * tableDrift p dv r + p i * (tableDrift p dv r * tableDrift p dv s)
    from fun i ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hcov, h1r, h1s, hsum, one_mul, he, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

private theorem posClamp_sdde_equivalence {N M K q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (τ : Fin q → ℝ≥0) (φ : ℝ → EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (Q : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin K) ℝ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ≥0)
    (hY_nonneg : ∀ t ω i, 0 ≤ Y t ω i) (hφ_nonneg : ∀ u ≤ 0, ∀ i, 0 ≤ φ u i)
    (hGQ : ∀ y yD s, (∀ i, 0 ≤ y i) → (∀ j i, 0 ≤ yD j i) →
      G y yD s * (G y yD s)ᵀ = Q y yD s * (Q y yD s)ᵀ)
    (hQ_pred : ∀ i k,
      IsStronglyPredictable ℱ (fun s ω ↦ Q (Y s ω) (delayedEval τ φ Y s ω) s i k))
    (hY : IsItoSDDESolution hW τ φ f G Y T) :
    ∃ (WQ : Fin K → ℝ≥0 → (Ω × MultiWienerSpace (Fin N)) × MultiWienerSpace (Fin K) → ℝ)
      (hWQ : IsFilteredIndepPreBrownian
        ((ℱ.prod (multiWienerFiltration (Fin N))).prod (multiWienerFiltration (Fin K))) WQ
        ((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin K)))),
      (∀ k, ∀ᵐ p ∂((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin K))),
        Continuous (fun t ↦ WQ k t p)) ∧
      IsItoSDDESolution hWQ τ φ f Q (fun t p ↦ Y t p.1.1) T := by
  let Gpos := fun y (yD : Fin q → _) s ↦ G (posClamp y) (fun j ↦ posClamp (yD j)) s
  let Qpos := fun y (yD : Fin q → _) s ↦ Q (posClamp y) (fun j ↦ posClamp (yD j)) s
  have hc (s : ℝ≥0) (ω : Ω) := And.intro (posClamp_eq_self (hY_nonneg s ω))
    (posClamp_delayedEval τ hY_nonneg hφ_nonneg s ω)
  obtain ⟨WQ, hWQ, hcWQ, hYQpos⟩ := samplePathEquivalence_of_mul_transpose_eq hW hcW τ φ f Gpos
    Qpos Y T (isItoSDDESolution_congr_diff (fun s ω ↦ by
      simp only [Gpos, (hc s ω).1, (hc s ω).2]) hY)
    (fun y yD s ↦ hGQ _ _ s (posClamp_nonneg y) (fun j ↦ posClamp_nonneg _)) fun i k ↦ by
      simpa only [show (fun s ω ↦ Qpos (Y s ω) (delayedEval τ φ Y s ω) s i k) =
        fun s ω ↦ Q (Y s ω) (delayedEval τ φ Y s ω) s i k from funext fun s ↦ funext fun ω ↦ by
          simp only [Qpos, (hc s ω).1, (hc s ω).2]] using hQ_pred i k
  exact ⟨WQ, hWQ, hcWQ, isItoSDDESolution_congr_diff (fun s p ↦ by
    simp only [Qpos, posClamp_eq_self (hY_nonneg s p.1.1),
      posClamp_delayedEval τ (fun t p' ↦ hY_nonneg t p'.1.1) hφ_nonneg s p]) hYQpos⟩

/-- **Algorithmic SDDE equivalence (`paper.tex:282-288`)**: any diffusion matrix `Q` satisfying
`Q * Qᵀ = Σ` on the nonnegative orthant yields a sample-path-equivalent Itô SDDE on any nonnegative
orthant solution of the canonical `reactionDiffMatrix` SDDE. -/
theorem algorithm_sdde_equivalence {N m K : ℕ} (net : DelayedReactionNetwork N m)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin (2 * m - net.m₂) → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (φ : ℝ → EuclideanSpace ℝ (Fin N))
    (Q : EuclideanSpace ℝ (Fin N) → (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin K) ℝ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ≥0)
    (hprop : ∀ j x, (∀ i, 0 ≤ x i) → 0 ≤ net.propensity j x)
    (hQ : ∀ y yD s, (∀ i, 0 ≤ y i) → (∀ j i, 0 ≤ yD j i) →
      Q y yD s * (Q y yD s)ᵀ =
        tableCov (reactionTableRates net y yD) (reactionTableStateChanges net))
    (hY_nonneg : ∀ t ω i, 0 ≤ Y t ω i) (hφ_nonneg : ∀ u ≤ 0, ∀ i, 0 ≤ φ u i)
    (hY : IsItoSDDESolution hW net.delay φ (fun y yD _ ↦ reactionDrift net y yD)
      (fun y yD _ ↦ reactionDiffMatrix net y yD) Y T)
    (hQ_pred : ∀ i k,
      IsStronglyPredictable ℱ (fun s ω ↦ Q (Y s ω) (delayedEval net.delay φ Y s ω) s i k)) :
    ∃ (WQ : Fin K → ℝ≥0 → (Ω × MultiWienerSpace (Fin N)) × MultiWienerSpace (Fin K) → ℝ)
      (hWQ : IsFilteredIndepPreBrownian
        ((ℱ.prod (multiWienerFiltration (Fin N))).prod (multiWienerFiltration (Fin K))) WQ
        ((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin K)))),
      (∀ k, ∀ᵐ p ∂((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin K))),
        Continuous (fun t ↦ WQ k t p)) ∧
      IsItoSDDESolution hWQ net.delay φ (fun y yD _ ↦ reactionDrift net y yD) Q
        (fun t p ↦ Y t p.1.1) T :=
  posClamp_sdde_equivalence hW hcW net.delay φ (fun y yD _ ↦ reactionDrift net y yD)
    (fun y yD _ ↦ reactionDiffMatrix net y yD) Q Y T hY_nonneg hφ_nonneg
    (fun y yD s hy hyD ↦ by
      rw [← table1_cov_eq_reactionDiffMatrix_mul_transpose net y yD
          (fun j ↦ hprop j y hy) (fun j ↦ hprop j (yD j) (hyD j)), hQ y yD s hy hyD])
    hQ_pred hY

private theorem reindexed_sdde_equivalence {N M K q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin M → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (τ : Fin q → ℝ≥0) (φ : ℝ → EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (Q : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin K) ℝ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)) (T : ℝ≥0)
    (hY_nonneg : ∀ t ω i, 0 ≤ Y t ω i) (hφ_nonneg : ∀ u ≤ 0, ∀ i, 0 ≤ φ u i)
    (hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hY0 : ∀ ω, Y 0 ω = φ 0)
    (hGQ : ∀ y yD s, (∀ i, 0 ≤ y i) → (∀ j i, 0 ≤ yD j i) →
      G y yD s * (G y yD s)ᵀ = Q y yD s * (Q y yD s)ᵀ)
    (hQ_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦
      Q (posClamp p.1) (fun j ↦ posClamp (p.2.1 j)) p.2.2)
    (hY : IsItoSDDESolution hW τ φ f G Y T) :
    ∃ (WQ : Fin K → ℝ≥0 → (Ω × MultiWienerSpace (Fin N)) × MultiWienerSpace (Fin K) → ℝ)
      (hWQ : IsFilteredIndepPreBrownian
        ((ℱ.prod (multiWienerFiltration (Fin N))).prod (multiWienerFiltration (Fin K))) WQ
        ((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin K)))),
      (∀ k, ∀ᵐ p ∂((P.prod (multiWienerMeasure (Fin N))).prod (multiWienerMeasure (Fin K))),
        Continuous (fun t ↦ WQ k t p)) ∧
      IsItoSDDESolution hWQ τ φ f Q (fun t p ↦ Y t p.1.1) T := by
  let Qpos := fun y (yD : Fin q → _) s ↦ Q (posClamp y) (fun j ↦ posClamp (yD j)) s
  have hQpos_pred := isStronglyPredictable_diffCoeff_of_measurable (Q := Qpos) τ
    ((isItoSDDESolution_iff ..).mp hY).1 hY_cont hφ_cont hY0 hQ_cont.measurable
  refine posClamp_sdde_equivalence hW hcW τ φ f G Q Y T hY_nonneg hφ_nonneg hGQ (fun i k ↦ ?_) hY
  simpa only [show (fun s ω ↦ Q (Y s ω) (delayedEval τ φ Y s ω) s i k) =
    fun s ω ↦ Qpos (Y s ω) (delayedEval τ φ Y s ω) s i k from funext fun s ↦ funext fun ω ↦ by
      simp only [Qpos]; rw [posClamp_eq_self (hY_nonneg s ω),
        posClamp_delayedEval τ hY_nonneg hφ_nonneg s ω]] using hQpos_pred i k

/-- Permutation invariance of the drift vector `μ` under any reindexing equivalence `σ`. -/
theorem drift_perm_invariant {N : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (σ : ι' ≃ ι) (rates : ι → ℝ) (steps : ι → EuclideanSpace ℝ (Fin N)) :
    tableDrift (rates ∘ σ) (steps ∘ σ) = tableDrift rates steps := by
  rw [tableDrift_def, tableDrift_def]; exact σ.sum_comp fun i ↦ rates i • steps i

/-- Permutation invariance of the covariance matrix `Σ` under any reindexing equivalence `σ`. -/
theorem cov_perm_invariant {N : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (σ : ι' ≃ ι) (rates : ι → ℝ) (steps : ι → EuclideanSpace ℝ (Fin N)) :
    tableCov (rates ∘ σ) (steps ∘ σ) = tableCov rates steps := by
  ext r s; rw [tableCov_apply, tableCov_apply]
  exact σ.sum_comp fun i ↦ rates i * steps i r * steps i s

/-- Combining table entries with identical state-change vectors preserves the drift vector `μ`
when the merged rates are summed along fibers (`paper.tex:289`). -/
theorem drift_merge_same_vector {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (rates : ι → ℝ) (steps : ι → EuclideanSpace ℝ (Fin N))
    (mergedSteps : κ → EuclideanSpace ℝ (Fin N)) (hf : ∀ i, steps i = mergedSteps (f i)) :
    tableDrift (fun k ↦ ∑ i : ι with f i = k, rates i) mergedSteps = tableDrift rates steps := by
  rw [tableDrift_def, tableDrift_def]; simp_rw [Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ f fun i ↦ rates i • steps i]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ by
    rw [hf i, (Finset.mem_filter.mp hi).2]

/-- Combining table entries with identical state-change vectors preserves the covariance matrix `Σ`
when the merged rates are summed along fibers (`paper.tex:289`). -/
theorem cov_merge_same_vector {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (rates : ι → ℝ) (steps : ι → EuclideanSpace ℝ (Fin N))
    (mergedSteps : κ → EuclideanSpace ℝ (Fin N)) (hf : ∀ i, steps i = mergedSteps (f i)) :
    tableCov (fun k ↦ ∑ i : ι with f i = k, rates i) mergedSteps = tableCov rates steps := by
  ext r s; rw [tableCov_apply, tableCov_apply]; simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ f fun i ↦ rates i * steps i r * steps i s]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ by
    rw [hf i, (Finset.mem_filter.mp hi).2]

/-- **Remark 1 normal-scaling discrepancy (`paper.tex:291`)**: for any `a ≥ 0`, `Δt ≥ 0` with
`a * Δt ≠ 1`, the true normal approximation `N(a Δt, a Δt)` equals `a Δt + √(a Δt) N(0, 1)` with
variance `a Δt`, whereas the unscaled formula `a Δt + N(0, 1)` in Remark 1 equals `N(a Δt, 1)`
with variance `1 ≠ a Δt` and strictly different distribution. -/
theorem remark1_normal_scaling_discrepancy {a Δt : ℝ} (ha : 0 ≤ a) (hΔt : 0 ≤ Δt)
    (hne : a * Δt ≠ 1) :
    let v : ℝ≥0 := ⟨a * Δt, mul_nonneg ha hΔt⟩
    (gaussianReal 0 1).map (fun z ↦ a * Δt + Real.sqrt (a * Δt) * z) =
      gaussianReal (a * Δt) v ∧
    Var[fun z ↦ a * Δt + Real.sqrt (a * Δt) * z; gaussianReal 0 1] = a * Δt ∧
    (gaussianReal 0 1).map (fun z ↦ a * Δt + z) = gaussianReal (a * Δt) 1 ∧
    Var[fun z ↦ a * Δt + z; gaussianReal 0 1] = 1 ∧
    Var[fun z ↦ a * Δt + z; gaussianReal 0 1] ≠
      Var[fun z ↦ a * Δt + Real.sqrt (a * Δt) * z; gaussianReal 0 1] ∧
    gaussianReal (a * Δt) 1 ≠ gaussianReal (a * Δt) v := by
  intro v; have hv_pos : 0 ≤ a * Δt := mul_nonneg ha hΔt
  have hscaled : (gaussianReal 0 1).map (fun z ↦ a * Δt + Real.sqrt (a * Δt) * z) =
      gaussianReal (a * Δt) v := by
    rw [show (fun z : ℝ ↦ a * Δt + Real.sqrt (a * Δt) * z) =
        (fun x : ℝ ↦ a * Δt + x) ∘ (fun z : ℝ ↦ Real.sqrt (a * Δt) * z) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    simp only [mul_zero, zero_add, mul_one]; congr 1; ext; simp [v, Real.sq_sqrt hv_pos]; rfl
  have hunscaled : (gaussianReal 0 1).map (fun z ↦ a * Δt + z) = gaussianReal (a * Δt) 1 := by
    simpa [zero_add] using gaussianReal_map_const_add (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (a * Δt)
  have hvs : Var[fun z ↦ a * Δt + Real.sqrt (a * Δt) * z; gaussianReal 0 1] = a * Δt := by
    rw [← variance_id_map (by fun_prop), hscaled, variance_id_gaussianReal]; rfl
  have hvu : Var[fun z ↦ a * Δt + z; gaussianReal 0 1] = 1 := by
    rw [← variance_id_map (by fun_prop), hunscaled, variance_id_gaussianReal]; norm_num
  exact ⟨hscaled, hvs, hunscaled, hvu, by rw [hvu, hvs]; exact hne.symm,
    fun h ↦ hne (congrArg NNReal.toReal ((gaussianReal_ext_iff ..).mp h).2.symm)⟩

end Section3Algorithm

/-! ### 2. Section 4.1 Example 1 -/

section Example1

private def ex1V : Fin 5 → Fin 2 → ℤ
  | 0 => fun i ↦ if i = 0 then 1 else 0
  | 1 => fun i ↦ if i = 0 then -1 else 0
  | 2 => fun i ↦ if i = 0 then 0 else -1
  | 3 => fun i ↦ if i = 0 then -1 else 1
  | 4 => fun i ↦ if i = 0 then 1 else -1

private def ex1VR : Fin 5 → Fin 2 → ℤ
  | 4 => fun i ↦ if i = 0 then 0 else -1
  | _ => fun _ ↦ 0

private def ex1VP : Fin 5 → Fin 2 → ℤ
  | 4 => fun i ↦ if i = 0 then 1 else 0
  | _ => fun _ ↦ 0

/-- Delayed reaction network for Example 1 (`m₁ = 3`, `m₂ = 4`, `m = 5`, `paper.tex:300-306`). -/
def ex1Network (a b c d : ℝ) (τ₄ τ₅ : ℝ≥0) : DelayedReactionNetwork 2 5 :=
  { m₁ := 3, m₂ := 4, hm₁₂ := by norm_num, hm₂m := by norm_num,
    v := ex1V, vR := ex1VR, vP := ex1VP,
    hv_split := fun j hj ↦ by
      fin_cases j <;> dsimp only at hj ⊢ <;> first | omega | (ext i; fin_cases i <;> rfl),
    delay := fun j ↦ match j with | 3 => τ₄ | 4 => τ₅ | _ => 0,
    propensity := fun j y ↦ match j with
      | 0 => b | 1 => d * y 0 | 2 => d * y 1 | 3 => a * y 0 * y 1 | 4 => c * y 1 }

/-- Non-delayed reaction count `m₁ = 3` for `ex1Network`. -/
@[simp] theorem ex1Network_m₁ (a b c d : ℝ) (τ₄ τ₅ : ℝ≥0) :
    (ex1Network a b c d τ₄ τ₅).m₁ = 3 := by rfl

/-- Non-consuming reaction cutoff `m₂ = 4` for `ex1Network`. -/
@[simp] theorem ex1Network_m₂ (a b c d : ℝ) (τ₄ τ₅ : ℝ≥0) :
    (ex1Network a b c d τ₄ τ₅).m₂ = 4 := by rfl

/-- Delay vector evaluation for `ex1Network`. -/
@[simp] theorem ex1Network_delay (a b c d : ℝ) (τ₄ τ₅ : ℝ≥0) (j : Fin 5) :
    (ex1Network a b c d τ₄ τ₅).delay j = match j with | 3 => τ₄ | 4 => τ₅ | _ => 0 := by rfl

/-- Propensity evaluation for `ex1Network`. -/
@[simp] theorem ex1Network_propensity (a b c d : ℝ) (τ₄ τ₅ : ℝ≥0) (j : Fin 5)
    (y : EuclideanSpace ℝ (Fin 2)) :
    (ex1Network a b c d τ₄ τ₅).propensity j y = match j with
      | 0 => b | 1 => d * y 0 | 2 => d * y 1 | 3 => a * y 0 * y 1 | 4 => c * y 1 := by rfl

private lemma ex1_reactionDrift_coords (a b c d : ℝ) (τ₄ τ₅ : ℝ≥0) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 5 → EuclideanSpace ℝ (Fin 2)) :
    reactionDrift (ex1Network a b c d τ₄ τ₅) y yD 0 =
      b - d * y 0 - a * yD 3 0 * yD 3 1 + c * yD 4 1 ∧
    reactionDrift (ex1Network a b c d τ₄ τ₅) y yD 1 =
      a * yD 3 0 * yD 3 1 - d * y 1 - c * y 1 := by
  rw [reactionDrift_apply, reactionDrift_apply]
  simp_rw [Finset.sum_filter, Fin.sum_univ_five]
  simp only [ex1Network, Fin.val_zero, Fin.val_one, Fin.val_two, ex1V, ex1VR, ex1VP]
  constructor <;> norm_num <;> ring

/-- Drift identity `μ = (P₁ - P₂ - P₄ + P₆, P₄ - P₃ - P₅)` for Example 1 (`paper.tex:338-341`). -/
theorem ex1_drift_eq_mu (a b c d : ℝ) (τ₄ τ₅ : ℝ≥0) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 5 → EuclideanSpace ℝ (Fin 2)) :
    let P : Fin 6 → ℝ := fun i ↦
      reactionTableRates (ex1Network a b c d τ₄ τ₅) y yD (Fin.cast (by simp) i)
    reactionDrift (ex1Network a b c d τ₄ τ₅) y yD 0 = P 0 - P 1 - P 3 + P 5 ∧
    reactionDrift (ex1Network a b c d τ₄ τ₅) y yD 1 = P 3 - P 2 - P 4 := by
  dsimp only
  have hP (i : Fin 6) : reactionTableRates (ex1Network a b c d τ₄ τ₅) y yD (Fin.cast (by simp) i) =
      match i with
      | 0 => b | 1 => d * y 0 | 2 => d * y 1 | 3 => a * yD 3 0 * yD 3 1 | 4 => c * y 1
      | 5 => c * yD 4 1 := by
    fin_cases i
    · exact reactionTableRates_block₁ _ y yD 0 (by simp)
    · exact reactionTableRates_block₁ _ y yD 1 (by simp)
    · exact reactionTableRates_block₁ _ y yD 2 (by simp)
    · exact reactionTableRates_block₂ _ y yD 3 (by simp) (by simp)
    · exact reactionTableRates_block₃ _ y yD 4 (by simp)
    · exact reactionTableRates_block₄ _ y yD 4 (by simp)
  simp only [hP]; exact ex1_reactionDrift_coords a b c d τ₄ τ₅ y yD

/-- Deterministic mean-field DDE right-hand side for Example 1 (`\label{DDE model}`,
`paper.tex:309-314`). -/
def ex1DdeRhs (a b c d : ℝ) (τ₄ τ₅ : ℝ≥0) (X : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    if i = 0 then b - d * X t 0 - a * X (t - τ₄) 0 * X (t - τ₄) 1 + c * X (t - τ₅) 1
    else a * X (t - τ₄) 0 * X (t - τ₄) 1 - c * X t 1 - d * X t 1

/-- Unfolding identity for `ex1DdeRhs`. -/
theorem ex1DdeRhs_def (a b c d : ℝ) (τ₄ τ₅ : ℝ≥0) (X : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ex1DdeRhs a b c d τ₄ τ₅ X t = WithLp.toLp 2 fun i ↦
      if i = 0 then b - d * X t 0 - a * X (t - τ₄) 0 * X (t - τ₄) 1 + c * X (t - τ₅) 1
      else a * X (t - τ₄) 0 * X (t - τ₄) 1 - c * X t 1 - d * X t 1 := by rfl

/-- Coordinate evaluation of `ex1DdeRhs`. -/
@[simp]
theorem ex1DdeRhs_apply (a b c d : ℝ) (τ₄ τ₅ : ℝ≥0) (X : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (i : Fin 2) :
    ex1DdeRhs a b c d τ₄ τ₅ X t i =
      if i = 0 then b - d * X t 0 - a * X (t - τ₄) 0 * X (t - τ₄) 1 + c * X (t - τ₅) 1
      else a * X (t - τ₄) 0 * X (t - τ₄) 1 - c * X t 1 - d * X t 1 := by rfl

/-- Agreement between `reactionDrift (ex1Network ...)` along a trajectory `X` and `ex1DdeRhs`. -/
theorem ex1_ddeRhs (a b c d : ℝ) (τ₄ τ₅ : ℝ≥0) (X : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    reactionDrift (ex1Network a b c d τ₄ τ₅) (X t)
        (fun j ↦ X (t - (ex1Network a b c d τ₄ τ₅).delay j)) =
      ex1DdeRhs a b c d τ₄ τ₅ X t := by
  have hc := ex1_reactionDrift_coords a b c d τ₄ τ₅ (X t)
    (fun j ↦ X (t - (ex1Network a b c d τ₄ τ₅).delay j))
  ext i; fin_cases i
  · change (reactionDrift _ _ _).ofLp 0 = (ex1DdeRhs _ _ _ _ _ _ _ _).ofLp 0
    rw [hc.1, ex1DdeRhs_apply]; simp
  · change (reactionDrift _ _ _).ofLp 1 = (ex1DdeRhs _ _ _ _ _ _ _ _).ofLp 1
    rw [hc.2, ex1DdeRhs_apply]; simp; ring

/-- Steady-state equations for the Example 1 deterministic DDE (`paper.tex:309-315`). -/
def ex1SteadyStateEq (a b c d x y : ℝ) : Prop :=
  b - d * x - a * x * y + c * y = 0 ∧ a * x * y - c * y - d * y = 0

/-- Characterization of `ex1SteadyStateEq` as vanishing of `ex1DdeRhs` on constant paths. -/
theorem ex1SteadyStateEq_iff_ddeRhs_zero (a b c d x y : ℝ) (τ₄ τ₅ : ℝ≥0) (t : ℝ) :
    ex1SteadyStateEq a b c d x y ↔
      ex1DdeRhs a b c d τ₄ τ₅
        (fun _ ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x else y) t = 0 := by
  constructor
  · rintro ⟨h1, h2⟩; ext i; fin_cases i <;> simp [ex1DdeRhs_apply, h1, h2]
  · intro h; have hi (i : Fin 2) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h
    simpa [ex1DdeRhs_apply] using ⟨hi 0, hi 1⟩

/-- Boundary steady state `E₁ = (b/d, 0)` of Example 1 (`paper.tex:315`). -/
def ex1E1 (b d : ℝ) : ℝ × ℝ := (b / d, 0)

/-- Interior steady state `E₂ = ((c+d)/a, (ab - d(c+d))/(ad))` of Example 1 (`paper.tex:315`). -/
def ex1E2 (a b c d : ℝ) : ℝ × ℝ := ((c + d) / a, (a * b - d * (c + d)) / (a * d))

/-- `E₁ = (b/d, 0)` is always a steady state when `d ≠ 0` (`paper.tex:315`). -/
theorem ex1_steadyState_E1 (a b c d : ℝ) (hd : d ≠ 0) :
    ex1SteadyStateEq a b c d (ex1E1 b d).1 (ex1E1 b d).2 := by
  simp only [ex1SteadyStateEq, ex1E1]; constructor <;> [field_simp; simp]; ring

/-- `E₂ = ((c+d)/a, (ab - d(c+d))/(ad))` is a steady state whenever `a ≠ 0` and `d ≠ 0`
(`paper.tex:315`). -/
theorem ex1_steadyState_E2 (a b c d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
    ex1SteadyStateEq a b c d (ex1E2 a b c d).1 (ex1E2 a b c d).2 := by
  simp only [ex1SteadyStateEq, ex1E2]; constructor <;> field_simp <;> ring

/-- Complete classification of steady states of Example 1 when `a ≠ 0` and `d ≠ 0`. -/
theorem ex1_steadyState_iff (a b c d x y : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
    ex1SteadyStateEq a b c d x y ↔ (x, y) = ex1E1 b d ∨ (x, y) = ex1E2 a b c d := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases mul_eq_zero.mp (by linarith : y * (a * x - (c + d)) = 0) with rfl | hx
    · left; ext <;> simp only [ex1E1]; field_simp; linarith
    · right; have hx' : x = (c + d) / a := by field_simp; linarith
      ext <;> simp only [ex1E2]
      · exact hx'
      · rw [hx'] at h1; field_simp at h1 ⊢; linarith
  · rintro (h | h)
    · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ex1_steadyState_E1 a b c d hd
    · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact ex1_steadyState_E2 a b c d ha hd

/-- Feasibility (`0 < E₂.1 ∧ 0 < E₂.2`) of `E₂` is equivalent to `d * (c + d) < a * b` when
`0 < a`, `0 < c`, and `0 < d` (`paper.tex:315`). -/
theorem ex1_steadyState_E2_feasible_iff {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) :
    (0 < (ex1E2 a b c d).1 ∧ 0 < (ex1E2 a b c d).2) ↔ d * (c + d) < a * b := by
  simp only [ex1E2]
  have h1 : 0 < (c + d) / a := div_pos (add_pos hc hd) ha
  have h2 : 0 < (a * b - d * (c + d)) / (a * d) ↔ d * (c + d) < a * b := by
    rw [div_pos_iff_of_pos_right (mul_pos ha hd), sub_pos]
  exact ⟨fun h ↦ h2.mp h.2, fun h ↦ ⟨h1, h2.mpr h⟩⟩

/-- Characteristic equation polynomial around `E₁ = (b/d, 0)` for Example 1 (`paper.tex:315`). -/
def charPolyE1 (a b c d τ₄ : ℝ) (z : ℂ) : ℂ :=
  (z + (d : ℂ)) * (z + ((c + d : ℝ) : ℂ) - ((a * b / d : ℝ) : ℂ) * Complex.exp (-z * (τ₄ : ℂ)))

/-- Unfolding identity for `charPolyE1`. -/
theorem charPolyE1_def (a b c d τ₄ : ℝ) (z : ℂ) :
    charPolyE1 a b c d τ₄ z =
      (z + (d : ℂ)) *
        (z + ((c + d : ℝ) : ℂ) - ((a * b / d : ℝ) : ℂ) * Complex.exp (-z * (τ₄ : ℂ))) := by rfl

/-- Delay-independent linear stability of `E₁` (`paper.tex:315`): if `0 < a, b, c, d` and
`a * b < d * (c + d)`, then `charPolyE1` has no roots in the closed right half-plane `0 ≤ z.re`
for any delay `τ₄ ≥ 0` (and any `τ₅`). -/
theorem ex1_E1_stable_all_delays {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c)
    (hd : 0 < d) (hcond : a * b < d * (c + d)) :
    ∀ τ₄ : ℝ, 0 ≤ τ₄ → ∀ z : ℂ, 0 ≤ z.re → charPolyE1 a b c d τ₄ z ≠ 0 := by
  intro τ₄ hτ₄ z hre hzero
  rw [charPolyE1_def, mul_eq_zero] at hzero
  rcases hzero with hfac1 | hfac2
  · have hre0 : (z + (d : ℂ)).re = 0 := by rw [hfac1]; rfl
    simp only [Complex.add_re, Complex.ofReal_re] at hre0; linarith
  · have hlhs : c + d ≤ ‖z + ((c + d : ℝ) : ℂ)‖ := by
      have hre_le := Complex.re_le_norm (z + ((c + d : ℝ) : ℂ))
      simp only [Complex.add_re, Complex.ofReal_re] at hre_le; linarith
    have hrhs : ‖((a * b / d : ℝ) : ℂ) * Complex.exp (-z * (τ₄ : ℂ))‖ ≤ a * b / d := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp,
        show (-z * (τ₄ : ℂ)).re = -(z.re * τ₄) by simp [Complex.mul_re]]
      exact (mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hre hτ₄)))
        (by positivity)).trans_eq (mul_one _)
    rw [congrArg norm (sub_eq_zero.mp hfac2)] at hlhs
    have hmul := (le_div_iff₀ hd).mp (hlhs.trans hrhs); nlinarith

/-- Delay-independent linear instability of `E₁` (`paper.tex:315`): if `0 < a, b, c, d` and
`d * (c + d) < a * b`, then for every delay `τ₄ ≥ 0`, `charPolyE1` has a strictly positive real
root `r > 0`. -/
theorem ex1_E1_unstable_all_delays {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hcond : d * (c + d) < a * b) :
    ∀ τ₄ : ℝ, 0 ≤ τ₄ → ∃ r : ℝ, 0 < r ∧ charPolyE1 a b c d τ₄ (r : ℂ) = 0 := by
  intro τ₄ hτ₄
  let g : ℝ → ℝ := fun x ↦ x + (c + d) - (a * b / d) * Real.exp (-x * τ₄)
  have hg0 : g 0 < 0 := by
    simp only [g, zero_add, neg_zero, zero_mul, Real.exp_zero, mul_one, sub_neg]
    exact (lt_div_iff₀ hd).mpr (by linarith)
  let M : ℝ := a * b / d
  have hgM : 0 < g M := by
    have hmul : M * Real.exp (-M * τ₄) ≤ M := (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        hτ₄)) (by positivity)).trans_eq (mul_one _)
    dsimp only [g]; linarith
  obtain ⟨r, hr_mem, hr_root⟩ := intermediate_value_Icc (show 0 ≤ M by positivity)
    (by fun_prop : Continuous g).continuousOn ⟨hg0.le, hgM.le⟩
  refine ⟨r, (eq_or_lt_of_le hr_mem.1).resolve_left (fun hr0 ↦ absurd (hr0 ▸ hr_root) hg0.ne), ?_⟩
  rw [charPolyE1_def, show (r : ℂ) + ((c + d : ℝ) : ℂ) -
      ((a * b / d : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * (τ₄ : ℂ)) = ((g r : ℝ) : ℂ) from by
    simp only [g, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_neg], hr_root, Complex.ofReal_zero, mul_zero]

/-- `2 × 2` covariance matrix `Σ` for Example 1 (`paper.tex:346-350`). -/
def ex1Sigma (a b c d : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 5 → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r s ↦
    if r = 0 then
      if s = 0 then b + d * y 0 + a * yD 3 0 * yD 3 1 + c * yD 4 1 else -(a * yD 3 0 * yD 3 1)
    else if s = 0 then -(a * yD 3 0 * yD 3 1) else d * y 1 + a * yD 3 0 * yD 3 1 + c * y 1

/-- Unfolding identity for `ex1Sigma`. -/
theorem ex1Sigma_def (a b c d : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 5 → EuclideanSpace ℝ (Fin 2)) :
    ex1Sigma a b c d y yD = Matrix.of fun r s ↦
      if r = 0 then
        if s = 0 then b + d * y 0 + a * yD 3 0 * yD 3 1 + c * yD 4 1 else -(a * yD 3 0 * yD 3 1)
      else if s = 0 then -(a * yD 3 0 * yD 3 1) else d * y 1 + a * yD 3 0 * yD 3 1 + c * y 1 :=
  by rfl

/-- Reduced `2 × 3` diffusion matrix `Q` for Example 1 (`paper.tex:359-363`). -/
def ex1MatrixQ (a b c d : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 5 → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun r k ↦
    if r = 0 then
      if k = 0 then Real.sqrt (b + d * y 0 + c * yD 4 1)
      else if k = 1 then -Real.sqrt (a * yD 3 0 * yD 3 1) else 0
    else
      if k = 0 then 0 else if k = 1 then Real.sqrt (a * yD 3 0 * yD 3 1)
      else Real.sqrt (d * y 1 + c * y 1)

/-- Unfolding identity for `ex1MatrixQ`. -/
theorem ex1MatrixQ_def (a b c d : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 5 → EuclideanSpace ℝ (Fin 2)) :
    ex1MatrixQ a b c d y yD = Matrix.of fun r k ↦
      if r = 0 then
        if k = 0 then Real.sqrt (b + d * y 0 + c * yD 4 1)
        else if k = 1 then -Real.sqrt (a * yD 3 0 * yD 3 1) else 0
      else
        if k = 0 then 0 else if k = 1 then Real.sqrt (a * yD 3 0 * yD 3 1)
        else Real.sqrt (d * y 1 + c * y 1) := by rfl

/-- `2 × 6` block diffusion matrix `H` for Example 1 (`reactionDiffMatrix` reindexed to `Fin 6`). -/
def ex1DiffMatrix (a b c d : ℝ) (τ₄ τ₅ : ℝ≥0) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 5 → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 6) ℝ :=
  (reactionDiffMatrix (ex1Network a b c d τ₄ τ₅) y yD).submatrix id (Fin.cast (by simp))

/-- Unfolding identity for `ex1DiffMatrix`. -/
theorem ex1DiffMatrix_def (a b c d : ℝ) (τ₄ τ₅ : ℝ≥0) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 5 → EuclideanSpace ℝ (Fin 2)) :
    ex1DiffMatrix a b c d τ₄ τ₅ y yD =
      (reactionDiffMatrix (ex1Network a b c d τ₄ τ₅) y yD).submatrix id
        (Fin.cast (by simp)) := by rfl

/-- `H * Hᵀ = ex1Sigma` for `H = reactionDiffMatrix (ex1Network ...)` on the nonnegative orthant. -/
theorem ex1_diff_cov_eq_sigma {a b c d : ℝ} (τ₄ τ₅ : ℝ≥0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (y : EuclideanSpace ℝ (Fin 2)) (yD : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (hy : ∀ i, 0 ≤ y i) (hyD : ∀ j i, 0 ≤ yD j i) :
    reactionDiffMatrix (ex1Network a b c d τ₄ τ₅) y yD *
        (reactionDiffMatrix (ex1Network a b c d τ₄ τ₅) y yD)ᵀ =
      ex1Sigma a b c d y yD := by
  have hy0 := hy 0; have hy1 := hy 1
  have hpy : ∀ j : Fin 5, 0 ≤ (ex1Network a b c d τ₄ τ₅).propensity j y := fun j ↦ by
    fin_cases j <;> simp only [ex1Network_propensity] <;> positivity
  have hpyD : ∀ j : Fin 5, 0 ≤ (ex1Network a b c d τ₄ τ₅).propensity j (yD j) := fun j ↦ by
    have h0 := hyD j 0; have h1 := hyD j 1
    fin_cases j <;> simp only [ex1Network_propensity] <;> positivity
  ext r s
  rw [reactionDiffMatrix_mul_transpose _ y yD hpy hpyD r s, ex1Sigma_def]
  simp_rw [Finset.sum_filter, Fin.sum_univ_five]
  fin_cases r <;> fin_cases s <;> dsimp only <;>
    simp only [ex1Network, ex1V, ex1VR, ex1VP, Matrix.of_apply, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two] <;> norm_num

/-- `ex1MatrixQ * ex1MatrixQᵀ = ex1Sigma` on the nonnegative orthant (`paper.tex:364`). -/
theorem ex1MatrixQ_mul_transpose_eq_sigma {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (y : EuclideanSpace ℝ (Fin 2)) (yD : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (hy : ∀ i, 0 ≤ y i) (hyD : ∀ j i, 0 ≤ yD j i) :
    ex1MatrixQ a b c d y yD * (ex1MatrixQ a b c d y yD)ᵀ = ex1Sigma a b c d y yD := by
  have hy0 := hy 0; have hy1 := hy 1; have hyD30 := hyD 3 0
  have hyD31 := hyD 3 1; have hyD41 := hyD 4 1
  have hp126 : 0 ≤ b + d * y 0 + c * yD 4 1 := by positivity
  have hp4 : 0 ≤ a * yD 3 0 * yD 3 1 := by positivity
  have hp35 : 0 ≤ d * y 1 + c * y 1 := by positivity
  ext r s; rw [Matrix.mul_apply, Fin.sum_univ_three, ex1MatrixQ_def, ex1Sigma_def]
  fin_cases r <;> fin_cases s <;>
    simp [Real.mul_self_sqrt hp126, Real.mul_self_sqrt hp4, Real.mul_self_sqrt hp35] <;> ring

/-- Sample-path equivalence between the `2 × 6` reaction SDDE (`ex1DiffMatrix`) and the reduced
`2 × 3` SDDE (`ex1MatrixQ`) for any continuous nonnegative-orthant solution of Example 1
(`paper.tex:365-371`). -/
theorem ex1_samplePathEquivalence {a b c d : ℝ} (τ₄ τ₅ : ℝ≥0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin 6 → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (φ : ℝ → EuclideanSpace ℝ (Fin 2)) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (T : ℝ≥0)
    (hY_nonneg : ∀ t ω i, 0 ≤ Y t ω i) (hφ_nonneg : ∀ u ≤ 0, ∀ i, 0 ≤ φ u i)
    (hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hY0 : ∀ ω, Y 0 ω = φ 0)
    (hY : IsItoSDDESolution hW (ex1Network a b c d τ₄ τ₅).delay φ
      (fun y yD _ ↦ reactionDrift (ex1Network a b c d τ₄ τ₅) y yD)
      (fun y yD _ ↦ ex1DiffMatrix a b c d τ₄ τ₅ y yD) Y T) :
    ∃ (WQ : Fin 3 → ℝ≥0 → (Ω × MultiWienerSpace (Fin 2)) × MultiWienerSpace (Fin 3) → ℝ)
      (hWQ : IsFilteredIndepPreBrownian
        ((ℱ.prod (multiWienerFiltration (Fin 2))).prod (multiWienerFiltration (Fin 3))) WQ
        ((P.prod (multiWienerMeasure (Fin 2))).prod (multiWienerMeasure (Fin 3)))),
      (∀ k, ∀ᵐ p ∂((P.prod (multiWienerMeasure (Fin 2))).prod (multiWienerMeasure (Fin 3))),
        Continuous (fun t ↦ WQ k t p)) ∧
      IsItoSDDESolution hWQ (ex1Network a b c d τ₄ τ₅).delay φ
        (fun y yD _ ↦ reactionDrift (ex1Network a b c d τ₄ τ₅) y yD)
        (fun y yD _ ↦ ex1MatrixQ a b c d y yD) (fun t p ↦ Y t p.1.1) T := by
  have hQ_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin 2) × (Fin 5 → EuclideanSpace ℝ (Fin 2)) × ℝ≥0 ↦
      ex1MatrixQ a b c d (posClamp p.1) (fun j ↦ posClamp (p.2.1 j)) := by
    refine continuous_matrix fun r k ↦ ?_
    have hy0 := continuous_posClamp_curr (N := 2) (q := 5) 0
    have hy1 := continuous_posClamp_curr (N := 2) (q := 5) 1
    have hyD30 := continuous_posClamp_delayed (N := 2) (q := 5) 3 0
    have hyD31 := continuous_posClamp_delayed (N := 2) (q := 5) 3 1
    have hyD41 := continuous_posClamp_delayed (N := 2) (q := 5) 4 1
    fin_cases r <;> fin_cases k <;> simp only [ex1MatrixQ_def, Matrix.of_apply]
    · exact ((continuous_const.add (continuous_const.mul hy0)).add
        (continuous_const.mul hyD41)).sqrt
    · exact (((continuous_const.mul hyD30).mul hyD31).sqrt).neg
    · exact continuous_const
    · exact continuous_const
    · exact ((continuous_const.mul hyD30).mul hyD31).sqrt
    · exact ((continuous_const.mul hy1).add (continuous_const.mul hy1)).sqrt
  refine reindexed_sdde_equivalence hW hcW (ex1Network a b c d τ₄ τ₅).delay φ
    (fun y yD _ ↦ reactionDrift (ex1Network a b c d τ₄ τ₅) y yD)
    (fun y yD _ ↦ ex1DiffMatrix a b c d τ₄ τ₅ y yD) (fun y yD _ ↦ ex1MatrixQ a b c d y yD) Y T
    hY_nonneg hφ_nonneg hY_cont hφ_cont hY0 (fun y yD _ hy hyD ↦ ?_) hQ_cont hY
  rw [ex1DiffMatrix_def, submatrix_finCast_mul_transpose _ (by simp),
    ex1_diff_cov_eq_sigma τ₄ τ₅ ha hb hc hd y yD hy hyD,
    ex1MatrixQ_mul_transpose_eq_sigma ha hb hc hd y yD hy hyD]

/-- Parameter tuple `(a, b, c, d, τ₄, τ₅) = (0.005, 1000, 1, 1, 1, 3.5)` for Figure 1 of Example 1
(`paper.tex:354`). -/
def ex1Fig1Params : ℝ × ℝ × ℝ × ℝ × ℝ≥0 × ℝ≥0 :=
  (0.005, 1000, 1, 1, 1, 7 / 2)

/-- Verification of Figure 1 parameter properties: `E₂ = (400, 600)`, feasibility `0 < 400, 600`,
and `d * (c + d) < a * b` (`2 < 5`, making `E₁` unstable for all delays). -/
theorem ex1Fig1Params_properties :
    let (a, b, c, d, _, τ₅) := ex1Fig1Params
    (τ₅ : ℝ) = 3.5 ∧
    d * (c + d) < a * b ∧
    ex1E2 a b c d = (400, 600) ∧
    0 < (ex1E2 a b c d).1 ∧ 0 < (ex1E2 a b c d).2 ∧
    ex1SteadyStateEq a b c d 400 600 ∧
    (∀ τ : ℝ, 0 ≤ τ → ∃ r : ℝ, 0 < r ∧ charPolyE1 a b c d τ (r : ℂ) = 0) := by
  dsimp only [ex1Fig1Params]
  have hcond : (1 : ℝ) * (1 + 1) < (0.005 : ℝ) * 1000 := by norm_num
  have he2 : ex1E2 0.005 1000 1 1 = (400, 600) := by simp only [ex1E2]; ext <;> norm_num
  refine ⟨by norm_num, hcond, he2, by rw [he2]; norm_num, by rw [he2]; norm_num,
    by simpa [he2] using ex1_steadyState_E2 0.005 1000 1 1 (by norm_num) (by norm_num),
    ex1_E1_unstable_all_delays (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcond⟩

end Example1

/-! ### 3. Section 4.2 Example 2 -/

section Example2

private def ex2V : Fin 4 → Fin 2 → ℤ
  | 0 => fun i ↦ if i = 0 then -1 else 0
  | 1 => fun i ↦ if i = 0 then -1 else 0
  | 2 => fun i ↦ if i = 0 then 2 else -1
  | 3 => fun i ↦ if i = 0 then -1 else 1

private def ex2VR : Fin 4 → Fin 2 → ℤ
  | 3 => fun i ↦ if i = 0 then -1 else 0
  | _ => fun _ ↦ 0

private def ex2VP : Fin 4 → Fin 2 → ℤ
  | 3 => fun i ↦ if i = 0 then 0 else 1
  | _ => fun _ ↦ 0

/-- Delayed reaction network for Example 2 (`m₁ = 2`, `m₂ = 3`, `m = 4`, `fig_aux.png` and
`paper.tex:389-396`, with Table 3 stoichiometry `vR₄ = (-1, 0)`, `vP₄ = (0, 1)`). -/
def ex2Network (a b c d : ℝ) (τ₃ τ₄ : ℝ≥0) : DelayedReactionNetwork 2 4 :=
  { m₁ := 2, m₂ := 3, hm₁₂ := by norm_num, hm₂m := by norm_num,
    v := ex2V, vR := ex2VR, vP := ex2VP,
    hv_split := fun j hj ↦ by
      fin_cases j <;> dsimp only at hj ⊢ <;> first | omega | (ext i; fin_cases i <;> rfl),
    delay := fun j ↦ match j with | 2 => τ₃ | 3 => τ₄ | _ => 0,
    propensity := fun j y ↦ match j with
      | 0 => a * y 0 | 1 => b * y 0 * y 1 | 2 => c * y 1 | 3 => d * (y 0) ^ 2 }

/-- Non-delayed reaction count `m₁ = 2` for `ex2Network`. -/
@[simp] theorem ex2Network_m₁ (a b c d : ℝ) (τ₃ τ₄ : ℝ≥0) :
    (ex2Network a b c d τ₃ τ₄).m₁ = 2 := by rfl

/-- Non-consuming reaction cutoff `m₂ = 3` for `ex2Network`. -/
@[simp] theorem ex2Network_m₂ (a b c d : ℝ) (τ₃ τ₄ : ℝ≥0) :
    (ex2Network a b c d τ₃ τ₄).m₂ = 3 := by rfl

/-- Delay vector evaluation for `ex2Network`. -/
@[simp] theorem ex2Network_delay (a b c d : ℝ) (τ₃ τ₄ : ℝ≥0) (j : Fin 4) :
    (ex2Network a b c d τ₃ τ₄).delay j = match j with | 2 => τ₃ | 3 => τ₄ | _ => 0 := by rfl

/-- Propensity evaluation for `ex2Network`. -/
@[simp] theorem ex2Network_propensity (a b c d : ℝ) (τ₃ τ₄ : ℝ≥0) (j : Fin 4)
    (y : EuclideanSpace ℝ (Fin 2)) :
    (ex2Network a b c d τ₃ τ₄).propensity j y = match j with
      | 0 => a * y 0 | 1 => b * y 0 * y 1 | 2 => c * y 1 | 3 => d * (y 0) ^ 2 := by rfl

private lemma ex2_reactionDrift_coords (a b c d : ℝ) (τ₃ τ₄ : ℝ≥0) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    reactionDrift (ex2Network a b c d τ₃ τ₄) y yD 0 =
      -a * y 0 - b * y 0 * y 1 + 2 * (c * yD 2 1) - d * (y 0) ^ 2 ∧
    reactionDrift (ex2Network a b c d τ₃ τ₄) y yD 1 = -(c * yD 2 1) + d * (yD 3 0) ^ 2 := by
  rw [reactionDrift_apply, reactionDrift_apply]
  simp_rw [Finset.sum_filter, Fin.sum_univ_four]
  simp only [ex2Network, Fin.val_zero, Fin.val_one, ex2V, ex2VR, ex2VP]
  constructor <;> norm_num; ring

/-- Drift identity `μ = (-P₁ - P₂ + 2 P₃ - P₄, -P₃ + P₅)` for Example 2 (`paper.tex:436-439`). -/
theorem ex2_drift_eq_mu (a b c d : ℝ) (τ₃ τ₄ : ℝ≥0) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    let P : Fin 5 → ℝ := fun i ↦
      reactionTableRates (ex2Network a b c d τ₃ τ₄) y yD (Fin.cast (by simp) i)
    reactionDrift (ex2Network a b c d τ₃ τ₄) y yD 0 = -P 0 - P 1 + 2 * P 2 - P 3 ∧
    reactionDrift (ex2Network a b c d τ₃ τ₄) y yD 1 = -P 2 + P 4 := by
  dsimp only
  have hP (i : Fin 5) : reactionTableRates (ex2Network a b c d τ₃ τ₄) y yD (Fin.cast (by simp) i) =
      match i with
      | 0 => a * y 0 | 1 => b * y 0 * y 1 | 2 => c * yD 2 1
      | 3 => d * (y 0) ^ 2 | 4 => d * (yD 3 0) ^ 2 := by
    fin_cases i
    · exact reactionTableRates_block₁ _ y yD 0 (by simp)
    · exact reactionTableRates_block₁ _ y yD 1 (by simp)
    · exact reactionTableRates_block₂ _ y yD 2 (by simp) (by simp)
    · exact reactionTableRates_block₃ _ y yD 3 (by simp)
    · exact reactionTableRates_block₄ _ y yD 3 (by simp)
  simp only [hP]; have hc := ex2_reactionDrift_coords a b c d τ₃ τ₄ y yD
  exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-- Deterministic mean-field DDE right-hand side for Example 2 (`\label{ex2_det}`,
`paper.tex:399-402`). -/
def ex2DdeRhs (a b c d : ℝ) (τ₃ τ₄ : ℝ≥0) (X : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    if i = 0 then 2 * c * X (t - τ₃) 1 - d * (X t 0) ^ 2 - b * X t 0 * X t 1 - a * X t 0
    else d * (X (t - τ₄) 0) ^ 2 - c * X (t - τ₃) 1

/-- Unfolding identity for `ex2DdeRhs`. -/
theorem ex2DdeRhs_def (a b c d : ℝ) (τ₃ τ₄ : ℝ≥0) (X : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ex2DdeRhs a b c d τ₃ τ₄ X t = WithLp.toLp 2 fun i ↦
      if i = 0 then 2 * c * X (t - τ₃) 1 - d * (X t 0) ^ 2 - b * X t 0 * X t 1 - a * X t 0
      else d * (X (t - τ₄) 0) ^ 2 - c * X (t - τ₃) 1 := by rfl

/-- Coordinate evaluation of `ex2DdeRhs`. -/
@[simp]
theorem ex2DdeRhs_apply (a b c d : ℝ) (τ₃ τ₄ : ℝ≥0) (X : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (i : Fin 2) :
    ex2DdeRhs a b c d τ₃ τ₄ X t i =
      if i = 0 then 2 * c * X (t - τ₃) 1 - d * (X t 0) ^ 2 - b * X t 0 * X t 1 - a * X t 0
      else d * (X (t - τ₄) 0) ^ 2 - c * X (t - τ₃) 1 := by rfl

/-- Agreement between `reactionDrift (ex2Network ...)` along a trajectory `X` and `ex2DdeRhs`. -/
theorem ex2_ddeRhs (a b c d : ℝ) (τ₃ τ₄ : ℝ≥0) (X : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    reactionDrift (ex2Network a b c d τ₃ τ₄) (X t)
        (fun j ↦ X (t - (ex2Network a b c d τ₃ τ₄).delay j)) =
      ex2DdeRhs a b c d τ₃ τ₄ X t := by
  have hc := ex2_reactionDrift_coords a b c d τ₃ τ₄ (X t)
    (fun j ↦ X (t - (ex2Network a b c d τ₃ τ₄).delay j))
  ext i; fin_cases i
  · change (reactionDrift _ _ _).ofLp 0 = (ex2DdeRhs _ _ _ _ _ _ _ _).ofLp 0
    rw [hc.1, ex2DdeRhs_apply]; simp; ring
  · change (reactionDrift _ _ _).ofLp 1 = (ex2DdeRhs _ _ _ _ _ _ _ _).ofLp 1
    rw [hc.2, ex2DdeRhs_apply]; simp; ring

/-- Steady-state equations for the Example 2 deterministic DDE (`paper.tex:399-407`). -/
def ex2SteadyStateEq (a b c d x y : ℝ) : Prop :=
  2 * c * y - d * x ^ 2 - b * x * y - a * x = 0 ∧ d * x ^ 2 - c * y = 0

/-- Characterization of `ex2SteadyStateEq` as vanishing of `ex2DdeRhs` on constant paths. -/
theorem ex2SteadyStateEq_iff_ddeRhs_zero (a b c d x y : ℝ) (τ₃ τ₄ : ℝ≥0) (t : ℝ) :
    ex2SteadyStateEq a b c d x y ↔
      ex2DdeRhs a b c d τ₃ τ₄
        (fun _ ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x else y) t = 0 := by
  constructor
  · rintro ⟨h1, h2⟩; ext i; fin_cases i <;> simp [ex2DdeRhs_apply, h1, h2]
  · intro h; have hi (i : Fin 2) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) h
    simpa [ex2DdeRhs_apply] using ⟨hi 0, hi 1⟩

/-- The trivial state `(0, 0)` is a steady state of Example 2 for all parameter values
(`paper.tex:404`). -/
theorem ex2_steadyState_trivial (a b c d : ℝ) : ex2SteadyStateEq a b c d 0 0 := by
  simp [ex2SteadyStateEq]

/-- Upper nontrivial steady-state `X^*_+` coordinate `(c/(2b))(1 + √(1 - 4ab/(cd)))` for
Example 2 (`paper.tex:406`). -/
def ex2NontrivialXPlus (a b c d : ℝ) : ℝ :=
  (c / (2 * b)) * (1 + Real.sqrt (1 - 4 * a * b / (c * d)))

/-- Lower nontrivial steady-state `X^*_-` coordinate `(c/(2b))(1 - √(1 - 4ab/(cd)))` for
Example 2 (`paper.tex:406`). -/
def ex2NontrivialXMinus (a b c d : ℝ) : ℝ :=
  (c / (2 * b)) * (1 - Real.sqrt (1 - 4 * a * b / (c * d)))

/-- Exact characterization of all nontrivial steady states `(x, y) ≠ (0, 0)` of Example 2 when
`0 < a, b, c, d`: `4ab ≤ cd`, `x = (c/(2b))(1 ± √(1 - 4ab/(cd)))`, and `y = (d/c) x²`. -/
theorem ex2_steadyState_nontrivial_iff {a b c d x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (ex2SteadyStateEq a b c d x y ∧ (x, y) ≠ (0, 0)) ↔
      4 * a * b ≤ c * d ∧
      ((x = ex2NontrivialXPlus a b c d ∨ x = ex2NontrivialXMinus a b c d) ∧
        y = (d / c) * x ^ 2) := by
  have hcd : 0 < c * d := mul_pos hc hd
  have hdisc_nonneg_iff : 0 ≤ 1 - 4 * a * b / (c * d) ↔ 4 * a * b ≤ c * d := by
    rw [sub_nonneg, div_le_one hcd]
  have hquad_id : ∀ t : ℝ, d * t - (b * d / c) * t ^ 2 - a =
      -(b * d / c) * ((t - c / (2 * b)) ^ 2 - (c / (2 * b)) ^ 2 * (1 - 4 * a * b / (c * d))) :=
    fun t ↦ by field_simp; ring
  constructor
  · rintro ⟨⟨h1, h2⟩, hne⟩
    have hy : y = (d / c) * x ^ 2 := by field_simp; linarith
    have hx_ne : x ≠ 0 := by
      rintro rfl; apply hne; simp only [Prod.mk.injEq, true_and]; linarith [hy]
    have hx_quad : d * x - (b * d / c) * x ^ 2 - a = 0 := by
      have h1' : x * (d * x - (b * d / c) * x ^ 2 - a) = 0 := by
        rw [hy] at h1; have hc0 : c ≠ 0 := hc.ne'; field_simp at h1 ⊢; linarith
      exact (mul_eq_zero.mp h1').resolve_left hx_ne
    have hsq : (x - c / (2 * b)) ^ 2 = (c / (2 * b)) ^ 2 * (1 - 4 * a * b / (c * d)) := by
      rw [hquad_id x] at hx_quad
      exact sub_eq_zero.mp ((mul_eq_zero.mp hx_quad).resolve_left (neg_ne_zero.mpr (by positivity)))
    have hnonneg : 0 ≤ 1 - 4 * a * b / (c * d) := by
      by_contra hlt; push Not at hlt
      linarith [sq_nonneg (x - c / (2 * b)),
        mul_neg_of_pos_of_neg (sq_pos_of_pos (by positivity : 0 < c / (2 * b))) hlt]
    have hsq2 : (x - c / (2 * b)) ^ 2 =
        ((c / (2 * b)) * Real.sqrt (1 - 4 * a * b / (c * d))) ^ 2 := by
      rw [hsq, mul_pow, Real.sq_sqrt hnonneg]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with h | h <;>
      refine ⟨hdisc_nonneg_iff.mp hnonneg, ?_, hy⟩
    · exact Or.inl (by dsimp only [ex2NontrivialXPlus]; linarith)
    · exact Or.inr (by dsimp only [ex2NontrivialXMinus]; linarith)
  · rintro ⟨hdisc, hx_cases, hy⟩
    have hnonneg : 0 ≤ 1 - 4 * a * b / (c * d) := hdisc_nonneg_iff.mpr hdisc
    have hsq : (x - c / (2 * b)) ^ 2 = (c / (2 * b)) ^ 2 * (1 - 4 * a * b / (c * d)) := by
      rcases hx_cases with rfl | rfl <;>
        [dsimp only [ex2NontrivialXPlus]; dsimp only [ex2NontrivialXMinus]] <;>
        [rw [show (c / (2 * b)) * (1 + Real.sqrt (1 - 4 * a * b / (c * d))) - c / (2 * b) =
            (c / (2 * b)) * Real.sqrt (1 - 4 * a * b / (c * d)) by ring];
         rw [show (c / (2 * b)) * (1 - Real.sqrt (1 - 4 * a * b / (c * d))) - c / (2 * b) =
            -((c / (2 * b)) * Real.sqrt (1 - 4 * a * b / (c * d))) by ring, neg_sq]] <;>
        rw [mul_pow, Real.sq_sqrt hnonneg]
    have hx_quad : d * x - (b * d / c) * x ^ 2 - a = 0 := by
      rw [hquad_id x, hsq, sub_self, mul_zero]
    have hx_pos : 0 < x := by
      have hsqrt_lt : Real.sqrt (1 - 4 * a * b / (c * d)) < 1 := by
        rw [Real.sqrt_lt' one_pos]; norm_num; positivity
      rcases hx_cases with rfl | rfl
      · exact mul_pos (by positivity) (by linarith [Real.sqrt_nonneg (1 - 4 * a * b / (c * d))])
      · exact mul_pos (by positivity) (by linarith)
    refine ⟨⟨?_, ?_⟩, fun h0 ↦ by rw [Prod.ext_iff] at h0; linarith [h0.1]⟩
    · rw [hy]; have h1' : x * (d * x - (b * d / c) * x ^ 2 - a) = 0 := by rw [hx_quad, mul_zero]
      field_simp at h1' ⊢; linarith
    · rw [hy]; field_simp; ring

/-- Distinctness and positivity of both nontrivial steady states whenever `4 * a * b < c * d`. -/
theorem ex2_nontrivial_distinct_pos {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hstrict : 4 * a * b < c * d) :
    0 < ex2NontrivialXMinus a b c d ∧
      ex2NontrivialXMinus a b c d < ex2NontrivialXPlus a b c d := by
  have hsqrt_pos : 0 < Real.sqrt (1 - 4 * a * b / (c * d)) :=
    Real.sqrt_pos.mpr (by rw [sub_pos, div_lt_one (mul_pos hc hd)]; exact hstrict)
  have hsqrt_lt : Real.sqrt (1 - 4 * a * b / (c * d)) < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num; positivity
  exact ⟨mul_pos (by positivity) (by linarith),
    by dsimp only [ex2NontrivialXMinus, ex2NontrivialXPlus]; gcongr; linarith⟩

/-- Explicit counterexample to the literal steady-state formula
`(X*, Y*) = (c / (2b)) * (1 ± √(1 - 4ab / (cd)))` at `paper.tex:406` under the Figure 2
parameters `a = 10`, `b = 0.005`, `c = 50`, `d = 0.01`: setting `X* = Y*` fails `dY/dt = 0`. -/
theorem ex2_literal_steadyState_false :
    let a : ℝ := 10; let b : ℝ := 0.005; let c : ℝ := 50; let d : ℝ := 0.01
    4 * a * b < c * d ∧
      ¬ ex2SteadyStateEq a b c d (ex2NontrivialXPlus a b c d) (ex2NontrivialXPlus a b c d) ∧
      ¬ ex2SteadyStateEq a b c d (ex2NontrivialXMinus a b c d) (ex2NontrivialXMinus a b c d) := by
  intro a b c d
  have hcond : 4 * a * b < c * d := by norm_num [a, b, c, d]
  have hdp := ex2_nontrivial_distinct_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hcond
  have hne_of {x : ℝ} (hx0 : 0 < x) (hx5000 : x ≠ 5000) : ¬ ex2SteadyStateEq a b c d x x := by
    rintro ⟨_, h2⟩
    have h1 := (mul_eq_zero.mp (by linarith : x * (d * x - c) = 0)).resolve_left hx0.ne'
    dsimp only [c, d] at h1; exact hx5000 (by linarith)
  refine ⟨hcond, hne_of (hdp.1.trans hdp.2) (fun h ↦ ?_), hne_of hdp.1 (fun h ↦ ?_)⟩ <;>
    [dsimp only [ex2NontrivialXPlus, a, b, c, d] at h;
     dsimp only [ex2NontrivialXMinus, a, b, c, d] at h] <;> norm_num at h

/-- `2 × 2` covariance matrix `Σ` for Example 2 (`paper.tex:444-447`). -/
def ex2Sigma (a b c d : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 4 → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r s ↦
    if r = 0 then
      if s = 0 then a * y 0 + b * y 0 * y 1 + 4 * (c * yD 2 1) + d * (y 0) ^ 2
      else -(2 * (c * yD 2 1))
    else if s = 0 then -(2 * (c * yD 2 1)) else c * yD 2 1 + d * (yD 3 0) ^ 2

/-- Unfolding identity for `ex2Sigma`. -/
theorem ex2Sigma_def (a b c d : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    ex2Sigma a b c d y yD = Matrix.of fun r s ↦
      if r = 0 then
        if s = 0 then a * y 0 + b * y 0 * y 1 + 4 * (c * yD 2 1) + d * (y 0) ^ 2
        else -(2 * (c * yD 2 1))
      else if s = 0 then -(2 * (c * yD 2 1)) else c * yD 2 1 + d * (yD 3 0) ^ 2 := by rfl

/-- Reduced `2 × 3` diffusion matrix `Q` for Example 2 (`paper.tex:451-454`). -/
def ex2MatrixQ (a b c d : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 4 → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun r k ↦
    if r = 0 then
      if k = 0 then Real.sqrt (a * y 0 + b * y 0 * y 1 + d * (y 0) ^ 2)
      else if k = 1 then 2 * Real.sqrt (c * yD 2 1) else 0
    else
      if k = 0 then 0 else if k = 1 then -Real.sqrt (c * yD 2 1)
      else Real.sqrt (d * (yD 3 0) ^ 2)

/-- Unfolding identity for `ex2MatrixQ`. -/
theorem ex2MatrixQ_def (a b c d : ℝ) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    ex2MatrixQ a b c d y yD = Matrix.of fun r k ↦
      if r = 0 then
        if k = 0 then Real.sqrt (a * y 0 + b * y 0 * y 1 + d * (y 0) ^ 2)
        else if k = 1 then 2 * Real.sqrt (c * yD 2 1) else 0
      else
        if k = 0 then 0 else if k = 1 then -Real.sqrt (c * yD 2 1)
        else Real.sqrt (d * (yD 3 0) ^ 2) := by rfl

/-- `2 × 5` block diffusion matrix `H` for Example 2 (`reactionDiffMatrix` reindexed to `Fin 5`). -/
def ex2DiffMatrix (a b c d : ℝ) (τ₃ τ₄ : ℝ≥0) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 4 → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 5) ℝ :=
  (reactionDiffMatrix (ex2Network a b c d τ₃ τ₄) y yD).submatrix id (Fin.cast (by simp))

/-- Unfolding identity for `ex2DiffMatrix`. -/
theorem ex2DiffMatrix_def (a b c d : ℝ) (τ₃ τ₄ : ℝ≥0) (y : EuclideanSpace ℝ (Fin 2))
    (yD : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    ex2DiffMatrix a b c d τ₃ τ₄ y yD =
      (reactionDiffMatrix (ex2Network a b c d τ₃ τ₄) y yD).submatrix id
        (Fin.cast (by simp)) := by rfl

/-- `H * Hᵀ = ex2Sigma` for `H = reactionDiffMatrix (ex2Network ...)` on the nonnegative orthant. -/
theorem ex2_diff_cov_eq_sigma {a b c d : ℝ} (τ₃ τ₄ : ℝ≥0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (y : EuclideanSpace ℝ (Fin 2)) (yD : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hy : ∀ i, 0 ≤ y i) (hyD : ∀ j i, 0 ≤ yD j i) :
    reactionDiffMatrix (ex2Network a b c d τ₃ τ₄) y yD *
        (reactionDiffMatrix (ex2Network a b c d τ₃ τ₄) y yD)ᵀ =
      ex2Sigma a b c d y yD := by
  have hy0 := hy 0; have hy1 := hy 1
  have hpy : ∀ j : Fin 4, 0 ≤ (ex2Network a b c d τ₃ τ₄).propensity j y := fun j ↦ by
    fin_cases j <;> simp only [ex2Network_propensity] <;> positivity
  have hpyD : ∀ j : Fin 4, 0 ≤ (ex2Network a b c d τ₃ τ₄).propensity j (yD j) := fun j ↦ by
    have h0 := hyD j 0; have h1 := hyD j 1
    fin_cases j <;> simp only [ex2Network_propensity] <;> positivity
  ext r s
  rw [reactionDiffMatrix_mul_transpose _ y yD hpy hpyD r s, ex2Sigma_def]
  simp_rw [Finset.sum_filter, Fin.sum_univ_four]
  fin_cases r <;> fin_cases s <;> dsimp only <;>
    simp only [ex2Network, ex2V, ex2VR, ex2VP, Matrix.of_apply, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two] <;> norm_num

/-- `ex2MatrixQ * ex2MatrixQᵀ = ex2Sigma` on the nonnegative orthant (`paper.tex:455`). -/
theorem ex2MatrixQ_mul_transpose_eq_sigma {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (y : EuclideanSpace ℝ (Fin 2)) (yD : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hy : ∀ i, 0 ≤ y i) (hyD : ∀ j i, 0 ≤ yD j i) :
    ex2MatrixQ a b c d y yD * (ex2MatrixQ a b c d y yD)ᵀ = ex2Sigma a b c d y yD := by
  have hy0 := hy 0; have hy1 := hy 1; have hyD21 := hyD 2 1
  have hp124 : 0 ≤ a * y 0 + b * y 0 * y 1 + d * (y 0) ^ 2 := by positivity
  have hp5 : 0 ≤ d * (yD 3 0) ^ 2 := by positivity
  have hsq3 : Real.sqrt (c * yD 2 1) * Real.sqrt (c * yD 2 1) = c * yD 2 1 :=
    Real.mul_self_sqrt (by positivity)
  ext r s; rw [Matrix.mul_apply, Fin.sum_univ_three, ex2MatrixQ_def, ex2Sigma_def]
  fin_cases r <;> fin_cases s <;> dsimp only <;>
    simp only [Matrix.of_apply, Matrix.transpose_apply] <;> norm_num
  · rw [Real.mul_self_sqrt hp124,
      show 2 * Real.sqrt (c * yD 2 1) * (2 * Real.sqrt (c * yD 2 1)) =
        4 * (Real.sqrt (c * yD 2 1) * Real.sqrt (c * yD 2 1)) by ring, hsq3]; ring
  · rw [mul_assoc, hsq3]
  · rw [mul_left_comm, hsq3]
  · rw [hsq3, Real.mul_self_sqrt hp5]

/-- Sample-path equivalence between the `2 × 5` reaction SDDE (`ex2DiffMatrix`) and the reduced
`2 × 3` SDDE (`ex2MatrixQ`) for any continuous nonnegative-orthant solution of Example 2
(`paper.tex:457-463`). -/
theorem ex2_samplePathEquivalence {a b c d : ℝ} (τ₃ τ₄ : ℝ≥0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : Fin 5 → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (φ : ℝ → EuclideanSpace ℝ (Fin 2)) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (T : ℝ≥0)
    (hY_nonneg : ∀ t ω i, 0 ≤ Y t ω i) (hφ_nonneg : ∀ u ≤ 0, ∀ i, 0 ≤ φ u i)
    (hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) (hY0 : ∀ ω, Y 0 ω = φ 0)
    (hY : IsItoSDDESolution hW (ex2Network a b c d τ₃ τ₄).delay φ
      (fun y yD _ ↦ reactionDrift (ex2Network a b c d τ₃ τ₄) y yD)
      (fun y yD _ ↦ ex2DiffMatrix a b c d τ₃ τ₄ y yD) Y T) :
    ∃ (WQ : Fin 3 → ℝ≥0 → (Ω × MultiWienerSpace (Fin 2)) × MultiWienerSpace (Fin 3) → ℝ)
      (hWQ : IsFilteredIndepPreBrownian
        ((ℱ.prod (multiWienerFiltration (Fin 2))).prod (multiWienerFiltration (Fin 3))) WQ
        ((P.prod (multiWienerMeasure (Fin 2))).prod (multiWienerMeasure (Fin 3)))),
      (∀ k, ∀ᵐ p ∂((P.prod (multiWienerMeasure (Fin 2))).prod (multiWienerMeasure (Fin 3))),
        Continuous (fun t ↦ WQ k t p)) ∧
      IsItoSDDESolution hWQ (ex2Network a b c d τ₃ τ₄).delay φ
        (fun y yD _ ↦ reactionDrift (ex2Network a b c d τ₃ τ₄) y yD)
        (fun y yD _ ↦ ex2MatrixQ a b c d y yD) (fun t p ↦ Y t p.1.1) T := by
  have hQ_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin 2) × (Fin 4 → EuclideanSpace ℝ (Fin 2)) × ℝ≥0 ↦
      ex2MatrixQ a b c d (posClamp p.1) (fun j ↦ posClamp (p.2.1 j)) := by
    refine continuous_matrix fun r k ↦ ?_
    have hy0 := continuous_posClamp_curr (N := 2) (q := 4) 0
    have hy1 := continuous_posClamp_curr (N := 2) (q := 4) 1
    have hyD21 := continuous_posClamp_delayed (N := 2) (q := 4) 2 1
    have hyD30 := continuous_posClamp_delayed (N := 2) (q := 4) 3 0
    fin_cases r <;> fin_cases k <;> simp only [ex2MatrixQ_def, Matrix.of_apply]
    · exact (((continuous_const.mul hy0).add ((continuous_const.mul hy0).mul hy1)).add
        (continuous_const.mul (hy0.pow 2))).sqrt
    · exact continuous_const.mul ((continuous_const.mul hyD21).sqrt)
    · exact continuous_const
    · exact continuous_const
    · exact ((continuous_const.mul hyD21).sqrt).neg
    · exact (continuous_const.mul (hyD30.pow 2)).sqrt
  refine reindexed_sdde_equivalence hW hcW (ex2Network a b c d τ₃ τ₄).delay φ
    (fun y yD _ ↦ reactionDrift (ex2Network a b c d τ₃ τ₄) y yD)
    (fun y yD _ ↦ ex2DiffMatrix a b c d τ₃ τ₄ y yD) (fun y yD _ ↦ ex2MatrixQ a b c d y yD) Y T
    hY_nonneg hφ_nonneg hY_cont hφ_cont hY0 (fun y yD _ hy hyD ↦ ?_) hQ_cont hY
  rw [ex2DiffMatrix_def, submatrix_finCast_mul_transpose _ (by simp),
    ex2_diff_cov_eq_sigma τ₃ τ₄ ha hb hc hd y yD hy hyD,
    ex2MatrixQ_mul_transpose_eq_sigma ha hb hc hd y yD hy hyD]

/-- Parameter tuple `(a, b, c, d, τ₃, τ₄) = (10, 0.005, 50, 0.01, 0.01, 0.03)` for Figure 2 of
Example 2 (`paper.tex:430`). -/
def ex2Fig2Params : ℝ × ℝ × ℝ × ℝ × ℝ≥0 × ℝ≥0 :=
  (10, 0.005, 50, 0.01, 1 / 100, 3 / 100)

/-- Verification of Figure 2 parameter properties: `4ab = 0.2 < 0.5 = cd`, exact nontrivial
steady-state coordinates `(5000 (1 ± √(3/5)), 8000 ± 10000 √(3/5))`, and steady-state validity. -/
theorem ex2Fig2Params_properties :
    let (a, b, c, d, τ₃, τ₄) := ex2Fig2Params
    (τ₃ : ℝ) = 0.01 ∧ (τ₄ : ℝ) = 0.03 ∧
    4 * a * b < c * d ∧
    ex2NontrivialXPlus a b c d = 5000 * (1 + Real.sqrt (3 / 5)) ∧
    ex2NontrivialXMinus a b c d = 5000 * (1 - Real.sqrt (3 / 5)) ∧
    (d / c) * (ex2NontrivialXPlus a b c d) ^ 2 = 8000 + 10000 * Real.sqrt (3 / 5) ∧
    (d / c) * (ex2NontrivialXMinus a b c d) ^ 2 = 8000 - 10000 * Real.sqrt (3 / 5) ∧
    ex2SteadyStateEq a b c d (5000 * (1 + Real.sqrt (3 / 5)))
      (8000 + 10000 * Real.sqrt (3 / 5)) ∧
    ex2SteadyStateEq a b c d (5000 * (1 - Real.sqrt (3 / 5)))
      (8000 - 10000 * Real.sqrt (3 / 5)) := by
  dsimp only [ex2Fig2Params]
  have hcond : 4 * (10 : ℝ) * 0.005 < 50 * 0.01 := by norm_num
  have hxplus : ex2NontrivialXPlus 10 0.005 50 0.01 = 5000 * (1 + Real.sqrt (3 / 5)) := by
    simp only [ex2NontrivialXPlus]; norm_num
  have hxminus : ex2NontrivialXMinus 10 0.005 50 0.01 = 5000 * (1 - Real.sqrt (3 / 5)) := by
    simp only [ex2NontrivialXMinus]; norm_num
  have hsq : Real.sqrt (3 / 5) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hyplus : (0.01 / 50 : ℝ) * (ex2NontrivialXPlus 10 0.005 50 0.01) ^ 2 =
      8000 + 10000 * Real.sqrt (3 / 5) := by rw [hxplus]; ring_nf; rw [hsq]; ring
  have hyminus : (0.01 / 50 : ℝ) * (ex2NontrivialXMinus 10 0.005 50 0.01) ^ 2 =
      8000 - 10000 * Real.sqrt (3 / 5) := by rw [hxminus]; ring_nf; rw [hsq]; ring
  have hss (x y : ℝ) (hx : x = ex2NontrivialXPlus 10 0.005 50 0.01 ∨
      x = ex2NontrivialXMinus 10 0.005 50 0.01) (hy : y = (0.01 / 50 : ℝ) * x ^ 2) :
      ex2SteadyStateEq 10 0.005 50 0.01 x y :=
    ((ex2_steadyState_nontrivial_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).mpr ⟨hcond.le, hx, hy⟩).1
  exact ⟨by norm_num, by norm_num, hcond, hxplus, hxminus, hyplus, hyminus,
    hss _ _ (Or.inl hxplus.symm) (hxplus ▸ hyplus.symm),
    hss _ _ (Or.inr hxminus.symm) (hxminus ▸ hyminus.symm)⟩

end Example2

end Papers.arxiv_2305_04056

end
