module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Shuhao Yan, Eilyan Bitar, "A
   Distributionally Robust Approach to Regret Optimal Control using the Wasserstein Distance",
   arXiv:2304.06783v2, https://arxiv.org/abs/2304.06783v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2304_06783.Formulation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Motivating Example: Scalar Single-Stage System (Section III)

Formalization of Section III (`Example.tex`) of Al Taha, Yan, and Bitar, *A Distributionally
Robust Approach to Regret Optimal Control using the Wasserstein Distance* (`arXiv:2304.06783`),
inside `namespace Papers.«arxiv-2304.06783»`:

1. **Scalar Single-Stage System (`n = 1, T = 1, m = 1`)**: dynamics `x₁ = x₀ + u₀ + w₀`, quadratic
   cost `J(u₀, w) = x₁² + c u₀²` (`c ≥ 1`), and characterization of `causalControllerSet 1 1 1`
   via linear causal feedback `u₀ = -k x₀`.
2. **Correlation Ambiguity Set `\mathcal{P}`**: zero-mean distributions on `ℝ²` with unit marginal
   variances and unknown correlation `ρ ∈ [-1, 1]`, realized for every `ρ ∈ [-1, 1]` by a
   symmetric four-point Dirac mixture.
3. **Table 1 (`tab:Ks_costs`)**: closed-form gains, expected costs, expected regrets, and unique
   minimax optimality of Optimal Noncausal, Optimal Causal, MRO, and DRO controllers.
4. **Discussion Comparisons**: equivalence of MRO with Optimal Causal at `ρ = 0`, worst-case cost
   at `ρ = 1`, strict dominance of MRO over DRO on `ρ ∈ [-1, 1/2)` versus worst-case dominance of
   DRO over MRO, and constant MRO expected regret `1 / (1 + c)` vs DRO regret `4 / (1 + c)` at
   `ρ = -1`.

## Main declarations

- `Papers.«arxiv-2304.06783».exampleA`, `Papers.«arxiv-2304.06783».exampleB`,
  `Papers.«arxiv-2304.06783».exampleF`, `Papers.«arxiv-2304.06783».exampleG`,
  `Papers.«arxiv-2304.06783».exampleQ`, `Papers.«arxiv-2304.06783».exampleR`,
  `Papers.«arxiv-2304.06783».exampleCausalGainMatrix`,
  `Papers.«arxiv-2304.06783».mem_causalControllerSet_one_iff`.
- `Papers.«arxiv-2304.06783».exampleSecondMomentMatrix`,
  `Papers.«arxiv-2304.06783».exampleAmbiguitySet`,
  `Papers.«arxiv-2304.06783».exampleRealizingMeasure`,
  `Papers.«arxiv-2304.06783».exampleRealizingMeasure_mem_exampleAmbiguitySet`.
- `Papers.«arxiv-2304.06783».exampleOptimalNoncausalCost`,
  `Papers.«arxiv-2304.06783».exampleOptimalCausalGain`, `Papers.«arxiv-2304.06783».exampleMROGain`,
  `Papers.«arxiv-2304.06783».exampleDROGain`,
  `Papers.«arxiv-2304.06783».example_expectedCost_optimalNoncausal`,
  `Papers.«arxiv-2304.06783».example_expectedCost_optimalCausal`,
  `Papers.«arxiv-2304.06783».example_expectedCost_mro`,
  `Papers.«arxiv-2304.06783».example_expectedCost_dro`,
  `Papers.«arxiv-2304.06783».example_mrocOptimalValue`,
  `Papers.«arxiv-2304.06783».example_drocOptimalValue`.
- `Papers.«arxiv-2304.06783».example_mro_expectedCost_lt_dro_of_lt_half`,
  `Papers.«arxiv-2304.06783».example_dro_worstCaseCost_lt_mro`,
  `Papers.«arxiv-2304.06783».example_dro_regret_at_neg_one_eq_four_mul_mro`.

## Source correspondence

`Example.tex` (`\label{sec:example}`):
- Section III-A (System Description): `x₁ = x₀ + u₀ + w₀`, `\mathcal{P}`, `J(u₀, w) = x₁² + c u₀²`.
- Table 1 (`\label{tab:Ks_costs}`): Optimal Noncausal, Optimal Causal, MRO, and DRO rows.
- Section III-B (Discussion): correlation regimes `ρ ∈ [-1, 1/2)`, `ρ = 0`, `ρ = 1`, `ρ = -1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal

namespace Papers.arxiv_2304_06783

section Helpers

private lemma sum_stateTrajIdx_one (f : StateTrajIdx 1 1 → ℝ) :
    ∑ p : StateTrajIdx 1 1, f p = f (0, 0) + f (1, 0) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]; simp

private lemma sum_inputTrajIdx_one (f : InputTrajIdx 1 1 → ℝ) :
    ∑ q : InputTrajIdx 1 1, f q = f (0, 0) := by
  rw [Fintype.sum_prod_type]; simp

private lemma example_quadForm_expand (M : Matrix (StateTrajIdx 1 1) (StateTrajIdx 1 1) ℝ)
    (w : StateTrajIdx 1 1 → ℝ) :
    w ⬝ᵥ (M *ᵥ w) = M (0, 0) (0, 0) * w (0, 0) ^ 2 +
      (M (0, 0) (1, 0) + M (1, 0) (0, 0)) * w (0, 0) * w (1, 0) +
      M (1, 0) (1, 0) * w (1, 0) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, sum_stateTrajIdx_one]; ring

end Helpers

/-! ### Section III-A: Scalar single-stage system (`n = 1, T = 1, m = 1`) -/

section SingleStageSystem

/-- State matrix `A₀ = [1]` for the scalar single-stage system (`n = 1, T = 1`). -/
def exampleA : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1

theorem exampleA_def : exampleA = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

@[simp, grind =] theorem exampleA_apply (t : Fin 1) :
    exampleA t = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- Input matrix `B₀ = [1]` for the scalar single-stage system (`n = 1, T = 1, m = 1`). -/
def exampleB : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1

theorem exampleB_def : exampleB = fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

@[simp, grind =] theorem exampleB_apply (t : Fin 1) :
    exampleB t = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

/-- Stacked input matrix `F = [0; 1] ∈ ℝ^{2 × 1}` for the scalar single-stage system. -/
def exampleF : Matrix (StateTrajIdx 1 1) (InputTrajIdx 1 1) ℝ :=
  ltvInputMatrix exampleA exampleB

theorem exampleF_def : exampleF = ltvInputMatrix exampleA exampleB := rfl

/-- Stacked disturbance matrix `G = [[1, 0], [1, 1]] ∈ ℝ^{2 × 2}` for the scalar system. -/
def exampleG : Matrix (StateTrajIdx 1 1) (StateTrajIdx 1 1) ℝ :=
  ltvDisturbanceMatrix exampleA

theorem exampleG_def : exampleG = ltvDisturbanceMatrix exampleA := rfl

@[simp] theorem exampleF_zero_zero : exampleF (0, 0) (0, 0) = 0 :=
  ltvInputMatrix_eq_zero_of_le exampleA exampleB 0 0 le_rfl

@[simp] theorem exampleF_one_zero : exampleF (1, 0) (0, 0) = 1 := by
  simp [exampleF_def, ltvInputMatrix_apply, exampleB_apply]

@[simp] theorem exampleG_zero_zero : exampleG (0, 0) (0, 0) = 1 :=
  ltvDisturbanceMatrix_diag_block exampleA 0 0 0

@[simp] theorem exampleG_zero_one : exampleG (0, 0) (1, 0) = 0 :=
  ltvDisturbanceMatrix_eq_zero_of_lt exampleA 0 0 Nat.zero_lt_one

@[simp] theorem exampleG_one_zero : exampleG (1, 0) (0, 0) = 1 := by
  rw [exampleG_def, ltvDisturbanceMatrix_apply]
  change (ltvTransition exampleA (0 : Fin 1).succ (0 : Fin 1).castSucc) 0 0 = 1
  rw [ltvTransition_succ_of_le exampleA 0 le_rfl]; simp [exampleA_apply]

@[simp] theorem exampleG_one_one : exampleG (1, 0) (1, 0) = 1 :=
  ltvDisturbanceMatrix_diag_block exampleA 1 0 0

/-- Single-stage rollout `x₁ = x₀ + u₀ + w₀` for `exampleA`, `exampleB`. -/
theorem example_ltvStateRollout_one (x₀ u₀ w₀ : ℝ) :
    ltvStateRollout exampleA exampleB (fun _ ↦ x₀) (fun _ _ ↦ u₀) (fun _ _ ↦ w₀) 1 0 =
      x₀ + u₀ + w₀ := by
  change (ltvStateRollout exampleA exampleB (fun _ ↦ x₀) (fun _ _ ↦ u₀)
    (fun _ _ ↦ w₀) (0 : Fin 1).succ) 0 = x₀ + u₀ + w₀
  rw [ltvStateRollout_succ]; simp [exampleA_apply, exampleB_apply, Matrix.one_mulVec]

/-- Terminal state weight matrix `Q = diag(0, 1) ∈ ℝ^{2 × 2}` penalizing `x₁²`. -/
def exampleQ : Matrix (StateTrajIdx 1 1) (StateTrajIdx 1 1) ℝ :=
  fun p q ↦ if p = (1, 0) ∧ q = (1, 0) then 1 else 0

theorem exampleQ_def :
    exampleQ = fun p q ↦ if p = (1, 0) ∧ q = (1, 0) then (1 : ℝ) else 0 := rfl

@[simp, grind =] theorem exampleQ_apply (p q : StateTrajIdx 1 1) :
    exampleQ p q = if p = (1, 0) ∧ q = (1, 0) then 1 else 0 := rfl

/-- Control weight matrix `R = [c] ∈ ℝ^{1 × 1}` penalizing `c u₀²`. -/
def exampleR (c : ℝ) : Matrix (InputTrajIdx 1 1) (InputTrajIdx 1 1) ℝ :=
  c • (1 : Matrix (InputTrajIdx 1 1) (InputTrajIdx 1 1) ℝ)

theorem exampleR_def (c : ℝ) :
    exampleR c = c • (1 : Matrix (InputTrajIdx 1 1) (InputTrajIdx 1 1) ℝ) := rfl

@[simp, grind =] theorem exampleR_apply (c : ℝ) (p q : InputTrajIdx 1 1) :
    exampleR c p q = if p = q then c else 0 := by simp [exampleR_def, Matrix.one_apply]

/-- `exampleQ` is positive semidefinite. -/
theorem posSemidef_exampleQ : exampleQ.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext p q; simp [exampleQ_apply, and_comm]
  · simp only [star_trivial, example_quadForm_expand]
    simp only [exampleQ_apply, Prod.mk.injEq, Fin.isValue, zero_ne_one, and_self, and_true,
      and_false, ↓reduceIte, zero_mul, add_zero, zero_add, one_mul]
    exact sq_nonneg (x (1, 0))

/-- For `0 < c`, `exampleR c` is positive definite. -/
theorem posDef_exampleR {c : ℝ} (hc : 0 < c) : (exampleR c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext p q; simp [exampleR_apply, eq_comm]
  · have hu0 : u (0, 0) ≠ 0 := fun h ↦ hu (by ext ⟨t, i⟩; fin_cases t; fin_cases i; exact h)
    simp only [star_trivial, dotProduct, Matrix.mulVec, sum_inputTrajIdx_one, exampleR_apply,
      ↓reduceIte]
    calc 0 < c * (u (0, 0) * u (0, 0)) := mul_pos hc (mul_self_pos.mpr hu0)
      _ = u (0, 0) * (c * u (0, 0)) := by ring

/-- For `1 ≤ c`, `exampleR c` is positive definite. -/
theorem posDef_exampleR_of_one_le {c : ℝ} (hc : 1 ≤ c) : (exampleR c).PosDef :=
  posDef_exampleR (by linarith)

/-- Expanded quadratic cost `J(u, w) = (x₀ + u₀ + w₀)² + c u₀²` for arbitrary `u, w`. -/
theorem example_quadControlCost_apply (c : ℝ) (u : InputTrajIdx 1 1 → ℝ)
    (w : StateTrajIdx 1 1 → ℝ) : quadControlCost exampleF exampleG exampleQ (exampleR c) u w =
      (w (0, 0) + u (0, 0) + w (1, 0)) ^ 2 + c * u (0, 0) ^ 2 := by
  simp [dotProduct, Matrix.mulVec, sum_stateTrajIdx_one, sum_inputTrajIdx_one]; ring

/-- Quadratic cost `J(u₀, w) = (x₀ + u₀ + w₀)² + c u₀²` in scalar coordinates. -/
theorem example_quadControlCost (c x₀ u₀ w₀ : ℝ) :
    quadControlCost exampleF exampleG exampleQ (exampleR c) (fun _ ↦ u₀)
        (packDisturbanceTraj (fun _ ↦ x₀) (fun _ _ ↦ w₀)) =
      (x₀ + u₀ + w₀) ^ 2 + c * u₀ ^ 2 := by rw [example_quadControlCost_apply]; rfl

/-- Causal linear controller `K_k = [-k, 0]` implementing `u₀ = -k x₀`. -/
def exampleCausalGainMatrix (k : ℝ) : Matrix (InputTrajIdx 1 1) (StateTrajIdx 1 1) ℝ :=
  fun _ q ↦ if q = (0, 0) then -k else 0

theorem exampleCausalGainMatrix_def (k : ℝ) :
    exampleCausalGainMatrix k = fun _ q ↦ if q = (0, 0) then -k else 0 := rfl

@[simp, grind =] theorem exampleCausalGainMatrix_apply (k : ℝ) (p : InputTrajIdx 1 1)
    (q : StateTrajIdx 1 1) : exampleCausalGainMatrix k p q = if q = (0, 0) then -k else 0 := rfl

theorem exampleCausalGainMatrix_injective : Function.Injective exampleCausalGainMatrix := by
  intro k₁ k₂ h
  have h0 := congrFun (congrFun h (0, 0)) (0, 0)
  simp only [exampleCausalGainMatrix_apply, ↓reduceIte, neg_inj] at h0; exact h0

@[simp] theorem exampleCausalGainMatrix_mulVec (k : ℝ) (w : StateTrajIdx 1 1 → ℝ) :
    (exampleCausalGainMatrix k *ᵥ w) (0, 0) = -k * w (0, 0) := by
  simp [Matrix.mulVec, dotProduct]

/-- Causality characterization for `n = 1, T = 1, m = 1`:
`K ∈ \mathcal{K} ↔ K_{(0,0),(1,0)} = 0`. -/
theorem mem_causalControllerSet_one_iff (K : Matrix (InputTrajIdx 1 1) (StateTrajIdx 1 1) ℝ) :
    K ∈ causalControllerSet 1 1 1 ↔ K (0, 0) (1, 0) = 0 := by
  rw [mem_causalControllerSet_iff]
  refine ⟨fun h ↦ h 0 0 1 0 Nat.zero_lt_one, fun h t i s j hts ↦ ?_⟩
  fin_cases t; fin_cases i; fin_cases j; fin_cases s
  · exact absurd hts (Nat.lt_irrefl 0)
  · exact h

/-- Every `exampleCausalGainMatrix k` lies in `causalControllerSet 1 1 1`. -/
theorem exampleCausalGainMatrix_mem_causalControllerSet (k : ℝ) :
    exampleCausalGainMatrix k ∈ causalControllerSet 1 1 1 := by
  rw [mem_causalControllerSet_one_iff]; simp

/-- Every causal controller in `causalControllerSet 1 1 1` has the form `u₀ = -k x₀`. -/
theorem eq_exampleCausalGainMatrix_of_mem_causalControllerSet
    {K : Matrix (InputTrajIdx 1 1) (StateTrajIdx 1 1) ℝ} (hK : K ∈ causalControllerSet 1 1 1) :
    K = exampleCausalGainMatrix (-K (0, 0) (0, 0)) := by
  rw [mem_causalControllerSet_one_iff] at hK
  ext ⟨t, i⟩ ⟨s, j⟩; fin_cases t; fin_cases i; fin_cases j; fin_cases s <;> simp [hK]

end SingleStageSystem

/-! ### Section III-A: Ambiguity set `\mathcal{P}` and symmetric four-point realizations -/

section AmbiguitySet

/-- Correlation second-moment matrix `[[1, ρ], [ρ, 1]]` on `StateTrajIdx 1 1`. -/
def exampleSecondMomentMatrix (ρ : ℝ) : Matrix (StateTrajIdx 1 1) (StateTrajIdx 1 1) ℝ :=
  fun p q ↦ if p = q then 1 else ρ

theorem exampleSecondMomentMatrix_def (ρ : ℝ) :
    exampleSecondMomentMatrix ρ = fun p q ↦ if p = q then (1 : ℝ) else ρ := rfl

@[simp, grind =] theorem exampleSecondMomentMatrix_apply (ρ : ℝ) (p q : StateTrajIdx 1 1) :
    exampleSecondMomentMatrix ρ p q = if p = q then 1 else ρ := rfl

/-- Ambiguity set `\mathcal{P}` of zero-mean distributions on `ℝ²` with unit marginal variances
and correlation coefficient `ρ ∈ [-1, 1]`. -/
def exampleAmbiguitySet : Set (Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))) :=
  {P | IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 2 P ∧ (∫ w, w ∂P) = 0 ∧
    ∃ ρ ∈ Set.Icc (-1 : ℝ) 1,
      ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix ρ}

theorem exampleAmbiguitySet_def : exampleAmbiguitySet =
    {P | IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 2 P ∧ (∫ w, w ∂P) = 0 ∧
      ∃ ρ ∈ Set.Icc (-1 : ℝ) 1,
        ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix ρ} := rfl

@[simp, grind =] theorem mem_exampleAmbiguitySet_iff
    {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} : P ∈ exampleAmbiguitySet ↔
      IsProbabilityMeasure P ∧ TauCeti.HasFiniteMoment 2 P ∧ (∫ w, w ∂P) = 0 ∧
        ∃ ρ ∈ Set.Icc (-1 : ℝ) 1,
          ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix ρ := Iff.rfl

/-- Support point `(1, 1) ∈ ℝ²` of the symmetric four-point realizing distribution. -/
def exampleVecPos : EuclideanSpace ℝ (StateTrajIdx 1 1) := toLp 2 (fun _ ↦ (1 : ℝ))

@[simp, grind =] theorem exampleVecPos_apply (p : StateTrajIdx 1 1) : exampleVecPos p = 1 := rfl

/-- Support point `(1, -1) ∈ ℝ²` of the symmetric four-point realizing distribution. -/
def exampleVecNeg : EuclideanSpace ℝ (StateTrajIdx 1 1) :=
  toLp 2 (fun p ↦ if p = (0, 0) then (1 : ℝ) else -1)

@[simp, grind =] theorem exampleVecNeg_apply (p : StateTrajIdx 1 1) :
    exampleVecNeg p = if p = (0, 0) then 1 else -1 := rfl

/-- Symmetric four-point distribution on `ℝ²` realizing correlation `ρ ∈ [-1, 1]`. -/
def exampleRealizingMeasure (ρ : ℝ) : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1)) :=
  ENNReal.ofReal ((1 + ρ) / 4) • Measure.dirac exampleVecPos +
    ENNReal.ofReal ((1 + ρ) / 4) • Measure.dirac (-exampleVecPos) +
    ENNReal.ofReal ((1 - ρ) / 4) • Measure.dirac exampleVecNeg +
    ENNReal.ofReal ((1 - ρ) / 4) • Measure.dirac (-exampleVecNeg)

theorem exampleRealizingMeasure_def (ρ : ℝ) : exampleRealizingMeasure ρ =
    ENNReal.ofReal ((1 + ρ) / 4) • Measure.dirac exampleVecPos +
      ENNReal.ofReal ((1 + ρ) / 4) • Measure.dirac (-exampleVecPos) +
      ENNReal.ofReal ((1 - ρ) / 4) • Measure.dirac exampleVecNeg +
      ENNReal.ofReal ((1 - ρ) / 4) • Measure.dirac (-exampleVecNeg) := rfl

/-- For `ρ ∈ [-1, 1]`, `exampleRealizingMeasure ρ` is a probability measure. -/
theorem isProbabilityMeasure_exampleRealizingMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (exampleRealizingMeasure ρ) := by
  refine ⟨?_⟩
  have h1 : 0 ≤ (1 + ρ) / 4 := by linarith [hρ.1]
  have h2 : 0 ≤ (1 - ρ) / 4 := by linarith [hρ.2]
  simp only [exampleRealizingMeasure_def, add_apply, smul_apply, Measure.dirac_apply,
    Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h1 h1, ← ENNReal.ofReal_add (by linarith) h2,
    ← ENNReal.ofReal_add (by linarith) h2,
    show (1 + ρ) / 4 + (1 + ρ) / 4 + (1 - ρ) / 4 + (1 - ρ) / 4 = 1 by ring, ENNReal.ofReal_one]

/-- Every `exampleRealizingMeasure ρ` has finite second moment. -/
theorem hasFiniteMoment_exampleRealizingMeasure (ρ : ℝ) :
    TauCeti.HasFiniteMoment 2 (exampleRealizingMeasure ρ) := by
  have hfin (x : EuclideanSpace ℝ (StateTrajIdx 1 1)) (c : ℝ) :
      IsFiniteMeasure (ENNReal.ofReal c • Measure.dirac x) := ⟨by simp⟩
  have hpt (x : EuclideanSpace ℝ (StateTrajIdx 1 1)) (c : ℝ) :
      TauCeti.HasFiniteMoment 2 (ENNReal.ofReal c • Measure.dirac x) :=
    (TauCeti.hasFiniteMoment_dirac 2 x).smul_measure ENNReal.ofReal_ne_top
  rw [exampleRealizingMeasure_def]
  have := hfin (-exampleVecPos) ((1 + ρ) / 4); have := hfin exampleVecNeg ((1 - ρ) / 4)
  have := hfin (-exampleVecNeg) ((1 - ρ) / 4)
  exact (((hpt _ _).add_measure (hpt _ _)).add_measure (hpt _ _)).add_measure (hpt _ _)

/-- Expectation formula against the four-point measure `exampleRealizingMeasure ρ`. -/
theorem integral_exampleRealizingMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (f : EuclideanSpace ℝ (StateTrajIdx 1 1) → E) : ∫ w, f w ∂exampleRealizingMeasure ρ =
      ((1 + ρ) / 4) • f exampleVecPos + ((1 + ρ) / 4) • f (-exampleVecPos) +
        ((1 - ρ) / 4) • f exampleVecNeg + ((1 - ρ) / 4) • f (-exampleVecNeg) := by
  have hint (x : EuclideanSpace ℝ (StateTrajIdx 1 1)) (c : ℝ) :
      Integrable f (ENNReal.ofReal c • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h1 : 0 ≤ (1 + ρ) / 4 := by linarith [hρ.1]
  have h2 : 0 ≤ (1 - ρ) / 4 := by linarith [hρ.2]
  rw [exampleRealizingMeasure_def,
    integral_add_measure ((hint _ _).add_measure (hint _ _) |>.add_measure (hint _ _)) (hint _ _),
    integral_add_measure ((hint _ _).add_measure (hint _ _)) (hint _ _),
    integral_add_measure (hint _ _) (hint _ _)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal h1,
    ENNReal.toReal_ofReal h2]

/-- `exampleRealizingMeasure ρ` has zero mean for every `ρ ∈ [-1, 1]`. -/
theorem integral_id_exampleRealizingMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ w, w ∂exampleRealizingMeasure ρ = 0 := by
  rw [integral_exampleRealizingMeasure hρ]; simp only [smul_neg]; abel

/-- `exampleRealizingMeasure ρ` has raw second-moment matrix `exampleSecondMomentMatrix ρ`. -/
theorem secondMomentMatrix_exampleRealizingMeasure {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ProbabilityTheory.secondMomentMatrix (exampleRealizingMeasure ρ) id =
      exampleSecondMomentMatrix ρ := by
  ext ⟨t, i⟩ ⟨s, j⟩; rw [secondMomentMatrix_apply, integral_exampleRealizingMeasure hρ]
  fin_cases i; fin_cases j; fin_cases t <;> fin_cases s <;> simp [id_eq, PiLp.neg_apply] <;> ring

/-- For every `ρ ∈ [-1, 1]`, `exampleRealizingMeasure ρ` belongs to `exampleAmbiguitySet`. -/
theorem exampleRealizingMeasure_mem_exampleAmbiguitySet {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    exampleRealizingMeasure ρ ∈ exampleAmbiguitySet :=
  ⟨isProbabilityMeasure_exampleRealizingMeasure hρ, hasFiniteMoment_exampleRealizingMeasure ρ,
    integral_id_exampleRealizingMeasure hρ, ρ, hρ, secondMomentMatrix_exampleRealizingMeasure hρ⟩

end AmbiguitySet

/-! ### Table 1 (`tab:Ks_costs`): Closed-form gains, expected costs, regrets, MRO, and DRO -/

section TableOne

/-- Optimal noncausal expected cost `J^\star := 2 c (1 + ρ) / (1 + c)` (Table 1 caption). -/
def exampleOptimalNoncausalCost (c ρ : ℝ) : ℝ := 2 * c * (1 + ρ) / (1 + c)

theorem exampleOptimalNoncausalCost_def (c ρ : ℝ) :
    exampleOptimalNoncausalCost c ρ = 2 * c * (1 + ρ) / (1 + c) := rfl

/-- Optimal noncausal gain matrix `K^\star = [-(1/(1+c)), -(1/(1+c))]` (Table 1, Row 1). -/
def exampleOptimalNoncausalGain (c : ℝ) : Matrix (InputTrajIdx 1 1) (StateTrajIdx 1 1) ℝ :=
  fun _ _ ↦ -(1 / (1 + c))

theorem exampleOptimalNoncausalGain_def (c : ℝ) :
    exampleOptimalNoncausalGain c = fun _ _ ↦ -(1 / (1 + c)) := rfl

@[simp, grind =] theorem exampleOptimalNoncausalGain_apply (c : ℝ) (p : InputTrajIdx 1 1)
    (q : StateTrajIdx 1 1) : exampleOptimalNoncausalGain c p q = -(1 / (1 + c)) := rfl

/-- Optimal causal gain `k_oc(ρ) = (1 + ρ) / (1 + c)` (Table 1, Row 2). -/
def exampleOptimalCausalGain (c ρ : ℝ) : ℝ := (1 + ρ) / (1 + c)

theorem exampleOptimalCausalGain_def (c ρ : ℝ) :
    exampleOptimalCausalGain c ρ = (1 + ρ) / (1 + c) := rfl

/-- MRO causal gain `k_mro = 1 / (1 + c)` (Table 1, Row 3). -/
def exampleMROGain (c : ℝ) : ℝ := 1 / (1 + c)

theorem exampleMROGain_def (c : ℝ) : exampleMROGain c = 1 / (1 + c) := rfl

/-- DRO causal gain `k_dro = 2 / (1 + c)` (Table 1, Row 4). -/
def exampleDROGain (c : ℝ) : ℝ := 2 / (1 + c)

theorem exampleDROGain_def (c : ℝ) : exampleDROGain c = 2 / (1 + c) := rfl

theorem exampleOptimalCausalGain_nonneg {c ρ : ℝ} (hc : 0 < c) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ exampleOptimalCausalGain c ρ := div_nonneg (by linarith [hρ.1]) (by linarith)

theorem exampleMROGain_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ exampleMROGain c :=
  div_nonneg zero_le_one (by linarith)

theorem exampleDROGain_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ exampleDROGain c :=
  div_nonneg (by norm_num) (by linarith)

/-- Table 1, Row 1 (gain): `optimalNoncausalGain` equals `-(1 / (1 + c)) * [1, 1]`. -/
theorem example_optimalNoncausalGain_eq {c : ℝ} (hc : 0 < c) :
    optimalNoncausalGain exampleF exampleG exampleQ (exampleR c) =
      exampleOptimalNoncausalGain c := by
  have hc1 : 1 + c ≠ 0 := by linarith
  have hD : controlHessian exampleF exampleQ (exampleR c) =
      (1 + c) • (1 : Matrix (InputTrajIdx 1 1) (InputTrajIdx 1 1) ℝ) := by
    ext ⟨t, i⟩ ⟨s, j⟩; fin_cases t; fin_cases i; fin_cases s; fin_cases j
    simp [controlHessian_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      sum_stateTrajIdx_one]; ring
  have hDinv : (controlHessian exampleF exampleQ (exampleR c))⁻¹ =
      (1 + c)⁻¹ • (1 : Matrix (InputTrajIdx 1 1) (InputTrajIdx 1 1) ℝ) :=
    Matrix.inv_eq_right_inv (by rw [hD, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, mul_inv_cancel₀ hc1, one_smul])
  rw [optimalNoncausalGain_def, hDinv]
  ext ⟨t, i⟩ ⟨s, j⟩; fin_cases t; fin_cases i; fin_cases j
  fin_cases s <;> simp [Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.transpose_apply, sum_stateTrajIdx_one]

/-- Table 1, Row 1 (policy): `u^\star(w) = -(1 / (1 + c)) (x₀ + w₀)`. -/
theorem example_optimalNoncausalControl_apply {c : ℝ} (hc : 0 < c) (w : StateTrajIdx 1 1 → ℝ) :
    optimalNoncausalControl exampleF exampleG exampleQ (exampleR c) w (0, 0) =
      -(1 / (1 + c)) * (w (0, 0) + w (1, 0)) := by
  rw [optimalNoncausalControl_apply, example_optimalNoncausalGain_eq hc]
  simp only [Matrix.mulVec, dotProduct, sum_stateTrajIdx_one, exampleOptimalNoncausalGain_apply]
  ring

private lemma example_trace_secondMoment_eq {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))}
    [IsProbabilityMeasure P] (hP : TauCeti.HasFiniteMoment 2 P) {ρ : ℝ}
    (hmom : ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix ρ)
    (M : Matrix (StateTrajIdx 1 1) (StateTrajIdx 1 1) ℝ) :
    (∫ w : EuclideanSpace ℝ (StateTrajIdx 1 1), w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) ∂P) =
      M (0, 0) (0, 0) + (M (0, 0) (1, 0) + M (1, 0) (0, 0)) * ρ + M (1, 0) (1, 0) := by
  rw [integral_quadForm_eq_trace_mul_secondMomentMatrix hP, hmom]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sum_stateTrajIdx_one]; ring

/-- Table 1, Row 1 (expected cost): `𝔼_P[J(u^\star(w), w)] = J^\star = 2 c (1 + ρ) / (1 + c)`. -/
theorem example_expectedCost_optimalNoncausal {c ρ : ℝ} (hc : 0 < c)
    {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P)
    (hmom : ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix ρ) :
    expectedCost exampleF exampleG exampleQ (exampleR c)
        (optimalNoncausalGain exampleF exampleG exampleQ (exampleR c)) P =
      exampleOptimalNoncausalCost c ρ := by
  have hc1 : 1 + c ≠ 0 := by linarith
  set M : Matrix (StateTrajIdx 1 1) (StateTrajIdx 1 1) ℝ := fun _ _ ↦ c / (1 + c)
  have hpt (w : StateTrajIdx 1 1 → ℝ) :
      quadControlCost exampleF exampleG exampleQ (exampleR c)
        (optimalNoncausalGain exampleF exampleG exampleQ (exampleR c) *ᵥ w) w = w ⬝ᵥ (M *ᵥ w) := by
    rw [example_quadControlCost_apply, ← optimalNoncausalControl_apply,
      example_optimalNoncausalControl_apply hc, example_quadForm_expand]
    dsimp only [M]; set x := w (0, 0); set y := w (1, 0); field_simp [hc1]; ring
  calc expectedCost exampleF exampleG exampleQ (exampleR c)
          (optimalNoncausalGain exampleF exampleG exampleQ (exampleR c)) P
      = ∫ w : EuclideanSpace ℝ (StateTrajIdx 1 1), w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) ∂P := by
        rw [expectedCost_def]
        exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ hpt w.ofLp)
    _ = M (0, 0) (0, 0) + (M (0, 0) (1, 0) + M (1, 0) (0, 0)) * ρ + M (1, 0) (1, 0) :=
        example_trace_secondMoment_eq hP hmom M
    _ = exampleOptimalNoncausalCost c ρ := by
        dsimp only [M]; rw [exampleOptimalNoncausalCost_def]; field_simp [hc1]; ring

/-- Closed-form expected cost `(1 - k)² + 2 (1 - k) ρ + 1 + c k²` of linear causal gain `k`. -/
theorem example_expectedCost_causal (c ρ k : ℝ)
    {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P)
    (hmom : ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix ρ) :
    expectedCost exampleF exampleG exampleQ (exampleR c) (exampleCausalGainMatrix k) P =
      (1 - k) ^ 2 + 2 * (1 - k) * ρ + 1 + c * k ^ 2 := by
  set M : Matrix (StateTrajIdx 1 1) (StateTrajIdx 1 1) ℝ :=
    fun p q ↦ if p = (0, 0) ∧ q = (0, 0) then (1 - k) ^ 2 + c * k ^ 2
      else if p = (1, 0) ∧ q = (1, 0) then 1 else 1 - k
  have hpt (w : StateTrajIdx 1 1 → ℝ) :
      quadControlCost exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix k *ᵥ w) w = w ⬝ᵥ (M *ᵥ w) := by
    rw [example_quadControlCost_apply, exampleCausalGainMatrix_mulVec, example_quadForm_expand]
    simp [M]; ring
  calc expectedCost exampleF exampleG exampleQ (exampleR c) (exampleCausalGainMatrix k) P
      = ∫ w : EuclideanSpace ℝ (StateTrajIdx 1 1), w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) ∂P := by
        rw [expectedCost_def]
        exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ hpt w.ofLp)
    _ = M (0, 0) (0, 0) + (M (0, 0) (1, 0) + M (1, 0) (0, 0)) * ρ + M (1, 0) (1, 0) :=
        example_trace_secondMoment_eq hP hmom M
    _ = (1 - k) ^ 2 + 2 * (1 - k) * ρ + 1 + c * k ^ 2 := by simp [M]; ring

/-- Completing-the-square identity for expected cost of linear causal gain `k`:
`𝔼_P[J(-k x₀, w)] = J^\star + (1 - ρ²) / (1 + c) + (1 + c) (k - k_oc(ρ))²`. -/
theorem example_expectedCost_causal_eq_add_sq {c ρ : ℝ} (hc : 0 < c) (k : ℝ)
    {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P)
    (hmom : ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix ρ) :
    expectedCost exampleF exampleG exampleQ (exampleR c) (exampleCausalGainMatrix k) P =
      exampleOptimalNoncausalCost c ρ + (1 - ρ ^ 2) / (1 + c) +
        (1 + c) * (k - exampleOptimalCausalGain c ρ) ^ 2 := by
  have hc1 : 1 + c ≠ 0 := by linarith
  rw [example_expectedCost_causal c ρ k hP hmom, exampleOptimalNoncausalCost_def,
    exampleOptimalCausalGain_def]; field_simp [hc1]; ring

/-- Closed-form expected regret `(1 - ρ²) / (1 + c) + (1 + c) (k - k_oc(ρ))²` of gain `k`. -/
theorem example_expectedRegret_causal {c ρ : ℝ} (hc : 0 < c) (k : ℝ)
    {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P)
    (hmom : ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix ρ) :
    expectedRegret exampleF exampleG exampleQ (exampleR c) (exampleCausalGainMatrix k) P =
      (1 - ρ ^ 2) / (1 + c) + (1 + c) * (k - exampleOptimalCausalGain c ρ) ^ 2 := by
  have hdec := expectedCost_eq_optimal_add_expectedRegret (F := exampleF) (G := exampleG)
    (Q := exampleQ) (R := exampleR c) (exampleCausalGainMatrix k) hP
  rw [example_expectedCost_causal_eq_add_sq hc k hP hmom,
    example_expectedCost_optimalNoncausal hc hP hmom] at hdec; linarith

/-- Table 1, Row 2 (Optimal Causal): expected cost is `J^\star + (1 - ρ²) / (1 + c)`. -/
theorem example_expectedCost_optimalCausal {c ρ : ℝ} (hc : 0 < c)
    {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P)
    (hmom : ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix ρ) :
    expectedCost exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleOptimalCausalGain c ρ)) P =
      exampleOptimalNoncausalCost c ρ + (1 - ρ ^ 2) / (1 + c) := by
  rw [example_expectedCost_causal_eq_add_sq hc _ hP hmom]; simp

/-- Optimal Causal controller uniquely minimizes expected cost over `causalControllerSet 1 1 1`. -/
theorem example_optimalCausal_isLeast_and_unique {c ρ : ℝ} (hc : 0 < c)
    {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P)
    (hmom : ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix ρ)
    {K : Matrix (InputTrajIdx 1 1) (StateTrajIdx 1 1) ℝ} (hK : K ∈ causalControllerSet 1 1 1) :
    expectedCost exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleOptimalCausalGain c ρ)) P ≤
      expectedCost exampleF exampleG exampleQ (exampleR c) K P ∧
    (expectedCost exampleF exampleG exampleQ (exampleR c) K P =
        expectedCost exampleF exampleG exampleQ (exampleR c)
          (exampleCausalGainMatrix (exampleOptimalCausalGain c ρ)) P ↔
      K = exampleCausalGainMatrix (exampleOptimalCausalGain c ρ)) := by
  set k := -K (0, 0) (0, 0)
  have hKeq : K = exampleCausalGainMatrix k :=
    eq_exampleCausalGainMatrix_of_mem_causalControllerSet hK
  rw [hKeq, example_expectedCost_causal_eq_add_sq hc k hP hmom,
    example_expectedCost_optimalCausal hc hP hmom]
  have hc1 : 0 < 1 + c := by linarith
  refine ⟨by have : 0 ≤ (1 + c) * (k - exampleOptimalCausalGain c ρ) ^ 2 := by positivity
             linarith, ⟨fun heq ↦ ?_, fun hk ↦ by rw [exampleCausalGainMatrix_injective hk]; simp⟩⟩
  have hsq0 : (1 + c) * (k - exampleOptimalCausalGain c ρ) ^ 2 = 0 := by linarith
  rw [sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq0).resolve_left hc1.ne'))]

/-- Table 1, Row 3 (MRO): expected cost is `J^\star + 1 / (1 + c)`. -/
theorem example_expectedCost_mro {c ρ : ℝ} (hc : 0 < c)
    {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P)
    (hmom : ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix ρ) :
    expectedCost exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleMROGain c)) P =
      exampleOptimalNoncausalCost c ρ + 1 / (1 + c) := by
  have hc1 : 1 + c ≠ 0 := by linarith
  rw [example_expectedCost_causal_eq_add_sq hc _ hP hmom, exampleMROGain_def,
    exampleOptimalCausalGain_def]; field_simp [hc1]; ring

/-- MRO achieves constant expected regret `1 / (1 + c)` across all `P ∈ exampleAmbiguitySet`. -/
theorem example_expectedRegret_mro {c : ℝ} (hc : 0 < c)
    {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} (hP : P ∈ exampleAmbiguitySet) :
    expectedRegret exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleMROGain c)) P = 1 / (1 + c) := by
  rcases hP with ⟨hprob, hmom2, _, ρ, _, hmom⟩
  have hc1 : 1 + c ≠ 0 := by linarith
  rw [example_expectedRegret_causal hc _ hmom2 hmom, exampleMROGain_def,
    exampleOptimalCausalGain_def]; field_simp [hc1]; ring

/-- Worst-case expected regret of MRO over `exampleAmbiguitySet` equals `1 / (1 + c)`. -/
theorem example_worstCaseExpectedRegret_mro {c : ℝ} (hc : 0 < c) :
    worstCaseExpectedRegret exampleAmbiguitySet exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleMROGain c)) = ((1 / (1 + c) : ℝ) : EReal) := by
  rw [worstCaseExpectedRegret_def]
  apply le_antisymm
  · refine iSup₂_le fun P hP ↦ ?_; rw [example_expectedRegret_mro hc hP]
  · have h0 : exampleRealizingMeasure 0 ∈ exampleAmbiguitySet :=
      exampleRealizingMeasure_mem_exampleAmbiguitySet ⟨by norm_num, by norm_num⟩
    rw [← example_expectedRegret_mro hc h0]
    exact le_iSup₂ (f := fun P (_ : P ∈ exampleAmbiguitySet) ↦
      (expectedRegret exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleMROGain c)) P : EReal)) _ h0

private lemma example_max_endpoint_regret_ge {c k : ℝ} (hc : 0 < c) :
    1 / (1 + c) ≤ max ((1 + c) * k ^ 2) ((1 + c) * (k - 2 / (1 + c)) ^ 2) ∧
    (max ((1 + c) * k ^ 2) ((1 + c) * (k - 2 / (1 + c)) ^ 2) = 1 / (1 + c) ↔
      k = 1 / (1 + c)) := by
  have hc1 : 0 < 1 + c := by linarith
  have hc1_ne : 1 + c ≠ 0 := hc1.ne'
  have hval : (1 + c) * (1 / (1 + c)) ^ 2 = 1 / (1 + c) := by field_simp [hc1_ne]
  have hnn1 : 0 ≤ 1 / (1 + c) := by positivity
  have hle : 1 / (1 + c) ≤ max ((1 + c) * k ^ 2) ((1 + c) * (k - 2 / (1 + c)) ^ 2) := by
    rcases le_total k (1 / (1 + c)) with hk | hk
    · have hdiff : 1 / (1 + c) ≤ 2 / (1 + c) - k := by
        have : 2 / (1 + c) - 1 / (1 + c) = 1 / (1 + c) := by ring
        linarith
      refine le_trans ?_ (le_max_right _ _)
      calc 1 / (1 + c) = (1 + c) * (1 / (1 + c)) ^ 2 := hval.symm
        _ ≤ (1 + c) * (2 / (1 + c) - k) ^ 2 := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
            rw [abs_of_nonneg hnn1, abs_of_nonneg (le_trans hnn1 hdiff)]; exact hdiff)) hc1.le
        _ = (1 + c) * (k - 2 / (1 + c)) ^ 2 := by ring
    · refine le_trans ?_ (le_max_left _ _)
      calc 1 / (1 + c) = (1 + c) * (1 / (1 + c)) ^ 2 := hval.symm
        _ ≤ (1 + c) * k ^ 2 := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
            rw [abs_of_nonneg hnn1, abs_of_nonneg (le_trans hnn1 hk)]; exact hk)) hc1.le
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hk ↦ ?_⟩⟩
  · have h1 : (1 + c) * k ^ 2 ≤ 1 / (1 + c) := heq ▸ le_max_left _ _
    have h2 : (1 + c) * (k - 2 / (1 + c)) ^ 2 ≤ 1 / (1 + c) := heq ▸ le_max_right _ _
    rcases lt_trichotomy k (1 / (1 + c)) with hlt | heqk | hgt
    · have hdiff : 1 / (1 + c) < 2 / (1 + c) - k := by
        have : 2 / (1 + c) - 1 / (1 + c) = 1 / (1 + c) := by ring
        linarith
      have hgt2 : (1 + c) * (1 / (1 + c)) ^ 2 < (1 + c) * (2 / (1 + c) - k) ^ 2 :=
        mul_lt_mul_of_pos_left (sq_lt_sq.mpr (by
          rw [abs_of_nonneg hnn1, abs_of_nonneg (le_of_lt (lt_of_le_of_lt hnn1 hdiff))]
          exact hdiff)) hc1
      have : (1 + c) * (2 / (1 + c) - k) ^ 2 = (1 + c) * (k - 2 / (1 + c)) ^ 2 := by ring
      linarith
    · exact heqk
    · have hgt1 : (1 + c) * (1 / (1 + c)) ^ 2 < (1 + c) * k ^ 2 :=
        mul_lt_mul_of_pos_left (sq_lt_sq.mpr (by
          rw [abs_of_nonneg hnn1, abs_of_nonneg (le_of_lt (lt_of_le_of_lt hnn1 hgt))]
          exact hgt)) hc1
      linarith
  · subst hk; rw [show 1 / (1 + c) - 2 / (1 + c) = -(1 / (1 + c)) by ring, neg_sq, hval, max_self]

/-- MRO uniquely minimizes worst-case expected regret over `causalControllerSet 1 1 1`. -/
theorem example_mro_unique_minimizer {c : ℝ} (hc : 0 < c)
    {K : Matrix (InputTrajIdx 1 1) (StateTrajIdx 1 1) ℝ} (hK : K ∈ causalControllerSet 1 1 1) :
    ((1 / (1 + c) : ℝ) : EReal) ≤
      worstCaseExpectedRegret exampleAmbiguitySet exampleF exampleG exampleQ (exampleR c) K ∧
    (worstCaseExpectedRegret exampleAmbiguitySet exampleF exampleG exampleQ (exampleR c) K =
        ((1 / (1 + c) : ℝ) : EReal) ↔ K = exampleCausalGainMatrix (exampleMROGain c)) := by
  set k := -K (0, 0) (0, 0)
  have hKeq : K = exampleCausalGainMatrix k :=
    eq_exampleCausalGainMatrix_of_mem_causalControllerSet hK
  have hc1_ne : 1 + c ≠ 0 := by linarith
  have hPm := exampleRealizingMeasure_mem_exampleAmbiguitySet ⟨le_rfl, (by norm_num : (-1 : ℝ) ≤ 1)⟩
  have hPp := exampleRealizingMeasure_mem_exampleAmbiguitySet ⟨(by norm_num : (-1 : ℝ) ≤ 1), le_rfl⟩
  have := isProbabilityMeasure_exampleRealizingMeasure ⟨le_rfl, (by norm_num : (-1 : ℝ) ≤ 1)⟩
  have := isProbabilityMeasure_exampleRealizingMeasure ⟨(by norm_num : (-1 : ℝ) ≤ 1), le_rfl⟩
  have hreg_m : expectedRegret exampleF exampleG exampleQ (exampleR c)
      (exampleCausalGainMatrix k) (exampleRealizingMeasure (-1)) = (1 + c) * k ^ 2 := by
    rw [example_expectedRegret_causal hc k (hasFiniteMoment_exampleRealizingMeasure _)
      (secondMomentMatrix_exampleRealizingMeasure ⟨le_rfl, by norm_num⟩),
      exampleOptimalCausalGain_def]; field_simp [hc1_ne]; ring
  have hreg_p : expectedRegret exampleF exampleG exampleQ (exampleR c)
      (exampleCausalGainMatrix k) (exampleRealizingMeasure 1) =
        (1 + c) * (k - 2 / (1 + c)) ^ 2 := by
    rw [example_expectedRegret_causal hc k (hasFiniteMoment_exampleRealizingMeasure _)
      (secondMomentMatrix_exampleRealizingMeasure ⟨by norm_num, le_rfl⟩),
      exampleOptimalCausalGain_def]; field_simp [hc1_ne]; ring
  have hle_wc : ((max ((1 + c) * k ^ 2) ((1 + c) * (k - 2 / (1 + c)) ^ 2) : ℝ) : EReal) ≤
      worstCaseExpectedRegret exampleAmbiguitySet exampleF exampleG exampleQ (exampleR c) K := by
    rw [hKeq, worstCaseExpectedRegret_def]
    rcases le_total ((1 + c) * k ^ 2) ((1 + c) * (k - 2 / (1 + c)) ^ 2) with hle_ab | hle_ba
    · rw [max_eq_right hle_ab, ← hreg_p]
      exact le_iSup₂ (f := fun P (_ : P ∈ exampleAmbiguitySet) ↦
        (expectedRegret exampleF exampleG exampleQ (exampleR c)
          (exampleCausalGainMatrix k) P : EReal)) _ hPp
    · rw [max_eq_left hle_ba, ← hreg_m]
      exact le_iSup₂ (f := fun P (_ : P ∈ exampleAmbiguitySet) ↦
        (expectedRegret exampleF exampleG exampleQ (exampleR c)
          (exampleCausalGainMatrix k) P : EReal)) _ hPm
  rcases example_max_endpoint_regret_ge (k := k) hc with ⟨hmax_ge, hmax_eq⟩
  refine ⟨(EReal.coe_le_coe_iff.mpr hmax_ge).trans hle_wc, ⟨fun heq ↦ ?_, fun hKmro ↦ ?_⟩⟩
  · have hle1 : ((max ((1 + c) * k ^ 2) ((1 + c) * (k - 2 / (1 + c)) ^ 2) : ℝ) : EReal) ≤
        ((1 / (1 + c) : ℝ) : EReal) := heq ▸ hle_wc
    rw [hKeq, hmax_eq.mp (le_antisymm (EReal.coe_le_coe_iff.mp hle1) hmax_ge), exampleMROGain_def]
  · rw [hKmro, example_worstCaseExpectedRegret_mro hc]

/-- MROC optimal value for the scalar single-stage system is `1 / (1 + c)`. -/
theorem example_mrocOptimalValue {c : ℝ} (hc : 0 < c) :
    mrocOptimalValue (causalControllerSet 1 1 1) exampleAmbiguitySet
        exampleF exampleG exampleQ (exampleR c) = ((1 / (1 + c) : ℝ) : EReal) := by
  rw [mrocOptimalValue_def]
  exact le_antisymm ((iInf₂_le (exampleCausalGainMatrix (exampleMROGain c))
      (exampleCausalGainMatrix_mem_causalControllerSet _)).trans
    (example_worstCaseExpectedRegret_mro hc).le)
    (le_iInf₂ fun K hK ↦ (example_mro_unique_minimizer hc hK).1)

/-- Table 1, Row 4 (DRO): expected cost is `J^\star + 2 (1 - ρ) / (1 + c)`. -/
theorem example_expectedCost_dro {c ρ : ℝ} (hc : 0 < c)
    {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P)
    (hmom : ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix ρ) :
    expectedCost exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleDROGain c)) P =
      exampleOptimalNoncausalCost c ρ + 2 * (1 - ρ) / (1 + c) := by
  have hc1 : 1 + c ≠ 0 := by linarith
  rw [example_expectedCost_causal_eq_add_sq hc _ hP hmom, exampleDROGain_def,
    exampleOptimalCausalGain_def]; field_simp [hc1]; ring

/-- For `1 ≤ c`, DRO expected cost over `exampleAmbiguitySet` is bounded above by
`4 c / (1 + c)`. -/
theorem example_expectedCost_dro_le_worstCase {c : ℝ} (hc : 1 ≤ c)
    {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} (hP : P ∈ exampleAmbiguitySet) :
    expectedCost exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleDROGain c)) P ≤ 4 * c / (1 + c) := by
  rcases hP with ⟨hprob, hmom2, _, ρ, hρ, hmom⟩
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < 1 + c := by linarith
  have hc1_ne : 1 + c ≠ 0 := hc1.ne'
  rw [example_expectedCost_dro hc0 hmom2 hmom, exampleOptimalNoncausalCost_def]
  have hdiff : 4 * c / (1 + c) - (2 * c * (1 + ρ) / (1 + c) + 2 * (1 - ρ) / (1 + c)) =
      2 * (c - 1) * (1 - ρ) / (1 + c) := by field_simp [hc1_ne]; ring
  have hnonneg : 0 ≤ 2 * (c - 1) * (1 - ρ) / (1 + c) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith [hρ.2])) hc1.le
  linarith

/-- At `ρ = 1`, DRO expected cost equals `4 c / (1 + c)`. -/
theorem example_expectedCost_dro_at_one {c : ℝ} (hc : 0 < c) :
    expectedCost exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleDROGain c)) (exampleRealizingMeasure 1) =
      4 * c / (1 + c) := by
  have hc1_ne : 1 + c ≠ 0 := by linarith
  have := isProbabilityMeasure_exampleRealizingMeasure ⟨by norm_num, le_rfl⟩
  rw [example_expectedCost_dro hc (hasFiniteMoment_exampleRealizingMeasure _)
    (secondMomentMatrix_exampleRealizingMeasure ⟨by norm_num, le_rfl⟩),
    exampleOptimalNoncausalCost_def]; field_simp [hc1_ne]; ring

/-- For `1 ≤ c`, DRO uniquely minimizes worst-case expected cost over
`causalControllerSet 1 1 1`. -/
theorem example_dro_unique_minimizer {c : ℝ} (hc : 1 ≤ c)
    {K : Matrix (InputTrajIdx 1 1) (StateTrajIdx 1 1) ℝ} (hK : K ∈ causalControllerSet 1 1 1) :
    ((4 * c / (1 + c) : ℝ) : EReal) ≤
      (⨆ P ∈ exampleAmbiguitySet,
        (expectedCost exampleF exampleG exampleQ (exampleR c) K P : EReal)) ∧
    ((⨆ P ∈ exampleAmbiguitySet,
        (expectedCost exampleF exampleG exampleQ (exampleR c) K P : EReal)) =
      ((4 * c / (1 + c) : ℝ) : EReal) ↔ K = exampleCausalGainMatrix (exampleDROGain c)) := by
  set k := -K (0, 0) (0, 0)
  have hKeq : K = exampleCausalGainMatrix k :=
    eq_exampleCausalGainMatrix_of_mem_causalControllerSet hK
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < 1 + c := by linarith
  have hc1_ne : 1 + c ≠ 0 := hc1.ne'
  have hPp := exampleRealizingMeasure_mem_exampleAmbiguitySet ⟨(by norm_num : (-1 : ℝ) ≤ 1), le_rfl⟩
  have := isProbabilityMeasure_exampleRealizingMeasure ⟨(by norm_num : (-1 : ℝ) ≤ 1), le_rfl⟩
  have hcost_p : expectedCost exampleF exampleG exampleQ (exampleR c)
      (exampleCausalGainMatrix k) (exampleRealizingMeasure 1) =
        4 * c / (1 + c) + (1 + c) * (k - 2 / (1 + c)) ^ 2 := by
    rw [example_expectedCost_causal_eq_add_sq hc0 k (hasFiniteMoment_exampleRealizingMeasure _)
      (secondMomentMatrix_exampleRealizingMeasure ⟨by norm_num, le_rfl⟩),
      exampleOptimalNoncausalCost_def, exampleOptimalCausalGain_def]; field_simp [hc1_ne]; ring
  have hle_wc : ((4 * c / (1 + c) + (1 + c) * (k - 2 / (1 + c)) ^ 2 : ℝ) : EReal) ≤
      (⨆ P ∈ exampleAmbiguitySet,
        (expectedCost exampleF exampleG exampleQ (exampleR c) K P : EReal)) := by
    rw [hKeq, ← hcost_p]
    exact le_iSup₂ (f := fun P (_ : P ∈ exampleAmbiguitySet) ↦
      (expectedCost exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix k) P : EReal)) _ hPp
  have hge : 4 * c / (1 + c) ≤ 4 * c / (1 + c) + (1 + c) * (k - 2 / (1 + c)) ^ 2 := by
    have : 0 ≤ (1 + c) * (k - 2 / (1 + c)) ^ 2 := by positivity
    linarith
  refine ⟨(EReal.coe_le_coe_iff.mpr hge).trans hle_wc, ⟨fun heq ↦ ?_, fun hKdro ↦ ?_⟩⟩
  · have hle1 : ((4 * c / (1 + c) + (1 + c) * (k - 2 / (1 + c)) ^ 2 : ℝ) : EReal) ≤
        ((4 * c / (1 + c) : ℝ) : EReal) := heq ▸ hle_wc
    have hle1' : 4 * c / (1 + c) + (1 + c) * (k - 2 / (1 + c)) ^ 2 ≤ 4 * c / (1 + c) :=
      EReal.coe_le_coe_iff.mp hle1
    have hsq0 : (1 + c) * (k - 2 / (1 + c)) ^ 2 = 0 := by linarith
    rw [hKeq, sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq0).resolve_left hc1.ne')),
      exampleDROGain_def]
  · rw [hKdro]
    refine le_antisymm (iSup₂_le fun P hP ↦ EReal.coe_le_coe_iff.mpr
      (example_expectedCost_dro_le_worstCase hc hP)) ?_
    rw [← example_expectedCost_dro_at_one hc0]
    exact le_iSup₂ (f := fun P (_ : P ∈ exampleAmbiguitySet) ↦
      (expectedCost exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleDROGain c)) P : EReal)) _ hPp

/-- DROC optimal value for the scalar single-stage system (`1 ≤ c`) is `4 c / (1 + c)`. -/
theorem example_drocOptimalValue {c : ℝ} (hc : 1 ≤ c) :
    drocOptimalValue (causalControllerSet 1 1 1) exampleAmbiguitySet
        exampleF exampleG exampleQ (exampleR c) = ((4 * c / (1 + c) : ℝ) : EReal) := by
  rw [drocOptimalValue_def]
  exact le_antisymm ((iInf₂_le (exampleCausalGainMatrix (exampleDROGain c))
      (exampleCausalGainMatrix_mem_causalControllerSet _)).trans
    ((example_dro_unique_minimizer hc (exampleCausalGainMatrix_mem_causalControllerSet _)).2.mpr
      rfl).le) (le_iInf₂ fun K hK ↦ (example_dro_unique_minimizer hc hK).1)

/-- At `ρ = -1`, the DRO controller incurs expected regret `4 / (1 + c)`. -/
theorem example_expectedRegret_dro_at_neg_one {c : ℝ} (hc : 0 < c)
    {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P)
    (hmom : ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix (-1)) :
    expectedRegret exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleDROGain c)) P = 4 / (1 + c) := by
  have hc1_ne : 1 + c ≠ 0 := by linarith
  rw [example_expectedRegret_causal hc _ hP hmom, exampleDROGain_def,
    exampleOptimalCausalGain_def]; field_simp [hc1_ne]; ring

end TableOne

/-! ### Section III-B: Discussion comparisons between MRO and DRO -/

section Discussion

/-- MRO coincides with the optimal causal controller at `ρ = 0`. -/
theorem exampleMROGain_eq_optimalCausalGain_zero (c : ℝ) :
    exampleMROGain c = exampleOptimalCausalGain c 0 := by
  simp [exampleMROGain_def, exampleOptimalCausalGain_def]

/-- For `0 < c` and `ρ ∈ [-1, 1/2)`, MRO achieves strictly lower expected cost than DRO. -/
theorem example_mro_expectedCost_lt_dro_of_lt_half {c ρ : ℝ} (hc : 0 < c)
    (hρ : ρ ∈ Set.Ico (-1 : ℝ) (1 / 2))
    {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P)
    (hmom : ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix ρ) :
    expectedCost exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleMROGain c)) P <
      expectedCost exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleDROGain c)) P := by
  have hc1 : 0 < 1 + c := by linarith
  rw [example_expectedCost_mro hc hP hmom, example_expectedCost_dro hc hP hmom]
  have hlt : 1 / (1 + c) < 2 * (1 - ρ) / (1 + c) :=
    div_lt_div_of_pos_right (by linarith [hρ.2]) hc1
  linarith

/-- For `1/2 < c` (and in particular all `1 ≤ c`), at `ρ = 1` DRO achieves strictly lower
expected cost than MRO. -/
theorem example_dro_expectedCost_lt_mro_at_one {c : ℝ} (hc : 1 / 2 < c)
    {P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P)
    (hmom : ProbabilityTheory.secondMomentMatrix P id = exampleSecondMomentMatrix 1) :
    expectedCost exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleDROGain c)) P <
      expectedCost exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleMROGain c)) P := by
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < 1 + c := by linarith
  rw [example_expectedCost_dro hc0 hP hmom, example_expectedCost_mro hc0 hP hmom]
  have hlt : 2 * (1 - (1 : ℝ)) / (1 + c) < 1 / (1 + c) := by
    simp only [sub_self, mul_zero, zero_div]; exact div_pos zero_lt_one hc1
  linarith

/-- For `1 ≤ c`, the worst-case expected cost of DRO (`4 c / (1 + c)`) is strictly smaller than
that of MRO (`(4 c + 1) / (1 + c)`). -/
theorem example_dro_worstCaseCost_lt_mro {c : ℝ} (hc : 1 ≤ c) :
    (⨆ P ∈ exampleAmbiguitySet,
        (expectedCost exampleF exampleG exampleQ (exampleR c)
          (exampleCausalGainMatrix (exampleDROGain c)) P : EReal)) <
      (⨆ P ∈ exampleAmbiguitySet,
        (expectedCost exampleF exampleG exampleQ (exampleR c)
          (exampleCausalGainMatrix (exampleMROGain c)) P : EReal)) := by
  have hc0 : 0 < c := by linarith
  have hc1 : 0 < 1 + c := by linarith
  have hc1_ne : 1 + c ≠ 0 := hc1.ne'
  have hPp := exampleRealizingMeasure_mem_exampleAmbiguitySet ⟨(by norm_num : (-1 : ℝ) ≤ 1), le_rfl⟩
  have := isProbabilityMeasure_exampleRealizingMeasure ⟨(by norm_num : (-1 : ℝ) ≤ 1), le_rfl⟩
  rw [((example_dro_unique_minimizer hc
    (exampleCausalGainMatrix_mem_causalControllerSet _)).2.mpr rfl)]
  have hmro_one : expectedCost exampleF exampleG exampleQ (exampleR c)
      (exampleCausalGainMatrix (exampleMROGain c)) (exampleRealizingMeasure 1) =
        (4 * c + 1) / (1 + c) := by
    rw [example_expectedCost_mro hc0 (hasFiniteMoment_exampleRealizingMeasure _)
      (secondMomentMatrix_exampleRealizingMeasure ⟨by norm_num, le_rfl⟩),
      exampleOptimalNoncausalCost_def]; field_simp [hc1_ne]; ring
  calc ((4 * c / (1 + c) : ℝ) : EReal)
      < (((4 * c + 1) / (1 + c) : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr (div_lt_div_of_pos_right (by linarith) hc1)
    _ = (expectedCost exampleF exampleG exampleQ (exampleR c)
          (exampleCausalGainMatrix (exampleMROGain c)) (exampleRealizingMeasure 1) : EReal) := by
        rw [hmro_one]
    _ ≤ (⨆ P ∈ exampleAmbiguitySet,
          (expectedCost exampleF exampleG exampleQ (exampleR c)
            (exampleCausalGainMatrix (exampleMROGain c)) P : EReal)) :=
        le_iSup₂ (f := fun P (_ : P ∈ exampleAmbiguitySet) ↦
          (expectedCost exampleF exampleG exampleQ (exampleR c)
            (exampleCausalGainMatrix (exampleMROGain c)) P : EReal)) _ hPp

/-- At `ρ = -1`, DRO expected regret (`4 / (1 + c)`) is four times the constant MRO expected
regret (`1 / (1 + c)`). -/
theorem example_dro_regret_at_neg_one_eq_four_mul_mro {c : ℝ} (hc : 0 < c)
    {P_neg P : Measure (EuclideanSpace ℝ (StateTrajIdx 1 1))} [IsProbabilityMeasure P_neg]
    (hP_neg : TauCeti.HasFiniteMoment 2 P_neg)
    (hmom : ProbabilityTheory.secondMomentMatrix P_neg id = exampleSecondMomentMatrix (-1))
    (hP : P ∈ exampleAmbiguitySet) :
    expectedRegret exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleDROGain c)) P_neg =
      4 * expectedRegret exampleF exampleG exampleQ (exampleR c)
        (exampleCausalGainMatrix (exampleMROGain c)) P := by
  rw [example_expectedRegret_dro_at_neg_one hc hP_neg hmom, example_expectedRegret_mro hc hP]; ring

end Discussion

end Papers.arxiv_2304_06783
