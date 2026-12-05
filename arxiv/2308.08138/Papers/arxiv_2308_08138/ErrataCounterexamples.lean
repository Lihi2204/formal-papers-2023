module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Yongxin Chen, "Data-Driven
   Adversarial Online Control for Unknown Linear Systems", arXiv:2308.08138 (v1),
   https://arxiv.org/abs/2308.08138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08138.Definitions
public import Papers.arxiv_2308_08138.LStepRepresentation
public import Papers.arxiv_2308_08138.RegretHelpers
public import Papers.arxiv_2308_08138.TrajectoryEstimation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2308_08138.Stage2Stability
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Literal Lemmas 4, 6, and 7

This module provides compiling, standard-Lean-axioms counterexamples to the literal statements
of three intermediate lemmas in `arXiv:2308.08138v1` (`paper.tex`) under all standing
assumptions:

1. **Literal Lemma 4 (`paper.tex:457-461`, `\label{lemmma: delta_d}`)**:
   `exists_lemma_delta_d_literal_counterexample` shows that for every `C₁ > 0` and `C₂ > 0`,
   omitting the extra `√N` numerator scaling on the disturbance term allows the clean-trajectory
   estimation error to exceed the literal bound with probability strictly greater than
   `4 exp(-δ²)`.
2. **Literal Lemma 6 (`paper.tex:472-484`, `\label{lemma: w'-hatw'}`)**:
   `exists_lemma_stage2_literal_counterexample` shows that omitting the pseudoinverse norm factor
   `‖(H_{ux} H_{ux}ᵀ)⁻¹‖` from the literal constants `C₃, C₄` allows the Stage 2 disturbance
   estimation error `‖ŵ_t - w_t‖₂` to exceed `C₄ δ_d` while `0 < δ_d < C₃`.
3. **Literal Lemma 7 (`paper.tex:519-525`, `\label{lemma: r1}`)**:
   `exists_lemma_r1_literal_counterexample` shows that even on an exact clean trajectory
   (`x̂ᵈ = xᵈ`, `δ_d = 0`, `T_s = 0`), omitting the OGD gradient-squared term from the literal
   constant `C₆` allows the Stage 2 regret term `R₁` to exceed `C₆ √T`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2308_08138

open Filter Matrix MeasureTheory Optimization ProbabilityTheory Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator InnerProductSpace ProbabilityTheory

/-! ### Shared Scalar LTI and Persistence-of-Excitation Helpers -/

section SharedHelpers

private lemma isControllableStable_zero_scalar {b : ℝ} (hb : b ≠ 0) :
    IsControllableStable (⟨0, !![b]⟩ : LTIMatrices 1 1) (1 / 2) := by
  refine ⟨?_, ⟨zero_lt_one, by norm_num, by norm_num, fun k hk ↦ ?_⟩⟩
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro v
    have h0 : ((0 : Matrix (Fin 1) (Fin 1) ℝ) ^ 0 * !![b]) *ᵥ ![b⁻¹ * v 0] = v := by
      ext i; fin_cases i
      simp only [pow_zero, Matrix.one_mul, mulVec, dotProduct, Fin.sum_univ_one, Fin.zero_eta,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
      rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
    exact h0 ▸ pow_mul_mulVec_mem_reachableSubmodule _ _ 0 ![b⁻¹ * v 0]
  · rw [zero_pow (by omega), norm_zero]; positivity

private lemma l2_opNorm_scalar_mat (b : ℝ) : ‖(!![b] : Matrix (Fin 1) (Fin 1) ℝ)‖ = |b| := by
  have hdiag : (!![b] : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ b) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  simp [pi_norm_const, Real.norm_eq_abs]

private lemma euclideanVecNorm_fin1 (v : Fin 1 → ℝ) : euclideanVecNorm v = |v 0| := by
  have hsq : euclideanVecNorm v ^ 2 = |v 0| ^ 2 := by
    rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  exact (sq_eq_sq₀ (euclideanVecNorm_nonneg _) (abs_nonneg _)).mp hsq

private lemma isSeqPersistentlyExciting_impulse {K N t₀ : ℕ}
    (h1 : K - 1 ≤ t₀) (h2 : t₀ ≤ N - K) :
    Matrix.IsSeqPersistentlyExciting K N (fun t (_ : Fin 1) ↦ if t = t₀ then (1 : ℝ) else 0) := by
  intro y
  let α : Fin (N - K + 1) → ℝ := fun j ↦
    if hj : j.1 ≤ t₀ ∧ t₀ - j.1 < K then y (⟨t₀ - j.1, hj.2⟩, 0) else 0
  refine ⟨α, ?_⟩
  ext ⟨k, i⟩; fin_cases i
  simp only [mulVec, dotProduct, Matrix.seqBlockHankel_apply]
  have hj0 : t₀ - k.1 < N - K + 1 := by omega
  rw [Finset.sum_eq_single (⟨t₀ - k.1, hj0⟩ : Fin (N - K + 1))]
  · have hsum : t₀ - k.1 + k.1 = t₀ := by omega
    have hcond : t₀ - k.1 ≤ t₀ ∧ t₀ - (t₀ - k.1) < K := ⟨Nat.sub_le _ _, by omega⟩
    have hsub : t₀ - (t₀ - k.1) = k.1 := by omega
    simp only [hsum, ↓reduceIte, one_mul, α]
    rw [dite_eq_left hcond]
    congr 1; exact Prod.ext (Fin.ext hsub) rfl
  · intro j _ hne
    have hneq : (j : ℕ) + (k : ℕ) ≠ t₀ := fun heq ↦ hne (Fin.ext (show j.1 = t₀ - k.1 by omega))
    simp [hneq]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma isAdversarialConvexCost_zero :
    IsAdversarialConvexCost (fun (_ : ℕ) (_ : Fin 1 → ℝ) (_ : Fin 1 → ℝ) ↦ (0 : ℝ)) 1 := by
  refine ⟨zero_lt_one, fun _ _ _ ↦ le_rfl, fun _ ↦ ⟨convexOn_const 0 convex_univ,
    differentiable_const 0, fun z ↦ ?_⟩⟩
  change ‖fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ (0 : ℝ)) z‖ ≤ 1
  simp

end SharedHelpers

/-! ### 1. Counterexample for Literal Lemma 4 (`\label{lemmma: delta_d}`) -/

section Lemma4Counterexample

/-- Counterexample for literal Lemma 4 (`paper.tex:457-461`, `\label{lemmma: delta_d}`):
for any universal constants $C_1, C_2 > 0$, omitting the extra $\sqrt{N}$ numerator scaling on the
disturbance term allows the clean-trajectory estimation error $\delta_d$ to exceed the literal
bound with probability strictly greater than $4 \exp(-\delta^2)$ under all standing assumptions. -/
theorem exists_lemma_delta_d_literal_counterexample (C₁ C₂ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ (N L T : ℕ) (_hN : 0 < N) (lti : LTIMatrices 1 1) (ρ ε δ : ℝ)
      (uData : ℕ → Fin 1 → ℝ) (xData : ℕ → Fin 1 → ℝ),
      let Ω := Fin N → Bool
      let _ : MeasurableSpace Bool := ⊤
      let P : Measure Ω :=
        Measure.pi fun _ : Fin N ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)
      ∃ (_ : IsProbabilityMeasure P)
        (uRollouts : Ω → Fin 1 → ℕ → Fin 1 → ℝ)
        (wRollouts : Ω → Fin 1 → ℕ → Fin 1 → ℝ)
        (xRollouts : Ω → Fin 1 → ℕ → Fin 1 → ℝ),
        IsControllableStable lti ρ ∧
        IsHorizonRegime 1 1 L N T ∧
        2 ≤ L ∧ 0 < δ ∧
        (∀ (k : Fin 1) (t : Fin N) (j : Fin 1), Measurable (fun ω ↦ uRollouts ω k t.1 j)) ∧
        (∀ (k : Fin 1) (t : Fin N) (r : Fin 1), Measurable (fun ω ↦ wRollouts ω k t.1 r)) ∧
        iIndepFun
          (fun idx : Fin 1 × Fin N × Fin 1 ↦ fun ω ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2) P ∧
        (∀ (k : Fin 1) (t : Fin N) (j : Fin 1),
          (∀ ω, uRollouts ω k t.1 j ∈ ({-1, 1} : Set ℝ)) ∧ ∫ ω, uRollouts ω k t.1 j ∂P = 0) ∧
        IndepFun
          (fun ω (idx : Fin 1 × Fin N × Fin 1) ↦ uRollouts ω idx.1 idx.2.1.1 idx.2.2)
          (fun ω (idx : Fin 1 × Fin N × Fin 1) ↦ wRollouts ω idx.1 idx.2.1.1 idx.2.2) P ∧
        (∀ ω, ∀ k : Fin 1, IsBoundedDisturbance (wRollouts ω k) ε) ∧
        (∀ ω, ∀ k : Fin 1, xRollouts ω k 0 = 0) ∧
        (∀ ω, ∀ k : Fin 1, ∀ t : ℕ,
          xRollouts ω k (t + 1) =
            lti.A *ᵥ xRollouts ω k t + lti.B *ᵥ uRollouts ω k t + wRollouts ω k t) ∧
        (∑ t : Fin N, euclideanVecNorm (uData t.1) ^ 2 ≤ 1) ∧
        xData 0 = 0 ∧
        IsCleanLTITrajectory lti.A lti.B (N + 1) uData xData ∧
        4 * Real.exp (-δ ^ 2) <
          P.real {ω |
            (C₁ * ε * (Real.sqrt (1 * N : ℕ) + Real.sqrt (1 * N : ℕ) + δ) +
              C₂ * ‖lti.B‖ * (N : ℝ) * (Real.sqrt (1 * N : ℕ) + δ)) /
              ((1 - ρ) * Real.sqrt (1 : ℕ)) <
            euclideanVecNorm
              (stackTraj N (estimateCleanTrajectory N 1 (xRollouts ω) (uRollouts ω) uData) -
                stackTraj N (fun t ↦ xData (t + 1)))} := by
  let K : ℕ := max 48 (Nat.ceil ((8 * C₁ + 1) ^ 2) + 1)
  have hK48 : 48 ≤ K := le_max_left _ _
  have hKceil : Nat.ceil ((8 * C₁ + 1) ^ 2) + 1 ≤ K := le_max_right _ _
  let N : ℕ := 3 * K
  let L : ℕ := K
  let T : ℕ := N ^ 2
  have hN144 : 144 ≤ N := by dsimp [N]; omega
  have hN : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hSqrtNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hSqrtN12 : (12 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hsq := Real.sqrt_le_sqrt (show (144 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN144)
    rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsq
    exact hsq
  let η : ℝ := 1 / (C₂ * (N : ℝ) * (3 * Real.sqrt (N : ℝ)) + 1)
  have hηpos : 0 < η := by positivity
  let lti : LTIMatrices 1 1 := ⟨0, !![η]⟩
  have hBnorm : ‖lti.B‖ = η := by
    change ‖(!![η] : Matrix (Fin 1) (Fin 1) ℝ)‖ = η
    rw [l2_opNorm_scalar_mat, abs_of_pos hηpos]
  let δ : ℝ := Real.sqrt ((N : ℝ) * Real.log 2 + Real.log 5)
  have hδarg : 0 < (N : ℝ) * Real.log 2 + Real.log 5 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have := Real.log_pos (by norm_num : (1 : ℝ) < 5); positivity
  have hδpos : 0 < δ := Real.sqrt_pos.mpr hδarg
  have hδsq : δ ^ 2 = (N : ℝ) * Real.log 2 + Real.log 5 := Real.sq_sqrt hδarg.le
  have hδle : δ ≤ 2 * Real.sqrt (N : ℝ) := by
    have hlog2le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog5le : Real.log 5 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
    have hsq : δ ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := by
      rw [hδsq, mul_pow, Real.sq_sqrt hNpos.le]; nlinarith
    nlinarith [hδpos, hSqrtNpos]
  let uData : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1 / Real.sqrt (N : ℝ)
  let xData : ℕ → Fin 1 → ℝ := controlTrajectory lti.A lti.B 0 uData
  let Ω := Fin N → Bool
  let _ : MeasurableSpace Bool := ⊤
  let μ : Measure Bool := Measure.uniformOfFinset (Finset.univ : Finset Bool)
  have hμProb : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, Measure.uniformOfFinset, ENNReal.inv_two_add_inv_two]
  let P : Measure Ω := Measure.pi fun _ : Fin N ↦ μ
  have hPprob : IsProbabilityMeasure P := inferInstance
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let uRollouts : Ω → Fin 1 → ℕ → Fin 1 → ℝ := fun ω _ t _ ↦
    if ht : t < N then rad (ω ⟨t, ht⟩) else 1
  let wRollouts : Ω → Fin 1 → ℕ → Fin 1 → ℝ := fun _ _ _ _ ↦ 1
  let xRollouts : Ω → Fin 1 → ℕ → Fin 1 → ℝ := fun ω k ↦
    noisyTrajectory lti 0 (uRollouts ω k) (wRollouts ω k)
  refine ⟨N, L, T, hN, lti, 1 / 2, 1, δ, uData, xData, hPprob, uRollouts, wRollouts, xRollouts,
    isControllableStable_zero_scalar hηpos.ne', ?_, by dsimp [L]; omega, hδpos, ?_, ?_, ?_, ?_,
    indepFun_const_right _ (fun _ ↦ (1 : ℝ)), ?_, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_, rfl,
    Matrix.isCleanLTITrajectory_controlTrajectory lti.A lti.B (N + 1) 0 uData, ?_⟩
  · -- IsHorizonRegime 1 1 L N T
    refine ⟨by dsimp [L]; omega, ?_, by dsimp [L, N]; omega, ?_⟩
    · have hTcast : (T : ℝ) = (Real.sqrt (N : ℝ)) ^ 4 := by
        dsimp [T]; push_cast
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hNpos.le]
      have hlogT : Real.log (T : ℝ) = 4 * Real.log (Real.sqrt (N : ℝ)) := by
        rw [hTcast, Real.log_pow]; norm_num
      have hlogSqrt : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hSqrtNpos]
      have h12le : 12 * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        calc 12 * Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
              mul_le_mul_of_nonneg_right hSqrtN12 hSqrtNpos.le
          _ = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      have hN3L : (N : ℝ) = 3 * (L : ℝ) := by dsimp [N, L]; push_cast; ring
      linarith
    · have hTcast : (T : ℝ) = (N : ℝ) ^ (2 : ℝ) := by dsimp [T]; norm_cast
      rw [hTcast, ← Real.rpow_mul hNpos.le]
      have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
      calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ < (N : ℝ) ^ (2 * ((2 : ℝ) / 3)) :=
            Real.rpow_lt_rpow_of_exponent_lt hNgt1 (by norm_num)
  · intro k t j
    have hfun : (fun ω : Ω ↦ uRollouts ω k t.1 j) = fun ω ↦ rad (ω t) := by
      ext ω; simp [uRollouts, t.2]
    rw [hfun]
    exact (measurable_of_countable rad).comp (measurable_pi_apply t)
  · intro _ _ _; exact measurable_const
  · -- iIndepFun of uRollouts via iIndepFun_pi
    have hpi : iIndepFun (fun (t : Fin N) (ω : Ω) ↦ rad (ω t)) P :=
      iIndepFun_pi (μ := fun _ : Fin N ↦ μ) (X := fun _ ↦ rad)
        (fun _ ↦ (measurable_of_countable rad).aemeasurable)
    have hinj : Function.Injective (fun idx : Fin 1 × Fin N × Fin 1 ↦ idx.2.1) := by
      intro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
      fin_cases a₁; fin_cases a₂; fin_cases c₁; fin_cases c₂
      exact congrArg (fun x ↦ (0, x, 0)) h
    convert hpi.precomp hinj using 1
    ext ⟨k, t, j⟩ ω; simp [uRollouts, t.2]
  · -- Rademacher support and zero expectation via measurePreserving_eval
    intro k t j
    refine ⟨fun ω ↦ ?_, ?_⟩
    · simp only [uRollouts, t.2, ↓reduceDIte, rad]; cases ω t <;> simp
    · have hfun : (fun ω : Ω ↦ uRollouts ω k t.1 j) = fun ω ↦ rad (ω t) := by
        ext ω; simp [uRollouts, t.2]
      rw [hfun, ← integral_map (measurable_pi_apply t).aemeasurable
        (measurable_of_countable rad).aestronglyMeasurable,
        (measurePreserving_eval (fun _ : Fin N ↦ μ) t).map_eq]
      have hμ_eq : μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false := by
        simp [μ, Measure.uniformOfFinset]
      rw [hμ_eq, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [rad]
  · intro ω k
    refine ⟨zero_le_one, fun t ↦ ?_⟩
    rw [euclideanVecNorm_fin1]; simp [wRollouts]
  · have hterm : ∀ t : Fin N, euclideanVecNorm (uData t.1) ^ 2 = (N : ℝ)⁻¹ := by
      intro t; rw [euclideanVecNorm_fin1]
      simp [uData, abs_of_pos hSqrtNpos, Real.sq_sqrt hNpos.le]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_inv_cancel₀ hNpos.ne']
  · -- Main probability lower bound at ω₀ := fun _ ↦ true
    let ω₀ : Ω := fun _ ↦ true
    have hxRoll0 : ∀ t : ℕ, t < N → xRollouts ω₀ 0 (t + 1) 0 = η + 1 := by
      intro t ht
      simp [xRollouts, noisyTrajectory_succ, lti, uRollouts, wRollouts, ht, ω₀, rad, dotProduct]
    have hxData1 : ∀ t : ℕ, xData (t + 1) 0 = η / Real.sqrt (N : ℝ) := by
      intro t
      simp [xData, controlTrajectory_succ, lti, uData, dotProduct, div_eq_mul_inv]
    have hest0 : ∀ t : Fin N,
        estimateCleanTrajectory N 1 (xRollouts ω₀) (uRollouts ω₀) uData t.1 0 =
          (η + 1) * Real.sqrt (N : ℝ) := by
      intro t
      simp only [estimateCleanTrajectory_def, t.2, ↓reduceDIte, Nat.cast_one, inv_one, one_smul,
        mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, stackedTrajStates_apply,
        stackedTrajInputs_apply, Fintype.sum_prod_type, Fin.sum_univ_one]
      have hsum : ∀ s : Fin N,
          xRollouts ω₀ 0 (t.1 + 1) 0 * uRollouts ω₀ 0 s.1 0 * uData s.1 0 =
            (η + 1) / Real.sqrt (N : ℝ) := by
        intro s; rw [hxRoll0 t.1 t.2]; simp [uRollouts, s.2, ω₀, rad, uData, div_eq_mul_inv]
      simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hSqrtNpos.ne']; rw [Real.sq_sqrt hNpos.le]
    have herr_ge : (N : ℝ) ≤
        euclideanVecNorm
          (stackTraj N (estimateCleanTrajectory N 1 (xRollouts ω₀) (uRollouts ω₀) uData) -
            stackTraj N (fun t ↦ xData (t + 1))) := by
      rw [euclideanVecNorm_stackTraj_sub]
      have hsq : (N : ℝ) ^ 2 ≤
          ‖WithLp.toLp 2 (fun p : Fin N × Fin 1 ↦
            estimateCleanTrajectory N 1 (xRollouts ω₀) (uRollouts ω₀) uData p.1.1 p.2 -
              xData (p.1.1 + 1) p.2)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        have hterm : ∀ t : Fin N,
            (N : ℝ) ≤
              (estimateCleanTrajectory N 1 (xRollouts ω₀) (uRollouts ω₀) uData t.1 0 -
                xData (t.1 + 1) 0) ^ 2 := by
          intro t; rw [hest0 t, hxData1 t.1]
          have hge : Real.sqrt (N : ℝ) ≤
              (η + 1) * Real.sqrt (N : ℝ) - η / Real.sqrt (N : ℝ) := by
            have hinv : 1 / Real.sqrt (N : ℝ) ≤ Real.sqrt (N : ℝ) := by
              rw [div_le_iff₀ hSqrtNpos, Real.mul_self_sqrt hNpos.le]
              exact_mod_cast (show 1 ≤ N by omega)
            have : η / Real.sqrt (N : ℝ) ≤ η * Real.sqrt (N : ℝ) := by
              rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv hηpos.le
            linarith
          calc (N : ℝ) = (Real.sqrt (N : ℝ)) ^ 2 := (Real.sq_sqrt hNpos.le).symm
            _ ≤ _ := pow_le_pow_left₀ hSqrtNpos.le hge 2
        calc (N : ℝ) ^ 2 = ∑ _t : Fin N, (N : ℝ) := by simp [sq]
          _ ≤ _ := Finset.sum_le_sum fun t _ ↦ hterm t
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun p : Fin N × Fin 1 ↦
        estimateCleanTrajectory N 1 (xRollouts ω₀) (uRollouts ω₀) uData p.1.1 p.2 -
          xData (p.1.1 + 1) p.2)), hNpos]
    have hlit_lt :
        (C₁ * 1 * (Real.sqrt (1 * N : ℕ) + Real.sqrt (1 * N : ℕ) + δ) +
          C₂ * ‖lti.B‖ * (N : ℝ) * (Real.sqrt (1 * N : ℕ) + δ)) /
          ((1 - (1 / 2 : ℝ)) * Real.sqrt (1 : ℕ)) < (N : ℝ) := by
      rw [hBnorm, one_mul, mul_one, Nat.cast_one, Real.sqrt_one, mul_one]
      have hterm1 : C₁ * (Real.sqrt (N : ℝ) + Real.sqrt (N : ℝ) + δ) ≤
          4 * C₁ * Real.sqrt (N : ℝ) := by nlinarith [hδle, hC₁]
      have hterm2 : C₂ * η * (N : ℝ) * (Real.sqrt (N : ℝ) + δ) < 1 := by
        have hden : 0 < C₂ * (N : ℝ) * (3 * Real.sqrt (N : ℝ)) + 1 := by positivity
        calc C₂ * η * (N : ℝ) * (Real.sqrt (N : ℝ) + δ)
            ≤ C₂ * η * (N : ℝ) * (3 * Real.sqrt (N : ℝ)) := by
              have : 0 ≤ C₂ * η * (N : ℝ) := by positivity
              nlinarith [hδle]
          _ = (C₂ * (N : ℝ) * (3 * Real.sqrt (N : ℝ))) /
                (C₂ * (N : ℝ) * (3 * Real.sqrt (N : ℝ)) + 1) := by dsimp [η]; ring
          _ < 1 := (div_lt_one hden).mpr (by linarith)
      have hNgt : (8 * C₁ + 1) ^ 2 < (N : ℝ) := by
        have h1 : (8 * C₁ + 1) ^ 2 ≤ (Nat.ceil ((8 * C₁ + 1) ^ 2) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil ((8 * C₁ + 1) ^ 2) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hKceil
        have h3 : (K : ℝ) ≤ (N : ℝ) := by dsimp [N]; exact_mod_cast (show K ≤ 3 * K by omega)
        linarith
      have hsqrt_gt : 8 * C₁ + 1 < Real.sqrt (N : ℝ) := by
        have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hNgt
        rwa [Real.sqrt_sq (by linarith)] at h1
      have hmul : (8 * C₁ + 1) * Real.sqrt (N : ℝ) < (N : ℝ) := by
        calc (8 * C₁ + 1) * Real.sqrt (N : ℝ)
            < Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := mul_lt_mul_of_pos_right hsqrt_gt hSqrtNpos
          _ = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      have hmul' : 8 * C₁ * Real.sqrt (N : ℝ) + Real.sqrt (N : ℝ) < (N : ℝ) := by
        linarith [show (8 * C₁ + 1) * Real.sqrt (N : ℝ) =
            8 * C₁ * Real.sqrt (N : ℝ) + Real.sqrt (N : ℝ) by ring]
      have hdiv : (C₁ * (Real.sqrt (N : ℝ) + Real.sqrt (N : ℝ) + δ) +
          C₂ * η * (N : ℝ) * (Real.sqrt (N : ℝ) + δ)) / (1 - (1 / 2 : ℝ)) =
          2 * (C₁ * (Real.sqrt (N : ℝ) + Real.sqrt (N : ℝ) + δ)) +
            2 * (C₂ * η * (N : ℝ) * (Real.sqrt (N : ℝ) + δ)) := by ring
      rw [hdiv]
      linarith [hSqrtN12]
    have hP0 : P.real {ω₀} = ((2 : ℝ) ^ N)⁻¹ := by
      have hset : ({ω₀} : Set Ω) = Set.univ.pi (fun t : Fin N ↦ {ω₀ t}) :=
        (Set.univ_pi_singleton ω₀).symm
      rw [Measure.real, hset, Measure.pi_pi]
      have hμ1 : ∀ t : Fin N, μ {ω₀ t} = (2 : ℝ≥0∞)⁻¹ := fun t ↦ by
        simp [μ, Measure.uniformOfFinset_apply_singleton]
      simp [hμ1, ENNReal.toReal_inv, ENNReal.toReal_pow]
    have hmono : P.real {ω₀} ≤ P.real {ω |
        (C₁ * 1 * (Real.sqrt (1 * N : ℕ) + Real.sqrt (1 * N : ℕ) + δ) +
          C₂ * ‖lti.B‖ * (N : ℝ) * (Real.sqrt (1 * N : ℕ) + δ)) /
          ((1 - (1 / 2 : ℝ)) * Real.sqrt (1 : ℕ)) <
        euclideanVecNorm
          (stackTraj N (estimateCleanTrajectory N 1 (xRollouts ω) (uRollouts ω) uData) -
            stackTraj N (fun t ↦ xData (t + 1)))} :=
      measureReal_mono (Set.singleton_subset_iff.mpr (lt_of_lt_of_le hlit_lt herr_ge))
    have hexp : 4 * Real.exp (-δ ^ 2) = (4 / 5 : ℝ) * ((2 : ℝ) ^ N)⁻¹ := by
      rw [hδsq, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
        Real.exp_log (by norm_num : (0 : ℝ) < 5),
        show (N : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ N) by rw [Real.log_pow],
        Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
      ring
    have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ N)⁻¹ := by positivity
    linarith

end Lemma4Counterexample

/-! ### 2. Counterexample for Literal Lemma 6 (`\label{lemma: w'-hatw'}`) -/

section Lemma6Counterexample

private noncomputable def l6B : ℝ := 1 / 1000000000
private noncomputable def l6Delta : ℝ := 1 / 300
private def l6UData : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 7 then 1 else 0
private noncomputable def l6XData : ℕ → Fin 1 → ℝ := controlTrajectory 0 !![l6B] 0 l6UData
private noncomputable def l6XHatData : ℕ → Fin 1 → ℝ := fun t ↦
  l6XData t + if t = 11 then ![l6Delta] else if t = 12 then ![l6Delta] else 0
private def l6M0 : Fin 5 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i.1 = 0 then !![1] else 0
private def l6W : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 1 else 0

private lemma l6XData_apply (t : ℕ) : l6XData t 0 = if t = 8 then l6B else 0 := by
  cases t with
  | zero => simp [l6XData, controlTrajectory_zero]
  | succ t => simp [l6XData, controlTrajectory_succ, l6UData, dotProduct]

private lemma l6Hux_same :
    hankelStackedUI 5 15 (by decide) l6UData l6XHatData =
      hankelStackedUI 5 15 (by decide) l6UData l6XData := by
  ext idx j
  rcases idx with p | i
  · rfl
  · fin_cases i
    have h11 : (j : ℕ) ≠ 11 := by omega
    have h12 : (j : ℕ) ≠ 12 := by omega
    simp [hankelStackedUI_apply_inr, l6XHatData, h11, h12]

private lemma l6Gram_eq_diagonal :
    hankelStackedUI 5 15 (by decide) l6UData l6XData *
      (hankelStackedUI 5 15 (by decide) l6UData l6XData)ᵀ =
      Matrix.diagonal (Sum.elim (fun _ : Fin 5 × Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ l6B ^ 2)) := by
  ext r c
  rcases r with ⟨k₁, i₁⟩ | i₁ <;> rcases c with ⟨k₂, i₂⟩ | i₂
  · fin_cases i₁; fin_cases i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hankelStackedUI_apply_inl,
      Matrix.diagonal_apply, Sum.inl.injEq, Prod.mk.injEq, and_true, Sum.elim_inl]
    by_cases hk : k₁ = k₂
    · subst hk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        Finset.sum_eq_single (⟨7 - k₁.1, by omega⟩ : Fin 11)]
      · simp [l6UData, (by omega : 7 - k₁.1 + k₁.1 = 7)]
      · intro j _ hne
        have hneq : (j : ℕ) + (k₁ : ℕ) ≠ 7 := fun h ↦ hne (Fin.ext (by dsimp; omega))
        simp [l6UData, hneq]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h1 : (j : ℕ) + (k₁ : ℕ) = 7
      · have h2 : (j : ℕ) + (k₂ : ℕ) ≠ 7 := fun h ↦ hk (Fin.ext (by omega))
        simp [l6UData, h1, h2]
      · simp [l6UData, h1]
  · fin_cases i₁; fin_cases i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hankelStackedUI_apply_inl,
      hankelStackedUI_apply_inr, Matrix.diagonal_apply, reduceCtorEq, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h8 : (j : ℕ) = 8
    · have h7 : (j : ℕ) + (k₁ : ℕ) ≠ 7 := by omega
      simp [l6UData, h7]
    · simp [l6XData_apply, h8]
  · fin_cases i₁; fin_cases i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hankelStackedUI_apply_inl,
      hankelStackedUI_apply_inr, Matrix.diagonal_apply, reduceCtorEq, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h8 : (j : ℕ) = 8
    · have h7 : (j : ℕ) + (k₂ : ℕ) ≠ 7 := by omega
      simp [l6UData, h7]
    · simp [l6XData_apply, h8]
  · fin_cases i₁; fin_cases i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hankelStackedUI_apply_inr,
      Matrix.diagonal_apply, ↓reduceIte, Sum.elim_inr]
    rw [Finset.sum_eq_single (⟨8, by decide⟩ : Fin 11)]
    · simp [l6XData_apply, sq]
    · intro j _ hne
      have h8 : (j : ℕ) ≠ 8 := fun h ↦ hne (Fin.ext h)
      simp [l6XData_apply, h8]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma l6Gram_inv :
    (hankelStackedUI 5 15 (by decide) l6UData l6XData *
      (hankelStackedUI 5 15 (by decide) l6UData l6XData)ᵀ)⁻¹ =
      Matrix.diagonal
        (Sum.elim (fun _ : Fin 5 × Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (l6B ^ 2)⁻¹)) := by
  rw [l6Gram_eq_diagonal]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext r c
  rcases r with p | i <;> rcases c with q | j <;>
    simp [Matrix.diagonal_apply, Matrix.one_apply, l6B]

private lemma l6HankelPredictor_apply_inl (k : Fin 5) :
    hankelPredictor 5 15 (by decide) l6UData l6XHatData 0 (Sum.inl (k, 0)) =
      if k.1 = 0 then l6Delta else if k.1 = 3 then l6B else 0 := by
  rw [hankelPredictor_def, l6Hux_same, l6Gram_inv, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    blockHankelRow_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hankelStackedUI_apply_inl, hankelStackedUI_apply_inr, Sum.elim_inl, Sum.elim_inr]
  have hcol : ∀ j : Fin (15 - 5 + 1),
      (∑ x : Fin 5, ∑ y : Fin 1,
        l6UData ((j : ℕ) + (x : ℕ)) y *
          if Sum.inl (x, y) = (Sum.inl (k, 0) : Fin 5 × Fin 1 ⊕ Fin 1) then (1 : ℝ) else 0) +
      (∑ x : Fin 1, l6XData (j : ℕ) x *
        if Sum.inr x = (Sum.inl (k, 0) : Fin 5 × Fin 1 ⊕ Fin 1) then (l6B ^ 2)⁻¹ else 0) =
      l6UData ((j : ℕ) + (k : ℕ)) 0 := by
    intro j
    simp only [reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero,
      Fin.sum_univ_one, Sum.inl.injEq, Prod.mk.injEq, and_true]
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcol]
  rw [Finset.sum_eq_single (⟨7 - k.1, by omega⟩ : Fin 11)]
  · simp only [l6UData, (by omega : 7 - k.1 + k.1 = 7), ↓reduceIte, mul_one,
      l6XHatData, Pi.add_apply, l6XData_apply]
    fin_cases k <;> simp
  · intro j _ hne
    have hneq : (j : ℕ) + (k : ℕ) ≠ 7 := fun h ↦ hne (Fin.ext (by dsimp; omega))
    simp [l6UData, hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma l6HankelPredictor_apply_inr :
    hankelPredictor 5 15 (by decide) l6UData l6XHatData 0 (Sum.inr 0) = l6Delta / l6B := by
  rw [hankelPredictor_def, l6Hux_same, l6Gram_inv, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    blockHankelRow_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hankelStackedUI_apply_inl, hankelStackedUI_apply_inr, Sum.elim_inl, Sum.elim_inr]
  have hcol : ∀ j : Fin (15 - 5 + 1),
      (∑ x : Fin 5, ∑ y : Fin 1,
        l6UData ((j : ℕ) + (x : ℕ)) y *
          if Sum.inl (x, y) = (Sum.inr 0 : Fin 5 × Fin 1 ⊕ Fin 1) then (1 : ℝ) else 0) +
      (∑ x : Fin 1, l6XData (j : ℕ) x *
        if Sum.inr x = (Sum.inr 0 : Fin 5 × Fin 1 ⊕ Fin 1) then (l6B ^ 2)⁻¹ else 0) =
      l6XData (j : ℕ) 0 * (l6B ^ 2)⁻¹ := fun j ↦ by
    simp only [reduceCtorEq, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add,
      Fin.sum_univ_one]
  simp_rw [hcol]
  rw [Finset.sum_eq_single (⟨8, by decide⟩ : Fin 11)]
  · simp only [l6XHatData, Pi.add_apply, l6XData_apply]; norm_num [l6B, l6Delta]
  · intro j _ hne
    have h8 : (j : ℕ) ≠ 8 := fun h ↦ hne (Fin.ext h)
    simp [l6XData_apply, h8]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Counterexample for literal Lemma 6 (`paper.tex:472-484`, `\label{lemma: w'-hatw'}`):
under all standing assumptions and $0 < \delta_d < C_3^{\mathrm{lit}}$ (with $\delta_d \le 1/2$
and invertible $\hat{H}_{ux} \hat{H}_{ux}^\top$), omitting the pseudoinverse norm factor
$\|(H_{ux} H_{ux}^\top)^{-1}\|$ from $C_3^{\mathrm{lit}}, C_4^{\mathrm{lit}}$ allows
$\|\hat{\mathbf{w}}_t - \mathbf{w}_t\|_2 > C_4^{\mathrm{lit}} \delta_d$. -/
theorem exists_lemma_stage2_literal_counterexample :
    ∃ (L N T : ℕ) (hL : 0 < L) (lti : LTIMatrices 1 1) (ρ ε D G : ℝ)
      (c : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (w : ℕ → Fin 1 → ℝ)
      (Mset : Set (Fin L → Matrix (Fin 1) (Fin 1) ℝ))
      (hM : IsConvexControllerSet L Mset D)
      (uData : ℕ → Fin 1 → ℝ) (xData xHatData : ℕ → Fin 1 → ℝ) (t : ℕ),
      IsControllableStable lti ρ ∧
      IsBoundedDisturbance w ε ∧
      IsAdversarialConvexCost c G ∧
      IsHorizonRegime 1 1 L N T ∧
      2 ≤ L ∧ L + 2 * 1 ≤ N ∧
      (∑ s : Fin N, euclideanVecNorm (uData s.1) ^ 2 ≤ 1) ∧
      xData 0 = 0 ∧
      Matrix.IsCleanLTITrajectory lti.A lti.B N uData xData ∧
      Matrix.IsSeqPersistentlyExciting (L + 2 * 1) N uData ∧
      IsUnit (hankelStackedUI L N hL uData xData *
        (hankelStackedUI L N hL uData xData)ᵀ) ∧
      IsUnit (hankelStackedUI L N hL uData xHatData *
        (hankelStackedUI L N hL uData xHatData)ᵀ) ∧
      let δ_d := euclideanVecNorm (stackTraj N xHatData - stackTraj N xData)
      let C3_lit := (1 - ρ) ^ 2 /
        (2 * (1 - ρ ^ 2) * ((L : ℝ) * D ^ 2 + 1) +
          2 * (1 + ρ) * ‖lti.B‖ * (L : ℝ) * D)
      let C4_lit :=
        (2 * ‖lti.B‖ * (L : ℝ) * D * ε * (1 + ρ) +
          2 * (1 - ρ ^ 2) * ((L : ℝ) * D ^ 2 + 2) * ε) / (1 - ρ) ^ 3
      0 < δ_d ∧ δ_d < C3_lit ∧ δ_d ≤ 1 / 2 ∧
      C4_lit * δ_d <
        euclideanVecNorm
          ((cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (t + 1)).2.2.1 t -
            accDisturbance lti.A w t) := by
  let lti : LTIMatrices 1 1 := ⟨0, !![l6B]⟩
  let c : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun _ _ _ ↦ 0
  let Mset : Set (Fin 5 → Matrix (Fin 1) (Fin 1) ℝ) := {l6M0}
  have hM : IsConvexControllerSet 5 Mset 1 := by
    refine ⟨Set.singleton_nonempty _, isClosed_singleton, convex_singleton _, zero_lt_one, ?_⟩
    intro M hMin i; rw [Set.mem_singleton_iff] at hMin; subst hMin
    dsimp [l6M0]; split_ifs
    · rw [l2_opNorm_scalar_mat]; norm_num
    · rw [norm_zero]; norm_num
  have hBpos : 0 < l6B := by dsimp [l6B]; norm_num
  have hab : IsControllableStable lti (1 / 2) := isControllableStable_zero_scalar hBpos.ne'
  have hclean : Matrix.IsCleanLTITrajectory lti.A lti.B 15 l6UData l6XData :=
    Matrix.isCleanLTITrajectory_controlTrajectory 0 !![l6B] 15 0 l6UData
  have hpe : Matrix.IsSeqPersistentlyExciting (5 + 2 * 1) 15 l6UData :=
    isSeqPersistentlyExciting_impulse (by omega) (by omega)
  have hGramUnit : IsUnit (hankelStackedUI 5 15 (by decide) l6UData l6XData *
      (hankelStackedUI 5 15 (by decide) l6UData l6XData)ᵀ) :=
    isUnit_hankelStackedUI_mul_transpose hab (by decide) (by decide) hclean hpe
  have hBnorm : ‖lti.B‖ = l6B := by
    change ‖(!![l6B] : Matrix (Fin 1) (Fin 1) ℝ)‖ = l6B
    rw [l2_opNorm_scalar_mat, abs_of_pos hBpos]
  refine ⟨5, 15, 100, by decide, lti, 1 / 2, 1, 1, 1, c, l6W, Mset, hM,
    l6UData, l6XData, l6XHatData, 8, hab, ?_, isAdversarialConvexCost_zero, ?_,
    by decide, by decide, ?_, rfl, hclean, hpe, hGramUnit, l6Hux_same.symm ▸ hGramUnit, ?_⟩
  · refine ⟨zero_le_one, fun t ↦ ?_⟩
    rw [euclideanVecNorm_fin1]; dsimp [l6W]; split_ifs <;> norm_num
  · refine ⟨by decide, ?_, by decide, ?_⟩
    · have hexp1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h100 : (100 : ℝ) < Real.exp 5 := by
        calc (100 : ℝ) < (2.718 : ℝ) ^ 5 := by norm_num
          _ < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ hexp1 (by norm_num) (by decide)
          _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h100.le
    · have hpow : ((15 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < ((100 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
      rw [← Real.rpow_natCast (15 : ℝ) 3, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (100 : ℝ) 2, ← Real.rpow_mul (by norm_num)] at hpow
      norm_num at hpow; exact hpow
  · rw [Finset.sum_eq_single (⟨7, by decide⟩ : Fin 15)]
    · rw [euclideanVecNorm_fin1]; simp [l6UData]
    · intro s _ hne; rw [euclideanVecNorm_fin1]
      have hs : s.1 ≠ 7 := fun h ↦ hne (Fin.ext h)
      simp [l6UData, hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  · dsimp only
    set δ_d := euclideanVecNorm (stackTraj 15 l6XHatData - stackTraj 15 l6XData)
    have hδsq : δ_d ^ 2 = 2 * l6Delta ^ 2 := by
      dsimp [δ_d]
      rw [euclideanVecNorm_stackTraj_sub, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      have hsub : ∀ s : Fin 15, (l6XHatData s.1 0 - l6XData s.1 0) ^ 2 =
          if s.1 = 11 ∨ s.1 = 12 then l6Delta ^ 2 else 0 := fun s ↦ by
        simp only [l6XHatData, Pi.add_apply]
        by_cases h11 : s.1 = 11
        · simp [h11]
        · by_cases h12 : s.1 = 12 <;> simp [h11, h12]
      simp_rw [hsub]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun s : Fin 15 ↦ s.1 = 11 ∨ s.1 = 12).card = 2 := by decide
      rw [hcard]; norm_num
    have hδpos : 0 < δ_d := by
      have : 0 < δ_d ^ 2 := by rw [hδsq]; dsimp [l6Delta]; norm_num
      nlinarith [euclideanVecNorm_nonneg (stackTraj 15 l6XHatData - stackTraj 15 l6XData)]
    have hδlt : δ_d < 1 / 200 := by
      have : δ_d ^ 2 < (1 / 200 : ℝ) ^ 2 := by rw [hδsq]; dsimp [l6Delta]; norm_num
      nlinarith [hδpos]
    have hC3gt : 1 / 200 < (1 - (1 / 2 : ℝ)) ^ 2 /
        (2 * (1 - (1 / 2 : ℝ) ^ 2) * ((5 : ℝ) * 1 ^ 2 + 1) +
          2 * (1 + (1 / 2 : ℝ)) * ‖lti.B‖ * (5 : ℝ) * 1) := by
      rw [hBnorm]; dsimp [l6B]; norm_num
    have hC4lt :
        (2 * ‖lti.B‖ * (5 : ℝ) * 1 * 1 * (1 + (1 / 2 : ℝ)) +
          2 * (1 - (1 / 2 : ℝ) ^ 2) * ((5 : ℝ) * 1 ^ 2 + 2) * 1) / (1 - (1 / 2 : ℝ)) ^ 3 * δ_d <
        1 := by
      rw [hBnorm]
      have hc4 : (2 * l6B * (5 : ℝ) * 1 * 1 * (1 + (1 / 2 : ℝ)) +
          2 * (1 - (1 / 2 : ℝ) ^ 2) * ((5 : ℝ) * 1 ^ 2 + 2) * 1) / (1 - (1 / 2 : ℝ)) ^ 3 < 100 := by
        dsimp [l6B]; norm_num
      have hnn : 0 ≤ (2 * l6B * (5 : ℝ) * 1 * 1 * (1 + (1 / 2 : ℝ)) +
          2 * (1 - (1 / 2 : ℝ) ^ 2) * ((5 : ℝ) * 1 ^ 2 + 2) * 1) / (1 - (1 / 2 : ℝ)) ^ 3 := by
        dsimp [l6B]; norm_num
      nlinarith
    refine ⟨hδpos, hδlt.trans hC3gt, by linarith, ?_⟩
    let hist := cleanTrajADACHistory lti c l6W 100 5 15 (by decide) hM 1 l6UData l6XHatData
    let xSeq : ℕ → Fin 1 → ℝ := fun s ↦ (hist s).1 s
    let uSeq : ℕ → Fin 1 → ℝ := fun s ↦ (hist (s + 1)).2.1 s
    let wHatSeq : ℕ → Fin 1 → ℝ := fun s ↦ (hist (s + 1)).2.2.1 s
    have hPref := cleanTrajADACHistory_prefix lti c l6W 100 5 15 (by decide) hM 1 l6UData l6XHatData
    have hMsucc : ∀ s : ℕ, (hist (s + 1)).2.2.2 = l6M0 := fun s ↦ by
      dsimp only [hist]
      rw [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
      dsimp only
      let e := controllerVecEquiv 5 1 1
      let hproj := convexControllerImage_props hM
      rw [← metricProj_eq_hilbertProjection hproj.1 hproj.2.1 hproj.2.2]
      have hprojEq : ∀ z, e.symm (metricProj (e '' Mset) z) = l6M0 := fun z ↦ by
        obtain ⟨M', hM'in, hM'eq⟩ := metricProj_mem hproj.1 hproj.2.1 hproj.2.2 z
        rw [Set.mem_singleton_iff] at hM'in; subst hM'in
        rw [← hM'eq, LinearEquiv.symm_apply_apply]
      exact hprojEq _
    have hu0 : uSeq 0 0 = 0 := by
      simp [uSeq, hist, cleanTrajADACHistory_succ, cleanTrajADACStep_def, adacPolicyControl_def]
    have huSucc : ∀ s : ℕ, uSeq (s + 1) 0 = wHatSeq s 0 := fun s ↦ by
      have h1 : uSeq (s + 1) 0 = adacPolicyControl l6M0 (hist (s + 1)).2.2.1 (s + 1) 0 := by
        have hstep : uSeq (s + 1) =
          adacPolicyControl (hist (s + 1)).2.2.2 (hist (s + 1)).2.2.1 (s + 1) := by
          simp [uSeq, hist, cleanTrajADACHistory_succ, cleanTrajADACStep_def]
        rw [hstep, hMsucc s]
      rw [h1, adacPolicyControl_def, Finset.sum_apply, Finset.sum_eq_single (0 : Fin 5)]
      · simp only [l6M0, Fin.val_zero, ↓reduceIte, histVec_of_le _ (show 1 ≤ s + 1 by omega),
          Nat.add_sub_cancel, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, one_mul]
        rfl
      · intro i _ hi
        have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [l6M0, hi0]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hx0 : xSeq 0 0 = 0 := rfl
    have hxSucc : ∀ s : ℕ, xSeq (s + 1) 0 = l6B * uSeq s 0 + l6W s 0 := fun s ↦ by
      have hxEq : xSeq (s + 1) = lti.A *ᵥ (hist s).1 s + lti.B *ᵥ uSeq s + l6W s := by
        simp [xSeq, uSeq, hist, cleanTrajADACHistory_succ, cleanTrajADACStep_def]
      simpa [lti, dotProduct] using congr_fun hxEq 0
    have hwHatRec : ∀ s : ℕ,
        wHatSeq s 0 =
          l6W s 0 - l6Delta * histVec uSeq (s + 1) 4 0 -
            (l6Delta / l6B) * (histVec xSeq (s + 1) 4 0 - histVec wHatSeq s 4 0) := fun s ↦ by
      have hstep : wHatSeq s = accNoiseAlg 5 15 (by decide) l6UData l6XHatData
          (uStepWindow 5 (Function.update (hist s).2.1 s (uSeq s)) s)
          (histVec (Function.update (hist s).1 (s + 1) (xSeq (s + 1))) (s + 1) 4)
          (xSeq (s + 1)) (histVec (hist s).2.2.1 s 4) := by
        simp [wHatSeq, xSeq, uSeq, hist, cleanTrajADACHistory_succ, cleanTrajADACStep_def]
      have hUwin : uStepWindow 5 (Function.update (hist s).2.1 s (uSeq s)) s =
          uStepWindow 5 uSeq s := by
        ext k i; simp only [uStepWindow_def]
        split_ifs with hk
        · by_cases hle : 4 - k.1 ≤ s + 1
          · rw [histVec_of_le _ hle, histVec_of_le _ hle]
            rcases Nat.lt_or_eq_of_le (show s + 1 - (4 - k.1) ≤ s by omega) with hlt | heq
            · rw [Function.update_of_ne hlt.ne]; exact congr_fun (hPref.2.1 s _ hlt) i
            · rw [heq, Function.update_self]
          · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
        · rfl
      have hXwin : histVec (Function.update (hist s).1 (s + 1) (xSeq (s + 1))) (s + 1) 4 =
          histVec xSeq (s + 1) 4 := by
        by_cases hle : 4 ≤ s + 1
        · rw [histVec_of_le _ hle, histVec_of_le _ hle,
            Function.update_of_ne (by omega : s + 1 - 4 ≠ s + 1)]
          exact hPref.1 s _ (by omega)
        · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
      have hWwin : histVec (hist s).2.2.1 s 4 = histVec wHatSeq s 4 := by
        by_cases hle : 4 ≤ s
        · rw [histVec_of_le _ hle, histVec_of_le _ hle]; exact hPref.2.2 s _ (by omega)
        · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
      rw [hUwin, hXwin, hWwin] at hstep
      have h0 := congr_fun hstep 0
      rw [accNoiseAlg_def, Pi.sub_apply, mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_prod_type] at h0
      simp only [Fin.sum_univ_one, Fin.sum_univ_five, l6HankelPredictor_apply_inl,
        l6HankelPredictor_apply_inr, stackedPredictorInput_def, Sum.elim_inl, Sum.elim_inr,
        Function.uncurry_apply_pair, Pi.sub_apply] at h0
      have hv : (0 : Fin 5).1 = 0 ∧ (1 : Fin 5).1 = 1 ∧ (2 : Fin 5).1 = 2 ∧
          (3 : Fin 5).1 = 3 ∧ (4 : Fin 5).1 = 4 := by decide
      rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2] at h0
      norm_num at h0
      have hu0w : uStepWindow 5 uSeq s 0 0 = histVec uSeq (s + 1) 4 0 := by
        simp [uStepWindow_def]
      have hu3w : uStepWindow 5 uSeq s 3 0 = uSeq s 0 := by
        simp [uStepWindow_def]
      rw [hu0w, hu3w, hxSucc s] at h0; rw [histVec_succ xSeq s 3]; linarith
    have hw0 : wHatSeq 0 0 = 1 := by
      rw [hwHatRec 0]
      simp [l6W]
    have hu1 : uSeq 1 0 = 1 := by rw [huSucc 0, hw0]
    have hx1 : xSeq 1 0 = 1 := by rw [hxSucc 0, hu0]; simp [l6W]
    have hw1 : wHatSeq 1 0 = 0 := by
      rw [hwHatRec 1]
      simp [l6W]
    have hu2 : uSeq 2 0 = 0 := by rw [huSucc 1, hw1]
    have hx2 : xSeq 2 0 = l6B := by rw [hxSucc 1, hu1]; simp [l6W]
    have hw2 : wHatSeq 2 0 = 0 := by
      rw [hwHatRec 2]
      simp [l6W]
    have hu3 : uSeq 3 0 = 0 := by rw [huSucc 2, hw2]
    have hx3 : xSeq 3 0 = 0 := by rw [hxSucc 2, hu2]; simp [l6W]
    have hw3 : wHatSeq 3 0 = 0 := by
      rw [hwHatRec 3]
      simp [l6W, hu0, hx0]
    have hu4 : uSeq 4 0 = 0 := by rw [huSucc 3, hw3]
    have hx4 : xSeq 4 0 = 0 := by rw [hxSucc 3, hu3]; simp [l6W]
    have hw4 : wHatSeq 4 0 = -l6Delta := by
      rw [hwHatRec 4]
      simp [l6W, hu1, hx1, hw0]
    have hu5 : uSeq 5 0 = -l6Delta := by rw [huSucc 4, hw4]
    have hx5 : xSeq 5 0 = 0 := by rw [hxSucc 4, hu4]; simp [l6W]
    have hw8 : wHatSeq 8 0 = l6Delta ^ 2 - l6Delta ^ 2 / l6B := by
      rw [hwHatRec 8]
      simp only [l6W, OfNat.ofNat_ne_zero, ↓reduceIte, histVec_of_le _ (by decide : 4 ≤ 9),
        histVec_of_le _ (by decide : 4 ≤ 8)]
      rw [show 9 - 4 = 5 by rfl, show 8 - 4 = 4 by rfl, hu5, hx5, hw4]; ring
    have hacc8 : accDisturbance lti.A l6W 8 0 = 0 := by simp [accDisturbance_succ, lti, l6W]
    have herr8 : euclideanVecNorm (wHatSeq 8 - accDisturbance lti.A l6W 8) =
        |l6Delta ^ 2 - l6Delta ^ 2 / l6B| := by
      rw [euclideanVecNorm_fin1, Pi.sub_apply, hw8, hacc8, sub_zero]
    have hbig : (1 : ℝ) < |l6Delta ^ 2 - l6Delta ^ 2 / l6B| := by
      have hneg : l6Delta ^ 2 - l6Delta ^ 2 / l6B < -1 := by dsimp [l6Delta, l6B]; norm_num
      rw [abs_of_neg (by linarith)]; linarith
    exact hC4lt.trans (herr8 ▸ hbig)

end Lemma6Counterexample

/-! ### 3. Counterexample for Literal Lemma 7 (`\label{lemma: r1}`) -/

section Lemma7Counterexample

private noncomputable def l7Phi (s : ℝ) : ℝ := (Real.sqrt (1 + s ^ 2) + s) / 2

private lemma l7Phi_nonneg (s : ℝ) : 0 ≤ l7Phi s := by
  dsimp [l7Phi]
  have h1 : |s| ≤ Real.sqrt (1 + s ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  linarith [neg_le_abs s]

private lemma l7Phi_hasDerivAt (s : ℝ) :
    HasDerivAt l7Phi ((s / Real.sqrt (1 + s ^ 2) + 1) / 2) s := by
  have hpos : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add (1 : ℝ)
  have h2 := ((h1.sqrt hpos).add (hasDerivAt_id s)).div_const 2
  have hval : (2 * s / (2 * Real.sqrt (1 + s ^ 2)) + 1) / 2 =
      (s / Real.sqrt (1 + s ^ 2) + 1) / 2 := by
    field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 1 + s ^ 2)]
  rw [← hval]; exact h2

private lemma l7Phi_deriv_bounds (s : ℝ) :
    0 < (s / Real.sqrt (1 + s ^ 2) + 1) / 2 ∧ (s / Real.sqrt (1 + s ^ 2) + 1) / 2 < 1 := by
  have hpos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs : |s| < Real.sqrt (1 + s ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
  have hlt1 : s / Real.sqrt (1 + s ^ 2) < 1 := (div_lt_one hpos).mpr ((le_abs_self s).trans_lt habs)
  have hgt1 : -1 < s / Real.sqrt (1 + s ^ 2) := by
    rw [lt_div_iff₀ hpos]; linarith [neg_le_abs s, habs]
  exact ⟨by linarith, by linarith⟩

private lemma l7Phi_convexOn : ConvexOn ℝ Set.univ l7Phi := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, l7Phi]
  have hsqrt : Real.sqrt (1 + (a * x + b * y) ^ 2) ≤
      a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2) := by
    have hcs : 1 + x * y ≤ Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) := by
      have hsq : (1 + x * y) ^ 2 ≤ (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (x - y)]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (1 + x ^ 2)) (Real.sqrt_nonneg (1 + y ^ 2))]
    have hsq : 1 + (a * x + b * y) ^ 2 ≤
        (a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2)) ^ 2 := by
      have hx : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
      have hy : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
      have h2ab : 2 * a * b * (1 + x * y) ≤
          2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      calc 1 + (a * x + b * y) ^ 2
          = (a + b) ^ 2 + (a * x + b * y) ^ 2 := by rw [hab, one_pow]
        _ = a ^ 2 * (1 + x ^ 2) + b ^ 2 * (1 + y ^ 2) + 2 * a * b * (1 + x * y) := by ring
        _ ≤ a ^ 2 * (1 + x ^ 2) + b ^ 2 * (1 + y ^ 2) +
              2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) := by linarith
        _ = a ^ 2 * Real.sqrt (1 + x ^ 2) ^ 2 + b ^ 2 * Real.sqrt (1 + y ^ 2) ^ 2 +
              2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) := by rw [hx, hy]
        _ = (a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2)) ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  linarith

private noncomputable def l7Cost (t : ℕ) (u _ : Fin 1 → ℝ) : ℝ :=
  if Odd t then l7Phi (u 0) else l7Phi (-u 0)

private lemma l7Cost_isAdversarialConvexCost : IsAdversarialConvexCost l7Cost 1 := by
  let proj : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (Sum.inl 0)
  have hprojNorm : ‖proj‖ ≤ 1 :=
    proj.opNorm_le_bound zero_le_one fun z ↦ by
      simpa [proj, one_mul] using PiLp.norm_apply_le z (Sum.inl 0)
  have hcomp : ∀ (Lmap : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] ℝ), ‖Lmap‖ ≤ 1 →
      ConvexOn ℝ Set.univ (fun z ↦ l7Phi (Lmap z)) ∧
      Differentiable ℝ (fun z ↦ l7Phi (Lmap z)) ∧
      ∀ z, ‖fderiv ℝ (fun w ↦ l7Phi (Lmap w)) z‖ ≤ 1 := fun Lmap hL ↦ by
    refine ⟨l7Phi_convexOn.comp_linearMap Lmap.toLinearMap, fun z ↦
      ((l7Phi_hasDerivAt (Lmap z)).hasFDerivAt.comp z Lmap.hasFDerivAt).differentiableAt,
      fun z ↦ ?_⟩
    change ‖fderiv ℝ (l7Phi ∘ Lmap) z‖ ≤ 1
    rw [((l7Phi_hasDerivAt (Lmap z)).hasFDerivAt.comp z Lmap.hasFDerivAt).fderiv]
    have hbd := l7Phi_deriv_bounds (Lmap z)
    calc ‖(ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            ((Lmap z / Real.sqrt (1 + (Lmap z) ^ 2) + 1) / 2)).comp Lmap‖
        ≤ ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            ((Lmap z / Real.sqrt (1 + (Lmap z) ^ 2) + 1) / 2)‖ * ‖Lmap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := by
          refine mul_le_mul ?_ hL (norm_nonneg _) zero_le_one
          rw [ContinuousLinearMap.norm_smulRight_apply, norm_one, one_mul, Real.norm_eq_abs,
            abs_of_pos hbd.1]
          exact hbd.2.le
      _ = 1 := one_mul 1
  refine ⟨zero_lt_one, fun t u _ ↦ by dsimp [l7Cost]; split_ifs <;> exact l7Phi_nonneg _,
    fun t ↦ ?_⟩
  by_cases ht : Odd t
  · have hfn : (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        l7Cost t (fun j ↦ z.ofLp (Sum.inl j)) (fun i ↦ z.ofLp (Sum.inr i))) =
        fun z ↦ l7Phi (proj z) := by ext z; simp [l7Cost, ht, proj]
    rw [hfn]; exact hcomp proj hprojNorm
  · have hfn : (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        l7Cost t (fun j ↦ z.ofLp (Sum.inl j)) (fun i ↦ z.ofLp (Sum.inr i))) =
        fun z ↦ l7Phi ((-proj) z) := by ext z; simp [l7Cost, ht, proj]
    rw [hfn]; exact hcomp (-proj) (by rwa [norm_neg])

private abbrev l7L : ℕ := 160
private abbrev l7N : ℕ := 480
private abbrev l7T : ℕ := 2 ^ 220
private noncomputable def l7Eps : ℝ := 4 * (2 : ℝ) ^ 110
private def l7UData : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 162 then 1 else 0
private def l7XData : ℕ → Fin 1 → ℝ := controlTrajectory 0 !![1] 0 l7UData
private noncomputable def l7W : ℕ → Fin 1 → ℝ := fun _ _ ↦ l7Eps

private def l7Mset : Set (Fin l7L → Matrix (Fin 1) (Fin 1) ℝ) :=
  { M | M 0 0 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ ∀ i : Fin l7L, i ≠ 0 → M i = 0 }

private def l7Mat (a : ℝ) : Fin l7L → Matrix (Fin 1) (Fin 1) ℝ :=
  fun i ↦ if i = 0 then !![a] else 0

private lemma l7Mat_mem {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) : l7Mat a ∈ l7Mset :=
  ⟨by simp [l7Mat, ha], fun i hi ↦ by simp [l7Mat, hi]⟩

private lemma l7Mset_isConvexControllerSet : IsConvexControllerSet l7L l7Mset 1 := by
  refine ⟨⟨(0 : Fin l7L → Matrix (Fin 1) (Fin 1) ℝ), ⟨by norm_num, fun _ _ ↦ rfl⟩⟩, ?_, ?_,
    zero_lt_one, ?_⟩
  · have hcont : Continuous (fun M : Fin l7L → Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0 0) := by fun_prop
    have h1 : IsClosed { M : Fin l7L → Matrix (Fin 1) (Fin 1) ℝ | M 0 0 0 ∈ Set.Icc (-1 : ℝ) 1 } :=
      isClosed_Icc.preimage hcont
    have h2 : IsClosed { M : Fin l7L → Matrix (Fin 1) (Fin 1) ℝ | ∀ i : Fin l7L, i ≠ 0 →
      M i = 0 } := by
      rw [show { M : Fin l7L → Matrix (Fin 1) (Fin 1) ℝ | ∀ i : Fin l7L, i ≠ 0 → M i = 0 } =
          ⋂ i : { i : Fin l7L // i ≠ 0 }, { M | M i.1 = 0 } by ext M; simp]
      exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (continuous_apply i.1)
    exact h1.inter h2
  · intro M₁ hM₁ M₂ hM₂ a b ha hb hab
    refine ⟨?_, fun i hi ↦ by simp [hM₁.2 i hi, hM₂.2 i hi]⟩
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (convex_Icc (-1 : ℝ) 1) hM₁.1 hM₂.1 ha hb hab
  · intro M hM i
    by_cases hi : i = 0
    · subst hi
      have hmat : M 0 = !![M 0 0 0] := by ext r c; fin_cases r; fin_cases c; simp
      rw [hmat, l2_opNorm_scalar_mat, abs_le]; exact hM.1
    · rw [hM.2 i hi, norm_zero]; norm_num

private lemma l7_hilbertProj_eq_mat
    (hproj : ((controllerVecEquiv l7L 1 1) '' l7Mset).Nonempty ∧
      IsClosed ((controllerVecEquiv l7L 1 1) '' l7Mset) ∧
      Convex ℝ ((controllerVecEquiv l7L 1 1) '' l7Mset))
    (x : EuclideanSpace ℝ (Fin l7L × Fin 1 × Fin 1)) {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hvar : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (x.ofLp (0, 0, 0) - a) * (y - a) ≤ 0) :
    metricProj ((controllerVecEquiv l7L 1 1) '' l7Mset) x =
      controllerVecEquiv l7L 1 1 (l7Mat a) := by
  refine ((eq_metricProj_iff hproj.1 hproj.2.1 hproj.2.2).mpr
    ⟨⟨l7Mat a, l7Mat_mem ha, rfl⟩, fun y hy ↦ ?_⟩).symm
  obtain ⟨M, hMin, rfl⟩ := hy
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, WithLp.ofLp_sub, Pi.sub_apply,
    controllerVecEquiv_apply, Fintype.sum_prod_type, Fin.sum_univ_one]
  rw [Finset.sum_eq_single (0 : Fin l7L)]
  · have hmul := hvar (M 0 0 0) hMin.1
    simp only [l7Mat, ↓reduceIte, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    linarith
  · intro i _ hi; simp [l7Mat, hi, hMin.2 i hi]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma l7_horizonRegime : IsHorizonRegime 1 1 l7L l7N l7T := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · have hTcast : (l7T : ℝ) = (2 : ℝ) ^ (220 : ℕ) := by norm_cast
    rw [hTcast, Real.log_pow]
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    norm_num; linarith
  · have hpow : ((l7N : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) < ((l7T : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast (l7N : ℝ) 3, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (l7T : ℝ) 2, ← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow; exact hpow

private lemma l7_varrho_lt :
    ((1 + (1 / 2 : ℝ) ^ l7L) / 2) ^ ((1 : ℝ) / (l7L : ℝ)) < (640 : ℝ) / 641 := by
  have hbase_le : (1 + (1 / 2 : ℝ) ^ l7L) / 2 ≤ 3 / 4 := by
    have := (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by decide : 1 ≤ l7L)).trans (by norm_num : (1 / 2 : ℝ) ^ 1 ≤ 1 / 2)
    linarith
  have h1 : Real.exp ((1 : ℝ) / 4) < 4 / 3 := by
    have hexp1 : Real.exp 1 < 2.719 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h4 : (Real.exp ((1 : ℝ) / 4)) ^ 4 < (4 / 3 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) h4
  have hbern : (1 + (1 : ℝ) / 640) ^ l7L < 4 / 3 := by
    calc (1 + (1 : ℝ) / 640) ^ l7L
        ≤ (Real.exp ((1 : ℝ) / 640)) ^ l7L := by
          gcongr; rw [add_comm]; exact Real.add_one_le_exp _
      _ = Real.exp ((1 : ℝ) / 4) := by rw [← Real.exp_nat_mul]; norm_num
      _ < 4 / 3 := h1
  have hinv_lt : (1 + (1 / 2 : ℝ) ^ l7L) / 2 < ((1 + (1 : ℝ) / 640) ^ l7L)⁻¹ := by
    have hlt : (4 / 3 : ℝ)⁻¹ < ((1 + (1 : ℝ) / 640) ^ l7L)⁻¹ :=
      inv_strictAnti₀ (by positivity) hbern
    have h34 : (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
    linarith
  have hpow_lt : ((1 + (1 / 2 : ℝ) ^ l7L) / 2) < ((640 : ℝ) / 641) ^ l7L := by
    have h640 : ((640 : ℝ) / 641) ^ l7L = ((1 + (1 : ℝ) / 640) ^ l7L)⁻¹ := by
      rw [← inv_pow]; congr 1; norm_num
    rw [h640]; exact hinv_lt
  have hrpow := Real.rpow_lt_rpow (by positivity) hpow_lt
    (by positivity : (0 : ℝ) < (1 : ℝ) / (l7L : ℝ))
  have hrhs : (((640 : ℝ) / 641) ^ l7L) ^ ((1 : ℝ) / (l7L : ℝ)) = (640 : ℝ) / 641 := by
    rw [← Real.rpow_natCast ((640 : ℝ) / 641) l7L, ← Real.rpow_mul (by norm_num)]
    have hexp : (l7L : ℝ) * ((1 : ℝ) / (l7L : ℝ)) = 1 := by dsimp [l7L]; norm_num
    rw [hexp, Real.rpow_one]
  rwa [hrhs] at hrpow

private lemma l7_C6_lt :
    let ϱ : ℝ := ((1 + (1 / 2 : ℝ) ^ l7L) / 2) ^ ((1 : ℝ) / (l7L : ℝ))
    2 * (l7L : ℝ) * 1 * 1 *
      (((l7L : ℝ) * ϱ / (1 - ϱ) ^ 2) *
        (1 / (1 - (1 / 2 : ℝ)) +
          ((3 * ((l7N : ℝ) + (l7N : ℝ) * 1 / (1 - (1 / 2 : ℝ))) - (l7N : ℝ) + 1) *
            (8 * ((l7N : ℝ) + (l7N : ℝ) * 1 / (1 - (1 / 2 : ℝ))) ^ 3 -
              4 * ((l7N : ℝ) + (l7N : ℝ) * 1 / (1 - (1 / 2 : ℝ))) ^ 2 + 1) -
            ((l7N : ℝ) + (l7N : ℝ) * 1 / (1 - (1 / 2 : ℝ))))) *
        (5786 * l7Eps)) *
      (2 : ℝ) ^ 110 <
    ((l7T - 2 : ℕ) : ℝ) * (l7Eps / 2) := by
  intro ϱ
  have hϱ_pos : 0 < ϱ := by dsimp [ϱ]; positivity
  have hϱ_lt : ϱ < (640 : ℝ) / 641 := l7_varrho_lt
  have hϱ_frac : (l7L : ℝ) * ϱ / (1 - ϱ) ^ 2 < 7 * 10 ^ 7 := by
    have hsq : (1 / 641 : ℝ) ^ 2 < (1 - ϱ) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by decide)
    calc (l7L : ℝ) * ϱ / (1 - ϱ) ^ 2
        < 160 / (1 / 641 : ℝ) ^ 2 :=
          div_lt_div₀ (by dsimp [l7L]; norm_num; linarith) hsq.le (by norm_num) (by positivity)
      _ < 7 * 10 ^ 7 := by norm_num
  have hCH_val :
      1 / (1 - (1 / 2 : ℝ)) +
        ((3 * ((l7N : ℝ) + (l7N : ℝ) * 1 / (1 - (1 / 2 : ℝ))) - (l7N : ℝ) + 1) *
          (8 * ((l7N : ℝ) + (l7N : ℝ) * 1 / (1 - (1 / 2 : ℝ))) ^ 3 -
            4 * ((l7N : ℝ) + (l7N : ℝ) * 1 / (1 - (1 / 2 : ℝ))) ^ 2 + 1) -
          ((l7N : ℝ) + (l7N : ℝ) * 1 / (1 - (1 / 2 : ℝ)))) < 10 ^ 14 := by norm_num
  have hCH_pos :
      0 < 1 / (1 - (1 / 2 : ℝ)) +
        ((3 * ((l7N : ℝ) + (l7N : ℝ) * 1 / (1 - (1 / 2 : ℝ))) - (l7N : ℝ) + 1) *
          (8 * ((l7N : ℝ) + (l7N : ℝ) * 1 / (1 - (1 / 2 : ℝ))) ^ 3 -
            4 * ((l7N : ℝ) + (l7N : ℝ) * 1 / (1 - (1 / 2 : ℝ))) ^ 2 + 1) -
          ((l7N : ℝ) + (l7N : ℝ) * 1 / (1 - (1 / 2 : ℝ)))) := by norm_num
  have hfrac_pos : 0 < (l7L : ℝ) * ϱ / (1 - ϱ) ^ 2 := by
    have : 0 < 1 - ϱ := by linarith
    positivity
  have hprod := mul_lt_mul'' hϱ_frac hCH_val hfrac_pos.le hCH_pos.le
  have hEpsPos : 0 < l7Eps := by dsimp [l7Eps]; positivity
  have hscale : 0 < 2 * (l7L : ℝ) * 1 * 1 * (5786 * l7Eps) * (2 : ℝ) ^ 110 := by positivity
  have hmul := mul_lt_mul_of_pos_right hprod hscale
  have hcast : ((l7T - 2 : ℕ) : ℝ) = (2 : ℝ) ^ 220 - 2 := by
    rw [Nat.cast_sub (by norm_num : 2 ≤ 2 ^ 220)]; norm_num
  have hnum : 2 * (160 : ℝ) * 1 * 1 * ((7 * 10 ^ 7) * 10 ^ 14 * 5786) * (2 : ℝ) ^ 110 <
      ((2 : ℝ) ^ 220 - 2) / 2 := by norm_num
  rw [hcast]
  nlinarith [hEpsPos]

/-- Counterexample for literal Lemma 7 (`paper.tex:519-525`, `\label{lemma: r1}`):
even on an exact clean trajectory ($\hat{x}^d = x^d$, $\delta_d = 0$, $T_s = 0$, $T_2 = T$)
under all standing assumptions, omitting the OGD gradient-squared term from $C_6^{\mathrm{lit}}$
allows $R_1 > C_6^{\mathrm{lit}} \sqrt{T}$. -/
theorem exists_lemma_r1_literal_counterexample :
    ∃ (L N T : ℕ) (hL : 0 < L) (lti : LTIMatrices 1 1) (ρ ε D G : ℝ)
      (c : ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (w : ℕ → Fin 1 → ℝ)
      (Mset : Set (Fin L → Matrix (Fin 1) (Fin 1) ℝ))
      (hM : IsConvexControllerSet L Mset D)
      (uData : ℕ → Fin 1 → ℝ) (xData : ℕ → Fin 1 → ℝ)
      (MStar : Fin L → Matrix (Fin 1) (Fin 1) ℝ),
      IsControllableStable lti ρ ∧
      IsBoundedDisturbance w ε ∧
      IsAdversarialConvexCost c G ∧
      IsHorizonRegime 1 1 L N T ∧
      2 ≤ L ∧ 0 < T ∧ L + 2 * 1 ≤ N ∧
      (∑ s : Fin N, euclideanVecNorm (uData s.1) ^ 2 ≤ 1) ∧
      xData 0 = 0 ∧
      Matrix.IsCleanLTITrajectory lti.A lti.B N uData xData ∧
      Matrix.IsSeqPersistentlyExciting (L + 2 * 1) N uData ∧
      IsUnit (hankelStackedUI L N hL uData xData *
        (hankelStackedUI L N hL uData xData)ᵀ) ∧
      MStar ∈ Mset ∧
      let h := (N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ)
      let C_H_lit := (3 * h - (N : ℝ) + 1) * (8 * h ^ 3 - 4 * h ^ 2 + 1) - h
      let C_4_lit :=
        (2 * ‖lti.B‖ * (L : ℝ) * D * ε * (1 + ρ) +
          2 * (1 - ρ ^ 2) * ((L : ℝ) * D ^ 2 + 2) * ε) / (1 - ρ) ^ 3
      let ϱ := ((1 + ρ ^ L) / 2) ^ ((1 : ℝ) / (L : ℝ))
      let C_6_lit := 2 * (L : ℝ) * D * G *
        (((L : ℝ) * ϱ / (1 - ϱ) ^ 2) * (‖lti.B‖ / (1 - ρ) + C_H_lit) *
          (ε / (1 - ρ) + C_4_lit))
      let hist := cleanTrajADACHistory lti c w T L N hL hM G uData xData
      let uSeq : ℕ → Fin 1 → ℝ := fun t ↦ (hist (t + 1)).2.1 t
      let xSeq : ℕ → Fin 1 → ℝ := fun t ↦ (hist t).1 t
      let wHatSeq : ℕ → Fin 1 → ℝ := fun t ↦ (hist (t + 1)).2.2.1 t
      C_6_lit * Real.sqrt T <
        ∑ t ∈ Finset.range T,
          (c t (uSeq t) (xSeq t) -
            c t (adacPolicyControl MStar wHatSeq t)
              (lStepPolicyState (predictorH1 L N hL uData xData)
                (predictorH2 L N hL uData xData)
                (adacPolicyControl MStar wHatSeq) wHatSeq t)) := by
  let lti : LTIMatrices 1 1 := ⟨0, !![1]⟩
  have hab : IsControllableStable lti (1 / 2) := isControllableStable_zero_scalar one_ne_zero
  have hBnorm : ‖lti.B‖ = 1 := by
    change ‖(!![(1 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1
    rw [l2_opNorm_scalar_mat]; norm_num
  have hclean : Matrix.IsCleanLTITrajectory lti.A lti.B l7N l7UData l7XData :=
    Matrix.isCleanLTITrajectory_controlTrajectory 0 !![1] l7N 0 l7UData
  have hpe : Matrix.IsSeqPersistentlyExciting (l7L + 2 * 1) l7N l7UData :=
    isSeqPersistentlyExciting_impulse (by decide) (by decide)
  have hGramUnit : IsUnit (hankelStackedUI l7L l7N (by decide) l7UData l7XData *
      (hankelStackedUI l7L l7N (by decide) l7UData l7XData)ᵀ) :=
    isUnit_hankelStackedUI_mul_transpose hab (by decide) (by decide) hclean hpe
  have hw : IsBoundedDisturbance l7W l7Eps := by
    refine ⟨by dsimp [l7Eps]; positivity, fun _ ↦ ?_⟩
    rw [euclideanVecNorm_fin1]; dsimp [l7W, l7Eps]; rw [abs_of_pos (by positivity)]
  have hM : IsConvexControllerSet l7L l7Mset 1 := l7Mset_isConvexControllerSet
  have huSum : ∑ s : Fin l7N, euclideanVecNorm (l7UData s.1) ^ 2 ≤ 1 := by
    rw [Finset.sum_eq_single (⟨162, by decide⟩ : Fin l7N)]
    · rw [euclideanVecNorm_fin1]; simp [l7UData]
    · intro s _ hne; rw [euclideanVecNorm_fin1]
      have hs : s.1 ≠ 162 := fun h ↦ hne (Fin.ext h)
      simp [l7UData, hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨l7L, l7N, l7T, by decide, lti, 1 / 2, l7Eps, 1, 1, l7Cost, l7W, l7Mset, hM,
    l7UData, l7XData, 0, hab, hw, l7Cost_isAdversarialConvexCost, ?_,
    by decide, by positivity, by decide, huSum, rfl, hclean, hpe, hGramUnit,
    ⟨by norm_num, fun _ _ ↦ rfl⟩, ?_⟩
  · exact l7_horizonRegime
  · dsimp only
    let hist := cleanTrajADACHistory lti l7Cost l7W l7T l7L l7N (by decide) hM 1 l7UData l7XData
    let uSeq : ℕ → Fin 1 → ℝ := fun t ↦ (hist (t + 1)).2.1 t
    let xSeq : ℕ → Fin 1 → ℝ := fun t ↦ (hist t).1 t
    let wHatSeq : ℕ → Fin 1 → ℝ := fun t ↦ (hist (t + 1)).2.2.1 t
    let MSeq : ℕ → Fin l7L → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ (hist t).2.2.2
    -- Step 1: exact recovery wHatSeq t = ![l7Eps] from Stage 2 stability with δ_d = 0
    have hwHatEq : ∀ t : ℕ, wHatSeq t = l7W t := by
      have hstab := accDisturbance_est_error_and_state_bound (T := l7T) (c := l7Cost)
        (hM := hM) (G := 1) (uData := l7UData) (xData := l7XData) (xHatData := l7XData)
        hab.2 hw (by decide) (by decide) huSum rfl hclean hGramUnit
        (by simp) (by simp) (by
          simp only [sub_self, euclideanVecNorm_zero]
          rw [stage2ErrorConstantC3_def, stage2PinvBound_def]; positivity)
      intro t
      have ht := (hstab t).1
      simp only [sub_self, euclideanVecNorm_zero, mul_zero] at ht
      have hzero := le_antisymm ht (euclideanVecNorm_nonneg _)
      have heq : wHatSeq t = accDisturbance lti.A l7W t := by
        ext i; fin_cases i
        rwa [euclideanVecNorm_fin1, Pi.sub_apply, abs_eq_zero, sub_eq_zero] at hzero
      rw [heq]; cases t with
      | zero => simp [accDisturbance_zero]
      | succ s => simp [accDisturbance_succ, lti]
    have hPref := cleanTrajADACHistory_prefix lti l7Cost l7W l7T l7L l7N (by decide) hM 1
      l7UData l7XData
    have hSqrtT : Real.sqrt (l7T : ℝ) = (2 : ℝ) ^ 110 := by
      rw [show (l7T : ℝ) = ((2 : ℝ) ^ 110) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    have hStepVal : 2 * (l7L : ℝ) * 1 / (1 * Real.sqrt (l7T : ℝ)) * l7Eps = 1280 := by
      rw [hSqrtT]; dsimp [l7Eps]; ring
    -- Step 2: clean OGD step projection helper
    let e := controllerVecEquiv l7L 1 1
    let hproj := convexControllerImage_props hM
    let fSurr : ℕ → EuclideanSpace ℝ (Fin l7L × Fin 1 × Fin 1) → ℝ := fun t v ↦
      l7Cost t (adacPolicyControl (e.symm v) (hist (t + 1)).2.2.1 t)
        (piTrajAlg l7L l7N (by decide) l7UData l7XData (hist (t + 1)).2.2.1 (e.symm v) t)
    let gSurr : ℕ → EuclideanSpace ℝ (Fin l7L × Fin 1 × Fin 1) := fun t ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l7L × Fin 1 × Fin 1))).symm
        (fderiv ℝ (fSurr t) (e (MSeq t)))
    have hMstep : ∀ t : ℕ, MSeq (t + 1) =
        e.symm (metricProj (e '' l7Mset)
          (e (MSeq t) - (2 * (l7L : ℝ) * 1 / (1 * Real.sqrt (l7T : ℝ))) • gSurr t)) := by
      intro t
      rw [metricProj_eq_hilbertProjection hproj.1 hproj.2.1 hproj.2.2]
      rfl
    have hM1 : MSeq 1 = l7Mat 0 := by
      rw [hMstep 0]
      have hf0 : fSurr 0 = fun _ ↦ l7Phi 0 := by ext v; simp [fSurr, l7Cost, adacPolicyControl_def]
      have hg0 : gSurr 0 = 0 := by simp [gSurr, hf0]
      have he0 : e (MSeq 0) = 0 := by
        ext p; simp [e, MSeq, hist, cleanTrajADACHistory_zero]
      rw [hg0, he0, smul_zero, sub_zero,
        l7_hilbertProj_eq_mat hproj 0 (a := 0) (by norm_num) (fun _ _ ↦ by simp),
        LinearEquiv.symm_apply_apply]
    have hgrad0 : ∀ (t : ℕ), 1 ≤ t → ∀ (a : ℝ), MSeq t = l7Mat a →
        (gSurr t).ofLp (0, 0, 0) =
          if Odd t then
            ((a * l7Eps) / Real.sqrt (1 + (a * l7Eps) ^ 2) + 1) / 2 * l7Eps
          else
            -(((-(a * l7Eps)) / Real.sqrt (1 + (-(a * l7Eps)) ^ 2) + 1) / 2) * l7Eps := by
      intro t ht a hMt
      let wNext := (hist (t + 1)).2.2.1
      have hwNext_lt : ∀ s ≤ t, wNext s = l7W s := fun s hs ↦ by
        dsimp only [wNext]; rw [hPref.2.2 (t + 1) s (by omega)]; exact hwHatEq s
      let uLin : EuclideanSpace ℝ (Fin l7L × Fin 1 × Fin 1) →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ adacPolicyControl (e.symm v) wNext t 0
            map_add' := fun v₁ v₂ ↦ by
              simp [adacPolicyControl_def, e, controllerVecEquiv_symm_apply, mulVec, dotProduct,
                Finset.sum_apply, Finset.sum_add_distrib, add_mul]
            map_smul' := fun r v ↦ by
              simp [adacPolicyControl_def, e, controllerVecEquiv_symm_apply, mulVec, dotProduct,
                Finset.sum_apply, Finset.mul_sum, mul_assoc] }
      have huLin_val : uLin (e (MSeq t)) = a * l7Eps := by
        change adacPolicyControl (e.symm (e (MSeq t))) wNext t 0 = a * l7Eps
        rw [e.symm_apply_apply, hMt, adacPolicyControl_def, Finset.sum_apply,
          Finset.sum_eq_single (0 : Fin l7L)]
        · simp [l7Mat, histVec_of_le _ ht, hwNext_lt (t - 1) (by omega), l7W, dotProduct]
        · intro i _ hi; simp [l7Mat, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      let e0 : EuclideanSpace ℝ (Fin l7L × Fin 1 × Fin 1) :=
        WithLp.toLp 2 (fun p : Fin l7L × Fin 1 × Fin 1 ↦ if p = (0, 0, 0) then (1 : ℝ) else 0)
      have huLin_e0 : uLin e0 = l7Eps := by
        change adacPolicyControl (e.symm e0) wNext t 0 = l7Eps
        rw [adacPolicyControl_def, Finset.sum_apply, Finset.sum_eq_single (0 : Fin l7L)]
        · simp [histVec_of_le _ ht, hwNext_lt (t - 1) (by omega), mulVec, dotProduct,
            e, controllerVecEquiv_symm_apply, e0, l7W]
        · intro i _ hi
          simp [mulVec, dotProduct, e, controllerVecEquiv_symm_apply, e0, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcoord : (gSurr t).ofLp (0, 0, 0) = (fderiv ℝ (fSurr t) (e (MSeq t))) e0 := by
        have h1 : ⟪gSurr t, e0⟫_ℝ = (fderiv ℝ (fSurr t) (e (MSeq t))) e0 :=
          InnerProductSpace.toDual_symm_apply
        rw [← h1, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, e0]
        rw [Finset.sum_eq_single ((0 : Fin l7L), (0 : Fin 1), (0 : Fin 1))]
        · simp
        · intro p _ hp; simp [hp]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcoord]
      by_cases hodd : Odd t
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h)]
        have hfEq : fSurr t = l7Phi ∘ uLin := by ext v; simp [fSurr, l7Cost, hodd, uLin, wNext]
        rw [hfEq, ((l7Phi_hasDerivAt (uLin (e (MSeq t)))).hasFDerivAt.comp
          (e (MSeq t)) uLin.hasFDerivAt).fderiv]
        simp [huLin_val, huLin_e0, mul_comm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
        have hfEq : fSurr t = l7Phi ∘ (-uLin) := by ext v; simp [fSurr, l7Cost, hodd, uLin, wNext]
        rw [hfEq, ((l7Phi_hasDerivAt ((-uLin) (e (MSeq t)))).hasFDerivAt.comp
          (e (MSeq t)) (-uLin).hasFDerivAt).fderiv]
        simp [huLin_val, huLin_e0, mul_comm]
    -- Step 3: oscillation MSeq t = l7Mat (if Odd t then 1 else -1) for t ≥ 2
    have hM2 : MSeq 2 = l7Mat (-1) := by
      have hg1 := hgrad0 1 le_rfl 0 hM1
      simp only [odd_one, ↓reduceIte, zero_mul, zero_div, zero_add] at hg1
      rw [hMstep 1, l7_hilbertProj_eq_mat hproj _ (a := -1) (by norm_num),
        LinearEquiv.symm_apply_apply]
      intro y hy
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hM1, e, controllerVecEquiv_apply, l7Mat, ↓reduceIte, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, hg1]
      have hval : 0 - 2 * (l7L : ℝ) * 1 / (1 * Real.sqrt (l7T : ℝ)) * (1 / 2 * l7Eps) = -640 := by
        linarith [hStepVal]
      rw [hval]; nlinarith [hy.1]
    have hMosc : ∀ k : ℕ, MSeq (k + 2) = l7Mat (if Odd (k + 2) then 1 else -1) := by
      intro k
      induction k with
      | zero =>
        have hnot : ¬ Odd 2 := by decide
        simpa [hnot] using hM2
      | succ k ih =>
        let t := k + 2
        have hg := hgrad0 t (by omega) (if Odd t then 1 else -1) ih
        have hgeHalf : (1 / 2 : ℝ) ≤ (l7Eps / Real.sqrt (1 + l7Eps ^ 2) + 1) / 2 := by
          have : 0 ≤ l7Eps / Real.sqrt (1 + l7Eps ^ 2) := by dsimp [l7Eps]; positivity
          linarith
        have hmul640 : 640 ≤ 2 * (l7L : ℝ) * 1 / (1 * Real.sqrt (l7T : ℝ)) *
            ((l7Eps / Real.sqrt (1 + l7Eps ^ 2) + 1) / 2 * l7Eps) := by
          have hpos : 0 ≤ 2 * (l7L : ℝ) * 1 / (1 * Real.sqrt (l7T : ℝ)) * l7Eps := by
            rw [hStepVal]; norm_num
          calc (640 : ℝ) = (1 / 2) * (2 * (l7L : ℝ) * 1 / (1 * Real.sqrt (l7T : ℝ)) * l7Eps) := by
                rw [hStepVal]; norm_num
            _ ≤ ((l7Eps / Real.sqrt (1 + l7Eps ^ 2) + 1) / 2) *
                  (2 * (l7L : ℝ) * 1 / (1 * Real.sqrt (l7T : ℝ)) * l7Eps) :=
                mul_le_mul_of_nonneg_right hgeHalf hpos
            _ = _ := by ring
        rw [show k + 1 + 2 = t + 1 by omega, hMstep t]
        by_cases hodd : Odd t
        · have hne : ¬ Odd (t + 1) := by rwa [Nat.odd_add_one, not_not]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
            l7_hilbertProj_eq_mat hproj _ (a := -1) (by norm_num),
            LinearEquiv.symm_apply_apply]
          intro y hy
          have hodd' : Odd (k + 2) := hodd
          simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            t, ih, hodd', ↓reduceIte, e, controllerVecEquiv_apply, l7Mat, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero]
          simp only [hodd, ↓reduceIte, one_mul] at hg; rw [hg]; nlinarith [hy.1, hmul640]
        · have hodd1 : Odd (t + 1) := by rwa [Nat.odd_add_one]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd1 h),
            l7_hilbertProj_eq_mat hproj _ (a := 1) (by norm_num),
            LinearEquiv.symm_apply_apply]
          intro y hy
          have hnot' : ¬ Odd (k + 2) := hodd
          simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            t, ih, hnot', ↓reduceIte, e, controllerVecEquiv_apply, l7Mat, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero]
          simp only [hodd, ↓reduceIte, neg_mul, one_mul, neg_neg] at hg; rw [hg]
          nlinarith [hy.2, hmul640]
    -- Step 4: lower bound R₁ ≥ (T - 2) * (ε / 2)
    let M0 : Fin l7L → Matrix (Fin 1) (Fin 1) ℝ := 0
    have hR1_ge : ((l7T - 2 : ℕ) : ℝ) * (l7Eps / 2) ≤
        ∑ t ∈ Finset.range l7T,
          (l7Cost t (uSeq t) (xSeq t) -
            l7Cost t (adacPolicyControl M0 wHatSeq t)
              (lStepPolicyState (predictorH1 l7L l7N (by decide) l7UData l7XData)
                (predictorH2 l7L l7N (by decide) l7UData l7XData)
                (adacPolicyControl M0 wHatSeq) wHatSeq t)) := by
      have hterm0 : l7Cost 0 (uSeq 0) (xSeq 0) -
          l7Cost 0 (adacPolicyControl M0 wHatSeq 0)
            (lStepPolicyState (predictorH1 l7L l7N (by decide) l7UData l7XData)
              (predictorH2 l7L l7N (by decide) l7UData l7XData)
              (adacPolicyControl M0 wHatSeq) wHatSeq 0) = 0 := by
        have hu0 : uSeq 0 = 0 := by
          simp [uSeq, hist, cleanTrajADACHistory_succ, cleanTrajADACStep_def, adacPolicyControl_def]
        simp [l7Cost, hu0, adacPolicyControl_def]
      have hterm1 : l7Cost 1 (uSeq 1) (xSeq 1) -
          l7Cost 1 (adacPolicyControl M0 wHatSeq 1)
            (lStepPolicyState (predictorH1 l7L l7N (by decide) l7UData l7XData)
              (predictorH2 l7L l7N (by decide) l7UData l7XData)
              (adacPolicyControl M0 wHatSeq) wHatSeq 1) = 0 := by
        have hu1 : uSeq 1 = 0 := by
          have : uSeq 1 = adacPolicyControl (MSeq 1) (hist 1).2.2.1 1 := by
            simp [uSeq, MSeq, hist, cleanTrajADACHistory_succ, cleanTrajADACStep_def]
          rw [this, hM1, adacPolicyControl_def]; ext i; fin_cases i
          simp only [Finset.sum_apply, mulVec, dotProduct, Fin.sum_univ_one]
          exact Finset.sum_eq_zero fun c _ ↦ by
            dsimp [l7Mat]; split_ifs <;> simp
        simp [l7Cost, hu1, adacPolicyControl_def, M0]
      have hterm_ge : ∀ k : ℕ, l7Eps / 2 ≤
          l7Cost (k + 2) (uSeq (k + 2)) (xSeq (k + 2)) -
            l7Cost (k + 2) (adacPolicyControl M0 wHatSeq (k + 2))
              (lStepPolicyState (predictorH1 l7L l7N (by decide) l7UData l7XData)
                (predictorH2 l7L l7N (by decide) l7UData l7XData)
                (adacPolicyControl M0 wHatSeq) wHatSeq (k + 2)) := fun k ↦ by
        have huK : uSeq (k + 2) 0 = (if Odd (k + 2) then 1 else -1) * l7Eps := by
          have h1 : uSeq (k + 2) =
            adacPolicyControl (MSeq (k + 2)) (hist (k + 2)).2.2.1 (k + 2) := by
            simp [uSeq, MSeq, hist, cleanTrajADACHistory_succ, cleanTrajADACStep_def]
          rw [h1, hMosc k, adacPolicyControl_def, Finset.sum_apply,
            Finset.sum_eq_single (0 : Fin l7L)]
          · rw [show ((0 : Fin l7L) : ℕ) + 1 = 1 from rfl,
              histVec_of_le _ (show 1 ≤ k + 2 by omega), show k + 2 - 1 = k + 1 by omega,
              hPref.2.2 (k + 2) (k + 1) (Nat.lt_succ_self _)]
            change (l7Mat (if Odd (k + 2) then 1 else -1) 0 *ᵥ wHatSeq (k + 1)) 0 =
              (if Odd (k + 2) then 1 else -1) * l7Eps
            rw [hwHatEq (k + 1)]
            simp [l7Mat, l7W, mulVec, dotProduct]
          · intro i _ hi; simp [l7Mat, hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hcostK : l7Cost (k + 2) (uSeq (k + 2)) (xSeq (k + 2)) -
            l7Cost (k + 2) (adacPolicyControl M0 wHatSeq (k + 2))
              (lStepPolicyState (predictorH1 l7L l7N (by decide) l7UData l7XData)
                (predictorH2 l7L l7N (by decide) l7UData l7XData)
                (adacPolicyControl M0 wHatSeq) wHatSeq (k + 2)) = l7Phi l7Eps - l7Phi 0 := by
          have h0 : adacPolicyControl M0 wHatSeq (k + 2) 0 = 0 := by
            simp [adacPolicyControl_def, M0]
          dsimp [l7Cost]; by_cases hodd : Odd (k + 2) <;> simp [hodd, huK, h0]
        rw [hcostK]; dsimp [l7Phi]
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (1 + l7Eps ^ 2) :=
          Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
        have hsqrt0 : Real.sqrt (1 + (0 : ℝ) ^ 2) = 1 := by norm_num
        rw [hsqrt0]; linarith
      conv_rhs =>
        rw [show l7T = 2 + (l7T - 2) by norm_num, Finset.sum_range_add]
        arg 2; simp only [add_comm 2]
      have htwo :
          ∑ x ∈ Finset.range 2,
            (l7Cost x (uSeq x) (xSeq x) -
              l7Cost x (adacPolicyControl M0 wHatSeq x)
                (lStepPolicyState (predictorH1 l7L l7N (by decide) l7UData l7XData)
                  (predictorH2 l7L l7N (by decide) l7UData l7XData)
                  (adacPolicyControl M0 wHatSeq) wHatSeq x)) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, hterm0, hterm1, add_zero]
      rw [htwo, zero_add]
      calc ((l7T - 2 : ℕ) : ℝ) * (l7Eps / 2) = ∑ _k ∈ Finset.range (l7T - 2), (l7Eps / 2) := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hterm_ge k
    -- Step 5: upper bound C_6_lit * √T and conclude
    rw [hBnorm, hSqrtT]
    have hC4_val :
        l7Eps / (1 - (1 / 2 : ℝ)) +
          (2 * 1 * (l7L : ℝ) * 1 * l7Eps * (1 + (1 / 2 : ℝ)) +
            2 * (1 - (1 / 2 : ℝ) ^ 2) * ((l7L : ℝ) * 1 ^ 2 + 2) * l7Eps) /
            (1 - (1 / 2 : ℝ)) ^ 3 = 5786 * l7Eps := by ring
    rw [hC4_val]
    exact lt_of_lt_of_le l7_C6_lt hR1_ge

end Lemma7Counterexample

end Papers.arxiv_2308_08138
