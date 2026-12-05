module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v1), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_15350/README.md. -/

public import Papers.arxiv_2307_15350.ConstructiveEstimator

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Counterexamples for Constructive Theorem 1 (`τ ≠ 0` and `k ≥ 3`)

Formalization of genuine, non-degenerate SEM counterexamples for the verified Section 4.1
(`Theorem 1`, `\eqref{betaeqemp}`) statement discrepancies in Kennerberg and Wit (2023),
*Optimal worst-risk minimization in structural equation models with random coefficients*
(`arXiv:2307.15350v1`), together with shared discrete-measure SEM helper definitions used across
counterexamples (see also `Papers.arxiv_2307_15350.BisectionCounterexamples` for Section 4.2):

1. **Constructive Theorem 1 (`\eqref{betaeqemp}`) failure for `τ ≠ 0` (`k = 2, p = 2, τ = 1`)**:
   - `sem_constructive_thm1_tau_ne_zero_counterexample`: genuine SEM on `Fin 3 → Bool` with uniform
     probability measure `unifBool3`, `B = 2⁻¹ I_3 ≠ 0`, `I - B` invertible, independent-component
     noise and shifts satisfying `𝔼[ε_i A_i^⊤ | B] = 0`, positive-definite `G^i - G^O` and
     `(1 + τ) G^i - τ G^O`, where `worstRiskMinimizers = {![0, 10]}` (`f = 34401`) is missed by
     `constructiveCandidateSet`.
   - `open_ball_constructive_thm1_tau_ne_zero_counterexample`: open positive-Lebesgue-measure
     neighborhood around `(θ₀, θ₁, θ₂)` where `constructiveArgmin ≠ worstRiskMinimizersOfParam`
     everywhere, including regular pairs outside `pairFullNullSet 2`.
2. **Constructive Theorem 1 (`\eqref{betaeqemp}`) failure for `k ≥ 3` (`k = 3, p = 2, τ = 0`)**:
   - `sem_constructive_thm1_k_three_counterexample`: genuine SEM on `Fin 3 → Bool` with
     `worstRiskMinimizers = {![0, 0]}` (`f = 26`) missed by `constructiveCandidateSet`.
   - `open_ball_constructive_thm1_k_three_counterexample`: open positive-Lebesgue-measure
     neighborhood in `(Fin 4 × EnvParamIdx 2 → ℝ)` where `constructiveArgmin ≠
     worstRiskMinimizersOfParam` everywhere.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2307.15350v1`):
- Section 4.1 (`Theorem 1` `\label{optimalregthm}`, `\eqref{Bij}`, `\eqref{betaeqemp}`,
  lines 503–527): `sem_constructive_thm1_tau_ne_zero_counterexample`,
  `open_ball_constructive_thm1_tau_ne_zero_counterexample`,
  `sem_constructive_thm1_k_three_counterexample`,
  `open_ball_constructive_thm1_k_three_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Matrix Polynomial ProbabilityTheory
open scoped Topology ENNReal NNReal

section CounterexampleHelpers

/-- Uniform probability measure on `Fin 3 → Bool`. -/
@[expose] def unifBool3 : Measure (Fin 3 → Bool) :=
  (8⁻¹ : ℝ≥0∞) • ∑ ω : Fin 3 → Bool, Measure.dirac ω

/-- Unfolding equation for `unifBool3`. -/
lemma unifBool3_def :
    unifBool3 = (8⁻¹ : ℝ≥0∞) • ∑ ω : Fin 3 → Bool, Measure.dirac ω := rfl

/-- `unifBool3` is a probability measure on `Fin 3 → Bool`. -/
lemma isProbabilityMeasure_unifBool3 : IsProbabilityMeasure unifBool3 := by
  refine ⟨?_⟩
  simp only [unifBool3, smul_apply, sum_apply, measure_univ, smul_eq_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  have h8 : ((2 ^ 3 : ℕ) : ℝ≥0∞) = 8 := by norm_num
  rw [h8]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    (∑ ω : Fin 3 → Bool, f ω) =
      f ![true, true, true] + f ![true, true, false] +
      f ![true, false, true] + f ![true, false, false] +
      f ![false, true, true] + f ![false, true, false] +
      f ![false, false, true] + f ![false, false, false] := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun ω ↦ (ω 0, ω 1, ω 2)
      invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
      left_inv := fun ω ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun t ↦ f ![t.1, t.2.1, t.2.2]) (fun ω ↦ by
    congr 1; ext i; fin_cases i <;> rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- Bochner integral with respect to `unifBool3` as `8⁻¹` times the finite sum over
`Fin 3 → Bool`. -/
lemma integral_unifBool3 (f : (Fin 3 → Bool) → ℝ) :
    ∫ ω, f ω ∂unifBool3 = (8⁻¹ : ℝ) * ∑ ω : Fin 3 → Bool, f ω := by
  have := isProbabilityMeasure_unifBool3
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hs : unifBool3.real {ω} = 8⁻¹ := by
    rw [Measure.real_def, unifBool3, smul_apply, sum_apply]
    simp only [Measure.dirac_apply' _ (MeasurableSet.singleton ω), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ω (fun _ _ h ↦ by simp [h])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_ofNat, mul_one]
  rw [hs, smul_eq_mul]

/-- Signed Rademacher value `±1` associated to a Boolean outcome. -/
@[expose] def sgnBool (b : Bool) : ℝ := if b then 1 else -1

/-- Unfolding equation for `sgnBool`. -/
lemma sgnBool_def (b : Bool) : sgnBool b = if b then 1 else -1 := rfl

/-- First Rademacher coordinate `sgnBool (ω 0)` on `Fin 3 → Bool`. -/
@[expose] def bx0 (ω : Fin 3 → Bool) : ℝ := sgnBool (ω 0)

/-- Unfolding equation for `bx0`. -/
lemma bx0_def (ω : Fin 3 → Bool) : bx0 ω = sgnBool (ω 0) := rfl

/-- Second Rademacher coordinate `sgnBool (ω 1)` on `Fin 3 → Bool`. -/
@[expose] def bx1 (ω : Fin 3 → Bool) : ℝ := sgnBool (ω 1)

/-- Unfolding equation for `bx1`. -/
lemma bx1_def (ω : Fin 3 → Bool) : bx1 ω = sgnBool (ω 1) := rfl

/-- Third Rademacher coordinate `sgnBool (ω 2)` on `Fin 3 → Bool`. -/
@[expose] def bx2 (ω : Fin 3 → Bool) : ℝ := sgnBool (ω 2)

/-- Unfolding equation for `bx2`. -/
lemma bx2_def (ω : Fin 3 → Bool) : bx2 ω = sgnBool (ω 2) := rfl

/-- Pairwise Rademacher product `bx0 ω * bx1 ω` on `Fin 3 → Bool`. -/
@[expose] def bz1 (ω : Fin 3 → Bool) : ℝ := bx0 ω * bx1 ω

/-- Unfolding equation for `bz1`. -/
lemma bz1_def (ω : Fin 3 → Bool) : bz1 ω = bx0 ω * bx1 ω := rfl

/-- Pairwise Rademacher product `bx0 ω * bx2 ω` on `Fin 3 → Bool`. -/
@[expose] def bz2 (ω : Fin 3 → Bool) : ℝ := bx0 ω * bx2 ω

/-- Unfolding equation for `bz2`. -/
lemma bz2_def (ω : Fin 3 → Bool) : bz2 ω = bx0 ω * bx2 ω := rfl

private def bz3 (ω : Fin 3 → Bool) : ℝ := bx1 ω * bx2 ω

/-- Constant non-zero `(p + 1) × (p + 1)` transfer matrix `2⁻¹ I` on `Fin 3 → Bool`. -/
@[expose] def halfIdB (p : ℕ) (_ : Fin 3 → Bool) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (2⁻¹ : ℝ) • 1

/-- Unfolding equation for `halfIdB`. -/
lemma halfIdB_def (p : ℕ) (ω : Fin 3 → Bool) :
    halfIdB p ω = (2⁻¹ : ℝ) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) := rfl

/-- Transfer-matrix non-degeneracy, `I - halfIdB p` invertibility, and explicit inverse `2 • 1`.
-/
lemma halfIdB_ok (p : ℕ) :
    (∀ ω, halfIdB p ω ≠ 0 ∧ IsUnit (1 - halfIdB p ω).det) ∧
      ∀ ω : Fin 3 → Bool,
        (1 - halfIdB p ω)⁻¹ = (2 : ℝ) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) := by
  have hsub (ω : Fin 3 → Bool) :
      1 - halfIdB p ω = (2⁻¹ : ℝ) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [halfIdB, hij]; norm_num
  have hinv (ω : Fin 3 → Bool) :
      (1 - halfIdB p ω)⁻¹ = (2 : ℝ) • (1 : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hsub ω, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]; norm_num
  refine ⟨fun ω ↦ ⟨fun h0 ↦ ?_, ?_⟩, hinv⟩
  · have h00 := congrFun (congrFun h0 0) 0; norm_num [halfIdB] at h00
  · rw [hsub ω, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    exact Ne.isUnit (by positivity)

private lemma posDef_diagonal_of_pos {p : ℕ} (d : Fin p → ℝ) (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)) fun x hx ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rw [← mul_assoc, mul_comm (x j) (d j), mul_assoc, ← sq]
    exact mul_nonneg (hd j).le (sq_nonneg _)
  · rw [← mul_assoc, mul_comm (x i) (d i), mul_assoc, ← sq]
    exact mul_pos (hd i) (sq_pos_of_ne_zero hi)

private lemma not_mem_pairLagrangeCandidates_of_det_ne_zero (φ : PairParam 2) {β : Fin 2 → ℝ}
    (hdet_grad :
      let u₁ := symMatrixOf (pairLeft φ) *ᵥ β - crossVecOf (pairLeft φ)
      let u₂ := symMatrixOf (pairRight φ) *ᵥ β - crossVecOf (pairRight φ)
      u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0) :
    β ∉ pairLagrangeCandidates φ := by
  rintro ⟨lam, -, hdet, rfl_β⟩
  have hunit : IsUnit (affineCovMatrixAt φ lam) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit
  have hM : affineCovMatrixAt φ lam *ᵥ β = affineTargetVecAt φ lam := by
    rw [rfl_β, lagrangePoint_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  rw [affineCovMatrixAt_def, affineCovMatrix_def, affineTargetVecAt_def, affineTargetVec_def,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec] at hM
  let u₁ := symMatrixOf (pairLeft φ) *ᵥ β - crossVecOf (pairLeft φ)
  let u₂ := symMatrixOf (pairRight φ) *ᵥ β - crossVecOf (pairRight φ)
  have hcomb (i : Fin 2) : (1 - lam) * u₁ i + lam * u₂ i = 0 := by
    have hi := congrFun hM i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [u₁, u₂, Pi.sub_apply]; linarith
  have h0 := hcomb 0
  have h1 := hcomb 1
  have hmul1 : (1 - lam) * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) = 0 := by
    calc (1 - lam) * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0)
        = ((1 - lam) * u₁ 0) * u₂ 1 - ((1 - lam) * u₁ 1) * u₂ 0 := by ring
      _ = (-(lam * u₂ 0)) * u₂ 1 - (-(lam * u₂ 1)) * u₂ 0 := by
          rw [eq_neg_of_add_eq_zero_left h0, eq_neg_of_add_eq_zero_left h1]
      _ = 0 := by ring
  have hmul2 : lam * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) = 0 := by
    calc lam * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0)
        = u₁ 0 * (lam * u₂ 1) - u₁ 1 * (lam * u₂ 0) := by ring
      _ = u₁ 0 * (-((1 - lam) * u₁ 1)) - u₁ 1 * (-((1 - lam) * u₁ 0)) := by
          rw [eq_neg_of_add_eq_zero_right h0, eq_neg_of_add_eq_zero_right h1]
      _ = 0 := by ring
  apply hdet_grad
  change u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0
  calc u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0
      = (1 - lam) * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) + lam * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) := by ring
    _ = 0 := by rw [hmul1, hmul2, add_zero]

private lemma not_mem_inflexionSet_of_grad_ne_zero {k : ℕ} (τ : ℝ) (θ₀ : EnvParam 2)
    (θ : Fin k → EnvParam 2)
    (hpd : ∀ i : Fin k, (symMatrixOf (shiftedEnvParam τ θ₀ (θ i))).PosDef)
    {β : Fin 2 → ℝ}
    (hgrad : ∀ i : Fin k,
      symMatrixOf (shiftedEnvParam τ θ₀ (θ i)) *ᵥ β -
        crossVecOf (shiftedEnvParam τ θ₀ (θ i)) ≠ 0) :
    β ∉ inflexionSet τ θ₀ θ := by
  rintro ⟨i, hi⟩
  dsimp only at hi
  apply hgrad i
  have hunit : IsUnit (symMatrixOf (shiftedEnvParam τ θ₀ (θ i))) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (hpd i).det_pos.ne'.isUnit
  have hmul : symMatrixOf (shiftedEnvParam τ θ₀ (θ i)) *ᵥ β =
      crossVecOf (shiftedEnvParam τ θ₀ (θ i)) := by
    rw [← hi, inflexionPoint_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  exact sub_eq_zero.mpr hmul

/-- Conditional expectation of any zero-mean function on `Fin 3 → Bool` given `sigmaMatrix
(halfIdB p)` vanishes `unifBool3`-a.e. -/
lemma condExp_bot_unifBool3 (p : ℕ) (g : (Fin 3 → Bool) → ℝ)
    (hg : ∫ ω, g ω ∂unifBool3 = 0) :
    unifBool3[g | sigmaMatrix (halfIdB p)] =ᵐ[unifBool3] 0 := by
  have := isProbabilityMeasure_unifBool3
  have hmB : sigmaMatrix (halfIdB p) = ⊥ := by
    rw [sigmaMatrix_def]; exact MeasurableSpace.comap_const _
  exact Eventually.of_forall fun ω ↦ by rw [hmB, condExp_bot]; simp [hg]

private lemma worstRiskSup_unifBool3_eq {p k : ℕ} (hk : 0 < k) (τ : ℝ)
    {Y₀ : (Fin 3 → Bool) → ℝ} {X₀ : (Fin 3 → Bool) → Fin p → ℝ}
    {Y_env : Fin k → (Fin 3 → Bool) → ℝ} {X_env : Fin k → (Fin 3 → Bool) → Fin p → ℝ}
    {θ₀ : EnvParam p} {θ : Fin k → EnvParam p}
    (h0 : popEnvParam unifBool3 X₀ Y₀ = θ₀)
    (hi : (fun i ↦ popEnvParam unifBool3 (X_env i) (Y_env i)) = θ) (β : Fin p → ℝ) :
    worstRiskSup τ (predRisk unifBool3 Y₀ X₀)
      (fun i ↦ predRisk unifBool3 (Y_env i) (X_env i)) hk β =
      worstRiskSupOfParam τ θ₀ θ hk β := by
  have := isProbabilityMeasure_unifBool3
  have hY₀ : MemLp Y₀ 2 unifBool3 := MemLp.of_discrete
  have hX₀ : ∀ j, MemLp (fun ω ↦ X₀ ω j) 2 unifBool3 := fun _ ↦ MemLp.of_discrete
  have hY : ∀ i, MemLp (Y_env i) 2 unifBool3 := fun _ ↦ MemLp.of_discrete
  have hX : ∀ i j, MemLp (fun ω ↦ X_env i ω j) 2 unifBool3 := fun _ _ ↦ MemLp.of_discrete
  simp only [worstRiskSupOfParam_def, worstRiskSup_def, ← h0, ← hi,
    predRisk_eq_quadFormOfEnvParam hY₀ hX₀,
    fun i ↦ predRisk_eq_quadFormOfEnvParam (hY i) (hX i)]

private lemma euclidDist_lt_imp_ball {p : ℕ} {β₀ : Fin p → ℝ} {δ : ℝ} (hδ : 0 < δ)
    {β : Fin p → ℝ} (hβ : euclidDist β β₀ < δ) : β ∈ Metric.ball β₀ δ := by
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro i
  have hi : |β i - β₀ i| ≤ euclidDist β β₀ := by
    rw [euclidDist_eq_sqrt, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (β j - β₀ j)) (Finset.mem_univ i))
  rw [Real.dist_eq]; exact hi.trans_lt hβ

end CounterexampleHelpers

/-! ### Constructive Theorem 1 Counterexamples (`τ ≠ 0` and `k ≥ 3`) -/

section ConstructiveTheorem1Counterexamples

/-- Transfer matrix `2⁻¹ I_3` used for Constructive Theorem 1 counterexamples. -/
def tauNeZeroB (_ : Fin 3 → Bool) : Matrix (Fin 3) (Fin 3) ℝ := (2⁻¹ : ℝ) • 1

/-- Observational noise vector for the `τ ≠ 0` Constructive Theorem 1 counterexample. -/
def tauNeZeroEps (ω : Fin 3 → Bool) : Fin 3 → ℝ :=
  (2⁻¹ : ℝ) • ![190 * bx2 ω + bx0 ω, bx1 ω, bx2 ω]

private def tauNeZeroA1 (ω : Fin 3 → Bool) : Fin 3 → ℝ :=
  (2⁻¹ : ℝ) • ![-10 * bz1 ω, bz1 ω, 3 * bz2 ω]

private def tauNeZeroA2 (ω : Fin 3 → Bool) : Fin 3 → ℝ :=
  (2⁻¹ : ℝ) • ![-10 * bz1 ω - 32 * bz2 ω + 24 * bz3 ω, -2 * bz1 ω, -5 * bz2 ω]

/-- Shift vectors for the two interventional environments in the `τ ≠ 0` counterexample. -/
noncomputable def tauNeZeroA : Fin 2 → (Fin 3 → Bool) → Fin 3 → ℝ :=
  ![tauNeZeroA1, tauNeZeroA2]

private lemma tauNeZero_moments :
    let X₀ := semCovariate (semSolution tauNeZeroB tauNeZeroEps 0)
    let Y₀ := semTarget (semSolution tauNeZeroB tauNeZeroEps 0)
    let X₁ := semCovariate (semSolution tauNeZeroB tauNeZeroEps tauNeZeroA1)
    let Y₁ := semTarget (semSolution tauNeZeroB tauNeZeroEps tauNeZeroA1)
    let X₂ := semCovariate (semSolution tauNeZeroB tauNeZeroEps tauNeZeroA2)
    let Y₂ := semTarget (semSolution tauNeZeroB tauNeZeroEps tauNeZeroA2)
    (covSecondMoment unifBool3 X₀ = Matrix.diagonal ![1, 1] ∧
      crossMoment unifBool3 X₀ Y₀ = ![0, 190] ∧
      ∫ ω, Y₀ ω ^ 2 ∂unifBool3 = 36101) ∧
    (covSecondMoment unifBool3 X₁ = Matrix.diagonal ![2, 10] ∧
      crossMoment unifBool3 X₁ Y₁ = ![-10, 190] ∧
      ∫ ω, Y₁ ω ^ 2 ∂unifBool3 = 36201) ∧
    (covSecondMoment unifBool3 X₂ = Matrix.diagonal ![5, 26] ∧
      crossMoment unifBool3 X₂ Y₂ = ![20, 350] ∧
      ∫ ω, Y₂ ω ^ 2 ∂unifBool3 = 37801) := by
  have hinv := (halfIdB_ok 2).2
  have hsol (A : (Fin 3 → Bool) → Fin 3 → ℝ) (v : (Fin 3 → Bool) → Fin 3 → ℝ)
      (hA : ∀ ω, A ω = (2⁻¹ : ℝ) • v ω) (ω : Fin 3 → Bool) :
      semSolution tauNeZeroB tauNeZeroEps A ω =
        ![190 * bx2 ω + bx0 ω, bx1 ω, bx2 ω] + v ω := by
    rw [semSolution_def, show tauNeZeroB = halfIdB 2 from rfl, hinv ω, tauNeZeroEps, hA ω,
      ← smul_add, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    norm_num
  have h0 (ω : Fin 3 → Bool) :
      semSolution tauNeZeroB tauNeZeroEps 0 ω = ![190 * bx2 ω + bx0 ω, bx1 ω, bx2 ω] := by
    simpa only [Pi.zero_apply, add_zero] using hsol 0 0 (fun _ ↦ by simp) ω
  have h1 (ω) := hsol tauNeZeroA1 (fun ω ↦ ![-10 * bz1 ω, bz1 ω, 3 * bz2 ω]) (fun _ ↦ rfl) ω
  have h2 (ω) := hsol tauNeZeroA2
    (fun ω ↦ ![-10 * bz1 ω - 32 * bz2 ω + 24 * bz3 ω, -2 * bz1 ω, -5 * bz2 ω]) (fun _ ↦ rfl) ω
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · ext i j; rw [covSecondMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, h0]
    fin_cases i <;> fin_cases j <;> norm_num [bx1, bx2, sgnBool]
  · ext i; rw [crossMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, semTarget_apply, h0]
    fin_cases i <;> norm_num [bx0, bx1, bx2, sgnBool]
  · rw [integral_unifBool3, sum_fin3_bool]
    simp only [semTarget_apply, h0]
    norm_num [bx0, bx2, sgnBool]
  · ext i j; rw [covSecondMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, h1]
    fin_cases i <;> fin_cases j <;> norm_num [bx0, bx1, bx2, bz1, bz2, sgnBool]
  · ext i; rw [crossMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, semTarget_apply, h1]
    fin_cases i <;> norm_num [bx0, bx1, bx2, bz1, bz2, sgnBool]
  · rw [integral_unifBool3, sum_fin3_bool]
    simp only [semTarget_apply, h1]
    norm_num [bx0, bx1, bx2, bz1, bz2, sgnBool]
  · ext i j; rw [covSecondMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, h2]
    fin_cases i <;> fin_cases j <;> norm_num [bx0, bx1, bx2, bz1, bz2, bz3, sgnBool]
  · ext i; rw [crossMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, semTarget_apply, h2]
    fin_cases i <;> norm_num [bx0, bx1, bx2, bz1, bz2, bz3, sgnBool]
  · rw [integral_unifBool3, sum_fin3_bool]
    simp only [semTarget_apply, h2]
    norm_num [bx0, bx1, bx2, bz1, bz2, bz3, sgnBool]

/-- Population parameter vector for the observational environment in the `τ ≠ 0`
counterexample. -/
def tauNeZeroTheta0 : EnvParam 2 :=
  envParamOf (Matrix.diagonal ![1, 1]) ![0, 190] 36101

/-- Population parameter vectors for the shifted environments in the `τ ≠ 0` counterexample. -/
def tauNeZeroTheta : Fin 2 → EnvParam 2 :=
  ![envParamOf (Matrix.diagonal ![2, 10]) ![-10, 190] 36201,
    envParamOf (Matrix.diagonal ![5, 26]) ![20, 350] 37801]

private lemma tauNeZero_pop_eq :
    let X₀ := semCovariate (semSolution tauNeZeroB tauNeZeroEps 0)
    let Y₀ := semTarget (semSolution tauNeZeroB tauNeZeroEps 0)
    let X_env := fun i : Fin 2 ↦ semCovariate (semSolution tauNeZeroB tauNeZeroEps (tauNeZeroA i))
    let Y_env := fun i : Fin 2 ↦ semTarget (semSolution tauNeZeroB tauNeZeroEps (tauNeZeroA i))
    popEnvParam unifBool3 X₀ Y₀ = tauNeZeroTheta0 ∧
      (fun i : Fin 2 ↦ popEnvParam unifBool3 (X_env i) (Y_env i)) = tauNeZeroTheta := by
  have hm := tauNeZero_moments
  refine ⟨?_, ?_⟩
  · rw [popEnvParam_def, hm.1.1, hm.1.2.1, hm.1.2.2]; rfl
  · ext i idx
    fin_cases i
    · change popEnvParam unifBool3
        (semCovariate (semSolution tauNeZeroB tauNeZeroEps tauNeZeroA1))
        (semTarget (semSolution tauNeZeroB tauNeZeroEps tauNeZeroA1)) idx =
        tauNeZeroTheta 0 idx
      rw [popEnvParam_def, hm.2.1.1, hm.2.1.2.1, hm.2.1.2.2]; rfl
    · change popEnvParam unifBool3
        (semCovariate (semSolution tauNeZeroB tauNeZeroEps tauNeZeroA2))
        (semTarget (semSolution tauNeZeroB tauNeZeroEps tauNeZeroA2)) idx =
        tauNeZeroTheta 1 idx
      rw [popEnvParam_def, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]; rfl

private lemma tauNeZero_shifted_eval (β : Fin 2 → ℝ) :
    quadFormOfEnvParam (shiftedEnvParam 1 tauNeZeroTheta0 (tauNeZeroTheta 0)) β =
      34401 + 3 * β 0 ^ 2 + 40 * β 0 + 19 * (β 1 - 10) ^ 2 ∧
    quadFormOfEnvParam (shiftedEnvParam 1 tauNeZeroTheta0 (tauNeZeroTheta 1)) β =
      34401 + 9 * β 0 ^ 2 - 80 * β 0 + 51 * (β 1 - 10) ^ 2 := by
  constructor <;>
  · rw [quadFormOfEnvParam_def, symMatrixOf_shiftedEnvParam, crossVecOf_shiftedEnvParam,
      targetSqOf_shiftedEnvParam]
    dsimp only [tauNeZeroTheta0, tauNeZeroTheta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
      symMatrixOf_envParamOf (Matrix.isSymm_diagonal _), crossVecOf_envParamOf,
      crossVecOf_envParamOf, targetSqOf_envParamOf, targetSqOf_envParamOf]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring

private lemma tauNeZero_sup_and_minimizers :
    worstRiskSupOfParam 1 tauNeZeroTheta0 tauNeZeroTheta (by omega) ![0, 10] = 34401 ∧
      worstRiskMinimizersOfParam 1 tauNeZeroTheta0 tauNeZeroTheta (by omega) = {![0, 10]} ∧
      ∀ i : Fin 2, (symMatrixOf (shiftedEnvParam 1 tauNeZeroTheta0 (tauNeZeroTheta i))).PosDef := by
  have hsup_eq (β : Fin 2 → ℝ) :
      worstRiskSupOfParam 1 tauNeZeroTheta0 tauNeZeroTheta (by omega) β =
        max (34401 + 3 * β 0 ^ 2 + 40 * β 0 + 19 * (β 1 - 10) ^ 2)
            (34401 + 9 * β 0 ^ 2 - 80 * β 0 + 51 * (β 1 - 10) ^ 2) := by
    rw [worstRiskSupOfParam_eq_sup (by norm_num : (0 : ℝ) ≤ 1 + 1)]
    have h01 := tauNeZero_shifted_eval β
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> [exact h01.1 ▸ le_max_left _ _; exact h01.2 ▸ le_max_right _ _]
    · exact max_le
        (h01.1 ▸ Finset.le_sup'
          (fun i ↦ quadFormOfEnvParam (shiftedEnvParam 1 tauNeZeroTheta0 (tauNeZeroTheta i)) β)
          (Finset.mem_univ (0 : Fin 2)))
        (h01.2 ▸ Finset.le_sup'
          (fun i ↦ quadFormOfEnvParam (shiftedEnvParam 1 tauNeZeroTheta0 (tauNeZeroTheta i)) β)
          (Finset.mem_univ (1 : Fin 2)))
  have hval : worstRiskSupOfParam 1 tauNeZeroTheta0 tauNeZeroTheta (by omega) ![0, 10] = 34401 := by
    rw [hsup_eq]; norm_num
  have hmin : worstRiskMinimizersOfParam 1 tauNeZeroTheta0 tauNeZeroTheta (by omega) =
      {![0, 10]} := by
    ext β
    rw [mem_worstRiskMinimizersOfParam_iff, Set.mem_singleton_iff]
    constructor
    · intro hβ
      have hle := hβ ![0, 10]
      rw [hsup_eq β, hval] at hle
      have hb0 : β 0 = 0 := by
        rcases le_or_gt 0 (β 0) with hpos | hneg
        · have h1 := (le_max_left _ _).trans hle
          nlinarith [sq_nonneg (β 1 - 10), sq_nonneg (β 0)]
        · have h2 := (le_max_right _ _).trans hle
          nlinarith [sq_nonneg (β 1 - 10), sq_nonneg (β 0)]
      have hb1 : β 1 = 10 := by
        have h1 := (le_max_left _ _).trans hle
        rw [hb0] at h1
        nlinarith [sq_nonneg (β 1 - 10)]
      ext i; fin_cases i <;> [exact hb0; exact hb1]
    · rintro rfl β'
      rw [hval, hsup_eq β']
      rcases le_or_gt 0 (β' 0) with hpos | hneg
      · exact le_max_of_le_left (by nlinarith [sq_nonneg (β' 0), sq_nonneg (β' 1 - 10)])
      · exact le_max_of_le_right (by nlinarith [sq_nonneg (β' 0), sq_nonneg (β' 1 - 10)])
  have ht0_eq : tauNeZeroTheta 0 = envParamOf (Matrix.diagonal ![2, 10]) ![-10, 190] 36201 := rfl
  have ht1_eq : tauNeZeroTheta 1 = envParamOf (Matrix.diagonal ![5, 26]) ![20, 350] 37801 := rfl
  refine ⟨hval, hmin, fun i ↦ ?_⟩
  fin_cases i
  · have hm' : symMatrixOf (shiftedEnvParam 1 tauNeZeroTheta0 (tauNeZeroTheta 0)) =
        Matrix.diagonal ![3, 19] := by
      rw [symMatrixOf_shiftedEnvParam, tauNeZeroTheta0, ht0_eq,
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _)]
      ext a b; fin_cases a <;> fin_cases b <;> norm_num
    dsimp; rw [hm']; exact posDef_diagonal_of_pos ![3, 19] fun j ↦ by fin_cases j <;> norm_num
  · have hm' : symMatrixOf (shiftedEnvParam 1 tauNeZeroTheta0 (tauNeZeroTheta 1)) =
        Matrix.diagonal ![9, 51] := by
      rw [symMatrixOf_shiftedEnvParam, tauNeZeroTheta0, ht1_eq,
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _)]
      ext a b; fin_cases a <;> fin_cases b <;> norm_num
    dsimp; rw [hm']; exact posDef_diagonal_of_pos ![9, 51] fun j ↦ by fin_cases j <;> norm_num

/-- **Counterexample to Constructive Theorem 1 (`\eqref{betaeqemp}`) for `τ ≠ 0` (`k = 2, τ = 1,
p = 2`)**: on a genuine SEM over `Fin 3 → Bool` with `B ≠ 0`, `I - B` invertible,
`𝔼[ε A_i^⊤ | B] = 0`, positive-definite `G^i - G^O` and `2 G^i - G^O`, the worst-risk objective
has the unique global minimizer `β* = ![0, 10]` (value `34401`), yet `![0, 10]` does not belong to
`constructiveCandidateSet 1 θ₀ θ`, so `constructiveArgmin ≠ worstRiskMinimizers`. -/
theorem sem_constructive_thm1_tau_ne_zero_counterexample :
    let X₀ := semCovariate (semSolution tauNeZeroB tauNeZeroEps 0)
    let Y₀ := semTarget (semSolution tauNeZeroB tauNeZeroEps 0)
    let X_env := fun i : Fin 2 ↦ semCovariate (semSolution tauNeZeroB tauNeZeroEps (tauNeZeroA i))
    let Y_env := fun i : Fin 2 ↦ semTarget (semSolution tauNeZeroB tauNeZeroEps (tauNeZeroA i))
    let R₀ := predRisk unifBool3 Y₀ X₀
    let R := fun i : Fin 2 ↦ predRisk unifBool3 (Y_env i) (X_env i)
    let β_star : Fin 2 → ℝ := ![0, 10]
    IsProbabilityMeasure unifBool3 ∧
      (∀ ω, tauNeZeroB ω ≠ 0 ∧ IsUnit (1 - tauNeZeroB ω).det) ∧
      (∀ i r s, unifBool3[fun ω ↦ tauNeZeroEps ω r * tauNeZeroA i ω s |
        sigmaMatrix tauNeZeroB] =ᵐ[unifBool3] 0) ∧
      (∀ i : Fin 2, (covSecondMoment unifBool3 (X_env i) -
        covSecondMoment unifBool3 X₀).PosDef) ∧
      worstRiskMinimizers 1 R₀ R (by omega) = {β_star} ∧
      worstRiskSup 1 R₀ R (by omega) β_star = 34401 ∧
      β_star ∉ constructiveCandidateSet 1 tauNeZeroTheta0 tauNeZeroTheta (by omega) ∧
      constructiveArgmin 1 tauNeZeroTheta0 tauNeZeroTheta (by omega) ≠
        worstRiskMinimizersOfParam 1 tauNeZeroTheta0 tauNeZeroTheta (by omega) := by
  intro X₀ Y₀ X_env Y_env R₀ R β_star
  have := isProbabilityMeasure_unifBool3
  have hm := tauNeZero_moments
  have hpop := tauNeZero_pop_eq
  obtain ⟨hval_param, hmin_set, hpd_sh⟩ := tauNeZero_sup_and_minimizers
  have hce (i : Fin 2) (r s : Fin 3) :
      unifBool3[fun ω ↦ tauNeZeroEps ω r * tauNeZeroA i ω s | sigmaMatrix tauNeZeroB] =ᵐ[unifBool3]
        0 := by
    refine condExp_bot_unifBool3 2 _ ?_
    rw [integral_unifBool3, sum_fin3_bool]
    fin_cases i <;> fin_cases r <;> fin_cases s <;>
      norm_num [tauNeZeroEps, tauNeZeroA, tauNeZeroA1, tauNeZeroA2,
        bx0, bx1, bx2, bz1, bz2, bz3, sgnBool]
  have hdiff_pd (i : Fin 2) :
      (covSecondMoment unifBool3 (X_env i) - covSecondMoment unifBool3 X₀).PosDef := by
    fin_cases i
    · change (covSecondMoment unifBool3 (X_env 0) - covSecondMoment unifBool3 X₀).PosDef
      have hmat : covSecondMoment unifBool3 (X_env 0) - covSecondMoment unifBool3 X₀ =
          Matrix.diagonal ![1, 9] := by
        dsimp [X_env, X₀, tauNeZeroA]; rw [hm.2.1.1, hm.1.1]
        ext a b; fin_cases a <;> fin_cases b <;> norm_num
      rw [hmat]; exact posDef_diagonal_of_pos ![1, 9] fun j ↦ by fin_cases j <;> norm_num
    · change (covSecondMoment unifBool3 (X_env 1) - covSecondMoment unifBool3 X₀).PosDef
      have hmat : covSecondMoment unifBool3 (X_env 1) - covSecondMoment unifBool3 X₀ =
          Matrix.diagonal ![4, 25] := by
        dsimp [X_env, X₀, tauNeZeroA]; rw [hm.2.2.1, hm.1.1]
        ext a b; fin_cases a <;> fin_cases b <;> norm_num
      rw [hmat]; exact posDef_diagonal_of_pos ![4, 25] fun j ↦ by fin_cases j <;> norm_num
  have hwr_eq := worstRiskSup_unifBool3_eq (by omega) 1 hpop.1 hpop.2
  have hval_star : worstRiskSup 1 R₀ R (by omega) β_star = 34401 := by
    dsimp [R₀, R]; rw [hwr_eq]; exact hval_param
  have hwr_set : worstRiskMinimizers 1 R₀ R (by omega) = {β_star} := by
    rw [← hmin_set]
    ext β; dsimp only [R₀, R]
    rw [mem_worstRiskMinimizers_iff, mem_worstRiskMinimizersOfParam_iff]
    constructor <;> intro h β'
    · have h' := h β'; rwa [← hwr_eq β, ← hwr_eq β']
    · have h' := h β'; rwa [hwr_eq β, hwr_eq β']
  have ht0_eq : tauNeZeroTheta 0 = envParamOf (Matrix.diagonal ![2, 10]) ![-10, 190] 36201 := rfl
  have ht1_eq : tauNeZeroTheta 1 = envParamOf (Matrix.diagonal ![5, 26]) ![20, 350] 37801 := rfl
  have hnot_inf : β_star ∉ inflexionSet 1 tauNeZeroTheta0 tauNeZeroTheta := by
    refine not_mem_inflexionSet_of_grad_ne_zero 1 tauNeZeroTheta0 tauNeZeroTheta hpd_sh
      fun i h0 ↦ ?_
    have hc0 := congrFun h0 0
    fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, symMatrixOf_shiftedEnvParam,
        crossVecOf_shiftedEnvParam, ht0_eq, tauNeZeroTheta0,
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        crossVecOf_envParamOf, crossVecOf_envParamOf] at hc0
      simp [β_star, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc0
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, symMatrixOf_shiftedEnvParam,
        crossVecOf_shiftedEnvParam, ht1_eq, tauNeZeroTheta0,
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        crossVecOf_envParamOf, crossVecOf_envParamOf] at hc0
      simp [β_star, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc0
  have hnot_int : β_star ∉ intersectionSet tauNeZeroTheta := by
    simp only [intersectionSet_def, Set.mem_iUnion]; rintro ⟨i, j, hij, hmem⟩
    have hij01 : i = 0 ∧ j = 1 := by clear hmem; revert i j hij; decide
    rcases hij01 with ⟨rfl, rfl⟩
    refine not_mem_pairLagrangeCandidates_of_det_ne_zero
        (pairParamOf (tauNeZeroTheta 0) (tauNeZeroTheta 1)) ?_ hmem.1
    dsimp only
    rw [pairLeft_pairParamOf, pairRight_pairParamOf, ht0_eq, ht1_eq,
      symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
      symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
      crossVecOf_envParamOf, crossVecOf_envParamOf]
    simp [β_star, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hnot_cand : β_star ∉ constructiveCandidateSet 1 tauNeZeroTheta0 tauNeZeroTheta
      (by omega) := by
    rw [constructiveCandidateSet_eq_union (by norm_num : (0 : ℝ) ≤ 1 + 1)]
    exact fun h ↦ h.elim hnot_inf hnot_int
  refine ⟨isProbabilityMeasure_unifBool3, (halfIdB_ok 2).1, hce, hdiff_pd, hwr_set, hval_star,
    hnot_cand, ?_⟩
  intro heq
  have hmem : β_star ∈ constructiveArgmin 1 tauNeZeroTheta0 tauNeZeroTheta (by omega) := by
    rw [heq, hmin_set]; rfl
  exact hnot_cand hmem.1

/-- **Open positive-Lebesgue-measure counterexample for Constructive Theorem 1 (`τ = 1, k = 2,
p = 2`)**: there exist nonempty open balls `U₀ ⊆ EnvParam 2` and `U_pair ⊆ PairParam 2` (hence
`0 < volume U_pair`) such that for every `(θ₀, φ) ∈ U₀ × U_pair`, `constructiveArgmin 1 θ₀
![pairLeft φ, pairRight φ]` differs from `worstRiskMinimizersOfParam`; in particular, regular
pairs `φ ∈ U_pair \ pairFullNullSet 2` also fail the constructive reduction formula. -/
theorem open_ball_constructive_thm1_tau_ne_zero_counterexample :
    ∃ (U₀ : Set (EnvParam 2)) (U_pair : Set (PairParam 2)),
      IsOpen U₀ ∧ IsOpen U_pair ∧ tauNeZeroTheta0 ∈ U₀ ∧
      pairParamOf (tauNeZeroTheta 0) (tauNeZeroTheta 1) ∈ U_pair ∧
      0 < volume U_pair ∧
      (∀ θ₀ ∈ U₀, ∀ φ ∈ U_pair,
        (∀ i : Fin 2, (symMatrixOf (![pairLeft φ, pairRight φ] i)).PosDef) ∧
        (∀ i : Fin 2,
          (symMatrixOf (shiftedEnvParam 1 θ₀ (![pairLeft φ, pairRight φ] i))).PosDef) ∧
        constructiveArgmin 1 θ₀ ![pairLeft φ, pairRight φ] (by omega) ≠
          worstRiskMinimizersOfParam 1 θ₀ ![pairLeft φ, pairRight φ] (by omega)) ∧
      ∃ θ₀ ∈ U₀, ∃ φ ∈ U_pair, IsRegularPairParam (by omega : 0 < 2) φ ∧
        constructiveArgmin 1 θ₀ ![pairLeft φ, pairRight φ] (by omega) ≠
          worstRiskMinimizersOfParam 1 θ₀ ![pairLeft φ, pairRight φ] (by omega) := by
  let φ₀ := pairParamOf (tauNeZeroTheta 0) (tauNeZeroTheta 1)
  let p₀ : EnvParam 2 × PairParam 2 := (tauNeZeroTheta0, φ₀)
  let θ_of : EnvParam 2 × PairParam 2 → Fin 2 → EnvParam 2 :=
    fun p ↦ ![pairLeft p.2, pairRight p.2]
  have ht0 : Tendsto (fun p : EnvParam 2 × PairParam 2 ↦ p.1) (𝓝 p₀) (𝓝 tauNeZeroTheta0) :=
    continuous_fst.continuousAt.tendsto
  have htl (i : Fin 2) : Tendsto (fun p : EnvParam 2 × PairParam 2 ↦ θ_of p i) (𝓝 p₀)
      (𝓝 (tauNeZeroTheta i)) := by
    have hsnd : Continuous (fun p : EnvParam 2 × PairParam 2 ↦ p.2) := continuous_snd
    fin_cases i
    · change Tendsto (fun p : EnvParam 2 × PairParam 2 ↦ pairLeft p.2) (𝓝 p₀)
        (𝓝 (tauNeZeroTheta 0))
      rw [show tauNeZeroTheta 0 = pairLeft φ₀ from (pairLeft_pairParamOf _ _).symm]
      refine Continuous.tendsto (continuous_pi fun idx ↦ ?_) p₀
      simp only [pairLeft_def, Function.comp_apply]
      exact (continuous_apply (Sum.inl idx)).comp hsnd
    · change Tendsto (fun p : EnvParam 2 × PairParam 2 ↦ pairRight p.2) (𝓝 p₀)
        (𝓝 (tauNeZeroTheta 1))
      rw [show tauNeZeroTheta 1 = pairRight φ₀ from (pairRight_pairParamOf _ _).symm]
      refine Continuous.tendsto (continuous_pi fun idx ↦ ?_) p₀
      simp only [pairRight_def, Function.comp_apply]
      exact (continuous_apply (Sum.inr idx)).comp hsnd
  have hpd_raw (i : Fin 2) : (symMatrixOf (tauNeZeroTheta i)).PosDef := by
    fin_cases i
    · change (symMatrixOf (tauNeZeroTheta 0)).PosDef
      simp only [tauNeZeroTheta, Matrix.cons_val_zero, symMatrixOf_envParamOf
        (Matrix.isSymm_diagonal _)]
      exact posDef_diagonal_of_pos ![2, 10] fun j ↦ by fin_cases j <;> norm_num
    · change (symMatrixOf (tauNeZeroTheta 1)).PosDef
      simp only [tauNeZeroTheta, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _)]
      exact posDef_diagonal_of_pos ![5, 26] fun j ↦ by fin_cases j <;> norm_num
  obtain ⟨-, hmin_set, hpd_sh⟩ := tauNeZero_sup_and_minimizers
  have hmin₀ : IsMinOn (worstRiskSupOfParam 1 tauNeZeroTheta0 tauNeZeroTheta (by omega))
      Set.univ ![0, 10] := fun β' _ ↦
    ((mem_worstRiskMinimizersOfParam_iff 1 tauNeZeroTheta0 tauNeZeroTheta (by omega) ![0, 10]).mp
      (hmin_set ▸ Set.mem_singleton _)) β'
  obtain ⟨hne_ev, hconv⟩ := tendsto_argmin_of_tendsto_envParam (by norm_num : (0 : ℝ) ≤ 1 + 1)
    (by omega : 0 < 2) hpd_sh hmin₀ ht0 htl
  have hpd_ev : ∀ᶠ p in 𝓝 p₀,
      (∀ i : Fin 2, (symMatrixOf (θ_of p i)).PosDef) ∧
      (∀ i : Fin 2, (symMatrixOf (shiftedEnvParam 1 p.1 (θ_of p i))).PosDef) := by
    have h1 (i : Fin 2) := eventually_posDef_symMatrixOf_of_tendsto (hpd_raw i) (htl i)
    have h2 (i : Fin 2) : ∀ᶠ p in 𝓝 p₀,
        (symMatrixOf (shiftedEnvParam 1 p.1 (θ_of p i))).PosDef := by
      refine eventually_posDef_symMatrixOf_of_tendsto (hpd_sh i) ?_
      rw [tendsto_pi_nhds]; intro idx
      simp only [shiftedEnvParam_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp (htl i)) idx)).sub
        (tendsto_const_nhds.mul ((tendsto_pi_nhds.mp ht0) idx))
    refine (((eventually_all_finset (Finset.univ : Finset (Fin 2))).mpr fun i _ ↦ h1 i).and
      ((eventually_all_finset (Finset.univ : Finset (Fin 2))).mpr fun i _ ↦ h2 i)).mono
      fun p ⟨hp1, hp2⟩ ↦ ⟨fun i ↦ hp1 i (Finset.mem_univ i), fun i ↦ hp2 i (Finset.mem_univ i)⟩
  have hgrad_cont (i : Fin 2) :
      Continuous fun q : (EnvParam 2 × PairParam 2) × (Fin 2 → ℝ) ↦
        symMatrixOf (θ_of q.1 i) *ᵥ q.2 - crossVecOf (θ_of q.1 i) := by
    fin_cases i
    · change Continuous fun q : (EnvParam 2 × PairParam 2) × (Fin 2 → ℝ) ↦
        symMatrixOf (pairLeft q.1.2) *ᵥ q.2 - crossVecOf (pairLeft q.1.2)
      refine Continuous.sub (Continuous.matrix_mulVec ?_ continuous_snd) ?_
      · refine continuous_matrix fun a b ↦ ?_
        simp only [symMatrixOf_apply, pairLeft_def, Function.comp_apply]
        exact (continuous_apply _).comp (continuous_snd.comp continuous_fst)
      · refine continuous_pi fun a ↦ ?_
        simp only [crossVecOf_apply, pairLeft_def, Function.comp_apply]
        exact (continuous_apply _).comp (continuous_snd.comp continuous_fst)
    · change Continuous fun q : (EnvParam 2 × PairParam 2) × (Fin 2 → ℝ) ↦
        symMatrixOf (pairRight q.1.2) *ᵥ q.2 - crossVecOf (pairRight q.1.2)
      refine Continuous.sub (Continuous.matrix_mulVec ?_ continuous_snd) ?_
      · refine continuous_matrix fun a b ↦ ?_
        simp only [symMatrixOf_apply, pairRight_def, Function.comp_apply]
        exact (continuous_apply _).comp (continuous_snd.comp continuous_fst)
      · refine continuous_pi fun a ↦ ?_
        simp only [crossVecOf_apply, pairRight_def, Function.comp_apply]
        exact (continuous_apply _).comp (continuous_snd.comp continuous_fst)
  have hgrad0_cont :
      Continuous fun q : (EnvParam 2 × PairParam 2) × (Fin 2 → ℝ) ↦
        symMatrixOf q.1.1 *ᵥ q.2 - crossVecOf q.1.1 := by
    refine Continuous.sub (Continuous.matrix_mulVec ?_ continuous_snd) ?_
    · refine continuous_matrix fun a b ↦ ?_
      simp only [symMatrixOf_apply]
      exact (continuous_apply _).comp (continuous_fst.comp continuous_fst)
    · refine continuous_pi fun a ↦ ?_
      simp only [crossVecOf_apply]
      exact (continuous_apply _).comp (continuous_fst.comp continuous_fst)
  have hgood_nbhd :
      {q : (EnvParam 2 × PairParam 2) × (Fin 2 → ℝ) |
        let u₀ := symMatrixOf q.1.1 *ᵥ q.2 - crossVecOf q.1.1
        let u₁ := symMatrixOf (θ_of q.1 0) *ᵥ q.2 - crossVecOf (θ_of q.1 0)
        let u₂ := symMatrixOf (θ_of q.1 1) *ᵥ q.2 - crossVecOf (θ_of q.1 1)
        (2 * u₁ 0 - u₀ 0 ≠ 0) ∧ (2 * u₂ 0 - u₀ 0 ≠ 0) ∧
          (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0)} ∈ 𝓝 (p₀, (![0, 10] : Fin 2 → ℝ)) := by
    let F : (EnvParam 2 × PairParam 2) × (Fin 2 → ℝ) → ℝ × ℝ × ℝ := fun q ↦
      let u₀ := symMatrixOf q.1.1 *ᵥ q.2 - crossVecOf q.1.1
      let u₁ := symMatrixOf (θ_of q.1 0) *ᵥ q.2 - crossVecOf (θ_of q.1 0)
      let u₂ := symMatrixOf (θ_of q.1 1) *ᵥ q.2 - crossVecOf (θ_of q.1 1)
      (2 * u₁ 0 - u₀ 0, 2 * u₂ 0 - u₀ 0, u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0)
    have hF : Continuous F := Continuous.prodMk
      ((continuous_const.mul ((continuous_apply 0).comp (hgrad_cont 0))).sub
        ((continuous_apply 0).comp hgrad0_cont))
      (Continuous.prodMk
        ((continuous_const.mul ((continuous_apply 0).comp (hgrad_cont 1))).sub
          ((continuous_apply 0).comp hgrad0_cont))
        ((((continuous_apply 0).comp (hgrad_cont 0)).mul
            ((continuous_apply 1).comp (hgrad_cont 1))).sub
          (((continuous_apply 1).comp (hgrad_cont 0)).mul
            ((continuous_apply 0).comp (hgrad_cont 1)))))
    have hopen : IsOpen {q : (EnvParam 2 × PairParam 2) × (Fin 2 → ℝ) |
        (F q).1 ≠ 0 ∧ (F q).2.1 ≠ 0 ∧ (F q).2.2 ≠ 0} := by
      have ho1 : IsOpen {q | (F q).1 ≠ 0} :=
        isOpen_ne_fun (continuous_fst.comp hF) (continuous_const (y := (0 : ℝ)))
      have ho2 : IsOpen {q | (F q).2.1 ≠ 0} :=
        isOpen_ne_fun (continuous_fst.comp (continuous_snd.comp hF))
          (continuous_const (y := (0 : ℝ)))
      have ho3 : IsOpen {q | (F q).2.2 ≠ 0} :=
        isOpen_ne_fun (continuous_snd.comp (continuous_snd.comp hF))
          (continuous_const (y := (0 : ℝ)))
      simpa only [Set.ofPred_and] using ho1.inter (ho2.inter ho3)
    refine hopen.mem_nhds ?_
    have ht0_eq : tauNeZeroTheta 0 = envParamOf (Matrix.diagonal ![2, 10]) ![-10, 190] 36201 :=
      rfl
    have ht1_eq : tauNeZeroTheta 1 = envParamOf (Matrix.diagonal ![5, 26]) ![20, 350] 37801 :=
      rfl
    have hθ0 : θ_of p₀ 0 = tauNeZeroTheta 0 := pairLeft_pairParamOf _ _
    have hθ1 : θ_of p₀ 1 = tauNeZeroTheta 1 := pairRight_pairParamOf _ _
    rw [Set.mem_ofPred_eq]
    dsimp only [F]
    rw [hθ0, hθ1]
    dsimp only [p₀]
    rw [ht0_eq, ht1_eq, tauNeZeroTheta0,
      symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
      symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
      symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
      crossVecOf_envParamOf, crossVecOf_envParamOf, crossVecOf_envParamOf]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hgood_nbhd
  obtain ⟨W_p, hWp, W_b, hWb, hWpb⟩ := hgood_nbhd
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hWb
  have hfail_nhds : {p : EnvParam 2 × PairParam 2 |
      (∀ i : Fin 2, (symMatrixOf (θ_of p i)).PosDef) ∧
      (∀ i : Fin 2, (symMatrixOf (shiftedEnvParam 1 p.1 (θ_of p i))).PosDef) ∧
      constructiveArgmin 1 p.1 (θ_of p) (by omega) ≠
        worstRiskMinimizersOfParam 1 p.1 (θ_of p) (by omega)} ∈ 𝓝 p₀ := by
    filter_upwards [hpd_ev, hWp, hne_ev, hconv δ hδ_pos] with p hp_pd hp_W ⟨β, hβ_min⟩ hβ_close
    refine ⟨hp_pd.1, hp_pd.2, fun heq ↦ ?_⟩
    have hβ_cand : β ∈ constructiveCandidateSet 1 p.1 (θ_of p) (by omega) := by
      have hmem : β ∈ constructiveArgmin 1 p.1 (θ_of p) (by omega) := heq ▸ hβ_min
      exact hmem.1
    rw [constructiveCandidateSet_eq_union (by norm_num : (0 : ℝ) ≤ 1 + 1)] at hβ_cand
    have hprop := hWpb (Set.mk_mem_prod hp_W (hδ_ball (euclidDist_lt_imp_ball hδ_pos
      (hβ_close β hβ_min))))
    rcases hprop with ⟨hu1, hu2, hdet_u⟩
    rcases hβ_cand with h_inf | h_int
    · refine not_mem_inflexionSet_of_grad_ne_zero 1 p.1 (θ_of p) hp_pd.2 (fun i h0 ↦ ?_) h_inf
      have hc0 := congrFun h0 0
      simp only [symMatrixOf_shiftedEnvParam, crossVecOf_shiftedEnvParam, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc0
      fin_cases i
      · apply hu1; norm_num at hc0 ⊢; linarith
      · apply hu2; norm_num at hc0 ⊢; linarith
    · simp only [intersectionSet_def, Set.mem_iUnion] at h_int
      obtain ⟨i, j, hij, hij_mem⟩ := h_int
      have hij01 : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
      rcases hij01 with ⟨rfl, rfl⟩
      have hpair_eq : pairParamOf (θ_of p 0) (θ_of p 1) = p.2 := by
        ext (idx | idx)
        · change (pairParamOf (pairLeft p.2) (pairRight p.2) ∘ Sum.inl) idx = _
          rw [← pairLeft_def, pairLeft_pairParamOf, pairLeft_def]; rfl
        · change (pairParamOf (pairLeft p.2) (pairRight p.2) ∘ Sum.inr) idx = _
          rw [← pairRight_def, pairRight_pairParamOf, pairRight_def]; rfl
      rw [hpair_eq] at hij_mem
      exact not_mem_pairLagrangeCandidates_of_det_ne_zero p.2 hdet_u hij_mem.1
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hfail_nhds
  obtain ⟨S₀, hS₀, S₁, hS₁, hS_sub⟩ := hfail_nhds
  obtain ⟨U₀, hU₀_sub, hU₀_open, hU₀_mem⟩ := mem_nhds_iff.mp hS₀
  obtain ⟨U_pair, hUp_sub, hUp_open, hUp_mem⟩ := mem_nhds_iff.mp hS₁
  have hvol_pos : 0 < volume U_pair := hUp_open.measure_pos volume ⟨φ₀, hUp_mem⟩
  have hdiff_pos : 0 < volume (U_pair \ pairFullNullSet 2 (by omega)) := by
    rwa [measure_sdiff_null (volume_pairFullNullSet 2 (by omega))]
  obtain ⟨φ_reg, hφ_in, hφ_not_null⟩ := nonempty_of_measure_ne_zero hdiff_pos.ne'
  refine ⟨U₀, U_pair, hU₀_open, hUp_open, hU₀_mem, hUp_mem, hvol_pos, fun θ₀ hθ₀ φ hφ ↦ ?_,
    tauNeZeroTheta0, hU₀_mem, φ_reg, hφ_in,
    isRegularPairParam_of_notMem_pairFullNullSet (by omega) hφ_not_null,
    (hS_sub (Set.mk_mem_prod (hU₀_sub hU₀_mem) (hUp_sub hφ_in))).2.2⟩
  exact hS_sub (Set.mk_mem_prod (hU₀_sub hθ₀) (hUp_sub hφ))

/-- Observational noise vector for the `k = 3, τ = 0` Constructive Theorem 1 counterexample. -/
def kThreeEps (ω : Fin 3 → Bool) : Fin 3 → ℝ :=
  (2⁻¹ : ℝ) • ![bx0 ω, bx1 ω, bx2 ω]

private def kThreeCenter : Fin 3 → Fin 2 → ℝ :=
  ![ ![5, 0], ![-3, 4], ![-3, -4] ]

/-- Shift vectors for the three interventional environments in the `k = 3` counterexample. -/
def kThreeA (i : Fin 3) (ω : Fin 3 → Bool) : Fin 3 → ℝ :=
  (2⁻¹ : ℝ) • ![-(kThreeCenter i 0 * bz1 ω + kThreeCenter i 1 * bz2 ω), -bz1 ω, -bz2 ω]

private lemma kThree_moments :
    let X₀ := semCovariate (semSolution tauNeZeroB kThreeEps 0)
    let Y₀ := semTarget (semSolution tauNeZeroB kThreeEps 0)
    let X_env := fun i : Fin 3 ↦ semCovariate (semSolution tauNeZeroB kThreeEps (kThreeA i))
    let Y_env := fun i : Fin 3 ↦ semTarget (semSolution tauNeZeroB kThreeEps (kThreeA i))
    (covSecondMoment unifBool3 X₀ = Matrix.diagonal ![1, 1] ∧
      crossMoment unifBool3 X₀ Y₀ = ![0, 0] ∧
      ∫ ω, Y₀ ω ^ 2 ∂unifBool3 = 1) ∧
    ∀ i : Fin 3,
      covSecondMoment unifBool3 (X_env i) = Matrix.diagonal ![2, 2] ∧
      crossMoment unifBool3 (X_env i) (Y_env i) = ![kThreeCenter i 0, kThreeCenter i 1] ∧
      ∫ ω, Y_env i ω ^ 2 ∂unifBool3 = 1 + kThreeCenter i 0 ^ 2 + kThreeCenter i 1 ^ 2 := by
  have hinv := (halfIdB_ok 2).2
  have h0 (ω : Fin 3 → Bool) :
      semSolution tauNeZeroB kThreeEps 0 ω = ![bx0 ω, bx1 ω, bx2 ω] := by
    rw [semSolution_def, show tauNeZeroB = halfIdB 2 from rfl, hinv ω, kThreeEps, Pi.zero_apply,
      add_zero, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    norm_num
  have hi (i : Fin 3) (ω : Fin 3 → Bool) :
      semSolution tauNeZeroB kThreeEps (kThreeA i) ω =
        ![bx0 ω - (kThreeCenter i 0 * bz1 ω + kThreeCenter i 1 * bz2 ω),
          bx1 ω - bz1 ω, bx2 ω - bz2 ω] := by
    rw [semSolution_def, show tauNeZeroB = halfIdB 2 from rfl, hinv ω, kThreeEps, kThreeA,
      ← smul_add, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    ext r; fin_cases r <;> simp <;> ring
  refine ⟨⟨?_, ?_, ?_⟩, fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · ext a b; rw [covSecondMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, h0]
    fin_cases a <;> fin_cases b <;> norm_num [bx1, bx2, sgnBool]
  · ext a; rw [crossMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, semTarget_apply, h0]
    fin_cases a <;> norm_num [bx0, bx1, bx2, sgnBool]
  · rw [integral_unifBool3, sum_fin3_bool]
    simp only [semTarget_apply, h0]
    norm_num [bx0, sgnBool]
  · ext a b; rw [covSecondMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, hi]
    fin_cases a <;> fin_cases b <;> norm_num [bx0, bx1, bx2, bz1, bz2, sgnBool]
  · ext a; rw [crossMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, semTarget_apply, hi]
    fin_cases i <;> fin_cases a <;> norm_num [kThreeCenter, bx0, bx1, bx2, bz1, bz2, sgnBool]
  · rw [integral_unifBool3, sum_fin3_bool]
    simp only [semTarget_apply, hi]
    fin_cases i <;> norm_num [kThreeCenter, bx0, bx1, bx2, bz1, bz2, sgnBool]

/-- Observational population parameter vector in the `k = 3, τ = 0` counterexample. -/
def kThreeTheta0 : EnvParam 2 :=
  envParamOf (Matrix.diagonal ![1, 1]) ![0, 0] 1

/-- Shifted-environment population parameter vectors in the `k = 3, τ = 0` counterexample. -/
def kThreeTheta : Fin 3 → EnvParam 2 :=
  ![envParamOf (Matrix.diagonal ![2, 2]) ![5, 0] 26,
    envParamOf (Matrix.diagonal ![2, 2]) ![-3, 4] 26,
    envParamOf (Matrix.diagonal ![2, 2]) ![-3, -4] 26]

private lemma kThree_pop_eq :
    let X₀ := semCovariate (semSolution tauNeZeroB kThreeEps 0)
    let Y₀ := semTarget (semSolution tauNeZeroB kThreeEps 0)
    let X_env := fun i : Fin 3 ↦ semCovariate (semSolution tauNeZeroB kThreeEps (kThreeA i))
    let Y_env := fun i : Fin 3 ↦ semTarget (semSolution tauNeZeroB kThreeEps (kThreeA i))
    popEnvParam unifBool3 X₀ Y₀ = kThreeTheta0 ∧
      (fun i : Fin 3 ↦ popEnvParam unifBool3 (X_env i) (Y_env i)) = kThreeTheta := by
  have hm := kThree_moments
  refine ⟨?_, ?_⟩
  · rw [popEnvParam_def, hm.1.1, hm.1.2.1, hm.1.2.2]; rfl
  · ext i idx
    dsimp only
    rw [popEnvParam_def, (hm.2 i).1, (hm.2 i).2.1, (hm.2 i).2.2]
    fin_cases i <;> simp [kThreeTheta, kThreeCenter] <;> norm_num

private lemma kThree_quad_eval (β : Fin 2 → ℝ) :
    quadFormOfEnvParam (kThreeTheta 0) β = 2 * β 0 ^ 2 + 2 * β 1 ^ 2 - 10 * β 0 + 26 ∧
    quadFormOfEnvParam (kThreeTheta 1) β =
      2 * β 0 ^ 2 + 2 * β 1 ^ 2 + 6 * β 0 - 8 * β 1 + 26 ∧
    quadFormOfEnvParam (kThreeTheta 2) β =
      2 * β 0 ^ 2 + 2 * β 1 ^ 2 + 6 * β 0 + 8 * β 1 + 26 := by
  have hk0 : kThreeTheta 0 = envParamOf (Matrix.diagonal ![2, 2]) ![5, 0] 26 := rfl
  have hk1 : kThreeTheta 1 = envParamOf (Matrix.diagonal ![2, 2]) ![-3, 4] 26 := rfl
  have hk2 : kThreeTheta 2 = envParamOf (Matrix.diagonal ![2, 2]) ![-3, -4] 26 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [quadFormOfEnvParam_def, hk0, symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
      crossVecOf_envParamOf, targetSqOf_envParamOf]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  · rw [quadFormOfEnvParam_def, hk1, symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
      crossVecOf_envParamOf, targetSqOf_envParamOf]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  · rw [quadFormOfEnvParam_def, hk2, symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
      crossVecOf_envParamOf, targetSqOf_envParamOf]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring

private lemma kThree_sup_and_minimizers :
    worstRiskSupOfParam 0 kThreeTheta0 kThreeTheta (by omega) 0 = 26 ∧
      worstRiskMinimizersOfParam 0 kThreeTheta0 kThreeTheta (by omega) = {(0 : Fin 2 → ℝ)} ∧
      ∀ i : Fin 3, (symMatrixOf (kThreeTheta i)).PosDef := by
  have hsup_lb (β : Fin 2 → ℝ) :
      26 + 2 * (β 0 ^ 2 + β 1 ^ 2) ≤
        worstRiskSupOfParam 0 kThreeTheta0 kThreeTheta (by omega) β := by
    rw [worstRiskSupOfParam_eq_sup (by norm_num : (0 : ℝ) ≤ 1 + 0)]
    have hev := kThree_quad_eval β
    have hle (i : Fin 3) : quadFormOfEnvParam (kThreeTheta i) β ≤
        Finset.univ.sup' ⟨(0 : Fin 3), Finset.mem_univ 0⟩
          (fun j ↦ quadFormOfEnvParam (shiftedEnvParam 0 kThreeTheta0 (kThreeTheta j)) β) := by
      simpa only [shiftedEnvParam_zero] using Finset.le_sup'
        (fun j ↦ quadFormOfEnvParam (shiftedEnvParam 0 kThreeTheta0 (kThreeTheta j)) β)
        (Finset.mem_univ i)
    linarith [hle 0, hle 1, hle 2, hev.1, hev.2.1, hev.2.2]
  have hval0 : worstRiskSupOfParam 0 kThreeTheta0 kThreeTheta (by omega) 0 = 26 := by
    have hge : (26 : ℝ) ≤ worstRiskSupOfParam 0 kThreeTheta0 kThreeTheta (by omega) 0 := by
      have h0 := hsup_lb 0
      norm_num at h0
      exact h0
    rw [worstRiskSupOfParam_eq_sup (by norm_num : (0 : ℝ) ≤ 1 + 0)]
    rw [worstRiskSupOfParam_eq_sup (by norm_num : (0 : ℝ) ≤ 1 + 0)] at hge
    apply le_antisymm _ hge
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [shiftedEnvParam_zero]
    have hev := kThree_quad_eval 0
    fin_cases i <;> simp [hev.1, hev.2.1, hev.2.2]
  have hmin : worstRiskMinimizersOfParam 0 kThreeTheta0 kThreeTheta (by omega) =
      {(0 : Fin 2 → ℝ)} := by
    ext β
    rw [mem_worstRiskMinimizersOfParam_iff, Set.mem_singleton_iff]
    constructor
    · intro hβ
      have hle := hβ 0
      have hlb := hsup_lb β
      rw [hval0] at hle
      have hb0 : β 0 = 0 := by nlinarith [sq_nonneg (β 0), sq_nonneg (β 1)]
      have hb1 : β 1 = 0 := by nlinarith [sq_nonneg (β 0), sq_nonneg (β 1)]
      ext i; fin_cases i <;> [exact hb0; exact hb1]
    · rintro rfl β'
      rw [hval0]
      exact le_trans (by nlinarith [sq_nonneg (β' 0), sq_nonneg (β' 1)]) (hsup_lb β')
  have hk0 : kThreeTheta 0 = envParamOf (Matrix.diagonal ![2, 2]) ![5, 0] 26 := rfl
  have hk1 : kThreeTheta 1 = envParamOf (Matrix.diagonal ![2, 2]) ![-3, 4] 26 := rfl
  have hk2 : kThreeTheta 2 = envParamOf (Matrix.diagonal ![2, 2]) ![-3, -4] 26 := rfl
  refine ⟨hval0, hmin, fun i ↦ ?_⟩
  have hm' : symMatrixOf (kThreeTheta i) = Matrix.diagonal ![2, 2] := by
    fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hk0,
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _)]
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hk1,
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _)]
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hk2,
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _)]
  rw [hm']; exact posDef_diagonal_of_pos ![2, 2] fun j ↦ by fin_cases j <;> norm_num

/-- **Counterexample to Constructive Theorem 1 (`\eqref{betaeqemp}`) for `k ≥ 3` at `τ = 0`
(`k = 3, p = 2, τ = 0`)**: on a genuine SEM over `Fin 3 → Bool` with `B ≠ 0`, `I - B` invertible,
`𝔼[ε A_i^⊤ | B] = 0`, positive-definite `G^i` and `G^i - G^O = I₂`, `worstRiskMinimizers` is the
singleton `{0}` (value `26`), yet `0 ∉ constructiveCandidateSet 0 θ₀ θ` and
`constructiveArgmin ≠ worstRiskMinimizers`. -/
theorem sem_constructive_thm1_k_three_counterexample :
    let X₀ := semCovariate (semSolution tauNeZeroB kThreeEps 0)
    let Y₀ := semTarget (semSolution tauNeZeroB kThreeEps 0)
    let X_env := fun i : Fin 3 ↦ semCovariate (semSolution tauNeZeroB kThreeEps (kThreeA i))
    let Y_env := fun i : Fin 3 ↦ semTarget (semSolution tauNeZeroB kThreeEps (kThreeA i))
    let R₀ := predRisk unifBool3 Y₀ X₀
    let R := fun i : Fin 3 ↦ predRisk unifBool3 (Y_env i) (X_env i)
    IsProbabilityMeasure unifBool3 ∧
      (∀ ω, tauNeZeroB ω ≠ 0 ∧ IsUnit (1 - tauNeZeroB ω).det) ∧
      (∀ i r s, unifBool3[fun ω ↦ kThreeEps ω r * kThreeA i ω s |
        sigmaMatrix tauNeZeroB] =ᵐ[unifBool3] 0) ∧
      (∀ i : Fin 3, (covSecondMoment unifBool3 (X_env i) -
        covSecondMoment unifBool3 X₀).PosDef) ∧
      worstRiskMinimizers 0 R₀ R (by omega) = {(0 : Fin 2 → ℝ)} ∧
      worstRiskSup 0 R₀ R (by omega) 0 = 26 ∧
      (0 : Fin 2 → ℝ) ∉ constructiveCandidateSet 0 kThreeTheta0 kThreeTheta (by omega) ∧
      constructiveArgmin 0 kThreeTheta0 kThreeTheta (by omega) ≠
        worstRiskMinimizersOfParam 0 kThreeTheta0 kThreeTheta (by omega) := by
  intro X₀ Y₀ X_env Y_env R₀ R
  have := isProbabilityMeasure_unifBool3
  have hm := kThree_moments
  have hpop := kThree_pop_eq
  obtain ⟨hval_param, hmin_set, hpd_raw⟩ := kThree_sup_and_minimizers
  have hce (i : Fin 3) (r s : Fin 3) :
      unifBool3[fun ω ↦ kThreeEps ω r * kThreeA i ω s |
        sigmaMatrix tauNeZeroB] =ᵐ[unifBool3] 0 := by
    refine condExp_bot_unifBool3 2 _ ?_
    rw [integral_unifBool3, sum_fin3_bool]
    fin_cases i <;> fin_cases r <;> fin_cases s <;>
      norm_num [kThreeEps, kThreeA, kThreeCenter, bx0, bx1, bx2, bz1, bz2, sgnBool]
  have hdiff_pd (i : Fin 3) :
      (covSecondMoment unifBool3 (X_env i) - covSecondMoment unifBool3 X₀).PosDef := by
    have hmat : covSecondMoment unifBool3 (X_env i) - covSecondMoment unifBool3 X₀ =
        Matrix.diagonal ![1, 1] := by
      dsimp [X_env, X₀]; rw [(hm.2 i).1, hm.1.1]
      ext a b; fin_cases a <;> fin_cases b <;> norm_num
    rw [hmat]; exact posDef_diagonal_of_pos ![1, 1] fun j ↦ by fin_cases j <;> norm_num
  have hwr_eq := worstRiskSup_unifBool3_eq (by omega) 0 hpop.1 hpop.2
  have hval0 : worstRiskSup 0 R₀ R (by omega) 0 = 26 := by
    dsimp [R₀, R]; rw [hwr_eq]; exact hval_param
  have hwr_set : worstRiskMinimizers 0 R₀ R (by omega) = {(0 : Fin 2 → ℝ)} := by
    rw [← hmin_set]
    ext β; dsimp only [R₀, R]
    rw [mem_worstRiskMinimizers_iff, mem_worstRiskMinimizersOfParam_iff]
    constructor <;> intro h β'
    · have h' := h β'; rwa [← hwr_eq β, ← hwr_eq β']
    · have h' := h β'; rwa [hwr_eq β, hwr_eq β']
  have hk0 : kThreeTheta 0 = envParamOf (Matrix.diagonal ![2, 2]) ![5, 0] 26 := rfl
  have hk1 : kThreeTheta 1 = envParamOf (Matrix.diagonal ![2, 2]) ![-3, 4] 26 := rfl
  have hk2 : kThreeTheta 2 = envParamOf (Matrix.diagonal ![2, 2]) ![-3, -4] 26 := rfl
  have hnot_inf : (0 : Fin 2 → ℝ) ∉ inflexionSet 0 kThreeTheta0 kThreeTheta := by
    refine not_mem_inflexionSet_of_grad_ne_zero 0 kThreeTheta0 kThreeTheta
      (fun i ↦ by simpa only [shiftedEnvParam_zero] using hpd_raw i) fun i h0 ↦ ?_
    have hc0 := congrFun h0 0
    rw [shiftedEnvParam_zero] at hc0
    fin_cases i
    · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hk0,
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _), crossVecOf_envParamOf] at hc0
      simp at hc0
    · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hk1,
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _), crossVecOf_envParamOf] at hc0
      simp at hc0
    · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hk2,
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _), crossVecOf_envParamOf] at hc0
      simp at hc0
  have hnot_int : (0 : Fin 2 → ℝ) ∉ intersectionSet kThreeTheta := by
    simp only [intersectionSet_def, Set.mem_iUnion]; rintro ⟨i, j, hij, hmem⟩
    refine not_mem_pairLagrangeCandidates_of_det_ne_zero
        (pairParamOf (kThreeTheta i) (kThreeTheta j)) ?_ hmem.1
    dsimp only
    rw [pairLeft_pairParamOf, pairRight_pairParamOf]
    rcases (by clear hmem; revert i j hij; decide :
        (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hk0, hk1, symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        crossVecOf_envParamOf, crossVecOf_envParamOf]
      simp
    · rw [hk0, hk2, symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        crossVecOf_envParamOf, crossVecOf_envParamOf]
      simp
    · rw [hk1, hk2, symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        crossVecOf_envParamOf, crossVecOf_envParamOf]
      simp; norm_num
  have hnot_cand : (0 : Fin 2 → ℝ) ∉ constructiveCandidateSet 0 kThreeTheta0 kThreeTheta
      (by omega) := by
    rw [constructiveCandidateSet_eq_union (by norm_num : (0 : ℝ) ≤ 1 + 0)]
    exact fun h ↦ h.elim hnot_inf hnot_int
  refine ⟨isProbabilityMeasure_unifBool3, (halfIdB_ok 2).1, hce, hdiff_pd, hwr_set, hval0,
    hnot_cand, ?_⟩
  intro heq
  have hmem : (0 : Fin 2 → ℝ) ∈ constructiveArgmin 0 kThreeTheta0 kThreeTheta (by omega) := by
    rw [heq, hmin_set]; rfl
  exact hnot_cand hmem.1

/-- **Open positive-Lebesgue-measure counterexample for Constructive Theorem 1 (`k = 3, τ = 0,
p = 2`)**: there exists a nonempty open set `U ⊆ (Fin 4 × EnvParamIdx 2 → ℝ)` of positive product
Lebesgue measure (`0 < volume U`) around `(kThreeTheta0, kThreeTheta)` on which `G_i` is positive
definite and `constructiveArgmin ≠ worstRiskMinimizersOfParam` at every point. -/
theorem open_ball_constructive_thm1_k_three_counterexample :
    let toTuple : EnvParam 2 → (Fin 3 → EnvParam 2) → (Fin 4 × EnvParamIdx 2 → ℝ) :=
      fun θ₀ θ q ↦ Fin.cases θ₀ θ q.1 q.2
    let θ₀Of : (Fin 4 × EnvParamIdx 2 → ℝ) → EnvParam 2 := fun x idx ↦ x (0, idx)
    let θOf : (Fin 4 × EnvParamIdx 2 → ℝ) → Fin 3 → EnvParam 2 :=
      fun x i idx ↦ x (i.succ, idx)
    ∃ U : Set (Fin 4 × EnvParamIdx 2 → ℝ),
      IsOpen U ∧ toTuple kThreeTheta0 kThreeTheta ∈ U ∧ 0 < volume U ∧
      ∀ x ∈ U,
        (∀ i : Fin 3, (symMatrixOf (θOf x i)).PosDef) ∧
        constructiveArgmin 0 (θ₀Of x) (θOf x) (by omega) ≠
          worstRiskMinimizersOfParam 0 (θ₀Of x) (θOf x) (by omega) := by
  intro toTuple θ₀Of θOf
  let x₀ := toTuple kThreeTheta0 kThreeTheta
  have ht0 : Tendsto θ₀Of (𝓝 x₀) (𝓝 kThreeTheta0) := by
    rw [tendsto_pi_nhds]; intro idx
    exact (continuous_apply ((0 : Fin 4), idx)).continuousAt.tendsto
  have htl (i : Fin 3) : Tendsto (fun x ↦ θOf x i) (𝓝 x₀) (𝓝 (kThreeTheta i)) := by
    rw [tendsto_pi_nhds]; intro idx
    exact (continuous_apply (i.succ, idx)).continuousAt.tendsto
  obtain ⟨-, hmin_set, hpd_raw⟩ := kThree_sup_and_minimizers
  have hpd_sh (i : Fin 3) :
      (symMatrixOf (shiftedEnvParam 0 kThreeTheta0 (kThreeTheta i))).PosDef := by
    simpa only [shiftedEnvParam_zero] using hpd_raw i
  have hmin₀ : IsMinOn (worstRiskSupOfParam 0 kThreeTheta0 kThreeTheta (by omega))
      Set.univ (0 : Fin 2 → ℝ) := fun β' _ ↦
    ((mem_worstRiskMinimizersOfParam_iff 0 kThreeTheta0 kThreeTheta (by omega) 0).mp
      (hmin_set ▸ Set.mem_singleton _)) β'
  obtain ⟨hne_ev, hconv⟩ := tendsto_argmin_of_tendsto_envParam (by norm_num : (0 : ℝ) ≤ 1 + 0)
    (by omega : 0 < 3) hpd_sh hmin₀ ht0 htl
  have hpd_ev : ∀ᶠ x in 𝓝 x₀, ∀ i : Fin 3, (symMatrixOf (θOf x i)).PosDef :=
    ((eventually_all_finset (Finset.univ : Finset (Fin 3))).mpr fun i _ ↦
      eventually_posDef_symMatrixOf_of_tendsto (hpd_raw i) (htl i)).mono
      fun _ hn i ↦ hn i (Finset.mem_univ i)
  have hgrad_cont (i : Fin 3) :
      Continuous fun q : (Fin 4 × EnvParamIdx 2 → ℝ) × (Fin 2 → ℝ) ↦
        symMatrixOf (θOf q.1 i) *ᵥ q.2 - crossVecOf (θOf q.1 i) := by
    refine Continuous.sub (Continuous.matrix_mulVec ?_ continuous_snd) ?_
    · refine continuous_matrix fun a b ↦ ?_
      simp only [θOf, symMatrixOf_apply]
      exact (continuous_apply _).comp continuous_fst
    · refine continuous_pi fun a ↦ ?_
      simp only [θOf, crossVecOf_apply]
      exact (continuous_apply _).comp continuous_fst
  let detFn (i j : Fin 3) (q : (Fin 4 × EnvParamIdx 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
    let ui := symMatrixOf (θOf q.1 i) *ᵥ q.2 - crossVecOf (θOf q.1 i)
    let uj := symMatrixOf (θOf q.1 j) *ᵥ q.2 - crossVecOf (θOf q.1 j)
    ui 0 * uj 1 - ui 1 * uj 0
  have hdet_cont (i j : Fin 3) : Continuous (detFn i j) :=
    (((continuous_apply 0).comp (hgrad_cont i)).mul ((continuous_apply 1).comp (hgrad_cont j))).sub
      (((continuous_apply 1).comp (hgrad_cont i)).mul ((continuous_apply 0).comp (hgrad_cont j)))
  have hgood_nbhd :
      {q : (Fin 4 × EnvParamIdx 2 → ℝ) × (Fin 2 → ℝ) |
        (∀ i : Fin 3, (symMatrixOf (θOf q.1 i) *ᵥ q.2 - crossVecOf (θOf q.1 i)) 0 ≠ 0) ∧
        (detFn 0 1 q ≠ 0 ∧ detFn 0 2 q ≠ 0 ∧ detFn 1 2 q ≠ 0)} ∈
        𝓝 (x₀, (0 : Fin 2 → ℝ)) := by
    have hk0 : kThreeTheta 0 = envParamOf (Matrix.diagonal ![2, 2]) ![5, 0] 26 := rfl
    have hk1 : kThreeTheta 1 = envParamOf (Matrix.diagonal ![2, 2]) ![-3, 4] 26 := rfl
    have hk2 : kThreeTheta 2 = envParamOf (Matrix.diagonal ![2, 2]) ![-3, -4] 26 := rfl
    have h1 : ∀ i : Fin 3,
        {q : (Fin 4 × EnvParamIdx 2 → ℝ) × (Fin 2 → ℝ) |
          (symMatrixOf (θOf q.1 i) *ᵥ q.2 - crossVecOf (θOf q.1 i)) 0 ≠ 0} ∈
          𝓝 (x₀, (0 : Fin 2 → ℝ)) := fun i ↦ by
      refine (isOpen_ne_fun ((continuous_apply 0).comp (hgrad_cont i))
        (continuous_const (y := (0 : ℝ)))).mem_nhds ?_
      have hθ0 : θOf x₀ i = kThreeTheta i := by
        ext idx; simp [x₀, toTuple, θOf]
      rw [Set.mem_ofPred_eq]
      dsimp only [Function.comp_apply]
      rw [hθ0]
      fin_cases i
      · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hk0,
          symMatrixOf_envParamOf (Matrix.isSymm_diagonal _), crossVecOf_envParamOf]
        simp
      · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hk1,
          symMatrixOf_envParamOf (Matrix.isSymm_diagonal _), crossVecOf_envParamOf]
        simp
      · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hk2,
          symMatrixOf_envParamOf (Matrix.isSymm_diagonal _), crossVecOf_envParamOf]
        simp
    have h2 (i j : Fin 3) (hij : i < j) :
        {q : (Fin 4 × EnvParamIdx 2 → ℝ) × (Fin 2 → ℝ) | detFn i j q ≠ 0} ∈
          𝓝 (x₀, (0 : Fin 2 → ℝ)) := by
      refine (isOpen_ne_fun (hdet_cont i j) (continuous_const (y := (0 : ℝ)))).mem_nhds ?_
      have hθ0 (r : Fin 3) : θOf x₀ r = kThreeTheta r := by
        ext idx; simp [x₀, toTuple, θOf]
      rw [Set.mem_ofPred_eq]
      dsimp only [detFn]
      rw [hθ0 i, hθ0 j]
      rcases (by clear h1; revert i j hij; decide :
          (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hk0, hk1, symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
          symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
          crossVecOf_envParamOf, crossVecOf_envParamOf]
        simp
      · rw [hk0, hk2, symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
          symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
          crossVecOf_envParamOf, crossVecOf_envParamOf]
        simp
      · rw [hk1, hk2, symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
          symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
          crossVecOf_envParamOf, crossVecOf_envParamOf]
        simp; norm_num
    filter_upwards [h1 0, h1 1, h1 2, h2 0 1 (by decide), h2 0 2 (by decide),
      h2 1 2 (by decide)] with q hq0 hq1 hq2 h01 h02 h12
    exact ⟨fun i ↦ by fin_cases i <;> assumption, h01, h02, h12⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hgood_nbhd
  obtain ⟨W_x, hWx, W_b, hWb, hWxb⟩ := hgood_nbhd
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hWb
  have hfail_nhds : {x : Fin 4 × EnvParamIdx 2 → ℝ |
      (∀ i : Fin 3, (symMatrixOf (θOf x i)).PosDef) ∧
      constructiveArgmin 0 (θ₀Of x) (θOf x) (by omega) ≠
        worstRiskMinimizersOfParam 0 (θ₀Of x) (θOf x) (by omega)} ∈ 𝓝 x₀ := by
    filter_upwards [hpd_ev, hWx, hne_ev, hconv δ hδ_pos] with x hx_pd hx_W ⟨β, hβ_min⟩ hβ_close
    refine ⟨hx_pd, fun heq ↦ ?_⟩
    have hβ_cand : β ∈ constructiveCandidateSet 0 (θ₀Of x) (θOf x) (by omega) := by
      have hmem : β ∈ constructiveArgmin 0 (θ₀Of x) (θOf x) (by omega) := heq ▸ hβ_min
      exact hmem.1
    rw [constructiveCandidateSet_eq_union (by norm_num : (0 : ℝ) ≤ 1 + 0)] at hβ_cand
    have hprop := hWxb (Set.mk_mem_prod hx_W (hδ_ball (euclidDist_lt_imp_ball hδ_pos
      (hβ_close β hβ_min))))
    rcases hprop with ⟨hgrad_ne, h01, h02, h12⟩
    rcases hβ_cand with h_inf | h_int
    · refine not_mem_inflexionSet_of_grad_ne_zero 0 (θ₀Of x) (θOf x)
        (fun i ↦ by simpa only [shiftedEnvParam_zero] using hx_pd i) (fun i h0 ↦ ?_) h_inf
      have hc0 := congrFun h0 0
      simp only [shiftedEnvParam_zero] at hc0
      exact hgrad_ne i hc0
    · simp only [intersectionSet_def, Set.mem_iUnion] at h_int
      obtain ⟨i, j, hij, hij_mem⟩ := h_int
      refine not_mem_pairLagrangeCandidates_of_det_ne_zero (pairParamOf (θOf x i) (θOf x j))
        ?_ hij_mem.1
      dsimp only
      rw [pairLeft_pairParamOf, pairRight_pairParamOf]
      rcases (by clear hij_mem; revert i j hij; decide :
          (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h01
      · exact h02
      · exact h12
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_nhds_iff.mp hfail_nhds
  exact ⟨U, hU_open, hU_mem, hU_open.measure_pos volume ⟨x₀, hU_mem⟩, fun x hx ↦ hU_sub hx⟩

end ConstructiveTheorem1Counterexamples

end Papers.arxiv_2307_15350

end
