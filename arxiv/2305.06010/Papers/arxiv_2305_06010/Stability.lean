/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Sun, Michael Cantoni, "On
   receding-horizon approximation in time-varying optimal control", arXiv:2305.06010 (v1),
   https://arxiv.org/abs/2305.06010. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06010.RecedingHorizon

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Closed-Loop Exponential Stability and One-Step Performance-Loss Bounds

Formalizes the closed-loop exponential stability analysis for receding-horizon control
(both for general horizon $T \ge 1$ and explicitly for the one-step lookahead scheme) and the
infinite-horizon performance-loss bound for the one-step policy under standard Lean axioms.

Key results:
- `hermMinEigenvalue`: totalized minimum eigenvalue helper for real Hermitian matrices.
- `rh_lyapunov_decrease` and `mpc_exponential_stable`: Lyapunov decrease and closed-loop
  exponential stability for the $T$-step receding-horizon policy.
- `oneStepOmegaBar`, `oneStepOmegaMin`, `oneStepStageMatrix`, `oneStepLambdaMin`,
  `oneStep_lyapunov_decrease`, `oneStep_value_bounds`, and `mpc_1step_exponential_stable`:
  explicit exponential decay rate and overshoot constant for the one-step policy.
- `riccati_monotone`: Loewner monotonicity of the lifted Riccati operator on positive definite
  matrices.
- `liftedValue_one_sub_le`: sharp repaired one-step value-function perturbation bound replacing
  the norm factor $\|P\|_2$ by $\|\mathcal{R}_t(P)\|_2$.
- `infRiccatiNormSup`, `oneStep_stageCost_summable`, and `oneStep_regret_bound`: summability
  of closed-loop stage costs and explicit upper bound on infinite-horizon performance loss.
-/

public section

namespace Papers.arxiv_2305_06010

noncomputable section

open Filter Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Topology

section PrivateHelpers

private lemma dotProduct_self_nonneg' {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma posSemidef_quad_nonneg' {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (v : ι → ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v

private lemma dotProduct_le_of_le' {ι : Type*} [Fintype ι] {M₁ M₂ : Matrix ι ι ℝ}
    (h : M₁ ≤ M₂) (v : ι → ℝ) : v ⬝ᵥ (M₁ *ᵥ v) ≤ v ⬝ᵥ (M₂ *ᵥ v) := by
  have hnn := posSemidef_quad_nonneg' (Matrix.le_iff.mp h) v
  rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
  exact hnn

private lemma mulVec_dot' {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma norm_toLp_sq_eq_dot' {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma posSemidef_quad_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ ‖M‖ * (x ⬝ᵥ x) := by
  rw [hM.l2_opNorm_eq_maxEigenvalue]
  simpa only [mul_comm (x ⬝ᵥ x)] using hM.isHermitian.dotProduct_le_maxEigenvalue_mul x

private lemma posDef_l2_opNorm_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : 0 < ‖M‖ := by
  rw [hM.posSemidef.l2_opNorm_eq_maxEigenvalue]
  exact hM.minEigenvalue_pos.trans_le hM.isHermitian.minEigenvalue_le_maxEigenvalue

private lemma minEigenvalue_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    hA.minEigenvalue ≤ hB.minEigenvalue := by
  obtain ⟨i, hi⟩ := hB.isLeast_range_eigenvalues_minEigenvalue.1
  set v : ι → ℝ := (hB.eigenvectorBasis i).ofLp
  have hv : v ⬝ᵥ v = 1 := by
    have h1 : ‖hB.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hB.eigenvectorBasis.norm_eq_one i, one_pow]
    rwa [norm_toLp_sq_eq_dot'] at h1
  have h1 := hA.minEigenvalue_mul_dotProduct_le v
  rw [hv, mul_one] at h1
  have h2 : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := dotProduct_le_of_le' hAB v
  have h3 : v ⬝ᵥ (B *ᵥ v) = hB.minEigenvalue := by
    rw [hB.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv, mul_one, hi]
  exact (h1.trans h2).trans_eq h3

private lemma liftedB_mulVecLin_surjective' {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (sys : LtvSystemData n m) (d t : ℕ)
    (hBB : (liftedB sys d t * (liftedB sys d t)ᵀ).PosDef) :
    Function.Surjective (liftedB sys d t).mulVecLin := fun y ↦ by
  refine ⟨(liftedB sys d t)ᵀ *ᵥ ((liftedB sys d t * (liftedB sys d t)ᵀ)⁻¹ *ᵥ y), ?_⟩
  change liftedB sys d t *ᵥ
    ((liftedB sys d t)ᵀ *ᵥ ((liftedB sys d t * (liftedB sys d t)ᵀ)⁻¹ *ᵥ y)) = y
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hBB.isUnit),
    Matrix.one_mulVec]

end PrivateHelpers

/-! ### Hermitian Minimum Eigenvalue Helper -/

section HermMinEigenvalue

/-- Minimum eigenvalue of a real matrix when it is Hermitian, and `0` otherwise. -/
def hermMinEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) : ℝ :=
  if h : M.IsHermitian then h.minEigenvalue else 0

/-- Definitional unfolding of `hermMinEigenvalue`. -/
theorem hermMinEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    hermMinEigenvalue M = if h : M.IsHermitian then h.minEigenvalue else 0 := by
  rfl

/-- Evaluation of `hermMinEigenvalue` on a Hermitian matrix. -/
theorem hermMinEigenvalue_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (h : M.IsHermitian) :
    hermMinEigenvalue M = h.minEigenvalue := by
  rw [hermMinEigenvalue_def]
  split_ifs
  rfl

/-- Evaluation of `hermMinEigenvalue` on a symmetric real matrix. -/
@[simp] theorem hermMinEigenvalue_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (h : M.IsSymm) :
    hermMinEigenvalue M = (Matrix.isHermitian_iff_isSymm.mpr h).minEigenvalue :=
  hermMinEigenvalue_of_isHermitian (Matrix.isHermitian_iff_isSymm.mpr h)

private lemma hermMinEigenvalue_mul_dotProduct_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x : ι → ℝ) :
    hermMinEigenvalue M * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  rw [hermMinEigenvalue_of_isHermitian hM]
  exact hM.minEigenvalue_mul_dotProduct_le x

private lemma hermMinEigenvalue_mono {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    hermMinEigenvalue A ≤ hermMinEigenvalue B := by
  rw [hermMinEigenvalue_of_isHermitian hA, hermMinEigenvalue_of_isHermitian hB]
  exact minEigenvalue_le_of_le hA hB hAB

private lemma hermMinEigenvalue_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    hermMinEigenvalue M ≤ ‖M‖ := by
  rw [hermMinEigenvalue_of_isHermitian hM.isHermitian, hM.l2_opNorm_eq_maxEigenvalue]
  exact hM.isHermitian.minEigenvalue_le_maxEigenvalue

end HermMinEigenvalue

/-! ### Closed-Loop Stability for One-Step and Multi-Step Receding-Horizon Policies -/

section ClosedLoopStability

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma oneStep_stage_balance (sys : LtvSystemData n m) (d t : ℕ)
    {Xnext : Matrix n n ℝ} (hX : Xnext.PosSemidef) (χ : n → ℝ) :
    let u := oneStepPolicy sys d t Xnext χ
    let xnext := liftedA sys d t *ᵥ χ + liftedB sys d t *ᵥ u
    χ ⬝ᵥ (liftedQ sys d t *ᵥ χ) + u ⬝ᵥ (liftedR sys d t *ᵥ u) +
        xnext ⬝ᵥ (Xnext *ᵥ xnext) =
      χ ⬝ᵥ (liftedRiccati sys d t Xnext *ᵥ χ) := by
  intro u xnext
  have hcomp := Matrix.lqr_step_completion_of_squares
    (liftedA sys d t) (liftedB sys d t) (liftedQ sys d t) (posDef_liftedR sys d t) hX χ u
  have hzero : u + Matrix.lqrGain (liftedA sys d t) (liftedB sys d t) (liftedR sys d t) Xnext *ᵥ
      χ = 0 := by
    rw [show u = -(oneStepGain sys d t Xnext *ᵥ χ) from oneStepPolicy_def sys d t Xnext χ,
      oneStepGain_def]
    exact neg_add_cancel _
  rw [hzero, zero_dotProduct, add_zero, ← liftedRiccati_def] at hcomp
  exact hcomp

/-- Uniform upper bound constant `ω̄ = sup_t ‖ℛ_t(X̂_{t+1})‖₂` for the one-step value function. -/
def oneStepOmegaBar (sys : LtvSystemData n m) (d : ℕ) (Xhat : ℕ → Matrix n n ℝ) : ℝ :=
  ⨆ t : ℕ, ‖liftedRiccati sys d t (Xhat (t + 1))‖

/-- Definitional formula for `oneStepOmegaBar`. -/
theorem oneStepOmegaBar_def (sys : LtvSystemData n m) (d : ℕ) (Xhat : ℕ → Matrix n n ℝ) :
    oneStepOmegaBar sys d Xhat = ⨆ t : ℕ, ‖liftedRiccati sys d t (Xhat (t + 1))‖ := by
  rfl

/-- Uniform lower bound constant `ω̲ = inf_t λ_min(ℛ_t(X̂_{t+1}))` for the one-step value
function. -/
def oneStepOmegaMin [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) : ℝ :=
  ⨅ t : ℕ, hermMinEigenvalue (liftedRiccati sys d t (Xhat (t + 1)))

/-- Definitional formula for `oneStepOmegaMin`. -/
theorem oneStepOmegaMin_def [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) :
    oneStepOmegaMin sys d Xhat =
      ⨅ t : ℕ, hermMinEigenvalue (liftedRiccati sys d t (Xhat (t + 1))) := by
  rfl

/-- Closed-loop stage-cost quadratic matrix `Q̃_t + K_tᵀ R̃_t K_t` associated with the one-step
lookahead policy. -/
def oneStepStageMatrix (sys : LtvSystemData n m) (d : ℕ) (Xhat : ℕ → Matrix n n ℝ)
    (t : ℕ) : Matrix n n ℝ :=
  liftedQ sys d t +
    (oneStepGain sys d t (Xhat (t + 1)))ᵀ * liftedR sys d t *
      oneStepGain sys d t (Xhat (t + 1))

/-- Definitional formula for `oneStepStageMatrix`. -/
theorem oneStepStageMatrix_def (sys : LtvSystemData n m) (d : ℕ) (Xhat : ℕ → Matrix n n ℝ)
    (t : ℕ) :
    oneStepStageMatrix sys d Xhat t =
      liftedQ sys d t +
        (oneStepGain sys d t (Xhat (t + 1)))ᵀ * liftedR sys d t *
          oneStepGain sys d t (Xhat (t + 1)) := by
  rfl

/-- Uniform stage-cost coercivity constant `λ̲ = inf_t λ_min(Q̃_t + K_tᵀ R̃_t K_t)`. -/
def oneStepLambdaMin [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) : ℝ :=
  ⨅ t : ℕ, hermMinEigenvalue (oneStepStageMatrix sys d Xhat t)

/-- Definitional formula for `oneStepLambdaMin`. -/
theorem oneStepLambdaMin_def [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) :
    oneStepLambdaMin sys d Xhat =
      ⨅ t : ℕ, hermMinEigenvalue (oneStepStageMatrix sys d Xhat t) := by
  rfl

private lemma isHermitian_oneStepStageMatrix (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) (t : ℕ) :
    (oneStepStageMatrix sys d Xhat t).IsHermitian := by
  rw [oneStepStageMatrix_def]
  have hQ : (liftedQ sys d t).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d t)
  have hK : ((oneStepGain sys d t (Xhat (t + 1)))ᵀ * liftedR sys d t *
      oneStepGain sys d t (Xhat (t + 1))).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      ((posDef_liftedR sys d t).posSemidef.conjTranspose_mul_mul_same
        (oneStepGain sys d t (Xhat (t + 1)))).isHermitian
  exact hQ.add hK

private lemma quad_oneStepStageMatrix (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) (t : ℕ) (χ : n → ℝ) :
    let u := oneStepPolicy sys d t (Xhat (t + 1)) χ
    χ ⬝ᵥ (oneStepStageMatrix sys d Xhat t *ᵥ χ) =
      χ ⬝ᵥ (liftedQ sys d t *ᵥ χ) + u ⬝ᵥ (liftedR sys d t *ᵥ u) := by
  intro u
  set K := oneStepGain sys d t (Xhat (t + 1))
  have hu : u = -(K *ᵥ χ) := oneStepPolicy_def sys d t (Xhat (t + 1)) χ
  rw [oneStepStageMatrix_def, Matrix.add_mulVec, dotProduct_add]
  congr 1
  rw [hu, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, mulVec_dot',
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma liftedQ_le_oneStepStageMatrix (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) (t : ℕ) :
    liftedQ sys d t ≤ oneStepStageMatrix sys d Xhat t := by
  rw [oneStepStageMatrix_def, Matrix.le_iff, add_sub_cancel_left]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posDef_liftedR sys d t).posSemidef.conjTranspose_mul_mul_same
      (oneStepGain sys d t (Xhat (t + 1)))

private lemma oneStepStageMatrix_le_liftedRiccati (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) (t : ℕ) (hX : (Xhat (t + 1)).PosSemidef) :
    oneStepStageMatrix sys d Xhat t ≤ liftedRiccati sys d t (Xhat (t + 1)) := by
  rw [Matrix.le_iff]
  have hherm :
      (liftedRiccati sys d t (Xhat (t + 1)) - oneStepStageMatrix sys d Xhat t).IsHermitian :=
    (posSemidef_liftedRiccati sys d t hX).isHermitian.sub
      (isHermitian_oneStepStageMatrix sys d Xhat t)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun χ ↦ ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg, quad_oneStepStageMatrix]
  have hbal := oneStep_stage_balance sys d t hX χ
  dsimp only at hbal
  have hnn := posSemidef_quad_nonneg' hX
    (liftedA sys d t *ᵥ χ + liftedB sys d t *ᵥ oneStepPolicy sys d t (Xhat (t + 1)) χ)
  linarith

/-- Uniform upper boundedness of the sequence `t ↦ ‖ℛ_t(X̂_{t+1})‖₂`. -/
theorem bddAbove_l2_opNorm_liftedRiccati_seq [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d)
    (Xhat : ℕ → Matrix n n ℝ) (hX_pos : ∀ t, (Xhat (t + 1)).PosDef) :
    BddAbove (Set.range fun t : ℕ ↦ ‖liftedRiccati sys d t (Xhat (t + 1))‖) := by
  obtain ⟨M, _, hM⟩ := liftedRiccati_uniform_upper_bound sys d hb hu
  refine ⟨M, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (hM t (Xhat (t + 1)) (hX_pos t).posSemidef).1

/-- Pointwise dominance of `oneStepOmegaBar` over `‖ℛ_t(X̂_{t+1})‖₂`. -/
theorem l2_opNorm_liftedRiccati_le_oneStepOmegaBar [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d)
    (Xhat : ℕ → Matrix n n ℝ) (hX_pos : ∀ t, (Xhat (t + 1)).PosDef) (t : ℕ) :
    ‖liftedRiccati sys d t (Xhat (t + 1))‖ ≤ oneStepOmegaBar sys d Xhat := by
  rw [oneStepOmegaBar_def]
  exact le_ciSup (bddAbove_l2_opNorm_liftedRiccati_seq sys d hb hu Xhat hX_pos) t

/-- Strict positivity of `oneStepOmegaBar`. -/
theorem oneStepOmegaBar_pos [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d)
    (Xhat : ℕ → Matrix n n ℝ) (hX_pos : ∀ t, (Xhat (t + 1)).PosDef) :
    0 < oneStepOmegaBar sys d Xhat :=
  (posDef_l2_opNorm_pos
    (posDef_liftedRiccati_of_posSemidef sys d hu 0 (hX_pos 0).posSemidef)).trans_le
    (l2_opNorm_liftedRiccati_le_oneStepOmegaBar sys d hb hu Xhat hX_pos 0)

/-- Uniform lower boundedness of the sequence `t ↦ λ_min(ℛ_t(X̂_{t+1}))`. -/
theorem bddBelow_minEigenvalue_liftedRiccati_seq [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hu : HasUniformLiftedCtrlObs sys d) (Xhat : ℕ → Matrix n n ℝ)
    (hX_pos : ∀ t, (Xhat (t + 1)).PosDef) :
    BddBelow
      (Set.range fun t : ℕ ↦ hermMinEigenvalue (liftedRiccati sys d t (Xhat (t + 1)))) := by
  obtain ⟨qMin, _, hQ⟩ := liftedQ_posDef_and_inv_l2_opNorm_le sys d hu
  refine ⟨qMin, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  have hR_herm := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_liftedRiccati sys d t (hX_pos t).isHermitian.isSymm)
  rw [hermMinEigenvalue_of_isHermitian hR_herm]
  exact (hQ t).2.1.trans (minEigenvalue_liftedQ_le_liftedRiccati sys d t (hX_pos t).posSemidef)

/-- Pointwise lower bound by `oneStepOmegaMin` on `λ_min(ℛ_t(X̂_{t+1}))`. -/
theorem oneStepOmegaMin_le_hermMinEigenvalue [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hu : HasUniformLiftedCtrlObs sys d) (Xhat : ℕ → Matrix n n ℝ)
    (hX_pos : ∀ t, (Xhat (t + 1)).PosDef) (t : ℕ) :
    oneStepOmegaMin sys d Xhat ≤ hermMinEigenvalue (liftedRiccati sys d t (Xhat (t + 1))) := by
  rw [oneStepOmegaMin_def]
  exact ciInf_le (bddBelow_minEigenvalue_liftedRiccati_seq sys d hu Xhat hX_pos) t

/-- Strict positivity of `oneStepOmegaMin`. -/
theorem oneStepOmegaMin_pos [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hu : HasUniformLiftedCtrlObs sys d) (Xhat : ℕ → Matrix n n ℝ)
    (hX_pos : ∀ t, (Xhat (t + 1)).PosDef) :
    0 < oneStepOmegaMin sys d Xhat := by
  obtain ⟨qMin, hqMin, hQ⟩ := liftedQ_posDef_and_inv_l2_opNorm_le sys d hu
  rw [oneStepOmegaMin_def]
  refine hqMin.trans_le (le_ciInf fun t ↦ ?_)
  have hR_herm := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_liftedRiccati sys d t (hX_pos t).isHermitian.isSymm)
  rw [hermMinEigenvalue_of_isHermitian hR_herm]
  exact (hQ t).2.1.trans (minEigenvalue_liftedQ_le_liftedRiccati sys d t (hX_pos t).posSemidef)

private lemma bddBelow_oneStepStageMatrix_minEigenvalue [Nonempty n] (sys : LtvSystemData n m)
    (d : ℕ) (hu : HasUniformLiftedCtrlObs sys d) (Xhat : ℕ → Matrix n n ℝ) :
    BddBelow (Set.range fun t : ℕ ↦ hermMinEigenvalue (oneStepStageMatrix sys d Xhat t)) := by
  obtain ⟨qMin, _, hQ⟩ := liftedQ_posDef_and_inv_l2_opNorm_le sys d hu
  refine ⟨qMin, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hQ_herm := Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d t)
  have hle := hermMinEigenvalue_mono hQ_herm (isHermitian_oneStepStageMatrix sys d Xhat t)
    (liftedQ_le_oneStepStageMatrix sys d Xhat t)
  rw [hermMinEigenvalue_of_isHermitian hQ_herm] at hle
  exact (hQ t).2.1.trans hle

/-- Pointwise lower bound by `oneStepLambdaMin` on `λ_min(Q̃_t + K_tᵀ R̃_t K_t)`. -/
theorem oneStepLambdaMin_le_hermMinEigenvalue [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hu : HasUniformLiftedCtrlObs sys d) (Xhat : ℕ → Matrix n n ℝ) (t : ℕ) :
    oneStepLambdaMin sys d Xhat ≤ hermMinEigenvalue (oneStepStageMatrix sys d Xhat t) := by
  rw [oneStepLambdaMin_def]
  exact ciInf_le (bddBelow_oneStepStageMatrix_minEigenvalue sys d hu Xhat) t

/-- Positivity and upper bound `0 < λ̲ ≤ ω̄` for the one-step stage-cost coercivity constant. -/
theorem oneStepLambdaMin_pos_and_le_omegaBar [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d)
    (Xhat : ℕ → Matrix n n ℝ) (hX_pos : ∀ t, (Xhat (t + 1)).PosDef) :
    0 < oneStepLambdaMin sys d Xhat ∧
      oneStepLambdaMin sys d Xhat ≤ oneStepOmegaBar sys d Xhat := by
  obtain ⟨qMin, hqMin, hQ⟩ := liftedQ_posDef_and_inv_l2_opNorm_le sys d hu
  refine ⟨?_, ?_⟩
  · rw [oneStepLambdaMin_def]
    refine hqMin.trans_le (le_ciInf fun t ↦ ?_)
    have hQ_herm := Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d t)
    have hle := hermMinEigenvalue_mono hQ_herm (isHermitian_oneStepStageMatrix sys d Xhat t)
      (liftedQ_le_oneStepStageMatrix sys d Xhat t)
    rw [hermMinEigenvalue_of_isHermitian hQ_herm] at hle
    exact (hQ t).2.1.trans hle
  · have hR0_psd := posSemidef_liftedRiccati sys d 0 (hX_pos 0).posSemidef
    calc oneStepLambdaMin sys d Xhat
        ≤ hermMinEigenvalue (oneStepStageMatrix sys d Xhat 0) :=
          oneStepLambdaMin_le_hermMinEigenvalue sys d hu Xhat 0
      _ ≤ hermMinEigenvalue (liftedRiccati sys d 0 (Xhat 1)) :=
          hermMinEigenvalue_mono (isHermitian_oneStepStageMatrix sys d Xhat 0) hR0_psd.isHermitian
            (oneStepStageMatrix_le_liftedRiccati sys d Xhat 0 (hX_pos 0).posSemidef)
      _ ≤ ‖liftedRiccati sys d 0 (Xhat 1)‖ := hermMinEigenvalue_le_l2_opNorm hR0_psd
      _ ≤ oneStepOmegaBar sys d Xhat :=
          l2_opNorm_liftedRiccati_le_oneStepOmegaBar sys d hb hu Xhat hX_pos 0

/-- Quadratic sandwich for the one-step value function `W_1(t, χ, X̂_{t+1})`. -/
theorem oneStep_value_bounds [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d)
    (Xhat : ℕ → Matrix n n ℝ) (hX_pos : ∀ t, (Xhat (t + 1)).PosDef) (t : ℕ) (χ : n → ℝ) :
    oneStepOmegaMin sys d Xhat * (χ ⬝ᵥ χ) ≤ liftedValue sys d t 1 χ (Xhat (t + 1)) ∧
      liftedValue sys d t 1 χ (Xhat (t + 1)) ≤ oneStepOmegaBar sys d Xhat * (χ ⬝ᵥ χ) := by
  rw [liftedValue_eq_quad sys d t 1 χ (hX_pos t).posSemidef, liftedRiccatiIter_one]
  have hR_psd := posSemidef_liftedRiccati sys d t (hX_pos t).posSemidef
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (oneStepOmegaMin_le_hermMinEigenvalue sys d hu Xhat hX_pos t)
      (dotProduct_self_nonneg' χ)).trans
      (hermMinEigenvalue_mul_dotProduct_le hR_psd.isHermitian χ)
  · exact (posSemidef_quad_le_l2_opNorm hR_psd χ).trans
      (mul_le_mul_of_nonneg_right
        (l2_opNorm_liftedRiccati_le_oneStepOmegaBar sys d hb hu Xhat hX_pos t)
        (dotProduct_self_nonneg' χ))

private lemma liftedTrajectory_oneStepClosedLoopControl (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) (ξ : n → ℝ) :
    liftedTrajectory sys d 0 ξ (oneStepClosedLoopControl sys d Xhat ξ) =
      oneStepClosedLoopTrajectory sys d Xhat ξ := by
  rw [oneStepClosedLoopControl_def, oneStepClosedLoopTrajectory_def]
  exact liftedTrajectory_liftedFeedbackControl sys d 0
    (fun s ↦ oneStepGain sys d s (Xhat (s + 1))) ξ

private lemma oneStepClosedLoop_stage_balance (sys : LtvSystemData n m) (d : ℕ)
    (Xhat : ℕ → Matrix n n ℝ) (hX_pos : ∀ t, (Xhat (t + 1)).PosDef) (ξ : n → ℝ) (t : ℕ) :
    let x := oneStepClosedLoopTrajectory sys d Xhat ξ
    let u := oneStepClosedLoopControl sys d Xhat ξ
    x t ⬝ᵥ (liftedQ sys d t *ᵥ x t) + u t ⬝ᵥ (liftedR sys d t *ᵥ u t) +
        x (t + 1) ⬝ᵥ (Xhat (t + 1) *ᵥ x (t + 1)) =
      liftedValue sys d t 1 (x t) (Xhat (t + 1)) := by
  intro x u
  have hu_eq : u t = oneStepPolicy sys d t (Xhat (t + 1)) (x t) :=
    oneStepClosedLoopControl_apply sys d Xhat ξ t
  have hx_next : x (t + 1) = liftedA sys d t *ᵥ x t + liftedB sys d t *ᵥ u t := by
    rw [hu_eq]
    exact oneStepClosedLoopTrajectory_succ sys d Xhat ξ t
  have hbal := oneStep_stage_balance sys d t (hX_pos t).posSemidef (x t)
  dsimp only at hbal
  rw [← hu_eq, ← hx_next] at hbal
  rw [liftedValue_eq_quad sys d t 1 (x t) (hX_pos t).posSemidef, liftedRiccatiIter_one]
  exact hbal

/-- One-step Lyapunov decrease inequality along the one-step closed-loop trajectory. -/
theorem oneStep_lyapunov_decrease [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hu : HasUniformLiftedCtrlObs sys d) (Xhat : ℕ → Matrix n n ℝ)
    (hX_pos : ∀ t, (Xhat (t + 1)).PosDef)
    (hX_dec : ∀ t, 1 ≤ t → liftedRiccati sys d t (Xhat (t + 1)) ≤ Xhat t)
    (ξ : n → ℝ) (t : ℕ) :
    let x := oneStepClosedLoopTrajectory sys d Xhat ξ
    let u := oneStepClosedLoopControl sys d Xhat ξ
    liftedValue sys d (t + 1) 1 (x (t + 1)) (Xhat (t + 2)) -
        liftedValue sys d t 1 (x t) (Xhat (t + 1)) ≤
      -(x t ⬝ᵥ (liftedQ sys d t *ᵥ x t)) - u t ⬝ᵥ (liftedR sys d t *ᵥ u t) ∧
    -(x t ⬝ᵥ (liftedQ sys d t *ᵥ x t)) - u t ⬝ᵥ (liftedR sys d t *ᵥ u t) ≤
      -(oneStepLambdaMin sys d Xhat * (x t ⬝ᵥ x t)) := by
  intro x u
  have hbal := oneStepClosedLoop_stage_balance sys d Xhat hX_pos ξ t
  dsimp only at hbal
  have hW_next : liftedValue sys d (t + 1) 1 (x (t + 1)) (Xhat (t + 2)) =
      x (t + 1) ⬝ᵥ (liftedRiccati sys d (t + 1) (Xhat (t + 2)) *ᵥ x (t + 1)) := by
    rw [liftedValue_eq_quad sys d (t + 1) 1 (x (t + 1)) (hX_pos (t + 1)).posSemidef,
      liftedRiccatiIter_one]
  have hdec : x (t + 1) ⬝ᵥ (liftedRiccati sys d (t + 1) (Xhat (t + 2)) *ᵥ x (t + 1)) ≤
      x (t + 1) ⬝ᵥ (Xhat (t + 1) *ᵥ x (t + 1)) :=
    dotProduct_le_of_le' (hX_dec (t + 1) (Nat.succ_le_succ (Nat.zero_le t))) (x (t + 1))
  refine ⟨by linarith, ?_⟩
  have hquad := quad_oneStepStageMatrix sys d Xhat t (x t)
  dsimp only at hquad
  rw [← oneStepClosedLoopControl_apply sys d Xhat ξ t] at hquad
  have hlb : oneStepLambdaMin sys d Xhat * (x t ⬝ᵥ x t) ≤
      x t ⬝ᵥ (oneStepStageMatrix sys d Xhat t *ᵥ x t) :=
    (mul_le_mul_of_nonneg_right (oneStepLambdaMin_le_hermMinEigenvalue sys d hu Xhat t)
      (dotProduct_self_nonneg' (x t))).trans
      (hermMinEigenvalue_mul_dotProduct_le (isHermitian_oneStepStageMatrix sys d Xhat t) (x t))
  linarith

/-- Explicit closed-loop exponential stability for the one-step receding-horizon policy. -/
theorem mpc_1step_exponential_stable [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d)
    (Xhat : ℕ → Matrix n n ℝ) (hX_pos : ∀ t, (Xhat (t + 1)).PosDef)
    (_hX_bdd : ∃ M : ℝ, ∀ t, ‖Xhat (t + 1)‖ ≤ M)
    (hX_dec : ∀ t, 1 ≤ t → liftedRiccati sys d t (Xhat (t + 1)) ≤ Xhat t) :
    let ωBar := oneStepOmegaBar sys d Xhat
    let ωMin := oneStepOmegaMin sys d Xhat
    let lamMin := oneStepLambdaMin sys d Xhat
    (0 < ωBar ∧ 0 < ωMin ∧ 0 < lamMin ∧ lamMin ≤ ωBar) ∧
    ∀ (ξ : n → ℝ) (t : ℕ),
      let x := oneStepClosedLoopTrajectory sys d Xhat ξ
      x t ⬝ᵥ x t ≤ (ωBar / ωMin) * (1 - lamMin / ωBar) ^ t * (ξ ⬝ᵥ ξ) := by
  intro ωBar ωMin lamMin
  have hωBar : 0 < ωBar := oneStepOmegaBar_pos sys d hb hu Xhat hX_pos
  have hωMin : 0 < ωMin := oneStepOmegaMin_pos sys d hu Xhat hX_pos
  obtain ⟨hlamMin, hlam_le⟩ := oneStepLambdaMin_pos_and_le_omegaBar sys d hb hu Xhat hX_pos
  refine ⟨⟨hωBar, hωMin, hlamMin, hlam_le⟩, fun ξ t ↦ ?_⟩
  intro x
  let ρ : ℝ := 1 - lamMin / ωBar
  have hρ_nn : 0 ≤ ρ := by
    dsimp only [ρ]
    have hdiv : lamMin / ωBar ≤ 1 := (div_le_one hωBar).mpr hlam_le
    linarith
  have hW_decay : ∀ k : ℕ,
      liftedValue sys d k 1 (x k) (Xhat (k + 1)) ≤
        ρ ^ k * liftedValue sys d 0 1 ξ (Xhat 1) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, x, oneStepClosedLoopTrajectory_zero, zero_add]
      exact le_rfl
    | succ k ih =>
      obtain ⟨hdec1, hdec2⟩ := oneStep_lyapunov_decrease sys d hu Xhat hX_pos hX_dec ξ k
      have hdec : liftedValue sys d (k + 1) 1 (x (k + 1)) (Xhat (k + 2)) -
          liftedValue sys d k 1 (x k) (Xhat (k + 1)) ≤ -(lamMin * (x k ⬝ᵥ x k)) :=
        hdec1.trans hdec2
      have hW_ub := (oneStep_value_bounds sys d hb hu Xhat hX_pos k (x k)).2
      have hstep : liftedValue sys d (k + 1) 1 (x (k + 1)) (Xhat (k + 2)) ≤
          ρ * liftedValue sys d k 1 (x k) (Xhat (k + 1)) := by
        have hmul : (lamMin / ωBar) * liftedValue sys d k 1 (x k) (Xhat (k + 1)) ≤
            lamMin * (x k ⬝ᵥ x k) := by
          calc (lamMin / ωBar) * liftedValue sys d k 1 (x k) (Xhat (k + 1))
              ≤ (lamMin / ωBar) * (ωBar * (x k ⬝ᵥ x k)) :=
                mul_le_mul_of_nonneg_left hW_ub (div_nonneg hlamMin.le hωBar.le)
            _ = lamMin * (x k ⬝ᵥ x k) := by field_simp [hωBar.ne']
        dsimp only [ρ]
        linarith
      calc liftedValue sys d (k + 1) 1 (x (k + 1)) (Xhat (k + 2))
          ≤ ρ * liftedValue sys d k 1 (x k) (Xhat (k + 1)) := hstep
        _ ≤ ρ * (ρ ^ k * liftedValue sys d 0 1 ξ (Xhat 1)) :=
            mul_le_mul_of_nonneg_left ih hρ_nn
        _ = ρ ^ (k + 1) * liftedValue sys d 0 1 ξ (Xhat 1) := by rw [pow_succ', mul_assoc]
  have hlo := (oneStep_value_bounds sys d hb hu Xhat hX_pos t (x t)).1
  have hW0_ub := (oneStep_value_bounds sys d hb hu Xhat hX_pos 0 ξ).2
  have hchain : ωMin * (x t ⬝ᵥ x t) ≤ ρ ^ t * (ωBar * (ξ ⬝ᵥ ξ)) :=
    (hlo.trans (hW_decay t)).trans (mul_le_mul_of_nonneg_left hW0_ub (pow_nonneg hρ_nn t))
  rw [show (ωBar / ωMin) * ρ ^ t * (ξ ⬝ᵥ ξ) = (ρ ^ t * (ωBar * (ξ ⬝ᵥ ξ))) / ωMin by ring]
  exact (le_div_iff₀ hωMin).mpr (by linarith)

/-- Lyapunov decrease inequality for the `T`-step receding-horizon value function along the
closed-loop trajectory. -/
theorem rh_lyapunov_decrease (sys : LtvSystemData n m) (d : ℕ) {T : ℕ} (hT : 0 < T)
    (X : ℕ → Matrix n n ℝ) (hX_pos : ∀ t, (X (t + T)).PosDef)
    (hX_dec : ∀ t, liftedRiccati sys d (t + T) (X (t + T + 1)) ≤ X (t + T))
    (ξ : n → ℝ) (t : ℕ) :
    let x := rhClosedLoopTrajectory sys d T X ξ
    let u := rhClosedLoopControl sys d T X ξ
    liftedValue sys d (t + 1) T (x (t + 1)) (X (t + 1 + T)) -
        liftedValue sys d t T (x t) (X (t + T)) ≤
      -(x t ⬝ᵥ (liftedQ sys d t *ᵥ x t)) - u t ⬝ᵥ (liftedR sys d t *ᵥ u t) := by
  intro x u
  let Xhat : ℕ → Matrix n n ℝ :=
    fun s ↦ liftedRiccatiIter sys d s (T - 1) (X (s + (T - 1)))
  have hT_eq : (T - 1) + 1 = T := Nat.sub_add_cancel hT
  have hXhat_psd : ∀ s : ℕ, (Xhat (s + 1)).PosSemidef := fun s ↦ by
    have hidx : s + 1 + (T - 1) = s + T := by omega
    dsimp only [Xhat]
    rw [hidx]
    exact posSemidef_liftedRiccatiIter sys d (s + 1) (T - 1) (hX_pos s).posSemidef
  have hric_eq : ∀ s : ℕ,
      liftedRiccati sys d s (Xhat (s + 1)) = liftedRiccatiIter sys d s T (X (s + T)) := fun s ↦ by
    have hidx : s + 1 + (T - 1) = s + T := by omega
    dsimp only [Xhat]
    rw [hidx, ← liftedRiccatiIter_succ, hT_eq]
  have hXhat_dec : liftedRiccati sys d (t + 1) (Xhat (t + 2)) ≤ Xhat (t + 1) := by
    rw [hric_eq (t + 1)]
    have hidx1 : t + 1 + (T - 1) = t + T := by omega
    have hidx2 : t + 1 + T = t + T + 1 := by omega
    have hX_next : (X (t + T + 1)).PosSemidef := by
      rw [← hidx2]
      exact (hX_pos (t + 1)).posSemidef
    dsimp only [Xhat]
    rw [hidx1, hidx2]
    have hsplit : liftedRiccatiIter sys d (t + 1) T (X (t + T + 1)) =
        liftedRiccatiIter sys d (t + 1) (T - 1)
          (liftedRiccati sys d (t + T) (X (t + T + 1))) := by
      have h1 := liftedRiccatiIter_add sys d (t + 1) (T - 1) 1 (X (t + T + 1))
      rw [hT_eq, hidx1, liftedRiccatiIter_one] at h1
      exact h1
    rw [hsplit]
    exact liftedRiccatiIter_mono sys d (t + 1) (T - 1)
      (posSemidef_liftedRiccati sys d (t + T) hX_next) (hX_dec t)
  have hx_eq : x = oneStepClosedLoopTrajectory sys d Xhat ξ :=
    rhClosedLoopTrajectory_eq_oneStep sys d hT X ξ
  have hu_eq : u = oneStepClosedLoopControl sys d Xhat ξ :=
    rhClosedLoopControl_eq_oneStep sys d hT X ξ
  have hut : u t = oneStepPolicy sys d t (Xhat (t + 1)) (x t) := by
    rw [hu_eq, hx_eq, oneStepClosedLoopControl_apply]
  have hx_next : x (t + 1) = liftedA sys d t *ᵥ x t + liftedB sys d t *ᵥ u t := by
    rw [hx_eq, oneStepClosedLoopTrajectory_succ, ← hx_eq, ← hut]
  have hbal := oneStep_stage_balance sys d t (hXhat_psd t) (x t)
  dsimp only at hbal
  rw [← hut, ← hx_next, hric_eq t] at hbal
  have hWt : liftedValue sys d t T (x t) (X (t + T)) =
      x t ⬝ᵥ (liftedRiccatiIter sys d t T (X (t + T)) *ᵥ x t) :=
    liftedValue_eq_quad sys d t T (x t) (hX_pos t).posSemidef
  have hWnext : liftedValue sys d (t + 1) T (x (t + 1)) (X (t + 1 + T)) =
      x (t + 1) ⬝ᵥ (liftedRiccatiIter sys d (t + 1) T (X (t + 1 + T)) *ᵥ x (t + 1)) :=
    liftedValue_eq_quad sys d (t + 1) T (x (t + 1)) (hX_pos (t + 1)).posSemidef
  have hle : x (t + 1) ⬝ᵥ (liftedRiccatiIter sys d (t + 1) T (X (t + 1 + T)) *ᵥ x (t + 1)) ≤
      x (t + 1) ⬝ᵥ (Xhat (t + 1) *ᵥ x (t + 1)) := by
    rw [← hric_eq (t + 1)]
    exact dotProduct_le_of_le' hXhat_dec (x (t + 1))
  linarith

/-- Closed-loop exponential stability for the `T`-step receding-horizon policy. -/
theorem mpc_exponential_stable [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) {T : ℕ} (hT : 0 < T)
    (X : ℕ → Matrix n n ℝ) (hX_pos : ∀ t, (X (t + T)).PosDef)
    (hX_bdd : ∃ M : ℝ, ∀ t, ‖X (t + T)‖ ≤ M)
    (hX_dec : ∀ t, liftedRiccati sys d (t + T) (X (t + T + 1)) ≤ X (t + T)) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (ξ : n → ℝ) (t : ℕ),
        let x := rhClosedLoopTrajectory sys d T X ξ
        x t ⬝ᵥ x t ≤ C * ρ ^ t * (ξ ⬝ᵥ ξ) := by
  let Xhat : ℕ → Matrix n n ℝ :=
    fun s ↦ liftedRiccatiIter sys d s (T - 1) (X (s + (T - 1)))
  have hT_eq : (T - 1) + 1 = T := Nat.sub_add_cancel hT
  have hXhat_pos : ∀ t : ℕ, (Xhat (t + 1)).PosDef := fun t ↦ by
    have hidx : t + 1 + (T - 1) = t + T := by omega
    dsimp only [Xhat]
    rw [hidx]
    cases hTm : T - 1 with
    | zero =>
      rw [liftedRiccatiIter_zero]
      exact hX_pos t
    | succ k =>
      rw [liftedRiccatiIter_succ]
      exact posDef_liftedRiccati_of_posSemidef sys d hu (t + 1)
        (posSemidef_liftedRiccatiIter sys d (t + 2) k (hX_pos t).posSemidef)
  have hXhat_bdd : ∃ M : ℝ, ∀ t, ‖Xhat (t + 1)‖ ≤ M := by
    cases hTm : T - 1 with
    | zero =>
      obtain ⟨M, hM⟩ := hX_bdd
      refine ⟨M, fun t ↦ ?_⟩
      have hidx : t + 1 + (T - 1) = t + T := by omega
      dsimp only [Xhat]
      rw [hidx, hTm, liftedRiccatiIter_zero]
      exact hM t
    | succ k =>
      obtain ⟨M, _, hM⟩ := liftedRiccati_uniform_upper_bound sys d hb hu
      refine ⟨M, fun t ↦ ?_⟩
      have hidx : t + 1 + (T - 1) = t + T := by omega
      dsimp only [Xhat]
      rw [hidx, hTm, liftedRiccatiIter_succ]
      exact (hM (t + 1) _ (posSemidef_liftedRiccatiIter sys d (t + 2) k (hX_pos t).posSemidef)).1
  have hXhat_dec : ∀ s, 1 ≤ s → liftedRiccati sys d s (Xhat (s + 1)) ≤ Xhat s := fun s hs ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
    have hidx1 : t + 1 + (T - 1) = t + T := by omega
    have hidx2 : t + 1 + 1 + (T - 1) = t + T + 1 := by omega
    have hidx3 : t + 1 + T = t + T + 1 := by omega
    have hX_next : (X (t + T + 1)).PosSemidef := by
      rw [← hidx3]
      exact (hX_pos (t + 1)).posSemidef
    dsimp only [Xhat]
    rw [hidx1, hidx2, ← liftedRiccatiIter_succ, hT_eq]
    have hsplit : liftedRiccatiIter sys d (t + 1) T (X (t + T + 1)) =
        liftedRiccatiIter sys d (t + 1) (T - 1)
          (liftedRiccati sys d (t + T) (X (t + T + 1))) := by
      have h1 := liftedRiccatiIter_add sys d (t + 1) (T - 1) 1 (X (t + T + 1))
      rw [hT_eq, hidx1, liftedRiccatiIter_one] at h1
      exact h1
    rw [hsplit]
    exact liftedRiccatiIter_mono sys d (t + 1) (T - 1)
      (posSemidef_liftedRiccati sys d (t + T) hX_next) (hX_dec t)
  obtain ⟨⟨hωBar, hωMin, hlamMin, hlam_le⟩, hstab⟩ :=
    mpc_1step_exponential_stable sys d hb hu Xhat hXhat_pos hXhat_bdd hXhat_dec
  refine ⟨oneStepOmegaBar sys d Xhat / oneStepOmegaMin sys d Xhat,
    1 - oneStepLambdaMin sys d Xhat / oneStepOmegaBar sys d Xhat,
    div_pos hωBar hωMin, ?_, ?_, fun ξ t ↦ ?_⟩
  · have hdiv : oneStepLambdaMin sys d Xhat / oneStepOmegaBar sys d Xhat ≤ 1 :=
      (div_le_one hωBar).mpr hlam_le
    linarith
  · have hdiv : 0 < oneStepLambdaMin sys d Xhat / oneStepOmegaBar sys d Xhat :=
      div_pos hlamMin hωBar
    linarith
  · intro x
    have hx_eq : x = oneStepClosedLoopTrajectory sys d Xhat ξ :=
      rhClosedLoopTrajectory_eq_oneStep sys d hT X ξ
    rw [hx_eq]
    exact hstab ξ t

end ClosedLoopStability

/-! ### Bounded Performance Loss with One-Step Lookahead -/

section PerformanceLossBound

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Loewner monotonicity of the lifted Riccati operator on positive definite matrices. -/
theorem riccati_monotone (sys : LtvSystemData n m) (d t : ℕ) {X P : Matrix n n ℝ}
    (_hX : X.PosDef) (hP : P.PosDef) (hPX : P ≤ X) :
    liftedRiccati sys d t P ≤ liftedRiccati sys d t X :=
  liftedRiccati_mono sys d t hP.posSemidef hPX

/-- Sharp repaired one-step value-function perturbation bound: for `P ≤ X` positive definite,
`W_1(t, χ, X) - W_1(t, χ, P) ≤ ‖ℛ_t(P)‖₂ * (χ ⬝ᵥ χ) * (exp(δ(X, P)) - 1)`.
This corrects the norm factor `‖P‖₂` to `‖ℛ_t(P)‖₂` (the literal statement with `‖P‖₂` is
refuted separately in `Errata.lean`). -/
theorem liftedValue_one_sub_le [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) {X P : Matrix n n ℝ}
    (hX : X.PosDef) (hP : P.PosDef) (hPX : P ≤ X) (χ : n → ℝ) :
    liftedValue sys d t 1 χ X - liftedValue sys d t 1 χ P ≤
      ‖liftedRiccati sys d t P‖ * (χ ⬝ᵥ χ) * (Real.exp (forstnerDist X P) - 1) := by
  rw [liftedValue_eq_quad sys d t 1 χ hX.posSemidef,
    liftedValue_eq_quad sys d t 1 χ hP.posSemidef, liftedRiccatiIter_one, liftedRiccatiIter_one]
  set RX := liftedRiccati sys d t X
  set RP := liftedRiccati sys d t P
  have hRX : RX.PosDef := posDef_liftedRiccati_of_posSemidef sys d hu t hX.posSemidef
  have hRP : RP.PosDef := posDef_liftedRiccati_of_posSemidef sys d hu t hP.posSemidef
  have hR_le : RP ≤ RX := liftedRiccati_mono sys d t hP.posSemidef hPX
  have hquad : χ ⬝ᵥ (RX *ᵥ χ) - χ ⬝ᵥ (RP *ᵥ χ) ≤ (χ ⬝ᵥ χ) * ‖RX - RP‖ :=
    (le_abs_self _).trans
      (abs_dotProduct_sub_le_l2_opNorm hRX.isHermitian.isSymm hRP.isHermitian.isSymm χ)
  have hdiff : ‖RX - RP‖ ≤ ‖RP‖ * (Real.exp (forstnerDist RX RP) - 1) :=
    l2_opNorm_sub_le_mul_exp_forstnerDist hRX hRP hR_le
  obtain ⟨_, _, hq⟩ := liftedQ_posDef_and_inv_l2_opNorm_le sys d hu
  obtain ⟨_, _, hA⟩ := liftedA_isUnit_and_inv_l2_opNorm_le sys d hu
  obtain ⟨_, _, hBB⟩ := liftedBBt_posDef_and_inv_l2_opNorm_le sys d hu
  have hB_surj := liftedB_mulVecLin_surjective' sys d t (hBB t).1
  have hparams :=
    riccatiStep_contraction_params (hA t).2.1 hB_surj (hq t).1 (posDef_liftedR sys d t)
  have hcontr := riccatiStep_forstnerDist_le (hA t).2.1 hB_surj (hq t).1 (posDef_liftedR sys d t)
    hX hP
  dsimp only at hparams hcontr
  have hdist : forstnerDist RX RP ≤ forstnerDist X P := by
    have hRX_eq : RX = Matrix.riccatiStep (liftedA sys d t) (liftedB sys d t)
        (liftedQ sys d t) (liftedR sys d t) X := liftedRiccati_def sys d t X
    have hRP_eq : RP = Matrix.riccatiStep (liftedA sys d t) (liftedB sys d t)
        (liftedQ sys d t) (liftedR sys d t) P := liftedRiccati_def sys d t P
    rw [hRX_eq, hRP_eq]
    exact hcontr.trans (mul_le_of_le_one_left (forstnerDist_nonneg X P) hparams.2.2.le)
  have hexp : Real.exp (forstnerDist RX RP) - 1 ≤ Real.exp (forstnerDist X P) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr hdist) 1
  calc χ ⬝ᵥ (RX *ᵥ χ) - χ ⬝ᵥ (RP *ᵥ χ)
      ≤ (χ ⬝ᵥ χ) * ‖RX - RP‖ := hquad
    _ ≤ (χ ⬝ᵥ χ) * (‖RP‖ * (Real.exp (forstnerDist RX RP) - 1)) :=
        mul_le_mul_of_nonneg_left hdiff (dotProduct_self_nonneg' χ)
    _ ≤ (χ ⬝ᵥ χ) * (‖RP‖ * (Real.exp (forstnerDist X P) - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (norm_nonneg RP))
          (dotProduct_self_nonneg' χ)
    _ = ‖RP‖ * (χ ⬝ᵥ χ) * (Real.exp (forstnerDist X P) - 1) := by ring

/-- Uniform operator-norm supremum `λ̄ = sup_t ‖P_t‖₂` of the infinite-horizon Riccati
solution. -/
def infRiccatiNormSup (sys : LtvSystemData n m) (d : ℕ) : ℝ :=
  ⨆ t : ℕ, ‖liftedInfRiccati sys d t‖

/-- Definitional formula for `infRiccatiNormSup`. -/
theorem infRiccatiNormSup_def (sys : LtvSystemData n m) (d : ℕ) :
    infRiccatiNormSup sys d = ⨆ t : ℕ, ‖liftedInfRiccati sys d t‖ := by
  rfl

/-- Uniform upper boundedness of `t ↦ ‖P_t‖₂`. -/
theorem bddAbove_l2_opNorm_liftedInfRiccati [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) :
    BddAbove (Set.range fun t : ℕ ↦ ‖liftedInfRiccati sys d t‖) := by
  obtain ⟨pBar, _, hP⟩ := l2_opNorm_liftedInfRiccati_le sys d hb hu
  refine ⟨pBar, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (hP t).1

/-- Pointwise bound `‖P_t‖₂ ≤ infRiccatiNormSup sys d`. -/
theorem l2_opNorm_liftedInfRiccati_le_infRiccatiNormSup [Nonempty n] (sys : LtvSystemData n m)
    (d : ℕ) (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) :
    ‖liftedInfRiccati sys d t‖ ≤ infRiccatiNormSup sys d := by
  rw [infRiccatiNormSup_def]
  exact le_ciSup (bddAbove_l2_opNorm_liftedInfRiccati sys d hb hu) t

/-- Strict positivity of `infRiccatiNormSup`. -/
theorem infRiccatiNormSup_pos [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) :
    0 < infRiccatiNormSup sys d :=
  (posDef_l2_opNorm_pos (posDef_liftedInfRiccati sys d hb hu 0)).trans_le
    (l2_opNorm_liftedInfRiccati_le_infRiccatiNormSup sys d hb hu 0)

/-- Summability of the lifted stage costs under the exponentially stabilizing one-step policy. -/
theorem oneStep_stageCost_summable [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d)
    (Xhat : ℕ → Matrix n n ℝ) (hX_pos : ∀ t, (Xhat (t + 1)).PosDef)
    (hX_bdd : ∃ M : ℝ, ∀ t, ‖Xhat (t + 1)‖ ≤ M)
    (hX_dec : ∀ t, 1 ≤ t → liftedRiccati sys d t (Xhat (t + 1)) ≤ Xhat t)
    (ξ : n → ℝ) :
    Summable (liftedStageCost sys d 0 ξ (oneStepClosedLoopControl sys d Xhat ξ)) := by
  obtain ⟨⟨hωBar, hωMin, hlamMin, hlam_le⟩, hstab⟩ :=
    mpc_1step_exponential_stable sys d hb hu Xhat hX_pos hX_bdd hX_dec
  let ωBar := oneStepOmegaBar sys d Xhat
  let ωMin := oneStepOmegaMin sys d Xhat
  let lamMin := oneStepLambdaMin sys d Xhat
  let ρ : ℝ := 1 - lamMin / ωBar
  have hρ_nn : 0 ≤ ρ := by
    dsimp only [ρ]
    have hdiv : lamMin / ωBar ≤ 1 := (div_le_one hωBar).mpr hlam_le
    linarith
  have hρ_lt : ρ < 1 := by
    dsimp only [ρ]
    have hdiv : 0 < lamMin / ωBar := div_pos hlamMin hωBar
    linarith
  have hgeom : Summable (fun t : ℕ ↦ (ωBar * (ωBar / ωMin) * (ξ ⬝ᵥ ξ)) * ρ ^ t) :=
    (summable_geometric_of_lt_one hρ_nn hρ_lt).mul_left _
  refine Summable.of_nonneg_of_le (liftedStageCost_nonneg sys d 0 ξ _) (fun t ↦ ?_) hgeom
  set x := oneStepClosedLoopTrajectory sys d Xhat ξ
  set u := oneStepClosedLoopControl sys d Xhat ξ
  have hbal := oneStepClosedLoop_stage_balance sys d Xhat hX_pos ξ t
  dsimp only at hbal
  have hnn : 0 ≤ x (t + 1) ⬝ᵥ (Xhat (t + 1) *ᵥ x (t + 1)) :=
    posSemidef_quad_nonneg' (hX_pos t).posSemidef (x (t + 1))
  have hstage_le : liftedStageCost sys d 0 ξ u t ≤ ωBar * (x t ⬝ᵥ x t) := by
    rw [liftedStageCost_def, liftedTrajectory_oneStepClosedLoopControl, Nat.zero_add]
    have hW := (oneStep_value_bounds sys d hb hu Xhat hX_pos t (x t)).2
    linarith
  calc liftedStageCost sys d 0 ξ u t
      ≤ ωBar * (x t ⬝ᵥ x t) := hstage_le
    _ ≤ ωBar * ((ωBar / ωMin) * ρ ^ t * (ξ ⬝ᵥ ξ)) :=
        mul_le_mul_of_nonneg_left (hstab ξ t) hωBar.le
    _ = ωBar * (ωBar / ωMin) * (ξ ⬝ᵥ ξ) * ρ ^ t := by ring

/-- Explicit infinite-horizon performance-loss bound for the one-step receding-horizon policy. -/
theorem oneStep_regret_bound [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d)
    (Xhat : ℕ → Matrix n n ℝ) (hX_pos : ∀ t, (Xhat (t + 1)).PosDef)
    (hX_bdd : ∃ M : ℝ, ∀ t, ‖Xhat (t + 1)‖ ≤ M)
    (η : ℝ) (hη : 0 < η)
    (hX_dec : ∀ t, 1 ≤ t → liftedRiccati sys d t (Xhat (t + 1)) ≤ Xhat t)
    (hX_ge : ∀ t, 1 ≤ t → liftedInfRiccati sys d t ≤ Xhat t)
    (hX_dist : ∀ t, 1 ≤ t → forstnerDist (Xhat t) (liftedInfRiccati sys d t) ≤ η)
    (ξ : n → ℝ) :
    let lamBar := infRiccatiNormSup sys d
    let ωBar := oneStepOmegaBar sys d Xhat
    let ωMin := oneStepOmegaMin sys d Xhat
    let lamMin := oneStepLambdaMin sys d Xhat
    perfLossReal sys d ξ (oneStepClosedLoopControl sys d Xhat ξ) ≤
      (lamBar / lamMin) * (ωBar / ωMin) * ωBar * (Real.exp η - 1) * (ξ ⬝ᵥ ξ) ∧
    perfLoss sys d ξ (oneStepClosedLoopControl sys d Xhat ξ) ≤
      ENNReal.ofReal
        ((lamBar / lamMin) * (ωBar / ωMin) * ωBar * (Real.exp η - 1) * (ξ ⬝ᵥ ξ)) := by
  intro lamBar ωBar ωMin lamMin
  obtain ⟨⟨hωBar, hωMin, hlamMin, hlam_le⟩, hstab⟩ :=
    mpc_1step_exponential_stable sys d hb hu Xhat hX_pos hX_bdd hX_dec
  have hlamBar : 0 < lamBar := infRiccatiNormSup_pos sys d hb hu
  have hexp_nn : 0 ≤ Real.exp η - 1 := sub_nonneg.mpr (Real.one_le_exp hη.le)
  let ρ : ℝ := 1 - lamMin / ωBar
  have hρ_nn : 0 ≤ ρ := by
    dsimp only [ρ]
    have hdiv : lamMin / ωBar ≤ 1 := (div_le_one hωBar).mpr hlam_le
    linarith
  have hρ_lt : ρ < 1 := by
    dsimp only [ρ]
    have hdiv : 0 < lamMin / ωBar := div_pos hlamMin hωBar
    linarith
  set x := oneStepClosedLoopTrajectory sys d Xhat ξ
  set u := oneStepClosedLoopControl sys d Xhat ξ
  have hstep_le : ∀ t : ℕ,
      liftedStageCost sys d 0 ξ u t ≤
        lamBar * (Real.exp η - 1) * (x t ⬝ᵥ x t) +
          (x t ⬝ᵥ (liftedInfRiccati sys d t *ᵥ x t) -
            x (t + 1) ⬝ᵥ (liftedInfRiccati sys d (t + 1) *ᵥ x (t + 1))) := fun t ↦ by
    have hbal := oneStepClosedLoop_stage_balance sys d Xhat hX_pos ξ t
    dsimp only at hbal
    have hstage_eq : liftedStageCost sys d 0 ξ u t =
        liftedValue sys d t 1 (x t) (Xhat (t + 1)) -
          x (t + 1) ⬝ᵥ (Xhat (t + 1) *ᵥ x (t + 1)) := by
      rw [liftedStageCost_def, liftedTrajectory_oneStepClosedLoopControl, Nat.zero_add]
      linarith
    have hW_P : liftedValue sys d t 1 (x t) (liftedInfRiccati sys d (t + 1)) =
        x t ⬝ᵥ (liftedInfRiccati sys d t *ᵥ x t) :=
      liftedValue_liftedInfRiccati sys d hb hu t 1 (x t)
    have hX_ge_t : liftedInfRiccati sys d (t + 1) ≤ Xhat (t + 1) :=
      hX_ge (t + 1) (Nat.succ_le_succ (Nat.zero_le t))
    have hnext_le : x (t + 1) ⬝ᵥ (liftedInfRiccati sys d (t + 1) *ᵥ x (t + 1)) ≤
        x (t + 1) ⬝ᵥ (Xhat (t + 1) *ᵥ x (t + 1)) :=
      dotProduct_le_of_le' hX_ge_t (x (t + 1))
    have hlip := liftedValue_one_sub_le sys d hu t (hX_pos t)
      (posDef_liftedInfRiccati sys d hb hu (t + 1)) hX_ge_t (x t)
    rw [← liftedInfRiccati_eq_riccati sys d hb hu t] at hlip
    have hnorm_le : ‖liftedInfRiccati sys d t‖ ≤ lamBar :=
      l2_opNorm_liftedInfRiccati_le_infRiccatiNormSup sys d hb hu t
    have hdist_le :
        Real.exp (forstnerDist (Xhat (t + 1)) (liftedInfRiccati sys d (t + 1))) - 1 ≤
          Real.exp η - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr
        (hX_dist (t + 1) (Nat.succ_le_succ (Nat.zero_le t)))) 1
    have hdist_nn :
        0 ≤ Real.exp (forstnerDist (Xhat (t + 1)) (liftedInfRiccati sys d (t + 1))) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (forstnerDist_nonneg _ _))
    have hlip' : liftedValue sys d t 1 (x t) (Xhat (t + 1)) -
        liftedValue sys d t 1 (x t) (liftedInfRiccati sys d (t + 1)) ≤
        lamBar * (Real.exp η - 1) * (x t ⬝ᵥ x t) := by
      calc liftedValue sys d t 1 (x t) (Xhat (t + 1)) -
            liftedValue sys d t 1 (x t) (liftedInfRiccati sys d (t + 1))
          ≤ ‖liftedInfRiccati sys d t‖ * (x t ⬝ᵥ x t) *
              (Real.exp (forstnerDist (Xhat (t + 1)) (liftedInfRiccati sys d (t + 1))) - 1) :=
            hlip
        _ ≤ (lamBar * (x t ⬝ᵥ x t)) * (Real.exp η - 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hnorm_le (dotProduct_self_nonneg' (x t)))
              hdist_le hdist_nn (mul_nonneg hlamBar.le (dotProduct_self_nonneg' (x t)))
        _ = lamBar * (Real.exp η - 1) * (x t ⬝ᵥ x t) := by ring
    linarith
  have hpart : ∀ N : ℕ,
      (∑ t ∈ Finset.range N, liftedStageCost sys d 0 ξ u t) ≤
        (lamBar / lamMin) * (ωBar / ωMin) * ωBar * (Real.exp η - 1) * (ξ ⬝ᵥ ξ) +
          ξ ⬝ᵥ (liftedInfRiccati sys d 0 *ᵥ ξ) := fun N ↦ by
    have htele :
        (∑ t ∈ Finset.range N,
          (x t ⬝ᵥ (liftedInfRiccati sys d t *ᵥ x t) -
            x (t + 1) ⬝ᵥ (liftedInfRiccati sys d (t + 1) *ᵥ x (t + 1)))) =
          ξ ⬝ᵥ (liftedInfRiccati sys d 0 *ᵥ ξ) -
            x N ⬝ᵥ (liftedInfRiccati sys d N *ᵥ x N) := by
      induction N with
      | zero => simp [x]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have hsum1 :
        (∑ t ∈ Finset.range N, liftedStageCost sys d 0 ξ u t) ≤
          ∑ t ∈ Finset.range N,
            (lamBar * (Real.exp η - 1) * (x t ⬝ᵥ x t) +
              (x t ⬝ᵥ (liftedInfRiccati sys d t *ᵥ x t) -
                x (t + 1) ⬝ᵥ (liftedInfRiccati sys d (t + 1) *ᵥ x (t + 1)))) :=
      Finset.sum_le_sum fun t _ ↦ hstep_le t
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele] at hsum1
    have hPN_nn : 0 ≤ x N ⬝ᵥ (liftedInfRiccati sys d N *ᵥ x N) :=
      posSemidef_quad_nonneg' (posDef_liftedInfRiccati sys d hb hu N).posSemidef (x N)
    have hgeom_part : (∑ t ∈ Finset.range N, ρ ^ t) ≤ ωBar / lamMin := by
      have htsum : (∑' t : ℕ, ρ ^ t) = ωBar / lamMin := by
        rw [tsum_geometric_of_lt_one hρ_nn hρ_lt]
        have hsub : 1 - ρ = lamMin / ωBar := by dsimp only [ρ]; ring
        rw [hsub, inv_div]
      rw [← htsum]
      exact (summable_geometric_of_lt_one hρ_nn hρ_lt).sum_le_tsum (Finset.range N)
        fun t _ ↦ pow_nonneg hρ_nn t
    have hx_sum :
        (∑ t ∈ Finset.range N, x t ⬝ᵥ x t) ≤ (ωBar / ωMin) * (ωBar / lamMin) * (ξ ⬝ᵥ ξ) := by
      calc (∑ t ∈ Finset.range N, x t ⬝ᵥ x t)
          ≤ ∑ t ∈ Finset.range N, (ωBar / ωMin) * ρ ^ t * (ξ ⬝ᵥ ξ) :=
            Finset.sum_le_sum fun t _ ↦ hstab ξ t
        _ = (ωBar / ωMin) * (ξ ⬝ᵥ ξ) * (∑ t ∈ Finset.range N, ρ ^ t) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ by ring
        _ ≤ (ωBar / ωMin) * (ξ ⬝ᵥ ξ) * (ωBar / lamMin) :=
            mul_le_mul_of_nonneg_left hgeom_part
              (mul_nonneg (div_nonneg hωBar.le hωMin.le) (dotProduct_self_nonneg' ξ))
        _ = (ωBar / ωMin) * (ωBar / lamMin) * (ξ ⬝ᵥ ξ) := by ring
    have hterm :
        lamBar * (Real.exp η - 1) * (∑ t ∈ Finset.range N, x t ⬝ᵥ x t) ≤
          (lamBar / lamMin) * (ωBar / ωMin) * ωBar * (Real.exp η - 1) * (ξ ⬝ᵥ ξ) := by
      calc lamBar * (Real.exp η - 1) * (∑ t ∈ Finset.range N, x t ⬝ᵥ x t)
          ≤ lamBar * (Real.exp η - 1) * ((ωBar / ωMin) * (ωBar / lamMin) * (ξ ⬝ᵥ ξ)) :=
            mul_le_mul_of_nonneg_left hx_sum (mul_nonneg hlamBar.le hexp_nn)
        _ = (lamBar / lamMin) * (ωBar / ωMin) * ωBar * (Real.exp η - 1) * (ξ ⬝ᵥ ξ) := by ring
    linarith
  have hsum := oneStep_stageCost_summable sys d hb hu Xhat hX_pos hX_bdd hX_dec ξ
  have htsum_le :
      (∑' t : ℕ, liftedStageCost sys d 0 ξ u t) ≤
        (lamBar / lamMin) * (ωBar / ωMin) * ωBar * (Real.exp η - 1) * (ξ ⬝ᵥ ξ) +
          ξ ⬝ᵥ (liftedInfRiccati sys d 0 *ᵥ ξ) :=
    le_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpart)
  have hreal : perfLossReal sys d ξ u ≤
      (lamBar / lamMin) * (ωBar / ωMin) * ωBar * (Real.exp η - 1) * (ξ ⬝ᵥ ξ) := by
    rw [perfLossReal_def]
    linarith
  refine ⟨hreal, ?_⟩
  rw [perfLoss_eq_ofReal_perfLossReal sys d hb hu ξ u hsum]
  exact ENNReal.ofReal_le_ofReal hreal

end PerformanceLossBound

end

end Papers.arxiv_2305_06010

end
