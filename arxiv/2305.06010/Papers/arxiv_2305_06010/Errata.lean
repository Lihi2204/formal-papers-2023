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

/-!
# Errata Counterexamples, Sharp Repairs, and Standing-Assumption Witnesses

Formalizes two errata counterexamples, a sharp repair, and a nontrivial time-varying
joint witness for the standing assumptions of Sun and Cantoni (`arXiv:2305.06010v1`):

1. **Counterexample to literal `lemma:tilde_v_lipschitz`**: a scalar time-invariant system
   `scalarCounterexampleSystem` with `d = 1` satisfying all four standing assumptions where the
   literal bound with `‖P‖₂` fails (`100/33 > 1`) because the proof bounds the one-step Riccati
   image with `‖ℛ_t(P)‖₂` rather than `‖P‖₂`.
2. **Counterexample and sharp repair for `rem:lifted_props` (positive definiteness of `Q̃_t`)**:
   `alternatingQSystem` satisfies Assumptions 1–3 with `d = 1` yet has `Q̃_0 = 0`, while
   `posDef_liftedQ_of_injective_liftedXi` (and its equivalence
   `posDef_liftedQ_iff_injective_liftedXi`) shows that `Q̃_t ≻ 0` holds if and only if the
   `d`-block observability operator `Ξ_t` has full column rank.
3. **Nontrivial 2×2 time-varying joint standing-assumptions witness**: `tvTwoByTwoSystem` with
   alternating non-diagonal upper/lower triangular state matrices `A_k` and time-varying weights
   `Q_k` satisfying `StandingAssumptions tvTwoByTwoSystem 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2305_06010

noncomputable section

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### Private `d = 1` Lifted-Operator Simplifications and Matrix Helpers -/

section PrivateHelpers

private lemma dotProduct_self_nonneg_err {α : Type*} [Fintype α] (v : α → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma eq_zero_of_dotProduct_self_eq_zero {α : Type*} [Fintype α] {v : α → ℝ}
    (hv : v ⬝ᵥ v = 0) : v = 0 := by
  ext i
  have hsq : v i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (v j))).mp hv i
      (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hsq

private lemma smul_one_inv_err {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℝ} (ha : a ≠ 0) :
    (a • (1 : Matrix ι ι ℝ))⁻¹ = a⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ha, one_smul]

private lemma l2_opNorm_smul_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (c : ℝ) : ‖c • (1 : Matrix ι ι ℝ)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one]

private lemma liftedDelta_one_eq_zero {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : LtvSystemData n m) (t : ℕ) :
    liftedDelta sys 1 t = 0 := by
  ext ⟨p, i⟩ ⟨q, j⟩
  fin_cases p; fin_cases q
  rw [liftedDelta_def, hatA_inv_eq_hatAInv, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  fin_cases s
  · simp [hatB_apply]
  · rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine mul_eq_zero_of_left
      (Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_) _
    fin_cases r <;> simp [hatC_apply, hatAInv_apply]

private lemma liftedXi_one_apply {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : LtvSystemData n m) (t : ℕ) (p : Fin 1 × n) (j : n) :
    liftedXi sys 1 t p j = stageSqrtQ sys t p.2 j := by
  rcases p with ⟨r, i⟩
  have hr : r = ⟨0, by omega⟩ := Fin.ext (by omega)
  subst hr
  rw [liftedXi_def, hatA_inv_eq_hatAInv, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin 2)]
  · have hmul : ∀ l : n,
        (hatAInv sys 1 t * injE n 1) (⟨0, by omega⟩, l) j = (1 : Matrix n n ℝ) l j := by
      intro l
      rw [Matrix.mul_apply, Fintype.sum_prod_type,
        Finset.sum_eq_single (⟨0, by omega⟩ : Fin 2)]
      · simp [hatAInv_apply, injE_apply, Matrix.one_apply]
      · intro s _ hs
        have hs0 : s.val ≠ 0 := fun h ↦ hs (Fin.ext h)
        simp [injE_apply, hs0]
      · simp
    simp only [hmul, hatC_apply, ↓reduceIte, one_mul, add_zero]
    exact congrFun (congrFun (Matrix.mul_one (stageSqrtQ sys t)) i) j
  · intro s _ hs
    have hs0 : (0 : ℕ) ≠ s.val := fun h ↦ hs (Fin.ext h.symm)
    simp [hatC_apply, hs0]
  · simp

private lemma transpose_liftedXi_mul_self_one {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : LtvSystemData n m) (t : ℕ) :
    (liftedXi sys 1 t)ᵀ * liftedXi sys 1 t = sys.Q t := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one]
  simp only [Matrix.transpose_apply, liftedXi_one_apply]
  rw [← transpose_stageSqrtQ_mul_self sys t, Matrix.mul_apply]
  rfl

private lemma liftedQ_one_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : LtvSystemData n m) (t : ℕ) :
    liftedQ sys 1 t = sys.Q t := by
  rw [liftedQ_def, liftedDelta_one_eq_zero, transpose_liftedXi_mul_self_one]
  simp

private lemma liftedA_one_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : LtvSystemData n m) (t : ℕ) :
    liftedA sys 1 t = sys.A t := by
  rw [liftedA_def, liftedDelta_one_eq_zero, liftedPhi_eq_stateTransition]
  simp

private lemma liftedR_one_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : LtvSystemData n m) (t : ℕ) :
    liftedR sys 1 t = liftedRBlk sys 1 t := by
  rw [liftedR_def, liftedDelta_one_eq_zero]
  simp

private lemma liftedB_one_apply {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : LtvSystemData n m) (t : ℕ) (i : n) (q : Fin 1 × m) :
    liftedB sys 1 t i q = sys.B t i q.2 := by
  rcases q with ⟨r, j⟩
  fin_cases r
  rw [liftedB_def, liftedGamma_eq_ctrlMatrix, ctrlMatrix_apply]
  simp

private lemma liftedB_mul_transpose_one {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : LtvSystemData n m) (t : ℕ) :
    liftedB sys 1 t * (liftedB sys 1 t)ᵀ = sys.B t * (sys.B t)ᵀ := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one]
  simp only [Matrix.transpose_apply, liftedB_one_apply]
  rw [Matrix.mul_apply]
  rfl

private lemma ctrlMatrix_one_surjective_of_B_one {n : Type*} [Fintype n] [DecidableEq n]
    (sys : LtvSystemData n n) (k : ℕ) (hB : sys.B k = 1) :
    Function.Surjective (ctrlMatrix sys k 1).mulVecLin := by
  intro y
  refine ⟨fun p ↦ y p.2, ?_⟩
  ext i
  change (ctrlMatrix sys k 1 *ᵥ fun p ↦ y p.2) i = y i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one]
  simp [ctrlMatrix_apply, hB, Matrix.one_apply]

end PrivateHelpers

/-! ### 1. Counterexample to Literal `lemma:tilde_v_lipschitz` -/

section ScalarCounterexample

/-- Concrete scalar time-invariant LTV system `(A, B, Q, R) = (2, 1, 1, 10)` witnessing the
failure of the literal `‖P‖₂` factor in the one-step lifted value difference bound. -/
def scalarCounterexampleSystem : LtvSystemData (Fin 1) (Fin 1) where
  A _ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  B _ := 1
  Q _ := 1
  R _ := (10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  posSemidef_Q _ := Matrix.PosSemidef.one
  posDef_R _ := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 10)

@[simp] theorem scalarCounterexampleSystem_A (k : ℕ) :
    scalarCounterexampleSystem.A k = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rfl

@[simp] theorem scalarCounterexampleSystem_B (k : ℕ) :
    scalarCounterexampleSystem.B k = 1 := by
  rfl

@[simp] theorem scalarCounterexampleSystem_Q (k : ℕ) :
    scalarCounterexampleSystem.Q k = 1 := by
  rfl

@[simp] theorem scalarCounterexampleSystem_R (k : ℕ) :
    scalarCounterexampleSystem.R k = (10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rfl

/-- `scalarCounterexampleSystem` satisfies all four standing assumptions with lifting period
`d = 1`. -/
theorem scalarCounterexampleSystem_standingAssumptions :
    StandingAssumptions scalarCounterexampleSystem 1 where
  bounded_data := by
    rw [hasBoundedData_iff]
    refine ⟨2, 1, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, fun k ↦ ?_⟩
    simp
  invertible_A := by
    rw [hasInvertibleStateMatrices_iff]
    intro k
    refine isUnit_iff_exists.mpr ⟨((2 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ), ?_, ?_⟩
    · simp [smul_smul]
    · simp [smul_smul]
  uniformly_ctrl_obs := by
    rw [isUniformlyCtrlObs_iff]
    refine ⟨Nat.zero_lt_one, fun k ↦ ⟨ctrlMatrix_one_surjective_of_B_one _ k rfl, ?_⟩⟩
    intro x y hxy
    have h0 := congrFun hxy (⟨0, by omega⟩, 0)
    have hrow : ∀ z : Fin 1 → ℝ,
        (obsMatrix scalarCounterexampleSystem k 1).mulVecLin z (⟨0, by omega⟩, 0) =
          (stageSqrtQ scalarCounterexampleSystem k *ᵥ z) 0 := by
      intro z
      change (obsMatrix scalarCounterexampleSystem k 1 *ᵥ z) (⟨0, by omega⟩, 0) = _
      simp [Matrix.mulVec, dotProduct, obsMatrix_apply]
    rw [hrow x, hrow y] at h0
    have hvec :
        stageSqrtQ scalarCounterexampleSystem k *ᵥ x =
          stageSqrtQ scalarCounterexampleSystem k *ᵥ y := by
      ext i
      fin_cases i
      exact h0
    have hQ := congrArg ((stageSqrtQ scalarCounterexampleSystem k)ᵀ *ᵥ ·) hvec
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, transpose_stageSqrtQ_mul_self] at hQ
    simpa using hQ
  uniform_lifted_ctrl_obs := by
    rw [hasUniformLiftedCtrlObs_iff]
    refine ⟨Nat.zero_lt_one, ⟨1, by norm_num, fun t x ↦ ?_⟩,
      ⟨1, by norm_num, fun t x ↦ ?_⟩, ⟨4, by norm_num, fun t x ↦ ?_⟩⟩
    · rw [liftedQ_one_eq, scalarCounterexampleSystem_Q, Matrix.one_mulVec, one_mul]
    · rw [liftedB_mul_transpose_one, scalarCounterexampleSystem_B, Matrix.transpose_one,
        Matrix.mul_one, Matrix.one_mulVec, one_mul]
    · rw [liftedA_one_eq, scalarCounterexampleSystem_A, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      norm_num

private lemma liftedRiccati_scalarCounterexample (c : ℝ) (hc : 10 + c ≠ 0) :
    liftedRiccati scalarCounterexampleSystem 1 0 (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (1 + 4 * (c - c ^ 2 / (10 + c))) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hB : liftedB scalarCounterexampleSystem 1 0 =
      Matrix.of (fun (_ : Fin 1) (_ : Fin 1 × Fin 1) ↦ (1 : ℝ)) := by
    ext i ⟨r, j⟩
    fin_cases i; fin_cases r; fin_cases j
    simp [liftedB_one_apply]
  have hR : liftedR scalarCounterexampleSystem 1 0 =
      (10 : ℝ) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
    rw [liftedR_one_eq]
    ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
    fin_cases r₁; fin_cases i₁; fin_cases r₂; fin_cases i₂
    simp [liftedRBlk_apply]
  have hH :
      liftedR scalarCounterexampleSystem 1 0 +
          (liftedB scalarCounterexampleSystem 1 0)ᵀ *
            (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            liftedB scalarCounterexampleSystem 1 0 =
        (10 + c) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
    rw [hR, hB]
    ext ⟨r₁, i₁⟩ ⟨r₂, i₂⟩
    fin_cases r₁; fin_cases i₁; fin_cases r₂; fin_cases i₂
    simp [Matrix.mul_apply]
  have hHinv :
      (liftedR scalarCounterexampleSystem 1 0 +
          (liftedB scalarCounterexampleSystem 1 0)ᵀ *
            (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
            liftedB scalarCounterexampleSystem 1 0)⁻¹ =
        (10 + c)⁻¹ • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
    rw [hH, smul_one_inv_err hc]
  rw [liftedRiccati_eq, hHinv, liftedQ_one_eq, liftedA_one_eq, scalarCounterexampleSystem_Q,
    scalarCounterexampleSystem_A, hB]
  ext i j
  fin_cases i; fin_cases j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
    Matrix.of_apply, Fin.mk_zero, ↓reduceIte, smul_eq_mul]
  ring

private lemma forstnerDist_two_one :
    forstnerDist ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 = Real.log 2 := by
  have hX : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  rw [forstnerDist_eq_frobenius_norm_matLog hX Matrix.PosDef.one, forstnerMiddle_one_left]
  have hdiag2 : (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = diagonal (fun _ : Fin 1 ↦ (2 : ℝ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp
  have hmatLog :
      matLog ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
        diagonal (fun _ : Fin 1 ↦ Real.log 2) := by
    have hsym : (diagonal (fun _ : Fin 1 ↦ Real.log 2)).IsSymm := by
      ext i j
      fin_cases i; fin_cases j
      simp
    have hexp : NormedSpace.exp (diagonal (fun _ : Fin 1 ↦ Real.log 2)) =
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      have h := exp_inv_mul_diagonal_log_mul (T := (1 : Matrix (Fin 1) (Fin 1) ℝ)) isUnit_one
        (d := fun _ ↦ (2 : ℝ)) (fun _ ↦ by norm_num)
      simpa [hdiag2] using h
    exact (eq_matLog_of_exp_eq_of_isSymm hsym hexp).symm
  rw [hmatLog]
  have hsq :
      @Norm.norm (Matrix (Fin 1) (Fin 1) ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm
          (diagonal (fun _ : Fin 1 ↦ Real.log 2)) ^ 2 =
        (Real.log 2) ^ 2 := by
    have h0 := @norm_sq_eq_re_inner ℝ (Matrix (Fin 1) (Fin 1) ℝ) _ _
      Matrix.frobeniusInnerProductSpace (diagonal (fun _ : Fin 1 ↦ Real.log 2))
    rw [RCLike.re_to_real, Matrix.frobenius_real_inner_eq_sum_mul] at h0
    rw [h0]
    simp [sq]
  have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hnorm_nn :
      0 ≤ @Norm.norm (Matrix (Fin 1) (Fin 1) ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm
        (diagonal (fun _ : Fin 1 ↦ Real.log 2)) :=
    @norm_nonneg _ Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup.toSeminormedAddGroup
      _
  exact (sq_eq_sq₀ hnorm_nn hlog_nn).mp hsq

/-- Concrete existential witness refuting the literal `‖P‖₂` form of the one-step lifted value
difference bound on `scalarCounterexampleSystem`. -/
theorem literal_lemma_tilde_v_lipschitz_counterexample :
    ∃ (X P : Matrix (Fin 1) (Fin 1) ℝ) (t : ℕ) (χ : Fin 1 → ℝ),
      StandingAssumptions scalarCounterexampleSystem 1 ∧
      X.PosDef ∧ P.PosDef ∧ P ≤ X ∧
      ‖P‖ * (χ ⬝ᵥ χ) * (Real.exp (forstnerDist X P) - 1) <
        liftedValue scalarCounterexampleSystem 1 t 1 χ X -
          liftedValue scalarCounterexampleSystem 1 t 1 χ P := by
  let X : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  let χ : Fin 1 → ℝ := fun _ ↦ 1
  have hX : X.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  have hP : P.PosDef := Matrix.PosDef.one
  have hPX : P ≤ X := by
    rw [Matrix.le_iff]
    have hsub : X - P = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [X, P]; norm_num
    rw [hsub]
    exact Matrix.PosSemidef.one
  refine ⟨X, P, 0, χ, scalarCounterexampleSystem_standingAssumptions, hX, hP, hPX, ?_⟩
  rw [liftedValue_eq_quad _ _ _ _ _ hX.posSemidef, liftedValue_eq_quad _ _ _ _ _ hP.posSemidef,
    liftedRiccatiIter_one, liftedRiccatiIter_one]
  have hRP : liftedRiccati scalarCounterexampleSystem 1 0 P =
      (51 / 11 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h := liftedRiccati_scalarCounterexample 1 (by norm_num)
    rw [one_smul] at h
    convert h using 2
    norm_num
  have hRX : liftedRiccati scalarCounterexampleSystem 1 0 X =
      (23 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h := liftedRiccati_scalarCounterexample 2 (by norm_num)
    convert h using 2
    norm_num
  rw [hRX, hRP, forstnerDist_two_one, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hdot : χ ⬝ᵥ χ = 1 := by simp [χ, dotProduct]
  simp only [P, norm_one, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hdot]
  norm_num

/-- Refutation of the literal universal claim that the one-step lifted value difference is bounded
by `‖P‖₂ (χᵀ χ) (exp(δ(X, P)) - 1)` under the standing assumptions. -/
theorem not_literal_lemma_tilde_v_lipschitz :
    ¬ (∀ (sys : LtvSystemData (Fin 1) (Fin 1)) (d : ℕ), StandingAssumptions sys d →
      ∀ (X P : Matrix (Fin 1) (Fin 1) ℝ), X.PosDef → P.PosDef → P ≤ X →
        ∀ (t : ℕ) (χ : Fin 1 → ℝ),
          liftedValue sys d t 1 χ X - liftedValue sys d t 1 χ P ≤
            ‖P‖ * (χ ⬝ᵥ χ) * (Real.exp (forstnerDist X P) - 1)) := by
  intro hlit
  obtain ⟨X, P, t, χ, hSA, hX, hP, hPX, hgt⟩ := literal_lemma_tilde_v_lipschitz_counterexample
  exact not_le_of_gt hgt (hlit scalarCounterexampleSystem 1 hSA X P hX hP hPX t χ)

end ScalarCounterexample

/-! ### 2. Counterexample and Sharp Repair for Positive Definiteness of `Q̃_t` -/

section AlternatingQCounterexampleAndRepair

/-- Scalar LTV system with `(A_k, B_k, R_k) = (1, 1, 1)` and alternating state weights
`Q_k = 0` for even `k`, `Q_k = 1` for odd `k`. -/
def alternatingQSystem : LtvSystemData (Fin 1) (Fin 1) where
  A _ := 1
  B _ := 1
  Q k := if k % 2 = 0 then 0 else 1
  R _ := 1
  posSemidef_Q k := by
    split_ifs
    · exact Matrix.PosSemidef.zero
    · exact Matrix.PosSemidef.one
  posDef_R _ := Matrix.PosDef.one

@[simp] theorem alternatingQSystem_A (k : ℕ) : alternatingQSystem.A k = 1 := by rfl

@[simp] theorem alternatingQSystem_B (k : ℕ) : alternatingQSystem.B k = 1 := by rfl

@[simp] theorem alternatingQSystem_Q (k : ℕ) :
    alternatingQSystem.Q k = if k % 2 = 0 then 0 else 1 := by rfl

@[simp] theorem alternatingQSystem_R (k : ℕ) : alternatingQSystem.R k = 1 := by rfl

/-- `alternatingQSystem` satisfies Assumptions 1, 2, and 3 with `d = 1`. -/
theorem alternatingQSystem_assumptions_1_2_3 :
    HasBoundedData alternatingQSystem ∧
      HasInvertibleStateMatrices alternatingQSystem ∧
      IsUniformlyCtrlObs alternatingQSystem 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hasBoundedData_iff]
    refine ⟨1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, fun k ↦ ?_⟩
    simp only [alternatingQSystem_A, alternatingQSystem_B, alternatingQSystem_Q,
      alternatingQSystem_R, norm_one, le_refl, true_and, and_true]
    split_ifs <;> simp
  · rw [hasInvertibleStateMatrices_iff]
    intro k
    exact isUnit_one
  · rw [isUniformlyCtrlObs_iff]
    refine ⟨Nat.zero_lt_one, fun k ↦ ⟨ctrlMatrix_one_surjective_of_B_one _ k rfl, ?_⟩⟩
    intro x y hxy
    have hrow : ∀ (r : Fin 2) (z : Fin 1 → ℝ),
        (obsMatrix alternatingQSystem k 1).mulVecLin z (r, 0) =
          (stageSqrtQ alternatingQSystem (k + r.val) *ᵥ z) 0 := by
      intro r z
      have hst : stateTransition alternatingQSystem.A k r.val = 1 := by
        fin_cases r <;> simp
      change (obsMatrix alternatingQSystem k 1 *ᵥ z) (r, 0) = _
      simp [Matrix.mulVec, dotProduct, obsMatrix_apply, hst]
    have hrecover : ∀ r : Fin 2, alternatingQSystem.Q (k + r.val) = 1 → x = y := by
      intro r hQr
      have h0 := congrFun hxy (r, 0)
      rw [hrow r x, hrow r y] at h0
      have hvec :
          stageSqrtQ alternatingQSystem (k + r.val) *ᵥ x =
            stageSqrtQ alternatingQSystem (k + r.val) *ᵥ y := by
        ext i; fin_cases i; exact h0
      have hQ := congrArg ((stageSqrtQ alternatingQSystem (k + r.val))ᵀ *ᵥ ·) hvec
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, transpose_stageSqrtQ_mul_self, hQr] at hQ
      simpa using hQ
    by_cases hk : k % 2 = 0
    · refine hrecover ⟨1, by omega⟩ ?_
      simp [show (k + 1) % 2 ≠ 0 by omega]
    · refine hrecover ⟨0, by omega⟩ ?_
      simp [hk]

/-- The lifted state weight `Q̃_0` vanishes identically for `alternatingQSystem` with `d = 1`. -/
theorem liftedQ_alternatingQSystem_zero : liftedQ alternatingQSystem 1 0 = 0 := by
  rw [liftedQ_one_eq]
  simp

/-- Consequently `Q̃_0` fails to be positive definite for `alternatingQSystem` with `d = 1`. -/
theorem not_posDef_liftedQ_alternatingQSystem : ¬ (liftedQ alternatingQSystem 1 0).PosDef := by
  rw [liftedQ_alternatingQSystem_zero]
  intro hpd
  have hpos := hpd.dotProduct_mulVec_pos (x := fun _ : Fin 1 ↦ (1 : ℝ)) (by
    intro h0
    have := congrFun h0 0
    norm_num at this)
  simp at hpos

/-- Refutation of the literal claim that Assumptions 1–3 imply `Q̃_t ≻ 0` for all `t`. -/
theorem not_literal_rem_lifted_props_posDef_Q :
    ¬ (∀ (sys : LtvSystemData (Fin 1) (Fin 1)) (d : ℕ),
      HasBoundedData sys → HasInvertibleStateMatrices sys → IsUniformlyCtrlObs sys d →
        ∀ t, (liftedQ sys d t).PosDef) := by
  intro hlit
  obtain ⟨h1, h2, h3⟩ := alternatingQSystem_assumptions_1_2_3
  exact not_posDef_liftedQ_alternatingQSystem (hlit alternatingQSystem 1 h1 h2 h3 0)

/-- Sharp repair: if the `d`-block observability operator `Ξ_t` has full column rank
(injective `mulVecLin`), then the lifted state weight `Q̃_t` is positive definite. -/
theorem posDef_liftedQ_of_injective_liftedXi {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : LtvSystemData n m) (d t : ℕ)
    (hinj : Function.Injective (liftedXi sys d t).mulVecLin) :
    (liftedQ sys d t).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d t), fun χ hχ ↦ ?_⟩
  simp only [star_trivial]
  have hnn : 0 ≤ χ ⬝ᵥ (liftedQ sys d t *ᵥ χ) := by
    simpa only [star_trivial] using (posSemidef_liftedQ sys d t).dotProduct_mulVec_nonneg χ
  refine lt_of_le_of_ne hnn (Ne.symm fun hzero ↦ ?_)
  let w : Fin d × m → ℝ :=
    -((liftedR sys d t)⁻¹ *ᵥ ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ χ)))
  have hcs := liftedStageCost_eq_completion_of_squares sys d t χ w
  rw [show w + (liftedR sys d t)⁻¹ *ᵥ ((liftedDelta sys d t)ᵀ *ᵥ (liftedXi sys d t *ᵥ χ)) = 0
    from neg_add_cancel _, Matrix.mulVec_zero, dotProduct_zero, add_zero, hzero] at hcs
  have h1_nn : 0 ≤ (liftedXi sys d t *ᵥ χ + liftedDelta sys d t *ᵥ w) ⬝ᵥ
      (liftedXi sys d t *ᵥ χ + liftedDelta sys d t *ᵥ w) :=
    dotProduct_self_nonneg_err _
  have h2_nn : 0 ≤ w ⬝ᵥ (liftedRBlk sys d t *ᵥ w) := by
    simpa only [star_trivial] using
      (posDef_liftedRBlk sys d t).posSemidef.dotProduct_mulVec_nonneg w
  have hw_quad : w ⬝ᵥ (liftedRBlk sys d t *ᵥ w) = 0 := by linarith
  have hw_zero : w = 0 := by
    by_contra hw
    have hpos : 0 < w ⬝ᵥ (liftedRBlk sys d t *ᵥ w) := by
      simpa only [star_trivial] using (posDef_liftedRBlk sys d t).dotProduct_mulVec_pos hw
    linarith
  have hxi_quad : (liftedXi sys d t *ᵥ χ) ⬝ᵥ (liftedXi sys d t *ᵥ χ) = 0 := by
    simpa [hw_zero] using hcs
  have hxi_zero : liftedXi sys d t *ᵥ χ = 0 := eq_zero_of_dotProduct_self_eq_zero hxi_quad
  have hχ0 : χ = 0 := hinj (by simpa [Matrix.mulVecLin_apply] using hxi_zero)
  exact hχ hχ0

/-- Exact characterization showing the repair is sharp: `Q̃_t` is positive definite if and only if
the `d`-block observability operator `Ξ_t` has full column rank. -/
theorem posDef_liftedQ_iff_injective_liftedXi {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (sys : LtvSystemData n m) (d t : ℕ) :
    (liftedQ sys d t).PosDef ↔ Function.Injective (liftedXi sys d t).mulVecLin := by
  refine ⟨fun hpd ↦ ?_, posDef_liftedQ_of_injective_liftedXi sys d t⟩
  rw [injective_iff_map_eq_zero]
  intro χ hχ
  by_contra hne
  have hxi : liftedXi sys d t *ᵥ χ = 0 := hχ
  have hq : liftedQ sys d t *ᵥ χ = 0 := by
    rw [liftedQ_def, Matrix.sub_mulVec]
    simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hxi, Matrix.mulVec_zero, sub_self]
  have hpos : 0 < χ ⬝ᵥ (liftedQ sys d t *ᵥ χ) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hne
  rw [hq, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

end AlternatingQCounterexampleAndRepair

/-! ### 3. Nontrivial 2×2 Time-Varying Joint Standing-Assumptions Witness -/

section TimeVaryingTwoByTwoWitness

/-- Nontrivial 2×2 time-varying LTV system with alternating non-diagonal upper/lower triangular
state matrices `A_k` and time-varying state weights `Q_k`. -/
def tvTwoByTwoSystem : LtvSystemData (Fin 2) (Fin 2) where
  A k := if k % 2 = 0 then !![(1 : ℝ), (1 / 2 : ℝ); 0, 1] else !![(1 : ℝ), 0; (1 / 2 : ℝ), 1]
  B _ := 1
  Q k := (if k % 2 = 0 then (1 : ℝ) else 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  R _ := 1
  posSemidef_Q k := by
    split_ifs
    · simpa using (Matrix.PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
    · exact Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2)
  posDef_R _ := Matrix.PosDef.one

@[simp] theorem tvTwoByTwoSystem_A (k : ℕ) :
    tvTwoByTwoSystem.A k =
      if k % 2 = 0 then !![(1 : ℝ), (1 / 2 : ℝ); 0, 1] else !![(1 : ℝ), 0; (1 / 2 : ℝ), 1] := by
  rfl

@[simp] theorem tvTwoByTwoSystem_B (k : ℕ) : tvTwoByTwoSystem.B k = 1 := by rfl

@[simp] theorem tvTwoByTwoSystem_Q (k : ℕ) :
    tvTwoByTwoSystem.Q k =
      (if k % 2 = 0 then (1 : ℝ) else 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

@[simp] theorem tvTwoByTwoSystem_R (k : ℕ) : tvTwoByTwoSystem.R k = 1 := by rfl

/-- `tvTwoByTwoSystem` is genuinely time-varying (`A_0 ≠ A_1`). -/
theorem tvTwoByTwoSystem_timeVarying : tvTwoByTwoSystem.A 0 ≠ tvTwoByTwoSystem.A 1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [tvTwoByTwoSystem_A] at h01

private lemma l2_opNorm_upperTri_le :
    ‖!![(1 : ℝ), (1 / 2 : ℝ); 0, 1]‖ ≤ 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp ?_
  have hlhs :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) !![(1 : ℝ), (1 / 2 : ℝ); 0, 1] x‖ ^ 2 =
        (x 0 + 1 / 2 * x 1) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖(!![(1 : ℝ), (1 / 2 : ℝ); 0, 1] *ᵥ x.ofLp) 0‖ ^ 2 +
        ‖(!![(1 : ℝ), (1 / 2 : ℝ); 0, 1] *ᵥ x.ofLp) 1‖ ^ 2 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hrhs : (2 * ‖x‖) ^ 2 = 4 * ((x 0) ^ 2 + (x 1) ^ 2) := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  rw [hlhs, hrhs]
  nlinarith [sq_nonneg (x 0 - x 1)]

private lemma l2_opNorm_lowerTri_le :
    ‖!![(1 : ℝ), 0; (1 / 2 : ℝ), 1]‖ ≤ 2 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x))).mp ?_
  have hlhs :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) !![(1 : ℝ), 0; (1 / 2 : ℝ), 1] x‖ ^ 2 =
        (x 0) ^ 2 + (1 / 2 * x 0 + x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖(!![(1 : ℝ), 0; (1 / 2 : ℝ), 1] *ᵥ x.ofLp) 0‖ ^ 2 +
        ‖(!![(1 : ℝ), 0; (1 / 2 : ℝ), 1] *ᵥ x.ofLp) 1‖ ^ 2 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hrhs : (2 * ‖x‖) ^ 2 = 4 * ((x 0) ^ 2 + (x 1) ^ 2) := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  rw [hlhs, hrhs]
  nlinarith [sq_nonneg (x 0 - x 1)]

/-- `tvTwoByTwoSystem` satisfies all four standing assumptions jointly with `d = 1`. -/
theorem tvTwoByTwoSystem_standingAssumptions :
    StandingAssumptions tvTwoByTwoSystem 1 where
  bounded_data := by
    rw [hasBoundedData_iff]
    refine ⟨2, 1, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, fun k ↦ ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [tvTwoByTwoSystem_A]
      split_ifs
      · exact l2_opNorm_upperTri_le
      · exact l2_opNorm_lowerTri_le
    · simp
    · simp only [tvTwoByTwoSystem_Q, l2_opNorm_smul_one_eq]
      split_ifs <;> norm_num
    · simp
  invertible_A := by
    rw [hasInvertibleStateMatrices_iff]
    intro k
    simp only [tvTwoByTwoSystem_A]
    split_ifs
    · refine isUnit_iff_exists.mpr ⟨!![(1 : ℝ), -(1 / 2 : ℝ); 0, 1], ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · refine isUnit_iff_exists.mpr ⟨!![(1 : ℝ), 0; -(1 / 2 : ℝ), 1], ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  uniformly_ctrl_obs := by
    rw [isUniformlyCtrlObs_iff]
    refine ⟨Nat.zero_lt_one, fun k ↦ ⟨ctrlMatrix_one_surjective_of_B_one _ k rfl, ?_⟩⟩
    intro x y hxy
    have hvec :
        stageSqrtQ tvTwoByTwoSystem k *ᵥ x = stageSqrtQ tvTwoByTwoSystem k *ᵥ y := by
      ext i
      have hi := congrFun hxy (⟨0, by omega⟩, i)
      change (obsMatrix tvTwoByTwoSystem k 1 *ᵥ x) (⟨0, by omega⟩, i) =
        (obsMatrix tvTwoByTwoSystem k 1 *ᵥ y) (⟨0, by omega⟩, i) at hi
      simpa [Matrix.mulVec, dotProduct, obsMatrix_apply] using hi
    have hQ := congrArg ((stageSqrtQ tvTwoByTwoSystem k)ᵀ *ᵥ ·) hvec
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, transpose_stageSqrtQ_mul_self,
      tvTwoByTwoSystem_Q] at hQ
    have hc : (if k % 2 = 0 then (1 : ℝ) else 2) ≠ 0 := by split_ifs <;> norm_num
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hQ
    exact smul_right_injective (Fin 2 → ℝ) hc hQ
  uniform_lifted_ctrl_obs := by
    rw [hasUniformLiftedCtrlObs_iff]
    refine ⟨Nat.zero_lt_one, ⟨1, by norm_num, fun t x ↦ ?_⟩,
      ⟨1, by norm_num, fun t x ↦ ?_⟩, ⟨1 / 2, by norm_num, fun t x ↦ ?_⟩⟩
    · rw [liftedQ_one_eq, tvTwoByTwoSystem_Q, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
      have hnn := dotProduct_self_nonneg_err x
      split_ifs <;> nlinarith
    · rw [liftedB_mul_transpose_one, tvTwoByTwoSystem_B, Matrix.transpose_one, Matrix.mul_one,
        Matrix.one_mulVec, one_mul]
    · rw [liftedA_one_eq, tvTwoByTwoSystem_A]
      have hquad : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
          x ⬝ᵥ ((M * Mᵀ) *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) := by
        intro M
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [hquad]
      split_ifs
      · simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
      · simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]

end TimeVaryingTwoByTwoWitness

end

end Papers.arxiv_2305_06010

end
