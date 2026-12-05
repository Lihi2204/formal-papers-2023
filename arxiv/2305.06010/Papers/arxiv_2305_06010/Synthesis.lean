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

public import Papers.arxiv_2305_06010.Stability

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Receding-Horizon Policy Synthesis and Horizon Selection

Formalizes the receding-horizon terminal penalty synthesis, Riccati Förstner-metric contraction
with uniform parameters, Riemannian distance upper bounds, explicit infinite-horizon performance
loss bounds for the $T$-step receding-horizon policy, the sufficient prediction-horizon lower
bound for a prescribed tolerance, and joint non-vacuity of the horizon selection rule under
standard Lean axioms.

Key results:
- `terminalPenalty`, `posDef_terminalPenalty`, and `bddAbove_l2_opNorm_terminalPenalty`:
  the uniform terminal penalty candidate sequence and its operator-norm boundedness.
- `synthHatX` and `synthHatX_properties`: the equivalent one-step terminal penalty sequence,
  satisfying positive definiteness, Riccati decrease, domination of the infinite-horizon Riccati
  solution, and uniform operator-norm boundedness.
- `riccati_forstner_contraction`, `liftedZetaSup`, `liftedEpsInf`, and
  `liftedRiccati_forstnerDist_le_uniform`: pointwise and uniform strict contraction of the lifted
  Riccati operator in the Förstner metric.
- `quad_liftedInfRiccati_lt_riccatiUpperBound`,
  `minEigenvalue_liftedInfRiccati_lt_l2_opNorm_riccatiUpperBound`, `synthDeltaBar`,
  `synthDeltaBarQ`, and `synthDeltaBar_spec`: strict positivity and explicit upper bounds on the
  Förstner distance between the terminal penalty and the infinite-horizon Riccati solution.
- `rh_synthesis_regret_bound`, `rh_synthesis_regret_bound_of_bounds`, `rh_horizon_lower_bound`,
  and `exists_horizon_satisfying_corollary`: exponential stability, performance-loss bounds,
  horizon lower bound for a prescribed tolerance, and existence of a qualifying finite horizon.
-/

public section

namespace Papers.arxiv_2305_06010

noncomputable section

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

section PrivateHelpers

private lemma dotProduct_self_nonneg'' {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  have hne : ∃ i : ι, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hne
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma dotProduct_le_of_le'' {ι : Type*} [Fintype ι] {M₁ M₂ : Matrix ι ι ℝ}
    (h : M₁ ≤ M₂) (v : ι → ℝ) : v ⬝ᵥ (M₁ *ᵥ v) ≤ v ⬝ᵥ (M₂ *ᵥ v) := by
  have hnn : 0 ≤ v ⬝ᵥ ((M₂ - M₁) *ᵥ v) := by
    simpa only [star_trivial] using (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
  exact hnn

private lemma mulVec_dot'' {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma norm_toLp_sq_eq_dot'' {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma posSemidef_quad_le_l2_opNorm'' {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ ‖M‖ * (x ⬝ᵥ x) := by
  rw [hM.l2_opNorm_eq_maxEigenvalue]
  simpa only [mul_comm (x ⬝ᵥ x)] using hM.isHermitian.dotProduct_le_maxEigenvalue_mul x

private lemma hermMinEigenvalue_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B) :
    hermMinEigenvalue A ≤ hermMinEigenvalue B := by
  rw [hermMinEigenvalue_of_isHermitian hA, hermMinEigenvalue_of_isHermitian hB]
  obtain ⟨i, hi⟩ := hB.isLeast_range_eigenvalues_minEigenvalue.1
  set v : ι → ℝ := (hB.eigenvectorBasis i).ofLp
  have hv : v ⬝ᵥ v = 1 := by
    have h1 : ‖hB.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hB.eigenvectorBasis.norm_eq_one i, one_pow]
    rwa [norm_toLp_sq_eq_dot''] at h1
  have h1 := hA.minEigenvalue_mul_dotProduct_le v
  rw [hv, mul_one] at h1
  have h2 : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := dotProduct_le_of_le'' hAB v
  have h3 : v ⬝ᵥ (B *ᵥ v) = hB.minEigenvalue := by
    rw [hB.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv, mul_one, hi]
  exact (h1.trans h2).trans_eq h3

private lemma hermMinEigenvalue_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    0 < hermMinEigenvalue M := by
  rw [hermMinEigenvalue_of_isHermitian hM.isHermitian]
  exact hM.minEigenvalue_pos

private lemma posDef_l2_opNorm_pos'' {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : 0 < ‖M‖ := by
  rw [hM.posSemidef.l2_opNorm_eq_maxEigenvalue]
  exact hM.minEigenvalue_pos.trans_le hM.isHermitian.minEigenvalue_le_maxEigenvalue

private lemma contraction_ratio_mono {z₁ z₂ e₁ e₂ : ℝ}
    (hz₁ : 0 < z₁) (hz : z₁ ≤ z₂) (he₂ : 0 < e₂) (he : e₂ ≤ e₁) :
    z₁ / (z₁ + e₁) ≤ z₂ / (z₂ + e₂) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma posDef_liftedRiccatiIter {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype m] [DecidableEq m] (sys : LtvSystemData n m) (d : ℕ)
    (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) :
    ∀ k : ℕ, ∀ {X : Matrix n n ℝ}, X.PosDef → (liftedRiccatiIter sys d t k X).PosDef
  | 0, _, hX => by simpa only [liftedRiccatiIter_zero] using hX
  | k + 1, _, hX => by
    rw [liftedRiccatiIter_succ]
    exact posDef_liftedRiccati_of_posSemidef sys d hu t
      (posSemidef_liftedRiccatiIter sys d (t + 1) k hX.posSemidef)

private lemma l2_opNorm_forstnerMiddle_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X P : Matrix ι ι ℝ} (hX : X.PosDef) (hP : P.PosDef) :
    ‖forstnerMiddle P X‖ ≤ ‖X‖ / hermMinEigenvalue P := by
  set M := forstnerMiddle P X
  have hM : M.PosDef := posDef_forstnerMiddle hP hX
  have hMh : M.IsHermitian := hM.isHermitian
  obtain ⟨i, hi⟩ := hMh.isGreatest_range_eigenvalues_maxEigenvalue.1
  set v : ι → ℝ := (hMh.eigenvectorBasis i).ofLp
  have hv : v ⬝ᵥ v = 1 := by
    have h1 : ‖hMh.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hMh.eigenvectorBasis.norm_eq_one i, one_pow]
    rwa [norm_toLp_sq_eq_dot''] at h1
  have hnorm_M : ‖M‖ = v ⬝ᵥ (M *ᵥ v) := by
    rw [hM.posSemidef.l2_opNorm_eq_maxEigenvalue, hMh.mulVec_eigenvectorBasis i,
      dotProduct_smul, smul_eq_mul, hv, mul_one, hi]
  set S : Matrix ι ι ℝ := CFC.sqrt P
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hS_unit : IsUnit S := isUnit_of_mul_isUnit_left (hSS.symm ▸ hP.isUnit)
  have hS_symm : S.IsSymm :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.isSymm
  have hSinv_symm : S⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS_symm.eq]
  set w : ι → ℝ := S⁻¹ *ᵥ v
  have hSw : S *ᵥ w = v := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_unit),
      Matrix.one_mulVec]
  have hquad_M : v ⬝ᵥ (M *ᵥ v) = w ⬝ᵥ (X *ᵥ w) := by
    have hM_def : M = S⁻¹ * X * S⁻¹ := forstnerMiddle_def P X
    rw [hM_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_comm, mulVec_dot'', hSinv_symm.eq, dotProduct_comm]
  have hquad_P : w ⬝ᵥ (P *ᵥ w) = 1 := by
    rw [← hSS, ← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dot'', hS_symm.eq,
      dotProduct_comm, hSw, hv]
  have hP_min_pos : 0 < hermMinEigenvalue P := hermMinEigenvalue_pos_of_posDef hP
  have hw_le : hermMinEigenvalue P * (w ⬝ᵥ w) ≤ 1 := by
    rw [hermMinEigenvalue_of_isHermitian hP.isHermitian, ← hquad_P]
    exact hP.isHermitian.minEigenvalue_mul_dotProduct_le w
  have hw_div : w ⬝ᵥ w ≤ 1 / hermMinEigenvalue P :=
    (le_div_iff₀ hP_min_pos).mpr (by linarith)
  calc ‖M‖ = w ⬝ᵥ (X *ᵥ w) := hnorm_M.trans hquad_M
    _ ≤ ‖X‖ * (w ⬝ᵥ w) := posSemidef_quad_le_l2_opNorm'' hX.posSemidef w
    _ ≤ ‖X‖ * (1 / hermMinEigenvalue P) := mul_le_mul_of_nonneg_left hw_div (norm_nonneg X)
    _ = ‖X‖ / hermMinEigenvalue P := by ring

private lemma forstnerDist_le_sqrt_card_mul_log_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {X P : Matrix ι ι ℝ} (hX : X.PosDef) (hP : P.PosDef) (hPX : P ≤ X) :
    forstnerDist X P ≤ Real.sqrt (Fintype.card ι : ℝ) * Real.log (‖X‖ / hermMinEigenvalue P) := by
  set M := forstnerMiddle P X
  have hM_pos : M.PosDef := posDef_forstnerMiddle hP hX
  have hM_ge_one : (1 : Matrix ι ι ℝ) ≤ M := by
    rw [Matrix.le_iff]
    have hsub : M - 1 = forstnerMiddle P (X - P) := by
      rw [← forstnerMiddle_self hP]
      simp only [M, forstnerMiddle_def, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    exact posSemidef_forstnerMiddle P (Matrix.le_iff.mp hPX)
  have h1 := forstnerDist_eq_frobenius_norm_matLog hX hP
  have h2 := Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm (matLog M)
  have h3 : ‖matLog M‖ = Real.log ‖M‖ := l2_opNorm_matLog_eq_log hM_pos hM_ge_one
  have h4 : ‖M‖ ≤ ‖X‖ / hermMinEigenvalue P := l2_opNorm_forstnerMiddle_le hX hP
  have hlog : Real.log ‖M‖ ≤ Real.log (‖X‖ / hermMinEigenvalue P) :=
    Real.log_le_log (posDef_l2_opNorm_pos'' hM_pos) h4
  calc forstnerDist X P
      ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖matLog M‖ := h1.trans_le h2
    _ = Real.sqrt (Fintype.card ι : ℝ) * Real.log ‖M‖ := by rw [h3]
    _ ≤ Real.sqrt (Fintype.card ι : ℝ) * Real.log (‖X‖ / hermMinEigenvalue P) :=
        mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)

end PrivateHelpers

/-! ### Terminal Penalty Sequence and Synthesized One-Step Sequence -/

section TerminalPenaltyAndSynthHatX

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Proposed terminal penalty matrix sequence `X_{t+T}` constructed from the uniform Riccati
upper-bound matrix. -/
def terminalPenalty (sys : LtvSystemData n m) (d T t : ℕ) : Matrix n n ℝ :=
  riccatiUpperBound sys d (t + T)

/-- Definitional formula for `terminalPenalty`. -/
theorem terminalPenalty_def (sys : LtvSystemData n m) (d T t : ℕ) :
    terminalPenalty sys d T t = riccatiUpperBound sys d (t + T) := by
  rfl

/-- Positive definiteness of each terminal penalty matrix `terminalPenalty sys d T t`. -/
theorem posDef_terminalPenalty [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hu : HasUniformLiftedCtrlObs sys d) (T t : ℕ) :
    (terminalPenalty sys d T t).PosDef :=
  posDef_riccatiUpperBound sys d hu (t + T)

/-- Uniform operator-norm boundedness of the terminal penalty sequence. -/
theorem bddAbove_l2_opNorm_terminalPenalty [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (T : ℕ) :
    BddAbove (Set.range fun t : ℕ ↦ ‖terminalPenalty sys d T t‖) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ t : ℕ, ‖terminalPenalty sys d T t‖ ≤ M := by
  obtain ⟨rubBar, hrub_pos, hrub⟩ := l2_opNorm_riccatiUpperBound_le sys d hb hu
  refine ⟨⟨rubBar, ?_⟩, rubBar, hrub_pos, fun t ↦ hrub (t + T)⟩
  rintro _ ⟨t, rfl⟩
  exact hrub (t + T)

/-- Synthesized one-step terminal penalty sequence
`X̂_t = ℛ_t ∘ ⋯ ∘ ℛ_{t+T-2}(riccatiUpperBound_{t+T-1})`. -/
def synthHatX (sys : LtvSystemData n m) (d T t : ℕ) : Matrix n n ℝ :=
  liftedRiccatiIter sys d t (T - 1) (riccatiUpperBound sys d (t + (T - 1)))

/-- Definitional formula for `synthHatX`. -/
theorem synthHatX_def (sys : LtvSystemData n m) (d T t : ℕ) :
    synthHatX sys d T t =
      liftedRiccatiIter sys d t (T - 1) (riccatiUpperBound sys d (t + (T - 1))) := by
  rfl

/-- For `0 < T`, `synthHatX sys d T (t + 1)` is the `(T - 1)`-step Riccati iterate of
`terminalPenalty sys d T t`. -/
theorem synthHatX_succ_eq (sys : LtvSystemData n m) (d : ℕ) {T : ℕ} (hT : 0 < T) (t : ℕ) :
    synthHatX sys d T (t + 1) =
      liftedRiccatiIter sys d (t + 1) (T - 1) (terminalPenalty sys d T t) := by
  have hidx : t + 1 + (T - 1) = t + T := by omega
  rw [synthHatX_def, terminalPenalty_def, hidx]

/-- Structural properties of the synthesized one-step sequence `synthHatX`: positive definiteness,
Riccati decrease, domination of the infinite-horizon Riccati solution, and uniform operator-norm
boundedness. -/
theorem synthHatX_properties [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) {T : ℕ} (hT : 0 < T) :
    (∀ t : ℕ, (synthHatX sys d T t).PosDef) ∧
    (∀ t : ℕ, liftedRiccati sys d t (synthHatX sys d T (t + 1)) ≤ synthHatX sys d T t) ∧
    (∀ t : ℕ, liftedInfRiccati sys d t ≤ synthHatX sys d T t) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ t : ℕ, ‖synthHatX sys d T (t + 1)‖ ≤ M) ∧
    BddAbove (Set.range fun t : ℕ ↦ ‖synthHatX sys d T (t + 1)‖) := by
  obtain ⟨_, _, hBB⟩ := liftedBBt_posDef_and_inv_l2_opNorm_le sys d hu
  have hpos : ∀ t : ℕ, (synthHatX sys d T t).PosDef := fun t ↦ by
    rw [synthHatX_def]
    exact posDef_liftedRiccatiIter sys d hu t (T - 1)
      (posDef_riccatiUpperBound sys d hu (t + (T - 1)))
  have hdec : ∀ t : ℕ, liftedRiccati sys d t (synthHatX sys d T (t + 1)) ≤ synthHatX sys d T t := by
    intro t
    have hidx : t + 1 + (T - 1) = t + (T - 1) + 1 := by omega
    rw [synthHatX_def, synthHatX_def, hidx, ← liftedRiccatiIter_succ]
    have hsplit :
        liftedRiccatiIter sys d t (T - 1 + 1) (riccatiUpperBound sys d (t + (T - 1) + 1)) =
          liftedRiccatiIter sys d t (T - 1)
            (liftedRiccati sys d (t + (T - 1)) (riccatiUpperBound sys d (t + (T - 1) + 1))) := by
      rw [liftedRiccatiIter_add, liftedRiccatiIter_one]
    rw [hsplit]
    have hstep_le :
        liftedRiccati sys d (t + (T - 1)) (riccatiUpperBound sys d (t + (T - 1) + 1)) ≤
          riccatiUpperBound sys d (t + (T - 1)) :=
      liftedRiccati_le_riccatiUpperBound sys d (t + (T - 1)) (hBB (t + (T - 1))).1.isUnit
        (posDef_riccatiUpperBound sys d hu (t + (T - 1) + 1)).posSemidef
    have hstep_psd :
        (liftedRiccati sys d (t + (T - 1))
          (riccatiUpperBound sys d (t + (T - 1) + 1))).PosSemidef :=
      posSemidef_liftedRiccati sys d (t + (T - 1))
        (posDef_riccatiUpperBound sys d hu (t + (T - 1) + 1)).posSemidef
    exact liftedRiccatiIter_mono sys d t (T - 1) hstep_psd hstep_le
  have hge : ∀ t : ℕ, liftedInfRiccati sys d t ≤ synthHatX sys d T t := fun t ↦ by
    rw [liftedInfRiccati_eq_riccatiIter sys d hb hu t (T - 1), synthHatX_def]
    exact liftedRiccatiIter_mono sys d t (T - 1)
      (posSemidef_liftedInfRiccati sys d hb hu (t + (T - 1)))
      (liftedInfRiccati_le_riccatiUpperBound sys d hb hu (t + (T - 1)))
  have hbdd : ∃ M : ℝ, 0 < M ∧ ∀ t : ℕ, ‖synthHatX sys d T (t + 1)‖ ≤ M := by
    cases hTm : T - 1 with
    | zero =>
      obtain ⟨rubBar, hrub_pos, hrub⟩ := l2_opNorm_riccatiUpperBound_le sys d hb hu
      refine ⟨rubBar, hrub_pos, fun t ↦ ?_⟩
      rw [synthHatX_succ_eq sys d hT t, hTm, liftedRiccatiIter_zero, terminalPenalty_def]
      exact hrub (t + T)
    | succ k =>
      obtain ⟨M, hM_pos, hM⟩ := liftedRiccati_uniform_upper_bound sys d hb hu
      refine ⟨M, hM_pos, fun t ↦ ?_⟩
      rw [synthHatX_succ_eq sys d hT t, hTm, liftedRiccatiIter_succ]
      exact (hM (t + 1) _
        (posSemidef_liftedRiccatiIter sys d (t + 2) k
          (posDef_terminalPenalty sys d hu T t).posSemidef)).1
  obtain ⟨M, hM_pos, hM⟩ := hbdd
  refine ⟨hpos, hdec, hge, ⟨M, hM_pos, hM⟩, ⟨M, ?_⟩⟩
  rintro _ ⟨t, rfl⟩
  exact hM t

end TerminalPenaltyAndSynthHatX

/-! ### Förstner Contraction and Uniform Contraction Constants -/

section UniformContraction

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Pointwise strict contraction of the lifted Riccati operator in the Förstner metric. -/
theorem riccati_forstner_contraction [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ)
    {Y Z : Matrix n n ℝ} (hY : Y.PosDef) (hZ : Z.PosDef) :
    0 < liftedZeta sys d t ∧
    0 < liftedEps sys d t ∧
    liftedZeta sys d t / (liftedZeta sys d t + liftedEps sys d t) < 1 ∧
    forstnerDist (liftedRiccati sys d t Y) (liftedRiccati sys d t Z) ≤
      (liftedZeta sys d t / (liftedZeta sys d t + liftedEps sys d t)) * forstnerDist Y Z := by
  obtain ⟨_, εMin, _, hεMin_pos, hζ, hε, _⟩ := exists_uniform_riccati_contraction sys d hb hu
  have hζ_pos : 0 < liftedZeta sys d t := (hζ t).1
  have hε_pos : 0 < liftedEps sys d t := hεMin_pos.trans_le (hε t)
  refine ⟨hζ_pos, hε_pos, (div_lt_one (by linarith)).mpr (by linarith),
    liftedRiccati_forstnerDist_le sys d hu t hY hZ⟩

/-- Uniform supremum contraction parameter `ζ̄ = sup_t ζ_t`. -/
def liftedZetaSup (sys : LtvSystemData n m) (d : ℕ) : ℝ :=
  ⨆ t : ℕ, liftedZeta sys d t

/-- Definitional formula for `liftedZetaSup`. -/
theorem liftedZetaSup_def (sys : LtvSystemData n m) (d : ℕ) :
    liftedZetaSup sys d = ⨆ t : ℕ, liftedZeta sys d t := by
  rfl

/-- Uniform infimum contraction parameter `ε̲ = inf_t ε_t`. -/
def liftedEpsInf [Nonempty n] (sys : LtvSystemData n m) (d : ℕ) : ℝ :=
  ⨅ t : ℕ, liftedEps sys d t

/-- Definitional formula for `liftedEpsInf`. -/
theorem liftedEpsInf_def [Nonempty n] (sys : LtvSystemData n m) (d : ℕ) :
    liftedEpsInf sys d = ⨅ t : ℕ, liftedEps sys d t := by
  rfl

/-- Upper boundedness of the sequence `t ↦ liftedZeta sys d t`. -/
theorem bddAbove_liftedZeta [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) :
    BddAbove (Set.range fun t : ℕ ↦ liftedZeta sys d t) := by
  obtain ⟨ζBar, _, _, _, hζ, _, _⟩ := exists_uniform_riccati_contraction sys d hb hu
  refine ⟨ζBar, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (hζ t).2

/-- Strict positivity of `liftedZetaSup`. -/
theorem liftedZetaSup_pos [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) :
    0 < liftedZetaSup sys d := by
  obtain ⟨_, _, _, _, hζ, _, _⟩ := exists_uniform_riccati_contraction sys d hb hu
  rw [liftedZetaSup_def]
  exact (hζ 0).1.trans_le (le_ciSup (bddAbove_liftedZeta sys d hb hu) 0)

/-- Lower boundedness of the sequence `t ↦ liftedEps sys d t`. -/
theorem bddBelow_liftedEps [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) :
    BddBelow (Set.range fun t : ℕ ↦ liftedEps sys d t) := by
  obtain ⟨_, εMin, _, _, _, hε, _⟩ := exists_uniform_riccati_contraction sys d hb hu
  refine ⟨εMin, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hε t

/-- Strict positivity of `liftedEpsInf`. -/
theorem liftedEpsInf_pos [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) :
    0 < liftedEpsInf sys d := by
  obtain ⟨_, εMin, _, hεMin_pos, _, hε, _⟩ := exists_uniform_riccati_contraction sys d hb hu
  rw [liftedEpsInf_def]
  exact hεMin_pos.trans_le (le_ciInf hε)

/-- Uniform strict Förstner contraction of the lifted Riccati operator with rate
`ζ̄ / (ζ̄ + ε̲) ∈ (0, 1)`. -/
theorem liftedRiccati_forstnerDist_le_uniform [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) :
    (0 < liftedZetaSup sys d / (liftedZetaSup sys d + liftedEpsInf sys d) ∧
      liftedZetaSup sys d / (liftedZetaSup sys d + liftedEpsInf sys d) < 1) ∧
    ∀ (t : ℕ) {Y Z : Matrix n n ℝ}, Y.PosDef → Z.PosDef →
      forstnerDist (liftedRiccati sys d t Y) (liftedRiccati sys d t Z) ≤
        (liftedZetaSup sys d / (liftedZetaSup sys d + liftedEpsInf sys d)) *
          forstnerDist Y Z := by
  have hζBar_pos := liftedZetaSup_pos sys d hb hu
  have hεMin_pos := liftedEpsInf_pos sys d hb hu
  have hζ_bdd := bddAbove_liftedZeta sys d hb hu
  have hε_bdd := bddBelow_liftedEps sys d hb hu
  refine ⟨⟨div_pos hζBar_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
    fun t {Y Z} hY hZ ↦ ?_⟩
  obtain ⟨hζ_pos, _, _, hdist⟩ := riccati_forstner_contraction sys d hb hu t hY hZ
  have hζ_le : liftedZeta sys d t ≤ liftedZetaSup sys d := by
    rw [liftedZetaSup_def]
    exact le_ciSup hζ_bdd t
  have hε_le : liftedEpsInf sys d ≤ liftedEps sys d t := by
    rw [liftedEpsInf_def]
    exact ciInf_le hε_bdd t
  have hratio : liftedZeta sys d t / (liftedZeta sys d t + liftedEps sys d t) ≤
      liftedZetaSup sys d / (liftedZetaSup sys d + liftedEpsInf sys d) :=
    contraction_ratio_mono hζ_pos hζ_le hεMin_pos hε_le
  exact hdist.trans (mul_le_mul_of_nonneg_right hratio (forstnerDist_nonneg Y Z))

private lemma forstnerDist_liftedRiccatiIter_le [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) :
    ∀ (k t : ℕ) {Y Z : Matrix n n ℝ}, Y.PosDef → Z.PosDef →
      forstnerDist (liftedRiccatiIter sys d t k Y) (liftedRiccatiIter sys d t k Z) ≤
        (liftedZetaSup sys d / (liftedZetaSup sys d + liftedEpsInf sys d)) ^ k *
          forstnerDist Y Z
  | 0, _, _, _, _, _ => by
    simp only [liftedRiccatiIter_zero, pow_zero, one_mul, le_rfl]
  | k + 1, t, Y, Z, hY, hZ => by
    obtain ⟨⟨hρ_pos, _⟩, hstep⟩ := liftedRiccati_forstnerDist_le_uniform sys d hb hu
    rw [liftedRiccatiIter_succ, liftedRiccatiIter_succ]
    have hYk := posDef_liftedRiccatiIter sys d hu (t + 1) k hY
    have hZk := posDef_liftedRiccatiIter sys d hu (t + 1) k hZ
    have h1 := hstep t hYk hZk
    have hih := forstnerDist_liftedRiccatiIter_le sys d hb hu k (t + 1) hY hZ
    calc forstnerDist (liftedRiccati sys d t (liftedRiccatiIter sys d (t + 1) k Y))
            (liftedRiccati sys d t (liftedRiccatiIter sys d (t + 1) k Z))
        ≤ (liftedZetaSup sys d / (liftedZetaSup sys d + liftedEpsInf sys d)) *
            forstnerDist (liftedRiccatiIter sys d (t + 1) k Y)
              (liftedRiccatiIter sys d (t + 1) k Z) := h1
      _ ≤ (liftedZetaSup sys d / (liftedZetaSup sys d + liftedEpsInf sys d)) *
            ((liftedZetaSup sys d / (liftedZetaSup sys d + liftedEpsInf sys d)) ^ k *
              forstnerDist Y Z) := mul_le_mul_of_nonneg_left hih hρ_pos.le
      _ = (liftedZetaSup sys d / (liftedZetaSup sys d + liftedEpsInf sys d)) ^ (k + 1) *
            forstnerDist Y Z := by rw [pow_succ', mul_assoc]

end UniformContraction

/-! ### Riemannian Distance Bound and Strict Positivity -/

section RiemannianDistanceBound

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Explicit Förstner distance upper bound `δ̄` between the terminal penalty sequence and the
infinite-horizon Riccati solution. -/
def synthDeltaBar [Nonempty n] (sys : LtvSystemData n m) (d T : ℕ) : ℝ :=
  Real.sqrt (Fintype.card n) *
    Real.log
      (⨆ t : ℕ, ‖riccatiUpperBound sys d (t + T)‖ /
        hermMinEigenvalue (liftedInfRiccati sys d (t + T)))

/-- Definitional formula for `synthDeltaBar`. -/
theorem synthDeltaBar_def [Nonempty n] (sys : LtvSystemData n m) (d T : ℕ) :
    synthDeltaBar sys d T =
      Real.sqrt (Fintype.card n) *
        Real.log
          (⨆ t : ℕ, ‖riccatiUpperBound sys d (t + T)‖ /
            hermMinEigenvalue (liftedInfRiccati sys d (t + T))) := by
  rfl

/-- Computable upper bound `δ̄_Q` replacing `λ_min(P_{t+T})` by `λ_min(Q̃_{t+T})`. -/
def synthDeltaBarQ [Nonempty n] (sys : LtvSystemData n m) (d T : ℕ) : ℝ :=
  Real.sqrt (Fintype.card n) *
    Real.log
      (⨆ t : ℕ, ‖riccatiUpperBound sys d (t + T)‖ /
        hermMinEigenvalue (liftedQ sys d (t + T)))

/-- Definitional formula for `synthDeltaBarQ`. -/
theorem synthDeltaBarQ_def [Nonempty n] (sys : LtvSystemData n m) (d T : ℕ) :
    synthDeltaBarQ sys d T =
      Real.sqrt (Fintype.card n) *
        Real.log
          (⨆ t : ℕ, ‖riccatiUpperBound sys d (t + T)‖ /
            hermMinEigenvalue (liftedQ sys d (t + T))) := by
  rfl

/-- Strict quadratic separation between the infinite-horizon Riccati solution and the uniform
Riccati upper-bound matrix at every nonzero state. -/
theorem quad_liftedInfRiccati_lt_riccatiUpperBound [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ)
    {χ : n → ℝ} (hχ : χ ≠ 0) :
    χ ⬝ᵥ (liftedInfRiccati sys d t *ᵥ χ) < χ ⬝ᵥ (riccatiUpperBound sys d t *ᵥ χ) := by
  obtain ⟨_, _, hA⟩ := liftedA_isUnit_and_inv_l2_opNorm_le sys d hu
  obtain ⟨_, _, hBB⟩ := liftedBBt_posDef_and_inv_l2_opNorm_le sys d hu
  set P1 : Matrix n n ℝ := liftedInfRiccati sys d (t + 1)
  set P2 : Matrix n n ℝ := P1 + (1 : Matrix n n ℝ)
  have hP1 : P1.PosSemidef := posSemidef_liftedInfRiccati sys d hb hu (t + 1)
  have hP2 : P2.PosSemidef := hP1.add Matrix.PosSemidef.one
  set ustar : Fin d × m → ℝ :=
    -(Matrix.lqrGain (liftedA sys d t) (liftedB sys d t) (liftedR sys d t) P2 *ᵥ χ)
  set y : n → ℝ := liftedA sys d t *ᵥ χ + liftedB sys d t *ᵥ ustar
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hH_unit : IsUnit (Matrix.lqrControlHessian (liftedB sys d t) (liftedR sys d t) P2) :=
      Matrix.isUnit_lqrControlHessian _ (posDef_liftedR sys d t) hP2
    have hHu :
        Matrix.lqrControlHessian (liftedB sys d t) (liftedR sys d t) P2 *ᵥ ustar =
          -((liftedB sys d t)ᵀ * P2 * liftedA sys d t) *ᵥ χ := by
      dsimp only [ustar]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.lqrControlHessian_mul_lqrGain _ _ hH_unit, Matrix.neg_mulVec]
    have hRu : liftedR sys d t *ᵥ ustar = 0 := by
      rw [Matrix.lqrControlHessian_def, Matrix.add_mulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hHu
      have hsum0 :
          liftedR sys d t *ᵥ ustar +
            (liftedB sys d t)ᵀ *ᵥ (P2 *ᵥ (liftedB sys d t *ᵥ ustar + liftedA sys d t *ᵥ χ)) =
            0 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_add, ← add_assoc, hHu, Matrix.neg_mulVec,
          Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
      rw [add_comm (liftedB sys d t *ᵥ ustar) (liftedA sys d t *ᵥ χ)] at hsum0
      change liftedR sys d t *ᵥ ustar + (liftedB sys d t)ᵀ *ᵥ (P2 *ᵥ y) = 0 at hsum0
      rw [hy0, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at hsum0
      exact hsum0
    have hustar0 : ustar = 0 := by
      by_contra hu_ne
      have hpos : 0 < ustar ⬝ᵥ (liftedR sys d t *ᵥ ustar) := by
        simpa only [star_trivial] using (posDef_liftedR sys d t).dotProduct_mulVec_pos hu_ne
      rw [hRu, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hAχ0 : liftedA sys d t *ᵥ χ = 0 := by
      have : y = liftedA sys d t *ᵥ χ := by simp only [y, hustar0, Matrix.mulVec_zero, add_zero]
      exact this.symm.trans hy0
    have hχ0 : χ = 0 := by
      have hinv := congrArg (fun v ↦ (liftedA sys d t)⁻¹ *ᵥ v) hAχ0
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA t).2.1),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    exact hχ hχ0
  have hy_pos : 0 < y ⬝ᵥ y := dotProduct_self_pos_of_ne_zero hy_ne
  have hcomp2 := Matrix.lqr_step_completion_of_squares
    (liftedA sys d t) (liftedB sys d t) (liftedQ sys d t) (posDef_liftedR sys d t) hP2 χ ustar
  have hzero_gain :
      ustar + Matrix.lqrGain (liftedA sys d t) (liftedB sys d t) (liftedR sys d t) P2 *ᵥ χ = 0 :=
    neg_add_cancel _
  rw [hzero_gain, zero_dotProduct, add_zero, ← liftedRiccati_def] at hcomp2
  have hle1 := Matrix.le_lqr_step_cost
    (liftedA sys d t) (liftedB sys d t) (liftedQ sys d t) (posDef_liftedR sys d t) hP1 χ ustar
  rw [← liftedRiccati_def] at hle1
  have hyP2 : y ⬝ᵥ (P2 *ᵥ y) = y ⬝ᵥ (P1 *ᵥ y) + y ⬝ᵥ y := by
    simp only [P2, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  have hlt :
      χ ⬝ᵥ (liftedRiccati sys d t P1 *ᵥ χ) < χ ⬝ᵥ (liftedRiccati sys d t P2 *ᵥ χ) := by
    change χ ⬝ᵥ (liftedQ sys d t *ᵥ χ) + ustar ⬝ᵥ (liftedR sys d t *ᵥ ustar) +
        y ⬝ᵥ (P2 *ᵥ y) = χ ⬝ᵥ (liftedRiccati sys d t P2 *ᵥ χ) at hcomp2
    change χ ⬝ᵥ (liftedRiccati sys d t P1 *ᵥ χ) ≤
        χ ⬝ᵥ (liftedQ sys d t *ᵥ χ) + ustar ⬝ᵥ (liftedR sys d t *ᵥ ustar) +
        y ⬝ᵥ (P1 *ᵥ y) at hle1
    linarith
  have hub :
      χ ⬝ᵥ (liftedRiccati sys d t P2 *ᵥ χ) ≤ χ ⬝ᵥ (riccatiUpperBound sys d t *ᵥ χ) :=
    dotProduct_le_of_le''
      (liftedRiccati_le_riccatiUpperBound sys d t (hBB t).1.isUnit hP2) χ
  rw [liftedInfRiccati_eq_riccati sys d hb hu t]
  exact hlt.trans_le hub

/-- Strict inequality `λ_min(P_t) < ‖riccatiUpperBound_t‖₂` at every time step `t`. -/
theorem minEigenvalue_liftedInfRiccati_lt_l2_opNorm_riccatiUpperBound [Nonempty n]
    (sys : LtvSystemData n m) (d : ℕ) (hb : HasBoundedData sys)
    (hu : HasUniformLiftedCtrlObs sys d) (t : ℕ) :
    hermMinEigenvalue (liftedInfRiccati sys d t) < ‖riccatiUpperBound sys d t‖ := by
  have hP := posDef_liftedInfRiccati sys d hb hu t
  have hX := posDef_riccatiUpperBound sys d hu t
  have hPh := hP.isHermitian
  obtain ⟨i, hi⟩ := hPh.isLeast_range_eigenvalues_minEigenvalue.1
  set v : n → ℝ := (hPh.eigenvectorBasis i).ofLp
  have hv : v ⬝ᵥ v = 1 := by
    have h1 : ‖hPh.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hPh.eigenvectorBasis.norm_eq_one i, one_pow]
    rwa [norm_toLp_sq_eq_dot''] at h1
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hv
    exact zero_ne_one hv
  have hquad_P : v ⬝ᵥ (liftedInfRiccati sys d t *ᵥ v) =
      hermMinEigenvalue (liftedInfRiccati sys d t) := by
    rw [hermMinEigenvalue_of_isHermitian hPh, hPh.mulVec_eigenvectorBasis i,
      dotProduct_smul, smul_eq_mul, hv, mul_one, hi]
  have hlt := quad_liftedInfRiccati_lt_riccatiUpperBound sys d hb hu t hv_ne
  have hub := posSemidef_quad_le_l2_opNorm'' hX.posSemidef v
  rw [hv, mul_one] at hub
  rw [← hquad_P]
  exact hlt.trans_le hub

/-- Specification of `synthDeltaBar` and `synthDeltaBarQ`: strict positivity, boundedness of the
defining suprema, uniform Förstner-distance upper bound, and comparison with the `Q̃` bound. -/
theorem synthDeltaBar_spec [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) (T : ℕ) :
    0 < synthDeltaBar sys d T ∧
    BddAbove (Set.range fun t : ℕ ↦
      ‖riccatiUpperBound sys d (t + T)‖ / hermMinEigenvalue (liftedInfRiccati sys d (t + T))) ∧
    BddAbove (Set.range fun t : ℕ ↦
      ‖riccatiUpperBound sys d (t + T)‖ / hermMinEigenvalue (liftedQ sys d (t + T))) ∧
    (∀ t : ℕ,
      forstnerDist (riccatiUpperBound sys d (t + T)) (liftedInfRiccati sys d (t + T)) ≤
        synthDeltaBar sys d T) ∧
    synthDeltaBar sys d T ≤ synthDeltaBarQ sys d T := by
  obtain ⟨rubBar, hrub_pos, hrub⟩ := l2_opNorm_riccatiUpperBound_le sys d hb hu
  obtain ⟨qMin, hqMin_pos, hQ⟩ := liftedQ_posDef_and_inv_l2_opNorm_le sys d hu
  have hQ_min_ge : ∀ s : ℕ, qMin ≤ hermMinEigenvalue (liftedQ sys d s) := fun s ↦ by
    have hQh := Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d s)
    rw [hermMinEigenvalue_of_isHermitian hQh]
    exact (hQ s).2.1
  have hQ_le_P : ∀ s : ℕ,
      hermMinEigenvalue (liftedQ sys d s) ≤ hermMinEigenvalue (liftedInfRiccati sys d s) :=
    fun s ↦ hermMinEigenvalue_le_of_le
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d s))
      (posDef_liftedInfRiccati sys d hb hu s).isHermitian
      (liftedQ_le_liftedInfRiccati sys d hb hu s)
  have hratio_le_Q : ∀ s : ℕ,
      ‖riccatiUpperBound sys d s‖ / hermMinEigenvalue (liftedInfRiccati sys d s) ≤
        ‖riccatiUpperBound sys d s‖ / hermMinEigenvalue (liftedQ sys d s) := fun s ↦
    div_le_div_of_nonneg_left (norm_nonneg _)
      (hqMin_pos.trans_le (hQ_min_ge s)) (hQ_le_P s)
  have hratio_Q_ub : ∀ s : ℕ,
      ‖riccatiUpperBound sys d s‖ / hermMinEigenvalue (liftedQ sys d s) ≤ rubBar / qMin :=
    fun s ↦
      div_le_div₀ hrub_pos.le (hrub s) hqMin_pos (hQ_min_ge s)
  have hbdd_P :
      BddAbove (Set.range fun t : ℕ ↦
        ‖riccatiUpperBound sys d (t + T)‖ /
          hermMinEigenvalue (liftedInfRiccati sys d (t + T))) := by
    refine ⟨rubBar / qMin, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (hratio_le_Q (t + T)).trans (hratio_Q_ub (t + T))
  have hbdd_Q :
      BddAbove (Set.range fun t : ℕ ↦
        ‖riccatiUpperBound sys d (t + T)‖ / hermMinEigenvalue (liftedQ sys d (t + T))) := by
    refine ⟨rubBar / qMin, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hratio_Q_ub (t + T)
  have hsup_gt_one :
      1 < ⨆ t : ℕ,
        ‖riccatiUpperBound sys d (t + T)‖ /
          hermMinEigenvalue (liftedInfRiccati sys d (t + T)) := by
    have h0_lt := minEigenvalue_liftedInfRiccati_lt_l2_opNorm_riccatiUpperBound sys d hb hu (0 + T)
    have h0_pos := hermMinEigenvalue_pos_of_posDef (posDef_liftedInfRiccati sys d hb hu (0 + T))
    have h0_gt : 1 < ‖riccatiUpperBound sys d (0 + T)‖ /
        hermMinEigenvalue (liftedInfRiccati sys d (0 + T)) :=
      (one_lt_div h0_pos).mpr h0_lt
    exact h0_gt.trans_le (le_ciSup hbdd_P 0)
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card n : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hδ_pos : 0 < synthDeltaBar sys d T := by
    rw [synthDeltaBar_def]
    exact mul_pos hsqrt_pos (Real.log_pos hsup_gt_one)
  have hdist : ∀ t : ℕ,
      forstnerDist (riccatiUpperBound sys d (t + T)) (liftedInfRiccati sys d (t + T)) ≤
        synthDeltaBar sys d T := fun t ↦ by
    have hX := posDef_riccatiUpperBound sys d hu (t + T)
    have hP := posDef_liftedInfRiccati sys d hb hu (t + T)
    have hPX := liftedInfRiccati_le_riccatiUpperBound sys d hb hu (t + T)
    have h1 := forstnerDist_le_sqrt_card_mul_log_div hX hP hPX
    have hratio_pos :
        0 < ‖riccatiUpperBound sys d (t + T)‖ /
          hermMinEigenvalue (liftedInfRiccati sys d (t + T)) :=
      div_pos (posDef_l2_opNorm_pos'' hX) (hermMinEigenvalue_pos_of_posDef hP)
    have h2 :
        Real.log (‖riccatiUpperBound sys d (t + T)‖ /
            hermMinEigenvalue (liftedInfRiccati sys d (t + T))) ≤
          Real.log (⨆ s : ℕ, ‖riccatiUpperBound sys d (s + T)‖ /
            hermMinEigenvalue (liftedInfRiccati sys d (s + T))) :=
      Real.log_le_log hratio_pos (le_ciSup hbdd_P t)
    rw [synthDeltaBar_def]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hsqrt_pos.le)
  have hle_Q : synthDeltaBar sys d T ≤ synthDeltaBarQ sys d T := by
    rw [synthDeltaBar_def, synthDeltaBarQ_def]
    refine mul_le_mul_of_nonneg_left ?_ hsqrt_pos.le
    refine Real.log_le_log (zero_lt_one.trans hsup_gt_one) ?_
    exact ciSup_mono hbdd_Q fun t ↦ hratio_le_Q (t + T)
  exact ⟨hδ_pos, hbdd_P, hbdd_Q, hdist, hle_Q⟩

end RiemannianDistanceBound

/-! ### Main Synthesis Performance-Loss Bound and Horizon Selection -/

section MainSynthesis

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Main synthesis theorem: with `X_{t+T} = riccatiUpperBound_{t+T}`, the `T`-step receding-horizon
policy is exponentially stabilizing with summable stage costs and explicit infinite-horizon
performance-loss bound decaying exponentially in `T - 1`. -/
theorem rh_synthesis_regret_bound [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) {T : ℕ} (hT : 0 < T) :
    let X := riccatiUpperBound sys d
    let Xhat := synthHatX sys d T
    let ωBar := oneStepOmegaBar sys d Xhat
    let ωMin := oneStepOmegaMin sys d Xhat
    let lamMin := oneStepLambdaMin sys d Xhat
    let lamBar := infRiccatiNormSup sys d
    let ζBar := liftedZetaSup sys d
    let εMin := liftedEpsInf sys d
    let δBar := synthDeltaBar sys d T
    (0 < ωBar ∧ 0 < ωMin ∧ 0 < lamMin ∧ lamMin ≤ ωBar ∧
      0 < lamBar ∧ 0 < ζBar ∧ 0 < εMin ∧ 0 < δBar) ∧
    (∀ (ξ : n → ℝ) (t : ℕ),
      let x := rhClosedLoopTrajectory sys d T X ξ
      x t ⬝ᵥ x t ≤ (ωBar / ωMin) * (1 - lamMin / ωBar) ^ t * (ξ ⬝ᵥ ξ)) ∧
    (∀ ξ : n → ℝ, Summable (liftedStageCost sys d 0 ξ (rhClosedLoopControl sys d T X ξ))) ∧
    (∀ ξ : n → ℝ,
      perfLossReal sys d ξ (rhClosedLoopControl sys d T X ξ) ≤
        (lamBar / lamMin) * (ωBar / ωMin) * ωBar *
          (Real.exp ((ζBar / (ζBar + εMin)) ^ (T - 1) * δBar) - 1) * (ξ ⬝ᵥ ξ)) ∧
    (∀ ξ : n → ℝ,
      perfLoss sys d ξ (rhClosedLoopControl sys d T X ξ) ≤
        ENNReal.ofReal
          ((lamBar / lamMin) * (ωBar / ωMin) * ωBar *
            (Real.exp ((ζBar / (ζBar + εMin)) ^ (T - 1) * δBar) - 1) * (ξ ⬝ᵥ ξ))) := by
  intro X Xhat ωBar ωMin lamMin lamBar ζBar εMin δBar
  obtain ⟨hXhat_pos_all, hXhat_dec_all, hXhat_ge_all, ⟨M, _, hM⟩, _⟩ :=
    synthHatX_properties sys d hb hu hT
  have hXhat_pos : ∀ t : ℕ, (Xhat (t + 1)).PosDef := fun t ↦ hXhat_pos_all (t + 1)
  have hXhat_bdd : ∃ M : ℝ, ∀ t : ℕ, ‖Xhat (t + 1)‖ ≤ M := ⟨M, hM⟩
  have hXhat_dec : ∀ t : ℕ, 1 ≤ t → liftedRiccati sys d t (Xhat (t + 1)) ≤ Xhat t :=
    fun t _ ↦ hXhat_dec_all t
  have hXhat_ge : ∀ t : ℕ, 1 ≤ t → liftedInfRiccati sys d t ≤ Xhat t :=
    fun t _ ↦ hXhat_ge_all t
  have hlamBar_pos : 0 < lamBar := infRiccatiNormSup_pos sys d hb hu
  have hζBar_pos : 0 < ζBar := liftedZetaSup_pos sys d hb hu
  have hεMin_pos : 0 < εMin := liftedEpsInf_pos sys d hb hu
  obtain ⟨hδBar_pos, _, _, hδ_dist, _⟩ := synthDeltaBar_spec sys d hb hu T
  obtain ⟨⟨hρ_pos, _⟩, _⟩ := liftedRiccati_forstnerDist_le_uniform sys d hb hu
  set η : ℝ := (ζBar / (ζBar + εMin)) ^ (T - 1) * δBar
  have hη_pos : 0 < η := mul_pos (pow_pos hρ_pos (T - 1)) hδBar_pos
  have hXhat_dist : ∀ t : ℕ, 1 ≤ t → forstnerDist (Xhat t) (liftedInfRiccati sys d t) ≤ η := by
    intro t ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hidx : s + 1 + (T - 1) = s + T := by omega
    have hXhat_eq : Xhat (s + 1) =
        liftedRiccatiIter sys d (s + 1) (T - 1) (riccatiUpperBound sys d (s + T)) := by
      dsimp only [Xhat]
      rw [synthHatX_def, hidx]
    have hP_eq : liftedInfRiccati sys d (s + 1) =
        liftedRiccatiIter sys d (s + 1) (T - 1) (liftedInfRiccati sys d (s + T)) := by
      rw [← hidx]
      exact liftedInfRiccati_eq_riccatiIter sys d hb hu (s + 1) (T - 1)
    rw [hXhat_eq, hP_eq]
    have hcontr := forstnerDist_liftedRiccatiIter_le sys d hb hu (T - 1) (s + 1)
      (posDef_riccatiUpperBound sys d hu (s + T))
      (posDef_liftedInfRiccati sys d hb hu (s + T))
    exact hcontr.trans (mul_le_mul_of_nonneg_left (hδ_dist s) (pow_nonneg hρ_pos.le (T - 1)))
  have hXhat_fn : Xhat = fun s ↦ liftedRiccatiIter sys d s (T - 1) (X (s + (T - 1))) := by
    funext s
    exact synthHatX_def sys d T s
  have htraj_eq : ∀ ξ : n → ℝ,
      rhClosedLoopTrajectory sys d T X ξ = oneStepClosedLoopTrajectory sys d Xhat ξ := fun ξ ↦ by
    rw [hXhat_fn]
    exact rhClosedLoopTrajectory_eq_oneStep sys d hT X ξ
  have hctrl_eq : ∀ ξ : n → ℝ,
      rhClosedLoopControl sys d T X ξ = oneStepClosedLoopControl sys d Xhat ξ := fun ξ ↦ by
    rw [hXhat_fn]
    exact rhClosedLoopControl_eq_oneStep sys d hT X ξ
  obtain ⟨⟨hωBar_pos, hωMin_pos, hlamMin_pos, hlam_le⟩, hstab⟩ :=
    mpc_1step_exponential_stable sys d hb hu Xhat hXhat_pos hXhat_bdd hXhat_dec
  refine ⟨⟨hωBar_pos, hωMin_pos, hlamMin_pos, hlam_le,
      hlamBar_pos, hζBar_pos, hεMin_pos, hδBar_pos⟩,
    fun ξ t ↦ ?_, fun ξ ↦ ?_, fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · intro x
    have hx : x = oneStepClosedLoopTrajectory sys d Xhat ξ := htraj_eq ξ
    rw [hx]
    exact hstab ξ t
  · rw [hctrl_eq ξ]
    exact oneStep_stageCost_summable sys d hb hu Xhat hXhat_pos hXhat_bdd hXhat_dec ξ
  · rw [hctrl_eq ξ]
    exact (oneStep_regret_bound sys d hb hu Xhat hXhat_pos hXhat_bdd η hη_pos
      hXhat_dec hXhat_ge hXhat_dist ξ).1
  · rw [hctrl_eq ξ]
    exact (oneStep_regret_bound sys d hb hu Xhat hXhat_pos hXhat_bdd η hη_pos
      hXhat_dec hXhat_ge hXhat_dist ξ).2

/-- Monotonicity of the synthesis performance-loss bound under upper bounds on
`(ω̄, λ̄, δ̄, ζ̄)` and positive lower bounds on `(ω̲, λ̲, ε̲)`. -/
theorem rh_synthesis_regret_bound_of_bounds [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) {T : ℕ} (hT : 0 < T)
    {ωBar' ωMin' lamMin' lamBar' ζBar' εMin' δBar' : ℝ}
    (hωBar : oneStepOmegaBar sys d (synthHatX sys d T) ≤ ωBar')
    (hlamBar : infRiccatiNormSup sys d ≤ lamBar')
    (hδBar : synthDeltaBar sys d T ≤ δBar')
    (hζBar : liftedZetaSup sys d ≤ ζBar')
    (hωMin_pos : 0 < ωMin')
    (hωMin : ωMin' ≤ oneStepOmegaMin sys d (synthHatX sys d T))
    (hlamMin_pos : 0 < lamMin')
    (hlamMin : lamMin' ≤ oneStepLambdaMin sys d (synthHatX sys d T))
    (hεMin_pos : 0 < εMin')
    (hεMin : εMin' ≤ liftedEpsInf sys d) :
    ∀ ξ : n → ℝ,
      perfLossReal sys d ξ (rhClosedLoopControl sys d T (riccatiUpperBound sys d) ξ) ≤
        (lamBar' / lamMin') * (ωBar' / ωMin') * ωBar' *
          (Real.exp ((ζBar' / (ζBar' + εMin')) ^ (T - 1) * δBar') - 1) * (ξ ⬝ᵥ ξ) := by
  obtain ⟨⟨hωBar_pos, _, _, _, hlamBar_pos, hζBar_pos, hεMin_pos', hδBar_pos⟩,
      _, _, hreg, _⟩ := rh_synthesis_regret_bound sys d hb hu hT
  set ωBar := oneStepOmegaBar sys d (synthHatX sys d T)
  set ωMin := oneStepOmegaMin sys d (synthHatX sys d T)
  set lamMin := oneStepLambdaMin sys d (synthHatX sys d T)
  set lamBar := infRiccatiNormSup sys d
  set ζBar := liftedZetaSup sys d
  set εMin := liftedEpsInf sys d
  set δBar := synthDeltaBar sys d T
  have h1 : lamBar / lamMin ≤ lamBar' / lamMin' :=
    div_le_div₀ (hlamBar_pos.le.trans hlamBar) hlamBar hlamMin_pos hlamMin
  have h2 : ωBar / ωMin ≤ ωBar' / ωMin' :=
    div_le_div₀ (hωBar_pos.le.trans hωBar) hωBar hωMin_pos hωMin
  have h3 : ζBar / (ζBar + εMin) ≤ ζBar' / (ζBar' + εMin') :=
    contraction_ratio_mono hζBar_pos hζBar hεMin_pos hεMin
  have hρ_nn : 0 ≤ ζBar / (ζBar + εMin) := div_nonneg hζBar_pos.le (by linarith)
  have h4 : (ζBar / (ζBar + εMin)) ^ (T - 1) ≤ (ζBar' / (ζBar' + εMin')) ^ (T - 1) :=
    pow_le_pow_left₀ hρ_nn h3 (T - 1)
  have h5 : (ζBar / (ζBar + εMin)) ^ (T - 1) * δBar ≤
      (ζBar' / (ζBar' + εMin')) ^ (T - 1) * δBar' :=
    mul_le_mul h4 hδBar hδBar_pos.le (pow_nonneg (hρ_nn.trans h3) (T - 1))
  have hexp_nn : 0 ≤ Real.exp ((ζBar / (ζBar + εMin)) ^ (T - 1) * δBar) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (pow_nonneg hρ_nn (T - 1)) hδBar_pos.le))
  have h6 : Real.exp ((ζBar / (ζBar + εMin)) ^ (T - 1) * δBar) - 1 ≤
      Real.exp ((ζBar' / (ζBar' + εMin')) ^ (T - 1) * δBar') - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr h5) 1
  have h12 : (lamBar / lamMin) * (ωBar / ωMin) ≤ (lamBar' / lamMin') * (ωBar' / ωMin') :=
    mul_le_mul h1 h2 (div_nonneg hωBar_pos.le (hωMin_pos.le.trans hωMin))
      (div_nonneg (hlamBar_pos.le.trans hlamBar) hlamMin_pos.le)
  have h123 : (lamBar / lamMin) * (ωBar / ωMin) * ωBar ≤
      (lamBar' / lamMin') * (ωBar' / ωMin') * ωBar' :=
    mul_le_mul h12 hωBar hωBar_pos.le
      (mul_nonneg (div_nonneg (hlamBar_pos.le.trans hlamBar) hlamMin_pos.le)
        (div_nonneg (hωBar_pos.le.trans hωBar) hωMin_pos.le))
  have hcoeff :
      (lamBar / lamMin) * (ωBar / ωMin) * ωBar *
          (Real.exp ((ζBar / (ζBar + εMin)) ^ (T - 1) * δBar) - 1) ≤
        (lamBar' / lamMin') * (ωBar' / ωMin') * ωBar' *
          (Real.exp ((ζBar' / (ζBar' + εMin')) ^ (T - 1) * δBar') - 1) :=
    mul_le_mul h123 h6 hexp_nn
      (mul_nonneg
        (mul_nonneg (div_nonneg (hlamBar_pos.le.trans hlamBar) hlamMin_pos.le)
          (div_nonneg (hωBar_pos.le.trans hωBar) hωMin_pos.le))
        (hωBar_pos.le.trans hωBar))
  intro ξ
  exact (hreg ξ).trans (mul_le_mul_of_nonneg_right hcoeff (dotProduct_self_nonneg'' ξ))

/-- Sufficient prediction-horizon lower bound guaranteeing infinite-horizon performance loss at
most `βBar * (ξ ⬝ᵥ ξ)` for every initial state `ξ`. -/
theorem rh_horizon_lower_bound [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) {T : ℕ} (hT : 0 < T)
    {βBar : ℝ} (hβBar : 0 < βBar)
    (hhor :
      let Xhat := synthHatX sys d T
      let ωBar := oneStepOmegaBar sys d Xhat
      let ωMin := oneStepOmegaMin sys d Xhat
      let lamMin := oneStepLambdaMin sys d Xhat
      let lamBar := infRiccatiNormSup sys d
      let ζBar := liftedZetaSup sys d
      let εMin := liftedEpsInf sys d
      let δBar := synthDeltaBar sys d T
      Real.log (Real.log ((βBar * lamMin * ωMin / (ωBar * lamBar * ωBar) + 1) ^ (1 / δBar))) /
          Real.log (ζBar / (ζBar + εMin)) + 1 ≤ (T : ℝ)) :
    (∀ ξ : n → ℝ,
      perfLossReal sys d ξ (rhClosedLoopControl sys d T (riccatiUpperBound sys d) ξ) ≤
        βBar * (ξ ⬝ᵥ ξ)) ∧
    (∀ ξ : n → ℝ,
      perfLoss sys d ξ (rhClosedLoopControl sys d T (riccatiUpperBound sys d) ξ) ≤
        ENNReal.ofReal (βBar * (ξ ⬝ᵥ ξ))) := by
  obtain ⟨⟨hωBar_pos, hωMin_pos, hlamMin_pos, _, hlamBar_pos, hζBar_pos, hεMin_pos, hδBar_pos⟩,
      _, _, hreg_real, hreg_enn⟩ := rh_synthesis_regret_bound sys d hb hu hT
  set Xhat := synthHatX sys d T
  set ωBar := oneStepOmegaBar sys d Xhat
  set ωMin := oneStepOmegaMin sys d Xhat
  set lamMin := oneStepLambdaMin sys d Xhat
  set lamBar := infRiccatiNormSup sys d
  set ζBar := liftedZetaSup sys d
  set εMin := liftedEpsInf sys d
  set δBar := synthDeltaBar sys d T
  set ρ : ℝ := ζBar / (ζBar + εMin)
  have hρ_pos : 0 < ρ := div_pos hζBar_pos (by linarith)
  have hρ_lt_one : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt_one
  set a : ℝ := βBar * lamMin * ωMin / (ωBar * lamBar * ωBar) + 1
  have ha_gt_one : 1 < a := by
    have hfrac : 0 < βBar * lamMin * ωMin / (ωBar * lamBar * ωBar) := by positivity
    dsimp only [a]
    linarith
  have ha_pos : 0 < a := zero_lt_one.trans ha_gt_one
  set b : ℝ := a ^ (1 / δBar)
  have hlogb_eq : Real.log b = Real.log a / δBar := by
    dsimp only [b]
    rw [Real.log_rpow ha_pos]
    ring
  have hlogb_pos : 0 < Real.log b := by
    rw [hlogb_eq]
    exact div_pos (Real.log_pos ha_gt_one) hδBar_pos
  have hhor' : Real.log (Real.log b) / Real.log ρ ≤ ((T - 1 : ℕ) : ℝ) := by
    have hTsub : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
      rw [Nat.cast_sub hT, Nat.cast_one]
    rw [hTsub]
    dsimp only [Xhat, ωBar, ωMin, lamMin, lamBar, ζBar, εMin, δBar, ρ, a, b] at hhor ⊢
    linarith
  have hmul : ((T - 1 : ℕ) : ℝ) * Real.log ρ ≤ Real.log (Real.log b) :=
    (div_le_iff_of_neg hlogρ_neg).mp hhor'
  have hpow_le : ρ ^ (T - 1) ≤ Real.log b := by
    have hlog_pow : Real.log (ρ ^ (T - 1)) ≤ Real.log (Real.log b) := by
      rwa [Real.log_pow]
    have hexp := Real.exp_le_exp.mpr hlog_pow
    rwa [Real.exp_log (pow_pos hρ_pos (T - 1)), Real.exp_log hlogb_pos] at hexp
  have hexp_arg : ρ ^ (T - 1) * δBar ≤ Real.log a := by
    rw [hlogb_eq] at hpow_le
    exact (le_div_iff₀ hδBar_pos).mp hpow_le
  have hexp_le : Real.exp (ρ ^ (T - 1) * δBar) ≤ a := by
    have := Real.exp_le_exp.mpr hexp_arg
    rwa [Real.exp_log ha_pos] at this
  have hsub_le : Real.exp (ρ ^ (T - 1) * δBar) - 1 ≤
      βBar * lamMin * ωMin / (ωBar * lamBar * ωBar) := by
    dsimp only [a] at hexp_le
    linarith
  have hcoeff_pos : 0 < (lamBar / lamMin) * (ωBar / ωMin) * ωBar := by positivity
  have hcoeff_le :
      (lamBar / lamMin) * (ωBar / ωMin) * ωBar * (Real.exp (ρ ^ (T - 1) * δBar) - 1) ≤ βBar := by
    calc (lamBar / lamMin) * (ωBar / ωMin) * ωBar * (Real.exp (ρ ^ (T - 1) * δBar) - 1)
        ≤ (lamBar / lamMin) * (ωBar / ωMin) * ωBar *
            (βBar * lamMin * ωMin / (ωBar * lamBar * ωBar)) :=
          mul_le_mul_of_nonneg_left hsub_le hcoeff_pos.le
      _ = βBar := by
          field_simp [hωBar_pos.ne', hωMin_pos.ne', hlamMin_pos.ne', hlamBar_pos.ne']
  refine ⟨fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · exact (hreg_real ξ).trans (mul_le_mul_of_nonneg_right hcoeff_le (dotProduct_self_nonneg'' ξ))
  · exact (hreg_enn ξ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoeff_le (dotProduct_self_nonneg'' ξ)))

/-- Joint non-vacuity of the horizon selection rule: for every tolerance `βBar > 0`, there exists
a finite horizon `T > 0` satisfying the explicit horizon lower bound of `rh_horizon_lower_bound`
and consequently achieving performance loss at most `βBar * (ξ ⬝ᵥ ξ)`. -/
theorem exists_horizon_satisfying_corollary [Nonempty n] (sys : LtvSystemData n m) (d : ℕ)
    (hb : HasBoundedData sys) (hu : HasUniformLiftedCtrlObs sys d) {βBar : ℝ} (hβBar : 0 < βBar) :
    ∃ T : ℕ, 0 < T ∧
      let X := riccatiUpperBound sys d
      let Xhat := synthHatX sys d T
      let ωBar := oneStepOmegaBar sys d Xhat
      let ωMin := oneStepOmegaMin sys d Xhat
      let lamMin := oneStepLambdaMin sys d Xhat
      let lamBar := infRiccatiNormSup sys d
      let ζBar := liftedZetaSup sys d
      let εMin := liftedEpsInf sys d
      let δBar := synthDeltaBar sys d T
      Real.log (Real.log ((βBar * lamMin * ωMin / (ωBar * lamBar * ωBar) + 1) ^ (1 / δBar))) /
          Real.log (ζBar / (ζBar + εMin)) + 1 ≤ (T : ℝ) ∧
        (∀ ξ : n → ℝ, perfLossReal sys d ξ (rhClosedLoopControl sys d T X ξ) ≤ βBar * (ξ ⬝ᵥ ξ)) ∧
        (∀ ξ : n → ℝ,
          perfLoss sys d ξ (rhClosedLoopControl sys d T X ξ) ≤
            ENNReal.ofReal (βBar * (ξ ⬝ᵥ ξ))) := by
  obtain ⟨M, hM_pos, hM⟩ := liftedRiccati_uniform_upper_bound sys d hb hu
  obtain ⟨qMin, hqMin_pos, hQ⟩ := liftedQ_posDef_and_inv_l2_opNorm_le sys d hu
  obtain ⟨rubBar, hrub_pos, hrub⟩ := l2_opNorm_riccatiUpperBound_le sys d hb hu
  set lamBar := infRiccatiNormSup sys d
  set ζBar := liftedZetaSup sys d
  set εMin := liftedEpsInf sys d
  have hlamBar_pos : 0 < lamBar := infRiccatiNormSup_pos sys d hb hu
  have hζBar_pos : 0 < ζBar := liftedZetaSup_pos sys d hb hu
  have hεMin_pos : 0 < εMin := liftedEpsInf_pos sys d hb hu
  set ρ : ℝ := ζBar / (ζBar + εMin)
  have hρ_pos : 0 < ρ := div_pos hζBar_pos (by linarith)
  have hρ_lt_one : ρ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt_one
  have hQ_min_ge : ∀ s : ℕ, qMin ≤ hermMinEigenvalue (liftedQ sys d s) := fun s ↦ by
    have hQh := Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d s)
    rw [hermMinEigenvalue_of_isHermitian hQh]
    exact (hQ s).2.1
  have hqMin_lt_rub : qMin < rubBar := by
    have h1 : qMin ≤ hermMinEigenvalue (liftedInfRiccati sys d 0) :=
      (hQ_min_ge 0).trans (hermMinEigenvalue_le_of_le
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d 0))
        (posDef_liftedInfRiccati sys d hb hu 0).isHermitian
        (liftedQ_le_liftedInfRiccati sys d hb hu 0))
    have h2 := minEigenvalue_liftedInfRiccati_lt_l2_opNorm_riccatiUpperBound sys d hb hu 0
    exact (h1.trans_lt h2).trans_le (hrub 0)
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card n : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  set δMax : ℝ := Real.sqrt (Fintype.card n : ℝ) * Real.log (rubBar / qMin)
  have hδMax_pos : 0 < δMax :=
    mul_pos hsqrt_pos (Real.log_pos ((one_lt_div hqMin_pos).mpr hqMin_lt_rub))
  set aMin : ℝ := βBar * qMin * qMin / (M * lamBar * M) + 1
  have haMin_gt_one : 1 < aMin := by
    have hfrac : 0 < βBar * qMin * qMin / (M * lamBar * M) := by positivity
    dsimp only [aMin]
    linarith
  have hlog_aMin_pos : 0 < Real.log aMin := Real.log_pos haMin_gt_one
  set B : ℝ := Real.log (Real.log aMin / δMax) / Real.log ρ + 1
  set T : ℕ := Nat.floor (max B 0) + 1
  have hT_pos : 0 < T := Nat.succ_pos _
  have hB_le_T : B ≤ (T : ℝ) := by
    have h1 : B ≤ max B 0 := le_max_left B 0
    have h2 : max B 0 < (Nat.floor (max B 0) : ℝ) + 1 := Nat.lt_floor_add_one (max B 0)
    have h3 : (T : ℝ) = (Nat.floor (max B 0) : ℝ) + 1 := by
      dsimp only [T]
      push_cast
      rfl
    linarith
  set Xhat := synthHatX sys d T
  set ωBar := oneStepOmegaBar sys d Xhat
  set ωMin := oneStepOmegaMin sys d Xhat
  set lamMin := oneStepLambdaMin sys d Xhat
  set δBar := synthDeltaBar sys d T
  obtain ⟨hXhat_pos_all, _, _, _, _⟩ := synthHatX_properties sys d hb hu hT_pos
  have hωBar_le_M : ωBar ≤ M := by
    rw [show ωBar = ⨆ t : ℕ, ‖liftedRiccati sys d t (Xhat (t + 1))‖ from
      oneStepOmegaBar_def sys d Xhat]
    exact ciSup_le fun t ↦ (hM t _ (hXhat_pos_all (t + 1)).posSemidef).1
  have hqMin_le_ωMin : qMin ≤ ωMin := by
    rw [show ωMin = ⨅ t : ℕ, hermMinEigenvalue (liftedRiccati sys d t (Xhat (t + 1))) from
      oneStepOmegaMin_def sys d Xhat]
    refine le_ciInf fun t ↦ ?_
    have hR_herm := (posDef_liftedRiccati_of_posSemidef sys d hu t
      (hXhat_pos_all (t + 1)).posSemidef).isHermitian
    exact (hQ_min_ge t).trans (hermMinEigenvalue_le_of_le
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d t)) hR_herm
      (liftedQ_le_liftedRiccati sys d t (hXhat_pos_all (t + 1)).posSemidef))
  have hqMin_le_lamMin : qMin ≤ lamMin := by
    rw [show lamMin = ⨅ t : ℕ, hermMinEigenvalue (oneStepStageMatrix sys d Xhat t) from
      oneStepLambdaMin_def sys d Xhat]
    refine le_ciInf fun t ↦ ?_
    have hQ_herm := Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d t)
    have hK_psd : ((oneStepGain sys d t (Xhat (t + 1)))ᵀ * liftedR sys d t *
        oneStepGain sys d t (Xhat (t + 1))).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (posDef_liftedR sys d t).posSemidef.conjTranspose_mul_mul_same
          (oneStepGain sys d t (Xhat (t + 1)))
    have hS_herm : (oneStepStageMatrix sys d Xhat t).IsHermitian := by
      rw [oneStepStageMatrix_def]
      exact hQ_herm.add hK_psd.isHermitian
    have hQ_le_S : liftedQ sys d t ≤ oneStepStageMatrix sys d Xhat t := by
      rw [oneStepStageMatrix_def, Matrix.le_iff, add_sub_cancel_left]
      exact hK_psd
    exact (hQ_min_ge t).trans (hermMinEigenvalue_le_of_le hQ_herm hS_herm hQ_le_S)
  obtain ⟨hδBar_pos, hbdd_P, _, _, _⟩ := synthDeltaBar_spec sys d hb hu T
  have hδBar_le : δBar ≤ δMax := by
    rw [show δBar = Real.sqrt (Fintype.card n : ℝ) *
        Real.log (⨆ t : ℕ, ‖riccatiUpperBound sys d (t + T)‖ /
          hermMinEigenvalue (liftedInfRiccati sys d (t + T))) from
      synthDeltaBar_def sys d T]
    refine mul_le_mul_of_nonneg_left ?_ hsqrt_pos.le
    have hsup_pos : 0 < ⨆ t : ℕ, ‖riccatiUpperBound sys d (t + T)‖ /
        hermMinEigenvalue (liftedInfRiccati sys d (t + T)) := by
      have h0_pos : 0 < ‖riccatiUpperBound sys d (0 + T)‖ /
          hermMinEigenvalue (liftedInfRiccati sys d (0 + T)) :=
        div_pos (posDef_l2_opNorm_pos'' (posDef_riccatiUpperBound sys d hu (0 + T)))
          (hermMinEigenvalue_pos_of_posDef (posDef_liftedInfRiccati sys d hb hu (0 + T)))
      exact h0_pos.trans_le (le_ciSup hbdd_P 0)
    refine Real.log_le_log hsup_pos (ciSup_le fun t ↦ ?_)
    have hP_ge : qMin ≤ hermMinEigenvalue (liftedInfRiccati sys d (t + T)) :=
      (hQ_min_ge (t + T)).trans (hermMinEigenvalue_le_of_le
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_liftedQ sys d (t + T)))
        (posDef_liftedInfRiccati sys d hb hu (t + T)).isHermitian
        (liftedQ_le_liftedInfRiccati sys d hb hu (t + T)))
    exact div_le_div₀ hrub_pos.le (hrub (t + T)) hqMin_pos hP_ge
  have hωBar_pos : 0 < ωBar := oneStepOmegaBar_pos sys d hb hu Xhat (fun t ↦ hXhat_pos_all (t + 1))
  set aT : ℝ := βBar * lamMin * ωMin / (ωBar * lamBar * ωBar) + 1
  have haMin_le_aT : aMin ≤ aT := by
    dsimp only [aMin, aT]
    refine add_le_add ?_ le_rfl
    have hnum : βBar * qMin * qMin ≤ βBar * lamMin * ωMin := by
      have h1 : βBar * qMin ≤ βBar * lamMin :=
        mul_le_mul_of_nonneg_left hqMin_le_lamMin hβBar.le
      exact mul_le_mul h1 hqMin_le_ωMin hqMin_pos.le
        (mul_nonneg hβBar.le (hqMin_pos.le.trans hqMin_le_lamMin))
    have hden_pos : 0 < ωBar * lamBar * ωBar := by positivity
    have hden : ωBar * lamBar * ωBar ≤ M * lamBar * M := by
      have h1 : ωBar * lamBar ≤ M * lamBar :=
        mul_le_mul_of_nonneg_right hωBar_le_M hlamBar_pos.le
      exact mul_le_mul h1 hωBar_le_M hωBar_pos.le (mul_nonneg hM_pos.le hlamBar_pos.le)
    exact div_le_div₀
      (mul_nonneg (mul_nonneg hβBar.le (hqMin_pos.le.trans hqMin_le_lamMin))
        (hqMin_pos.le.trans hqMin_le_ωMin))
      hnum hden_pos hden
  have haT_pos : 0 < aT := (zero_lt_one.trans haMin_gt_one).trans_le haMin_le_aT
  have hlog_div_le : Real.log aMin / δMax ≤ Real.log (aT ^ (1 / δBar)) := by
    rw [Real.log_rpow haT_pos, one_div, inv_mul_eq_div]
    have hlog_le : Real.log aMin ≤ Real.log aT :=
      Real.log_le_log (zero_lt_one.trans haMin_gt_one) haMin_le_aT
    exact div_le_div₀ (hlog_aMin_pos.le.trans hlog_le) hlog_le hδBar_pos hδBar_le
  have hlog2_le : Real.log (Real.log aMin / δMax) ≤ Real.log (Real.log (aT ^ (1 / δBar))) :=
    Real.log_le_log (div_pos hlog_aMin_pos hδMax_pos) hlog_div_le
  have hhor_le_B :
      Real.log (Real.log (aT ^ (1 / δBar))) / Real.log ρ + 1 ≤ B := by
    dsimp only [B]
    have hdiv : Real.log (Real.log (aT ^ (1 / δBar))) / Real.log ρ ≤
        Real.log (Real.log aMin / δMax) / Real.log ρ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right hlog2_le (inv_nonpos.mpr hlogρ_neg.le)
    linarith
  have hhor :
      Real.log (Real.log (aT ^ (1 / δBar))) / Real.log ρ + 1 ≤ (T : ℝ) :=
    hhor_le_B.trans hB_le_T
  obtain ⟨hreal, henn⟩ := rh_horizon_lower_bound sys d hb hu hT_pos hβBar hhor
  exact ⟨T, hT_pos, hhor, hreal, henn⟩

end MainSynthesis

end

end Papers.arxiv_2305_06010

end
