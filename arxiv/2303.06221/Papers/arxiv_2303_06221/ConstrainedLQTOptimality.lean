module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Anuradha M. Annaswamy,
   "Indirect Adaptive Optimal Control in the Presence of Input Saturation", arXiv:2303.06221,
   https://arxiv.org/abs/2303.06221. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06221.ProblemFormulation
public import Mathlib.Analysis.ODE.Gronwall

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Input-Constrained Pontryagin Optimality, Radial Saturation, and MPC Optimality Gap

Formalization in Lean with standard axioms of Sections III.B and IV.B of Sunbochen Tang and
Anuradha M. Annaswamy, *Indirect Adaptive Optimal Control in the Presence of Input Saturation*,
`arXiv:2303.06221`:

1. **Pontryagin Maximum Principle for ball-constrained LQT (`lqtHamiltonian`,
   `reducedControlQuad`, `pmpUnconstrainedControl`, `IsAdjointSol`,
   `reducedControlQuad_eq_weightedNormSq_sub`, `pmp_optControl_eq_weightedProj`,
   `lqtCost_sub_lqtCost_ge_of_isAdjointSol`)**.
2. **Closed-form radial saturation under isotropic control weight
   (`weightedProj_admissibleBall_eq_ballSat`, `constrainedOptControl_eq_of_norm_gt`,
   `ballSat_ucOptControl_eq_linearFeedback`, `weightedProj_admissibleBall_ne_rescaled_fin2`)**.
3. **MPC parameter estimation bounds, Riccati gain sensitivity, and quadratic optimality gap
   (`estLambda`, `estPlantA`, `norm_estLambda_sub_le`, `norm_estPlantA_sub_le`,
   `unconstrainedLQTGain_sensitivity_bounds`, `mpc_optGap_le_sq`,
   `mpc_optGap_le_sq_of_param_bound`, `mpc_optGap_le_sq_plantRHS_of_unsaturated`)**.

## Source correspondence

Anchored to `main.tex` (Sections III.B and IV.B):
- Theorem 1 (lines 189–219): `lqtHamiltonian`, `reducedControlQuad`,
  `pmpUnconstrainedControl`, `IsAdjointSol`, `reducedControlQuad_eq_weightedNormSq_sub`,
  `pmp_optControl_eq_weightedProj`, `lqtCost_sub_lqtCost_ge_of_isAdjointSol`.
- Corollary 1 (`\label{coro: ball_cons_LQT}`, lines 220–229):
  `weightedProj_admissibleBall_eq_ballSat`, `constrainedOptControl_eq_of_norm_gt`,
  `ballSat_ucOptControl_eq_linearFeedback`, `weightedProj_admissibleBall_ne_rescaled_fin2`.
- Section IV.B (`\label{equ:para_bound}`, lines 421–423; `\label{equ:cost_gap}`, lines 440–452):
  `estLambda`, `estPlantA`, `norm_estLambda_sub_le`, `norm_estPlantA_sub_le`,
  `unconstrainedLQTGain_sensitivity_bounds`, `mpc_optGap_le_sq`,
  `mpc_optGap_le_sq_of_param_bound`, `mpc_optGap_le_sq_plantRHS_of_unsaturated`.

## Formalization notes

1. In `\label{coro: ball_cons_LQT}` (lines 220–229), the rescaled formula
   `u^* = u_{uc}^* (u_{max} / ‖u_{uc}^*‖)` omits the interior case `‖u_{uc}^*‖ ≤ u_{max}` where
   `u^* = u_{uc}^*` (`weightedProj_admissibleBall_ne_rescaled_fin2`);
   `weightedProj_admissibleBall_eq_ballSat` gives the exact piecewise radial saturation `ballSat`,
   and `constrainedOptControl_eq_of_norm_gt` formalizes the outer rescaling under
   `u_max < ‖u_{uc}‖`.
2. In the proof of Theorem 1 (`main.tex:214–216`), the displayed adjoint/transversality lines
   contain proof-only typos (`p(τ)ᵀ A_p` missing the minus sign for `-A_pᵀ p(τ)`, `2 Q` instead
   of `2 Q_f` in `p(t₁)`, and the free-terminal-time condition `H(t₁) = 0` on fixed `[t₀, t₁]`);
   `IsAdjointSol` uses the exact fixed-horizon adjoint ODE and terminal matrix `Q_f`.
-/

public section

open Filter MeasureTheory Matrix Set
open scoped InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2303_06221

section Helpers

private lemma inner_toEuclideanLin_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ :=
  Optimization.isAdjointPair_toEuclideanLin_transpose M x y

private lemma toEuclideanLin_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma toEuclideanLin_add_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  simp [Matrix.toEuclideanLin, map_add]

private lemma toEuclideanLin_sub_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  simp [Matrix.toEuclideanLin, map_sub]

private lemma toEuclideanLin_smul_apply {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  simp [Matrix.toEuclideanLin, map_smul]

private lemma matCLM_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matCLM (A + B) = matCLM A + matCLM B := by
  ext v i; simp [matCLM_apply, Matrix.toLpLin_apply]

private lemma matCLM_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matCLM (A - B) = matCLM A - matCLM B := by
  ext v i; simp [matCLM_apply, Matrix.toLpLin_apply]

private lemma matCLM_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matCLM (-A) = -matCLM A := by
  ext v i; simp [matCLM_apply, Matrix.toLpLin_apply]

private lemma norm_matCLM_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ‖matCLM (A + B)‖ ≤ ‖matCLM A‖ + ‖matCLM B‖ := by
  rw [matCLM_add]; exact norm_add_le _ _

private lemma norm_matCLM_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ‖matCLM (A - B)‖ ≤ ‖matCLM A‖ + ‖matCLM B‖ := by
  rw [matCLM_sub]; exact norm_sub_le _ _

private lemma norm_matCLM_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖matCLM (-A)‖ = ‖matCLM A‖ := by
  rw [matCLM_neg, norm_neg]

private lemma norm_matCLM_mul2_bound {l m n : ℕ} {A : Matrix (Fin l) (Fin m) ℝ}
    {B : Matrix (Fin m) (Fin n) ℝ} {a b : ℝ} (ha : ‖matCLM A‖ ≤ a) (hb : ‖matCLM B‖ ≤ b) :
    ‖matCLM (A * B)‖ ≤ a * b :=
  (norm_matCLM_mul_le A B).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private lemma norm_matCLM_mul3_bound {k l m n : ℕ} {A : Matrix (Fin k) (Fin l) ℝ}
    {B : Matrix (Fin l) (Fin m) ℝ} {C : Matrix (Fin m) (Fin n) ℝ} {a b c : ℝ}
    (ha : ‖matCLM A‖ ≤ a) (hb : ‖matCLM B‖ ≤ b) (hc : ‖matCLM C‖ ≤ c) :
    ‖matCLM (A * B * C)‖ ≤ a * b * c :=
  norm_matCLM_mul2_bound (norm_matCLM_mul2_bound ha hb) hc

private lemma weightedNormSq_le_opNorm_mul_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Optimization.weightedNormSq A v ≤ ‖matCLM A‖ * ‖v‖ ^ 2 := by
  rw [Optimization.weightedNormSq_def]
  calc ⟪v, A.toEuclideanLin v⟫_ℝ
      ≤ ‖v‖ * ‖A.toEuclideanLin v‖ := real_inner_le_norm v _
    _ ≤ ‖v‖ * (‖matCLM A‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A v) (norm_nonneg v)
    _ = ‖matCLM A‖ * ‖v‖ ^ 2 := by ring

private lemma weightedNormSq_sub_ge_two_inner {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hMs : Mᵀ = M) (hMp : M.PosSemidef) (u v : EuclideanSpace ℝ (Fin n)) :
    2 * ⟪M.toEuclideanLin v, u - v⟫_ℝ ≤
      Optimization.weightedNormSq M u - Optimization.weightedNormSq M v := by
  have hvec : u = v + (u - v) := by abel
  nth_rw 2 [hvec]
  rw [Optimization.weightedNormSq_add_eq hMs, Optimization.weightedInner_symm hMs,
    Optimization.weightedInner_def, real_inner_comm]
  linarith [Optimization.weightedNormSq_nonneg hMp (u - v)]

private lemma gronwallBound_zero_factor (K ε T : ℝ) :
    gronwallBound 0 K ε T = ε * gronwallBound 0 K 1 T := by
  by_cases hK : K = 0
  · simp [gronwallBound_K0, hK]
  · simp only [gronwallBound_of_K_ne_0 hK, zero_mul, zero_add]; ring

private lemma gronwallBound_zero_one_nonneg {K T : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T) :
    0 ≤ gronwallBound 0 K 1 T := by
  calc (0 : ℝ) = gronwallBound 0 K 1 0 := (gronwallBound_x0 0 K 1).symm
    _ ≤ gronwallBound 0 K 1 T := gronwallBound_mono le_rfl zero_le_one hK hT

private lemma norm_le_of_backward_deriv_le {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g dg : ℝ → E} {t₀ t₁ K ε : ℝ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hg_t1 : g t₁ = 0)
    (hg_deriv : ∀ τ ∈ Icc t₀ t₁, HasDerivAt g (dg τ) τ)
    (hbound : ∀ τ ∈ Icc t₀ t₁, ‖dg τ‖ ≤ K * ‖g τ‖ + ε) :
    ∀ τ ∈ Icc t₀ t₁, ‖g τ‖ ≤ ε * gronwallBound 0 K 1 (t₁ - t₀) := by
  let f : ℝ → E := fun s ↦ g (t₁ - s)
  have hf_deriv : ∀ s ∈ Icc 0 (t₁ - t₀), HasDerivAt f (-dg (t₁ - s)) s := fun s hs ↦ by
    have hsub : HasDerivAt (fun r : ℝ ↦ t₁ - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t₁
    simpa [f, Function.comp_def] using
      (hg_deriv (t₁ -
        s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).hasFDerivAt.comp_hasDerivAt s hsub
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf_deriv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (by simp [f, hg_t1] : ‖f 0‖ ≤ 0)
    (fun s hs ↦ by
      simpa [f] using hbound (t₁ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  intro τ hτ
  have hs : t₁ - τ ∈ Icc 0 (t₁ - t₀) := ⟨sub_nonneg.mpr hτ.2, sub_le_sub_left hτ.1 t₁⟩
  calc ‖g τ‖ = ‖f (t₁ - τ)‖ := by simp [f]
    _ ≤ gronwallBound 0 K ε ((t₁ - τ) - 0) := hgron (t₁ - τ) hs
    _ ≤ gronwallBound 0 K ε (t₁ - t₀) :=
        gronwallBound_mono le_rfl hε hK (by linarith [hτ.1])
    _ = ε * gronwallBound 0 K 1 (t₁ - t₀) := gronwallBound_zero_factor K ε (t₁ - t₀)

private lemma matCLM_eq_sum_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matCLM A = ∑ i : Fin m, ∑ j : Fin n, A i j • matCLM (Matrix.single i j 1) := by
  ext v i
  simp [matCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.single_apply,
    sum_apply, ite_and, Finset.sum_ite_eq]

private lemma hasDerivAt_matCLM_comp {m n : ℕ} {M dM : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {τ : ℝ} (hM : HasDerivAt M (dM τ) τ) :
    HasDerivAt (fun s ↦ matCLM (M s)) (matCLM (dM τ)) τ := by
  have hd := HasDerivAt.sum fun (i : Fin m) (_ : i ∈ Finset.univ) ↦
    HasDerivAt.sum fun (j : Fin n) (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).smul_const (matCLM (Matrix.single i j 1))
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    simp only [Finset.sum_apply]; exact matCLM_eq_sum_single (M s))).congr_deriv
    (matCLM_eq_sum_single (dM τ)).symm

private lemma closedLoopMatrix_ucGainK1 {n_x n_u : ℕ}
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) (τ : ℝ) :
    closedLoopMatrix A_p B_p lam (ucGainK1 R B_p lam S₂) τ =
      A_p - (effInputMatrix B_p lam * R⁻¹ * (effInputMatrix B_p lam)ᵀ) * S₂ τ := by
  simp [closedLoopMatrix_def, ucGainK1_def, Matrix.mul_assoc, sub_eq_add_neg]

private lemma ucRiccatiS2RHS_eq {n_x n_u : ℕ}
    {Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    (hR : R.PosDef) (A_p : Matrix (Fin n_x) (Fin n_x) ℝ) (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (lam : Fin n_u → ℝ) {S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ} {τ : ℝ}
    (hSym : (S₂ τ).IsSymm) :
    policyEvalS2RHS Q R A_p B_p lam (ucGainK1 R B_p lam S₂) S₂ τ =
      -Q - S₂ τ * A_p - A_pᵀ * S₂ τ +
        S₂ τ * (effInputMatrix B_p lam * R⁻¹ * (effInputMatrix B_p lam)ᵀ) * S₂ τ := by
  have hR_sym : Rᵀ = R := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  have hR_unit : IsUnit R.det := IsUnit.mk0 R.det hR.det_pos.ne'
  have hRinv_sym : (R⁻¹)ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hR_sym]
  set B_eff := effInputMatrix B_p lam
  set G := B_eff * R⁻¹ * B_effᵀ
  have hG_sym : Gᵀ = G := by simp [G, Matrix.transpose_mul, hRinv_sym, Matrix.mul_assoc]
  have hquad : (ucGainK1 R B_p lam S₂ τ)ᵀ * R * (ucGainK1 R B_p lam S₂ τ) =
      S₂ τ * G * S₂ τ := by
    simp only [ucGainK1_def, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.transpose_mul, Matrix.transpose_transpose, hSym.eq, hRinv_sym]
    calc S₂ τ * (B_eff * R⁻¹) * R * (R⁻¹ * B_effᵀ * S₂ τ)
        = S₂ τ * B_eff * (R⁻¹ * R) * R⁻¹ * B_effᵀ * S₂ τ := by simp only [Matrix.mul_assoc]
      _ = S₂ τ * G * S₂ τ := by
          rw [Matrix.nonsing_inv_mul R hR_unit, Matrix.mul_one]
          simp only [G, Matrix.mul_assoc]
  rw [policyEvalS2RHS_def, closedLoopMatrix_ucGainK1, hquad]
  have h1 : S₂ τ * (A_p - G * S₂ τ) = S₂ τ * A_p - S₂ τ * G * S₂ τ := by
    rw [Matrix.mul_sub]; simp only [G, Matrix.mul_assoc]
  have h2 : (A_p - G * S₂ τ)ᵀ * (S₂ τ)ᵀ = A_pᵀ * S₂ τ - S₂ τ * G * S₂ τ := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.transpose_mul, hSym.eq, hG_sym,
      Matrix.mul_assoc]
  rw [h1, h2]; abel

private lemma ucRiccatiS1RHS_eq {n_x n_u : ℕ}
    {Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    (hR : R.PosDef) (A_p : Matrix (Fin n_x) (Fin n_x) ℝ) (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (lam : Fin n_u → ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_x))
    {S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ} {S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)} {τ : ℝ}
    (hSym : (S₂ τ).IsSymm) :
    policyEvalS1RHS Q R A_p B_p lam x_d (ucGainK1 R B_p lam S₂)
      (ucGainK0 R B_p lam S₁) S₂ S₁ τ =
      Q.toEuclideanLin (x_d τ) - A_pᵀ.toEuclideanLin (S₁ τ) +
        (S₂ τ * (effInputMatrix B_p lam * R⁻¹ * (effInputMatrix B_p lam)ᵀ)).toEuclideanLin (S₁ τ)
          := by
  have hR_sym : Rᵀ = R := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  have hR_unit : IsUnit R.det := IsUnit.mk0 R.det hR.det_pos.ne'
  have hRinv_sym : (R⁻¹)ᵀ = R⁻¹ := by rw [Matrix.transpose_nonsing_inv, hR_sym]
  set B_eff := effInputMatrix B_p lam
  set G := B_eff * R⁻¹ * B_effᵀ
  have hG_sym : Gᵀ = G := by simp [G, Matrix.transpose_mul, hRinv_sym, Matrix.mul_assoc]
  have ht1 : (S₂ τ * B_eff).toEuclideanLin (ucGainK0 R B_p lam S₁ τ) =
      -((S₂ τ * G).toEuclideanLin (S₁ τ)) := by
    rw [ucGainK0_def, map_neg, ← toEuclideanLin_mul_apply]
    congr 2; simp only [G, B_eff, Matrix.mul_assoc]
  have ht2 : (closedLoopMatrix A_p B_p lam (ucGainK1 R B_p lam S₂) τ)ᵀ.toEuclideanLin (S₁ τ) =
      A_pᵀ.toEuclideanLin (S₁ τ) - (S₂ τ * G).toEuclideanLin (S₁ τ) := by
    rw [closedLoopMatrix_ucGainK1, Matrix.transpose_sub, Matrix.transpose_mul, hSym.eq, hG_sym,
      toEuclideanLin_sub_apply]
  have ht3 : ((ucGainK1 R B_p lam S₂ τ)ᵀ * R).toEuclideanLin (ucGainK0 R B_p lam S₁ τ) =
      (S₂ τ * G).toEuclideanLin (S₁ τ) := by
    rw [ucGainK1_def, ucGainK0_def, Matrix.transpose_neg, Matrix.neg_mul,
      show (-((R⁻¹ * B_effᵀ * S₂ τ)ᵀ * R)).toEuclideanLin =
        -((R⁻¹ * B_effᵀ * S₂ τ)ᵀ * R).toEuclideanLin from map_neg _ _,
      LinearMap.neg_apply, map_neg, neg_neg, ← toEuclideanLin_mul_apply]
    congr 2
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSym.eq, hRinv_sym]
    calc S₂ τ * (B_eff * R⁻¹) * R * (R⁻¹ * B_effᵀ)
        = S₂ τ * B_eff * (R⁻¹ * R) * R⁻¹ * B_effᵀ := by simp only [Matrix.mul_assoc]
      _ = S₂ τ * G := by
          rw [Matrix.nonsing_inv_mul R hR_unit, Matrix.mul_one]; simp only [G, Matrix.mul_assoc]
  rw [policyEvalS1RHS_def]
  change Q.toEuclideanLin (x_d τ) -
    ((S₂ τ * B_eff).toEuclideanLin (ucGainK0 R B_p lam S₁ τ) +
      (closedLoopMatrix A_p B_p lam (ucGainK1 R B_p lam S₂) τ)ᵀ.toEuclideanLin (S₁ τ) +
      ((ucGainK1 R B_p lam S₂ τ)ᵀ * R).toEuclideanLin (ucGainK0 R B_p lam S₁ τ)) = _
  rw [ht1, ht2, ht3]; abel

private lemma riccatiS2RHS_diff_bound {n_x : ℕ}
    {A_p A_hat G G_hat S₂ S₂_hat : Matrix (Fin n_x) (Fin n_x) ℝ}
    {M_A M_G M_S2 C_A C_G δ : ℝ}
    (hAhat : ‖matCLM A_hat‖ ≤ M_A)
    (hG : ‖matCLM G‖ ≤ M_G) (hGhat : ‖matCLM G_hat‖ ≤ M_G)
    (hS2 : ‖matCLM S₂‖ ≤ M_S2) (hS2hat : ‖matCLM S₂_hat‖ ≤ M_S2)
    (hΔA : ‖matCLM (A_hat - A_p)‖ ≤ C_A * δ)
    (hΔG : ‖matCLM (G_hat - G)‖ ≤ C_G * δ) :
    ‖matCLM ((-S₂_hat * A_hat - A_hatᵀ * S₂_hat + S₂_hat * G_hat * S₂_hat) -
      (-S₂ * A_p - A_pᵀ * S₂ + S₂ * G * S₂))‖ ≤
      (2 * M_A + 2 * M_S2 * M_G) * ‖matCLM (S₂_hat - S₂)‖ +
        (2 * M_S2 * C_A + M_S2 ^ 2 * C_G) * δ := by
  set ΔS₂ := S₂_hat - S₂
  set ΔA := A_hat - A_p
  set ΔG := G_hat - G
  have hS_split : S₂_hat = ΔS₂ + S₂ := by simp [ΔS₂]
  have hG_split : G_hat = ΔG + G := by simp [ΔG]
  have hp1 : S₂_hat * A_hat - S₂ * A_p = ΔS₂ * A_hat + S₂ * ΔA := by
    calc S₂_hat * A_hat - S₂ * A_p = (ΔS₂ + S₂) * A_hat - S₂ * A_p := by rw [hS_split]
      _ = ΔS₂ * A_hat + S₂ * ΔA := by rw [Matrix.add_mul, Matrix.mul_sub]; abel
  have hp2 : A_hatᵀ * S₂_hat - A_pᵀ * S₂ = A_hatᵀ * ΔS₂ + ΔAᵀ * S₂ := by
    rw [hS_split, Matrix.mul_add, add_sub_assoc, ← Matrix.sub_mul, ← Matrix.transpose_sub]
  have hp3 : S₂_hat * G_hat * S₂_hat - S₂ * G * S₂ =
      ΔS₂ * G_hat * S₂_hat + S₂ * ΔG * S₂_hat + S₂ * G * ΔS₂ := by
    rw [hS_split, hG_split]; simp only [Matrix.add_mul, Matrix.mul_add, sub_eq_add_neg]; abel
  have hid :
      (-S₂_hat * A_hat - A_hatᵀ * S₂_hat + S₂_hat * G_hat * S₂_hat) -
        (-S₂ * A_p - A_pᵀ * S₂ + S₂ * G * S₂) =
        -(ΔS₂ * A_hat + S₂ * ΔA) - (A_hatᵀ * ΔS₂ + ΔAᵀ * S₂) +
          (ΔS₂ * G_hat * S₂_hat + S₂ * ΔG * S₂_hat + S₂ * G * ΔS₂) := by
    have hneg1 : -S₂_hat * A_hat - (-S₂ * A_p) = -(S₂_hat * A_hat - S₂ * A_p) := by
      simp only [sub_eq_add_neg, Matrix.neg_mul]; abel
    calc (-S₂_hat * A_hat - A_hatᵀ * S₂_hat + S₂_hat * G_hat * S₂_hat) -
          (-S₂ * A_p - A_pᵀ * S₂ + S₂ * G * S₂)
        = (-S₂_hat * A_hat - (-S₂ * A_p)) - (A_hatᵀ * S₂_hat - A_pᵀ * S₂) +
            (S₂_hat * G_hat * S₂_hat - S₂ * G * S₂) := by abel
      _ = _ := by rw [hneg1, hp1, hp2, hp3]
  have hb1 : ‖matCLM (ΔS₂ * A_hat + S₂ * ΔA)‖ ≤ M_A * ‖matCLM ΔS₂‖ + M_S2 * C_A * δ := by
    have ha := norm_matCLM_mul2_bound (le_rfl : ‖matCLM ΔS₂‖ ≤ _) hAhat
    have hb := norm_matCLM_mul2_bound hS2 hΔA
    linarith [norm_matCLM_add_le (ΔS₂ * A_hat) (S₂ * ΔA),
      mul_comm ‖matCLM ΔS₂‖ M_A, mul_assoc M_S2 C_A δ]
  have hb2 : ‖matCLM (A_hatᵀ * ΔS₂ + ΔAᵀ * S₂)‖ ≤ M_A * ‖matCLM ΔS₂‖ + M_S2 * C_A * δ := by
    have ha := norm_matCLM_mul2_bound
      ((norm_matCLM_transpose A_hat).le.trans hAhat) (le_rfl : ‖matCLM ΔS₂‖ ≤ _)
    have hb := norm_matCLM_mul2_bound ((norm_matCLM_transpose ΔA).le.trans hΔA) hS2
    linarith [norm_matCLM_add_le (A_hatᵀ * ΔS₂) (ΔAᵀ * S₂),
      show C_A * δ * M_S2 = M_S2 * C_A * δ by ring]
  have hb3 : ‖matCLM (ΔS₂ * G_hat * S₂_hat + S₂ * ΔG * S₂_hat + S₂ * G * ΔS₂)‖ ≤
      2 * M_S2 * M_G * ‖matCLM ΔS₂‖ + M_S2 ^ 2 * C_G * δ := by
    have ha := norm_matCLM_mul3_bound (le_rfl : ‖matCLM ΔS₂‖ ≤ _) hGhat hS2hat
    have hb := norm_matCLM_mul3_bound hS2 hΔG hS2hat
    have hc := norm_matCLM_mul3_bound hS2 hG (le_rfl : ‖matCLM ΔS₂‖ ≤ _)
    linarith [norm_matCLM_add_le (ΔS₂ * G_hat * S₂_hat + S₂ * ΔG * S₂_hat) (S₂ * G * ΔS₂),
      norm_matCLM_add_le (ΔS₂ * G_hat * S₂_hat) (S₂ * ΔG * S₂_hat),
      show ‖matCLM ΔS₂‖ * M_G * M_S2 + M_S2 * (C_G * δ) * M_S2 + M_S2 * M_G * ‖matCLM ΔS₂‖ =
        2 * M_S2 * M_G * ‖matCLM ΔS₂‖ + M_S2 ^ 2 * C_G * δ by ring]
  rw [hid]
  have hsub := norm_matCLM_sub_le (-(ΔS₂ * A_hat + S₂ * ΔA)) (A_hatᵀ * ΔS₂ + ΔAᵀ * S₂)
  rw [norm_matCLM_neg] at hsub
  linarith [norm_matCLM_add_le (-(ΔS₂ * A_hat + S₂ * ΔA) - (A_hatᵀ * ΔS₂ + ΔAᵀ * S₂))
    (ΔS₂ * G_hat * S₂_hat + S₂ * ΔG * S₂_hat + S₂ * G * ΔS₂)]

private lemma riccatiS1RHS_diff_bound {n_x : ℕ}
    {A_p A_hat G G_hat S₂ S₂_hat : Matrix (Fin n_x) (Fin n_x) ℝ}
    {S₁ S₁_hat : EuclideanSpace ℝ (Fin n_x)}
    {M_A M_G M_S2 M_S1 C_A C_G C_S2 δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hCA : 0 ≤ C_A) (hCG : 0 ≤ C_G) (hCS2 : 0 ≤ C_S2)
    (hAhat : ‖matCLM A_hat‖ ≤ M_A) (hGhat : ‖matCLM G_hat‖ ≤ M_G)
    (hS2 : ‖matCLM S₂‖ ≤ M_S2) (hS2hat : ‖matCLM S₂_hat‖ ≤ M_S2) (hS1 : ‖S₁‖ ≤ M_S1)
    (hΔA : ‖matCLM (A_hat - A_p)‖ ≤ C_A * δ)
    (hΔG : ‖matCLM (G_hat - G)‖ ≤ C_G * δ)
    (hΔS₂ : ‖matCLM (S₂_hat - S₂)‖ ≤ C_S2 * δ) :
    ‖(-A_hatᵀ.toEuclideanLin S₁_hat + (S₂_hat * G_hat).toEuclideanLin S₁_hat) -
      (-A_pᵀ.toEuclideanLin S₁ + (S₂ * G).toEuclideanLin S₁)‖ ≤
      (M_A + M_S2 * M_G) * ‖S₁_hat - S₁‖ +
        (C_A * M_S1 + (C_S2 * M_G + M_S2 * C_G) * M_S1) * δ := by
  set ΔS₁ := S₁_hat - S₁
  set ΔS₂ := S₂_hat - S₂
  set ΔA := A_hat - A_p
  set ΔG := G_hat - G
  have hS1_split : S₁_hat = ΔS₁ + S₁ := by simp [ΔS₁]
  have hS2_split : S₂_hat = ΔS₂ + S₂ := by simp [ΔS₂]
  have hG_split : G_hat = ΔG + G := by simp [ΔG]
  have hp1 : A_hatᵀ.toEuclideanLin S₁_hat - A_pᵀ.toEuclideanLin S₁ =
      A_hatᵀ.toEuclideanLin ΔS₁ + ΔAᵀ.toEuclideanLin S₁ := by
    rw [hS1_split, map_add, add_sub_assoc, ← toEuclideanLin_sub_apply, ← Matrix.transpose_sub]
  have hp2 : (S₂_hat * G_hat).toEuclideanLin S₁_hat - (S₂ * G).toEuclideanLin S₁ =
      (S₂_hat * G_hat).toEuclideanLin ΔS₁ + (ΔS₂ * G_hat + S₂ * ΔG).toEuclideanLin S₁ := by
    have hmat : S₂_hat * G_hat - S₂ * G = ΔS₂ * G_hat + S₂ * ΔG := by
      rw [hS2_split, hG_split]; simp only [Matrix.add_mul, Matrix.mul_add, sub_eq_add_neg]; abel
    rw [hS1_split, map_add, add_sub_assoc, ← toEuclideanLin_sub_apply, hmat]
  have hid :
      (-A_hatᵀ.toEuclideanLin S₁_hat + (S₂_hat * G_hat).toEuclideanLin S₁_hat) -
        (-A_pᵀ.toEuclideanLin S₁ + (S₂ * G).toEuclideanLin S₁) =
        -(A_hatᵀ.toEuclideanLin ΔS₁ + ΔAᵀ.toEuclideanLin S₁) +
          ((S₂_hat * G_hat).toEuclideanLin ΔS₁ + (ΔS₂ * G_hat + S₂ * ΔG).toEuclideanLin S₁) := by
    calc (-A_hatᵀ.toEuclideanLin S₁_hat + (S₂_hat * G_hat).toEuclideanLin S₁_hat) -
          (-A_pᵀ.toEuclideanLin S₁ + (S₂ * G).toEuclideanLin S₁)
        = -(A_hatᵀ.toEuclideanLin S₁_hat - A_pᵀ.toEuclideanLin S₁) +
            ((S₂_hat * G_hat).toEuclideanLin S₁_hat - (S₂ * G).toEuclideanLin S₁) := by abel
      _ = _ := by rw [hp1, hp2]
  have hMS2 : 0 ≤ M_S2 := (norm_nonneg _).trans hS2
  have hMG : 0 ≤ M_G := (norm_nonneg _).trans hGhat
  have hMS1 : 0 ≤ M_S1 := (norm_nonneg _).trans hS1
  have hb1 : ‖A_hatᵀ.toEuclideanLin ΔS₁ + ΔAᵀ.toEuclideanLin S₁‖ ≤
      M_A * ‖ΔS₁‖ + C_A * M_S1 * δ := by
    have h1 := (norm_toEuclideanLin_le A_hatᵀ ΔS₁).trans
      (mul_le_mul_of_nonneg_right ((norm_matCLM_transpose A_hat).le.trans hAhat) (norm_nonneg _))
    have h2 : ‖ΔAᵀ.toEuclideanLin S₁‖ ≤ C_A * M_S1 * δ :=
      (norm_toEuclideanLin_le _ _).trans (by
        rw [norm_matCLM_transpose]
        calc ‖matCLM ΔA‖ * ‖S₁‖ ≤ (C_A * δ) * M_S1 :=
              mul_le_mul hΔA hS1 (norm_nonneg _) (mul_nonneg hCA hδ₀)
          _ = C_A * M_S1 * δ := by ring)
    linarith [norm_add_le (A_hatᵀ.toEuclideanLin ΔS₁) (ΔAᵀ.toEuclideanLin S₁)]
  have hb2 : ‖(S₂_hat * G_hat).toEuclideanLin ΔS₁ + (ΔS₂ * G_hat + S₂ * ΔG).toEuclideanLin S₁‖ ≤
      M_S2 * M_G * ‖ΔS₁‖ + (C_S2 * M_G + M_S2 * C_G) * M_S1 * δ := by
    have h1 := (norm_toEuclideanLin_le (S₂_hat * G_hat) ΔS₁).trans
      (mul_le_mul_of_nonneg_right (norm_matCLM_mul2_bound hS2hat hGhat) (norm_nonneg _))
    have hmat_norm : ‖matCLM (ΔS₂ * G_hat + S₂ * ΔG)‖ ≤ (C_S2 * M_G + M_S2 * C_G) * δ := by
      linarith [norm_matCLM_add_le (ΔS₂ * G_hat) (S₂ * ΔG),
        norm_matCLM_mul2_bound hΔS₂ hGhat, norm_matCLM_mul2_bound hS2 hΔG,
        show (C_S2 * δ) * M_G + M_S2 * (C_G * δ) = (C_S2 * M_G + M_S2 * C_G) * δ by ring]
    have h2 : ‖(ΔS₂ * G_hat + S₂ * ΔG).toEuclideanLin S₁‖ ≤
        (C_S2 * M_G + M_S2 * C_G) * M_S1 * δ :=
      (norm_toEuclideanLin_le _ _).trans (by
        calc ‖matCLM (ΔS₂ * G_hat + S₂ * ΔG)‖ * ‖S₁‖
            ≤ ((C_S2 * M_G + M_S2 * C_G) * δ) * M_S1 :=
              mul_le_mul hmat_norm hS1 (norm_nonneg _) (mul_nonneg (by positivity) hδ₀)
          _ = (C_S2 * M_G + M_S2 * C_G) * M_S1 * δ := by ring)
    linarith [norm_add_le ((S₂_hat * G_hat).toEuclideanLin ΔS₁)
      ((ΔS₂ * G_hat + S₂ * ΔG).toEuclideanLin S₁)]
  rw [hid]
  have hadd := norm_add_le (-(A_hatᵀ.toEuclideanLin ΔS₁ + ΔAᵀ.toEuclideanLin S₁))
    ((S₂_hat * G_hat).toEuclideanLin ΔS₁ + (ΔS₂ * G_hat + S₂ * ΔG).toEuclideanLin S₁)
  rw [norm_neg] at hadd; linarith

end Helpers

/-! ### Part 1: Section III.B Theorem 1 — Pontryagin Maximum Principle for constrained LQT -/

/-- Pontryagin Hamiltonian `l(x, u, τ) + ⟪p, A_p x + B_p Λ u⟫` (normal multiplier `p₀ = 1`). -/
@[expose] noncomputable def lqtHamiltonian {n_x n_u : ℕ} (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_x))
    (A_p : Matrix (Fin n_x) (Fin n_x) ℝ) (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (lam : Fin n_u → ℝ) (x : EuclideanSpace ℝ (Fin n_x))
    (u : EuclideanSpace ℝ (Fin n_u)) (p : EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) : ℝ :=
  stageCost Q R x_d x u τ + ⟪p, linearPlantRHS A_p B_p lam x u⟫_ℝ

/-- Definitional unfolding of `lqtHamiltonian`. -/
theorem lqtHamiltonian_def {n_x n_u : ℕ} (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_x))
    (A_p : Matrix (Fin n_x) (Fin n_x) ℝ) (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (lam : Fin n_u → ℝ) (x : EuclideanSpace ℝ (Fin n_x))
    (u : EuclideanSpace ℝ (Fin n_u)) (p : EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) :
    lqtHamiltonian Q R x_d A_p B_p lam x u p τ =
      stageCost Q R x_d x u τ + ⟪p, linearPlantRHS A_p B_p lam x u⟫_ℝ :=
  rfl

/-- Control-dependent quadratic part `uᵀ R u + ⟪p, B_p Λ u⟫` of the Pontryagin Hamiltonian. -/
@[expose] noncomputable def reducedControlQuad {n_x n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (p : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) : ℝ :=
  Optimization.weightedNormSq R u + ⟪p, (effInputMatrix B_p lam).toEuclideanLin u⟫_ℝ

/-- Definitional unfolding of `reducedControlQuad`. -/
theorem reducedControlQuad_def {n_x n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (p : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) :
    reducedControlQuad R B_p lam p u =
      Optimization.weightedNormSq R u + ⟪p, (effInputMatrix B_p lam).toEuclideanLin u⟫_ℝ :=
  rfl

/-- Unconstrained Pontryagin Hamiltonian minimizer `u_{uc}^*(p) = -1/2 R⁻¹ (B_p Λ)ᵀ p`. -/
@[expose] noncomputable def pmpUnconstrainedControl {n_x n_u : ℕ}
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (lam : Fin n_u → ℝ) (p : EuclideanSpace ℝ (Fin n_x)) : EuclideanSpace ℝ (Fin n_u) :=
  -((1 / 2 : ℝ) • (R⁻¹ * (effInputMatrix B_p lam)ᵀ).toEuclideanLin p)

/-- Definitional unfolding of `pmpUnconstrainedControl`. -/
theorem pmpUnconstrainedControl_def {n_x n_u : ℕ} (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (p : EuclideanSpace ℝ (Fin n_x)) :
    pmpUnconstrainedControl R B_p lam p =
      -((1 / 2 : ℝ) • (R⁻¹ * (effInputMatrix B_p lam)ᵀ).toEuclideanLin p) :=
  rfl

/-- Splitting of `lqtHamiltonian` into state-only terms plus `reducedControlQuad`. -/
theorem lqtHamiltonian_eq_add_reducedControlQuad {n_x n_u : ℕ}
    (Q : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (x_d : ℝ → EuclideanSpace ℝ (Fin n_x)) (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u))
    (p : EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) :
    lqtHamiltonian Q R x_d A_p B_p lam x u p τ =
      Optimization.weightedNormSq Q (x - x_d τ) + ⟪p, A_p.toEuclideanLin x⟫_ℝ +
        reducedControlQuad R B_p lam p u := by
  simp only [lqtHamiltonian_def, stageCost_def, linearPlantRHS_def, reducedControlQuad_def,
    inner_add_right]; ring

/-- **Completion of squares for the Pontryagin Hamiltonian**:
`uᵀ R u + ⟪p, B_p Λ u⟫ = ‖u - u_{uc}^*‖_R^2 - ‖u_{uc}^*‖_R^2`. -/
theorem reducedControlQuad_eq_weightedNormSq_sub {n_x n_u : ℕ}
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} (hR : R.PosDef)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (p : EuclideanSpace ℝ (Fin n_x)) (u : EuclideanSpace ℝ (Fin n_u)) :
    reducedControlQuad R B_p lam p u =
      Optimization.weightedNormSq R (u - pmpUnconstrainedControl R B_p lam p) -
        Optimization.weightedNormSq R (pmpUnconstrainedControl R B_p lam p) := by
  have hR_sym : Rᵀ = R := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  have hR_unit : IsUnit R.det := IsUnit.mk0 R.det hR.det_pos.ne'
  set u₀ := pmpUnconstrainedControl R B_p lam p
  have hRu₀ : R.toEuclideanLin u₀ =
      -((1 / 2 : ℝ) • (effInputMatrix B_p lam)ᵀ.toEuclideanLin p) := by
    simp only [u₀, pmpUnconstrainedControl_def, map_neg, map_smul]; congr 2
    rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hR_unit,
      Matrix.one_mul]
  have hcross : Optimization.weightedInner R u u₀ =
      -(1 / 2 : ℝ) * ⟪p, (effInputMatrix B_p lam).toEuclideanLin u⟫_ℝ := by
    rw [Optimization.weightedInner_def, hRu₀, inner_neg_right, real_inner_smul_right,
      ← inner_toEuclideanLin_left, real_inner_comm]; ring
  rw [Optimization.weightedNormSq_sub_eq hR_sym u u₀, hcross, reducedControlQuad_def]; ring

/-- **Weighted metric projection characterization of constrained Hamiltonian minimization**:
`u* ∈ admissibleBall n_u u_max` minimizes `lqtHamiltonian` over `admissibleBall n_u u_max` if and
only if
`u* = Optimization.weightedProj (admissibleBall n_u u_max) R`
`(pmpUnconstrainedControl R B_p lam p)`. -/
theorem pmp_optControl_eq_weightedProj {n_x n_u : ℕ}
    {Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ} {u_max : ℝ}
    (hu_max : 0 ≤ u_max) (hR : R.PosDef)
    (x_d : ℝ → EuclideanSpace ℝ (Fin n_x)) (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) (p : EuclideanSpace ℝ (Fin n_x)) (τ : ℝ)
    (u_star : EuclideanSpace ℝ (Fin n_u)) :
    (u_star ∈ admissibleBall n_u u_max ∧
      IsMinOn (fun u ↦ lqtHamiltonian Q R x_d A_p B_p lam x u p τ)
        (admissibleBall n_u u_max) u_star) ↔
    u_star = Optimization.weightedProj (admissibleBall n_u u_max) R
      (pmpUnconstrainedControl R B_p lam p) := by
  have hnorm_sym : ∀ a b : EuclideanSpace ℝ (Fin n_u),
      Optimization.weightedNormSq R (a - b) = Optimization.weightedNormSq R (b - a) := fun a b ↦ by
    rw [← neg_sub b a, Optimization.weightedNormSq_neg]
  set u₀ := pmpUnconstrainedControl R B_p lam p
  set C₀ := Optimization.weightedNormSq Q (x - x_d τ) + ⟪p, A_p.toEuclideanLin x⟫_ℝ -
    Optimization.weightedNormSq R u₀
  have hH : ∀ u : EuclideanSpace ℝ (Fin n_u),
      lqtHamiltonian Q R x_d A_p B_p lam x u p τ =
        C₀ + Optimization.weightedNormSq R (u₀ - u) := fun u ↦ by
    rw [lqtHamiltonian_eq_add_reducedControlQuad, reducedControlQuad_eq_weightedNormSq_sub hR,
      hnorm_sym u u₀]
    dsimp only [C₀, u₀]; ring
  refine ⟨fun ⟨hu_mem, hmin⟩ ↦ ?_, fun heq ↦ ?_⟩
  · refine Optimization.eq_weightedProj_of_isMinOn (nonempty_admissibleBall hu_max)
      (isClosed_admissibleBall n_u u_max) (convex_admissibleBall n_u u_max) hR hu_mem fun y hy ↦ ?_
    have hle := isMinOn_iff.mp hmin y hy
    rw [hH u_star, hH y] at hle; exact le_of_add_le_add_left hle
  · rw [heq]
    refine ⟨Optimization.weightedProj_mem (nonempty_admissibleBall hu_max)
      (isClosed_admissibleBall n_u u_max) (convex_admissibleBall n_u u_max) hR u₀, fun y hy ↦ ?_⟩
    change lqtHamiltonian Q R x_d A_p B_p lam x
        (Optimization.weightedProj (admissibleBall n_u u_max) R u₀) p τ ≤
      lqtHamiltonian Q R x_d A_p B_p lam x y p τ
    rw [hH _, hH y]
    exact add_le_add_right (Optimization.weightedNormSq_sub_weightedProj_le
      (nonempty_admissibleBall hu_max) (isClosed_admissibleBall n_u u_max)
      (convex_admissibleBall n_u u_max) hR u₀ hy) C₀

/-- Adjoint ODE `ṗ(τ) = -A_pᵀ p(τ) - 2 Q (x(τ) - x_d(τ))` and terminal transversality condition
`p(t₁) = 2 Q_f (x(t₁) - x_d(t₁))` on `Set.Icc t₀ t₁`. -/
@[expose] def IsAdjointSol {n_x : ℕ} (Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (A_p : Matrix (Fin n_x) (Fin n_x) ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_x))
    (t₀ t₁ : ℝ) (x p : ℝ → EuclideanSpace ℝ (Fin n_x)) : Prop :=
  (∀ τ ∈ Icc t₀ t₁,
    HasDerivAt p (-A_pᵀ.toEuclideanLin (p τ) - (2 : ℝ) • Q.toEuclideanLin (x τ - x_d τ)) τ) ∧
    p t₁ = (2 : ℝ) • Q_f.toEuclideanLin (x t₁ - x_d t₁)

/-- Definitional unfolding of `IsAdjointSol`. -/
theorem isAdjointSol_def {n_x : ℕ} (Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (A_p : Matrix (Fin n_x) (Fin n_x) ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_x))
    (t₀ t₁ : ℝ) (x p : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    IsAdjointSol Q_f Q A_p x_d t₀ t₁ x p =
      ((∀ τ ∈ Icc t₀ t₁,
        HasDerivAt p (-A_pᵀ.toEuclideanLin (p τ) - (2 : ℝ) • Q.toEuclideanLin (x τ - x_d τ)) τ) ∧
        p t₁ = (2 : ℝ) • Q_f.toEuclideanLin (x t₁ - x_d t₁)) :=
  rfl

/-- Logical equivalence for `IsAdjointSol`. -/
@[simp, grind =]
theorem isAdjointSol_iff {n_x : ℕ} (Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (A_p : Matrix (Fin n_x) (Fin n_x) ℝ) (x_d : ℝ → EuclideanSpace ℝ (Fin n_x))
    (t₀ t₁ : ℝ) (x p : ℝ → EuclideanSpace ℝ (Fin n_x)) :
    IsAdjointSol Q_f Q A_p x_d t₀ t₁ x p ↔
      (∀ τ ∈ Icc t₀ t₁,
        HasDerivAt p (-A_pᵀ.toEuclideanLin (p τ) - (2 : ℝ) • Q.toEuclideanLin (x τ - x_d τ)) τ) ∧
        p t₁ = (2 : ℝ) • Q_f.toEuclideanLin (x t₁ - x_d t₁) :=
  Iff.rfl

/-- **Global Bolza optimality of the Pontryagin weighted-projection control**:
if `(x*, u*, p)` satisfies the saturated plant dynamics, the adjoint equations `IsAdjointSol`,
and the pointwise weighted-projection optimality condition
`u* τ = Optimization.weightedProj (admissibleBall n_u u_max) R`
`(pmpUnconstrainedControl R B_p lam (p τ))`,
then `lqtCost Q_f Q R x_d t₀ t₁ x* u* ≤ lqtCost Q_f Q R x_d t₀ t₁ x u` for every admissible
trajectory `(x, u)` with `x t₀ = x* t₀`. -/
theorem lqtCost_sub_lqtCost_ge_of_isAdjointSol {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t₀ t₁ u_max : ℝ}
    {x_star x : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {u_star u : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {p : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (ht : t₀ ≤ t₁) (hu_max : 0 ≤ u_max)
    (hQf : Q_f.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hxd_cont : ContinuousOn x_d (Icc t₀ t₁))
    (hu_star_cont : ContinuousOn u_star (Icc t₀ t₁))
    (hx_star_deriv : ∀ τ ∈ Icc t₀ t₁,
      HasDerivAt x_star (plantRHS A_p B_p lam u_max (x_star τ) (u_star τ)) τ)
    (hp_adj : IsAdjointSol Q_f Q A_p x_d t₀ t₁ x_star p)
    (hu_star_proj : ∀ τ ∈ Icc t₀ t₁,
      u_star τ = Optimization.weightedProj (admissibleBall n_u u_max) R
        (pmpUnconstrainedControl R B_p lam (p τ)))
    (hx₀ : x t₀ = x_star t₀)
    (hu_adm : ∀ τ ∈ Icc t₀ t₁, u τ ∈ admissibleBall n_u u_max)
    (hu_cont : ContinuousOn u (Icc t₀ t₁))
    (hx_deriv : ∀ τ ∈ Icc t₀ t₁,
      HasDerivAt x (plantRHS A_p B_p lam u_max (x τ) (u τ)) τ) :
    lqtCost Q_f Q R x_d t₀ t₁ x_star u_star ≤ lqtCost Q_f Q R x_d t₀ t₁ x u := by
  have hQf_sym : Q_fᵀ = Q_f := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQf.1.eq
  have hQ_sym : Qᵀ = Q := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.1.eq
  have hu_star_adm : ∀ τ ∈ Icc t₀ t₁, u_star τ ∈ admissibleBall n_u u_max := fun τ hτ ↦ by
    rw [hu_star_proj τ hτ]
    exact Optimization.weightedProj_mem (nonempty_admissibleBall hu_max)
      (isClosed_admissibleBall n_u u_max) (convex_admissibleBall n_u u_max) hR _
  let dφ : ℝ → ℝ := fun τ ↦
    -2 * ⟪Q.toEuclideanLin (x_star τ - x_d τ), x τ - x_star τ⟫_ℝ +
      ⟪p τ, (effInputMatrix B_p lam).toEuclideanLin (u τ - u_star τ)⟫_ℝ
  have hφ_deriv : ∀ τ ∈ Icc t₀ t₁, HasDerivAt (fun s ↦ ⟪p s, x s - x_star s⟫_ℝ) (dφ τ) τ := by
    intro τ hτ
    have hx_lin : HasDerivAt x (linearPlantRHS A_p B_p lam (x τ) (u τ)) τ := by
      have h := hx_deriv τ hτ
      rwa [plantRHS_eq_linearPlantRHS_of_mem_admissibleBall A_p B_p lam (x τ) (hu_adm τ hτ)] at h
    have hx_star_lin :
        HasDerivAt x_star (linearPlantRHS A_p B_p lam (x_star τ) (u_star τ)) τ := by
      have h := hx_star_deriv τ hτ
      rwa [plantRHS_eq_linearPlantRHS_of_mem_admissibleBall A_p B_p lam (x_star τ)
        (hu_star_adm τ hτ)] at h
    convert (hp_adj.1 τ hτ).inner ℝ (hx_lin.sub hx_star_lin) using 1
    have hAp_cancel :
        ⟪-A_pᵀ.toEuclideanLin (p τ), x τ - x_star τ⟫_ℝ +
          ⟪p τ, A_p.toEuclideanLin (x τ - x_star τ)⟫_ℝ = 0 := by
      rw [inner_neg_left, inner_toEuclideanLin_left, Matrix.transpose_transpose]; ring
    have hdx_sub :
        linearPlantRHS A_p B_p lam (x τ) (u τ) -
          linearPlantRHS A_p B_p lam (x_star τ) (u_star τ) =
        A_p.toEuclideanLin (x τ - x_star τ) +
          (effInputMatrix B_p lam).toEuclideanLin (u τ - u_star τ) := by
      simp only [linearPlantRHS_def, map_sub]; abel
    dsimp only [dφ]
    rw [hdx_sub, inner_add_right, inner_sub_left, real_inner_smul_left]
    dsimp only [Pi.sub_apply]
    linarith
  have hpt_stage : ∀ τ ∈ Icc t₀ t₁,
      0 ≤ stageCost Q R x_d (x τ) (u τ) τ - stageCost Q R x_d (x_star τ) (u_star τ) τ + dφ τ := by
    intro τ hτ
    have hQ_conv :
        2 * ⟪Q.toEuclideanLin (x_star τ - x_d τ), x τ - x_star τ⟫_ℝ ≤
          Optimization.weightedNormSq Q (x τ - x_d τ) -
            Optimization.weightedNormSq Q (x_star τ - x_d τ) := by
      simpa using weightedNormSq_sub_ge_two_inner hQ_sym hQ (x τ - x_d τ) (x_star τ - x_d τ)
    have hH_min := isMinOn_iff.mp
      (((pmp_optControl_eq_weightedProj (Q := Q) hu_max hR x_d A_p B_p lam
        (x_star τ) (p τ) τ (u_star τ)).mpr (hu_star_proj τ hτ)).2) (u τ) (hu_adm τ hτ)
    simp only [lqtHamiltonian_def, stageCost_def, linearPlantRHS_def, inner_add_right] at hH_min
    have hBlin : ⟪p τ, (effInputMatrix B_p lam).toEuclideanLin (u τ - u_star τ)⟫_ℝ =
        ⟪p τ, (effInputMatrix B_p lam).toEuclideanLin (u τ)⟫_ℝ -
          ⟪p τ, (effInputMatrix B_p lam).toEuclideanLin (u_star τ)⟫_ℝ := by
      rw [map_sub, inner_sub_right]
    dsimp only [dφ]; simp only [stageCost_def]; rw [hBlin]; linarith
  have hx_cont : ContinuousOn x (Icc t₀ t₁) :=
    fun τ hτ ↦ (hx_deriv τ hτ).continuousAt.continuousWithinAt
  have hx_star_cont : ContinuousOn x_star (Icc t₀ t₁) :=
    fun τ hτ ↦ (hx_star_deriv τ hτ).continuousAt.continuousWithinAt
  have hp_cont : ContinuousOn p (Icc t₀ t₁) :=
    fun τ hτ ↦ (hp_adj.1 τ hτ).continuousAt.continuousWithinAt
  have hdφ_cont : ContinuousOn dφ (Icc t₀ t₁) :=
    (((ContinuousOn.clm_apply (continuousOn_const (c := matCLM Q))
      (hx_star_cont.sub hxd_cont)).inner (hx_cont.sub hx_star_cont)).const_mul (-2)).add
      (hp_cont.inner (ContinuousOn.clm_apply
        (continuousOn_const (c := matCLM (effInputMatrix B_p lam))) (hu_cont.sub hu_star_cont)))
  have hstage_cont : ∀ (y : ℝ → EuclideanSpace ℝ (Fin n_x)) (v : ℝ → EuclideanSpace ℝ (Fin n_u)),
      ContinuousOn y (Icc t₀ t₁) → ContinuousOn v (Icc t₀ t₁) →
      ContinuousOn (fun τ ↦ stageCost Q R x_d (y τ) (v τ) τ) (Icc t₀ t₁) := fun y v hy hv ↦
    ((hy.sub hxd_cont).inner
      (ContinuousOn.clm_apply (continuousOn_const (c := matCLM Q)) (hy.sub hxd_cont))).add
      (hv.inner (ContinuousOn.clm_apply (continuousOn_const (c := matCLM R)) hv))
  have hint_dφ : IntervalIntegrable dφ volume t₀ t₁ :=
    ((uIcc_of_le ht).symm ▸ hdφ_cont).intervalIntegrable
  have hint_stage : IntervalIntegrable
      (fun τ ↦ stageCost Q R x_d (x τ) (u τ) τ -
        stageCost Q R x_d (x_star τ) (u_star τ) τ) volume t₀ t₁ :=
    ((uIcc_of_le ht).symm ▸ ((hstage_cont x u hx_cont hu_cont).sub
      (hstage_cont x_star u_star hx_star_cont hu_star_cont))).intervalIntegrable
  have hint_nonneg := intervalIntegral.integral_nonneg (μ := volume) ht hpt_stage
  rw [intervalIntegral.integral_add hint_stage hint_dφ,
    intervalIntegral.integral_sub
      (((uIcc_of_le ht).symm ▸ hstage_cont x u hx_cont hu_cont).intervalIntegrable)
      (((uIcc_of_le ht).symm ▸
        hstage_cont x_star u_star hx_star_cont hu_star_cont).intervalIntegrable)] at hint_nonneg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hφ_deriv τ ((uIcc_of_le ht) ▸ hτ)) hint_dφ
  have hφ0 : ⟪p t₀, x t₀ - x_star t₀⟫_ℝ = 0 := by rw [hx₀, sub_self, inner_zero_right]
  have hterm_conv :
      ⟪p t₁, x t₁ - x_star t₁⟫_ℝ ≤
        terminalCost Q_f (x_d t₁) (x t₁) - terminalCost Q_f (x_d t₁) (x_star t₁) := by
    rw [hp_adj.2, real_inner_smul_left]; simp only [terminalCost_def]
    simpa using weightedNormSq_sub_ge_two_inner hQf_sym hQf (x t₁ - x_d t₁) (x_star t₁ - x_d t₁)
  rw [lqtCost_def, lqtCost_def]; linarith

/-! ### Part 2: Section III.B Corollary 1 — Closed-form radial ball saturation -/

/-- **Corollary 1 (isotropic weighted projection = radial ball saturation)**:
under `IsIsotropicControlWeight R` (`R = R_u • 1`, `R_u > 0`) and `0 < u_max`, the `R`-weighted
metric projection onto `admissibleBall n_u u_max` coincides with `ballSat u_max`. -/
theorem weightedProj_admissibleBall_eq_ballSat {n_u : ℕ}
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} {u_max : ℝ}
    (hR : IsIsotropicControlWeight R) (hu : 0 < u_max)
    (u_uc : EuclideanSpace ℝ (Fin n_u)) :
    Optimization.weightedProj (admissibleBall n_u u_max) R u_uc = ballSat u_max u_uc := by
  rcases hR with ⟨R_u, hRu, rfl⟩
  symm
  rw [Optimization.eq_weightedProj_iff (nonempty_admissibleBall hu.le)
    (isClosed_admissibleBall n_u u_max) (convex_admissibleBall n_u u_max)
    (Matrix.PosDef.one.smul hRu)]
  have h1 := (Optimization.eq_weightedProj_iff (nonempty_admissibleBall hu.le)
    (isClosed_admissibleBall n_u u_max) (convex_admissibleBall n_u u_max)
    Matrix.PosDef.one).mp (ballSat_eq_weightedProj hu.le u_uc)
  refine ⟨h1.1, fun y hy ↦ ?_⟩
  have hinner : Optimization.weightedInner (R_u • (1 : Matrix (Fin n_u) (Fin n_u) ℝ))
      (u_uc - ballSat u_max u_uc) (y - ballSat u_max u_uc) =
      R_u * Optimization.weightedInner 1 (u_uc - ballSat u_max u_uc) (y - ballSat u_max u_uc) := by
    rw [Optimization.weightedInner_def, Optimization.weightedInner_def, toEuclideanLin_smul_apply,
      real_inner_smul_right]
  rw [hinner]
  exact mul_nonpos_of_nonneg_of_nonpos hRu.le (h1.2 y hy)

/-- Outside the admissible ball (`u_max < ‖u_uc‖`), the constrained optimal control rescales
`u_uc` radially by `u_max / ‖u_uc‖`. -/
theorem constrainedOptControl_eq_of_norm_gt {n_u : ℕ}
    {R : Matrix (Fin n_u) (Fin n_u) ℝ} {u_max : ℝ}
    (hR : IsIsotropicControlWeight R) (hu : 0 < u_max)
    {u_uc : EuclideanSpace ℝ (Fin n_u)} (hlt : u_max < ‖u_uc‖) :
    Optimization.weightedProj (admissibleBall n_u u_max) R u_uc = (u_max / ‖u_uc‖) • u_uc := by
  rw [weightedProj_admissibleBall_eq_ballSat hR hu, ballSat_of_lt_norm hlt]

/-- Gain-scheduled linear feedback form of the saturated unconstrained optimal control law:
`ballSat u_max (ucOptControl R B_p lam S₂ S₁ x τ)` is `linearFeedback` with gains scaled by
`satScale u_max (ucOptControl R B_p lam S₂ S₁ x s)`. -/
theorem ballSat_ucOptControl_eq_linearFeedback {n_x n_u : ℕ} (u_max : ℝ)
    (R : Matrix (Fin n_u) (Fin n_u) ℝ) (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (lam : Fin n_u → ℝ) (S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ)
    (S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)) (x : EuclideanSpace ℝ (Fin n_x)) (τ : ℝ) :
    ballSat u_max (ucOptControl R B_p lam S₂ S₁ x τ) =
      linearFeedback
        (fun s ↦ satScale u_max (ucOptControl R B_p lam S₂ S₁ x s) • ucGainK1 R B_p lam S₂ s)
        (fun s ↦ satScale u_max (ucOptControl R B_p lam S₂ S₁ x s) • ucGainK0 R B_p lam S₁ s)
        x τ := by
  rw [ballSat_eq_satScale_smul, ucOptControl_def, linearFeedback_def, linearFeedback_def,
    smul_add, toEuclideanLin_smul_apply, ucOptControl_def, linearFeedback_def]

/-- **Statement-discrepancy witness on `Fin 2` for Section III.B Corollary 1**:
for `R = 1` (isotropic positive diagonal control weight), `u_max = 2 > 0`, and
`u_uc = !₂[1, 0]` strictly inside the admissible ball (`0 < ‖u_uc‖ < u_max`), both
`Optimization.weightedProj (admissibleBall 2 u_max) R u_uc` and `ballSat u_max u_uc` equal `u_uc`
(norm `1`), whereas Corollary 1's literal printed formula `(u_max / ‖u_uc‖) • u_uc` rescales
`u_uc` to norm `u_max = 2` and differs from both. -/
theorem weightedProj_admissibleBall_ne_rescaled_fin2 :
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let u_max : ℝ := 2
    let u_uc : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    IsIsotropicControlWeight R ∧ 0 < u_max ∧ 0 < ‖u_uc‖ ∧ ‖u_uc‖ < u_max ∧
      Optimization.weightedProj (admissibleBall 2 u_max) R u_uc = u_uc ∧
      ballSat u_max u_uc = u_uc ∧
      (u_max / ‖u_uc‖) • u_uc ≠ Optimization.weightedProj (admissibleBall 2 u_max) R u_uc ∧
      (u_max / ‖u_uc‖) • u_uc ≠ ballSat u_max u_uc := by
  intro R u_max u_uc
  have hR : IsIsotropicControlWeight R := ⟨1, zero_lt_one, by simp [R]⟩
  have hu_norm : ‖u_uc‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u_uc, Fin.sum_univ_two]
  have hmem : u_uc ∈ admissibleBall 2 u_max := by
    rw [mem_admissibleBall_iff, hu_norm]
    norm_num [u_max]
  have hproj : Optimization.weightedProj (admissibleBall 2 u_max) R u_uc = u_uc :=
    Optimization.weightedProj_eq_self hmem
  have hsat : ballSat u_max u_uc = u_uc :=
    ballSat_of_norm_le (by rw [hu_norm]; norm_num [u_max])
  have hne : (u_max / ‖u_uc‖) • u_uc ≠ u_uc := by
    intro heq
    have hn := congrArg norm heq
    rw [norm_smul, hu_norm, div_one, Real.norm_of_nonneg (by norm_num [u_max]), mul_one] at hn
    norm_num [u_max] at hn
  refine ⟨hR, by norm_num [u_max], by rw [hu_norm]; norm_num, by rw [hu_norm]; norm_num [u_max],
    hproj, hsat, ?_, ?_⟩
  · rwa [hproj]
  · rwa [hsat]

/-! ### Part 3: Section IV.B — MPC parameter estimation error,
  Riccati sensitivity & optimality gap -/

/-- Diagonal actuator effectiveness estimate `Λ̂ = diag(λ̂)`. -/
@[expose] def estLambda {n_u : ℕ} (lam_hat : Fin n_u → ℝ) : Matrix (Fin n_u) (Fin n_u) ℝ :=
  Matrix.diagonal lam_hat

/-- Definitional unfolding of `estLambda`. -/
theorem estLambda_def {n_u : ℕ} (lam_hat : Fin n_u → ℝ) :
    estLambda lam_hat = Matrix.diagonal lam_hat :=
  rfl

/-- Certainty-equivalence plant state matrix estimate `Â_p = A_m - B_p Λ̂ K̂_x`. -/
@[expose] def estPlantA {n_x n_u : ℕ} (A_m : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam_hat : Fin n_u → ℝ)
    (K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ) : Matrix (Fin n_x) (Fin n_x) ℝ :=
  A_m - effInputMatrix B_p lam_hat * K_x_hat

/-- Definitional unfolding of `estPlantA`. -/
theorem estPlantA_def {n_x n_u : ℕ} (A_m : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam_hat : Fin n_u → ℝ)
    (K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ) :
    estPlantA A_m B_p lam_hat K_x_hat = A_m - effInputMatrix B_p lam_hat * K_x_hat :=
  rfl

/-- Operator-norm bound `‖matCLM (Λ̂ - Λ)‖ ≤ δ` from entrywise accuracy `|λ̂_i - λ_i| ≤ δ`. -/
theorem norm_estLambda_sub_le {n_u : ℕ} {lam_hat lam : Fin n_u → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hlam : ∀ i, |lam_hat i - lam i| ≤ δ) :
    ‖matCLM (estLambda lam_hat - Matrix.diagonal lam)‖ ≤ δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hδ fun v ↦ ?_
  have hsq : ‖matCLM (estLambda lam_hat - Matrix.diagonal lam) v‖ ^ 2 ≤ (δ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : (matCLM (estLambda lam_hat - Matrix.diagonal lam) v).ofLp i =
        (lam_hat i - lam i) * v.ofLp i := by
      simp [estLambda_def, matCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.diagonal_apply]
    simp only [hcoord, Real.norm_eq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr (by rw [abs_of_nonneg hδ]; exact hlam i)) (sq_nonneg _)
  nlinarith [norm_nonneg (matCLM (estLambda lam_hat - Matrix.diagonal lam) v),
    mul_nonneg hδ (norm_nonneg v)]

/-- Linear `O(δ)` plant matrix estimation error bound
`‖matCLM (Â_p - A_p)‖ ≤ ‖matCLM B_p‖ * (‖matCLM K_x‖ + ‖matCLM (diagonal lam)‖ + δ) * δ`
under the matching condition `A_p + B_p Λ K_x = A_m`. -/
theorem norm_estPlantA_sub_le {n_x n_u : ℕ}
    {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam_hat lam : Fin n_u → ℝ} {K_x_hat K_x : Matrix (Fin n_u) (Fin n_x) ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hmatch : A_p + effInputMatrix B_p lam * K_x = A_m)
    (hKx : ‖matCLM (K_x_hat - K_x)‖ ≤ δ) (hlam : ∀ i, |lam_hat i - lam i| ≤ δ) :
    ‖matCLM (estPlantA A_m B_p lam_hat K_x_hat - A_p)‖ ≤
      ‖matCLM B_p‖ * (‖matCLM K_x‖ + ‖matCLM (Matrix.diagonal lam)‖ + δ) * δ := by
  set ΔΛ := estLambda lam_hat - Matrix.diagonal lam
  set ΔK := K_x_hat - K_x
  have hΔΛ : ‖matCLM ΔΛ‖ ≤ δ := norm_estLambda_sub_le hδ hlam
  have hid :
      estPlantA A_m B_p lam_hat K_x_hat - A_p =
        -(B_p * (ΔΛ * K_x + Matrix.diagonal lam * ΔK + ΔΛ * ΔK)) := by
    rw [estPlantA_def, ← hmatch, effInputMatrix_def, effInputMatrix_def]
    have hΛ_hat : Matrix.diagonal lam_hat = ΔΛ + Matrix.diagonal lam := by simp [ΔΛ, estLambda_def]
    have hK_hat : K_x_hat = ΔK + K_x := by simp [ΔK]
    rw [hΛ_hat, hK_hat]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, sub_eq_add_neg]
    abel
  rw [hid, norm_matCLM_neg]
  have hinner : ‖matCLM (ΔΛ * K_x + Matrix.diagonal lam * ΔK + ΔΛ * ΔK)‖ ≤
      (‖matCLM K_x‖ + ‖matCLM (Matrix.diagonal lam)‖ + δ) * δ := by
    have h1 := mul_le_mul_of_nonneg_right hΔΛ (norm_nonneg (matCLM K_x))
    have h2 := mul_le_mul_of_nonneg_left hKx (norm_nonneg (matCLM (Matrix.diagonal lam)))
    have h3 := mul_le_mul hΔΛ hKx (norm_nonneg _) hδ
    linarith [norm_matCLM_add_le (ΔΛ * K_x + Matrix.diagonal lam * ΔK) (ΔΛ * ΔK),
      norm_matCLM_add_le (ΔΛ * K_x) (Matrix.diagonal lam * ΔK),
      norm_matCLM_mul_le ΔΛ K_x, norm_matCLM_mul_le (Matrix.diagonal lam) ΔK,
      norm_matCLM_mul_le ΔΛ ΔK,
      show δ * ‖matCLM K_x‖ + ‖matCLM (Matrix.diagonal lam)‖ * δ + δ * δ =
        (‖matCLM K_x‖ + ‖matCLM (Matrix.diagonal lam)‖ + δ) * δ by ring]
  calc ‖matCLM (B_p * (ΔΛ * K_x + Matrix.diagonal lam * ΔK + ΔΛ * ΔK))‖
      ≤ ‖matCLM B_p‖ * ‖matCLM (ΔΛ * K_x + Matrix.diagonal lam * ΔK + ΔΛ * ΔK)‖ :=
        norm_matCLM_mul_le _ _
    _ ≤ ‖matCLM B_p‖ * ((‖matCLM K_x‖ + ‖matCLM (Matrix.diagonal lam)‖ + δ) * δ) :=
        mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
    _ = ‖matCLM B_p‖ * (‖matCLM K_x‖ + ‖matCLM (Matrix.diagonal lam)‖ + δ) * δ := by ring

/-- **Riccati & optimal LQT gain sensitivity (`O(δ)` on `[t₀, t₁]`)**:
under `0 ≤ δ ≤ 1`, matching condition `A_p + B_p Λ K_x = A_m`, and parameter accuracy
`‖matCLM (K̂_x - K_x)‖ ≤ δ`, `|λ̂_i - λ_i| ≤ δ`, backward Grönwall yields explicit non-negative
constants `C_S2, C_S1, C_K1, C_K0` bounding `‖matCLM (S₂_hat τ - S₂ τ)‖ ≤ C_S2 * δ`,
`‖S₁_hat τ - S₁ τ‖ ≤ C_S1 * δ`, `‖matCLM (K₁_hat τ - K₁ τ)‖ ≤ C_K1 * δ`, and
`‖K₀_hat τ - K₀ τ‖ ≤ C_K0 * δ` for all `τ ∈ Icc t₀ t₁`. -/
theorem unconstrainedLQTGain_sensitivity_bounds {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam_hat lam : Fin n_u → ℝ} {K_x_hat K_x : Matrix (Fin n_u) (Fin n_x) ℝ}
    {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t₀ t₁ M_S2 M_S1 δ : ℝ}
    {S₂ S₂_hat : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ}
    {S₁ S₁_hat : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {S₀ S₀_hat : ℝ → ℝ}
    (ht : t₀ ≤ t₁) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hR : R.PosDef)
    (hmatch : A_p + effInputMatrix B_p lam * K_x = A_m)
    (hKx : ‖matCLM (K_x_hat - K_x)‖ ≤ δ) (hlam : ∀ i, |lam_hat i - lam i| ≤ δ)
    (hSol : IsUnconstrainedLQTSol Q_f Q R A_p B_p lam x_d t₀ t₁ S₂ S₁ S₀)
    (hSol_hat : IsUnconstrainedLQTSol Q_f Q R
      (estPlantA A_m B_p lam_hat K_x_hat) B_p lam_hat x_d t₀ t₁ S₂_hat S₁_hat S₀_hat)
    (hS2_bound : ∀ τ ∈ Icc t₀ t₁, ‖matCLM (S₂ τ)‖ ≤ M_S2)
    (hS2_hat_bound : ∀ τ ∈ Icc t₀ t₁, ‖matCLM (S₂_hat τ)‖ ≤ M_S2)
    (hS1_bound : ∀ τ ∈ Icc t₀ t₁, ‖S₁ τ‖ ≤ M_S1) :
    let M_B := ‖matCLM (effInputMatrix B_p lam)‖ + ‖matCLM B_p‖
    let C_A := ‖matCLM B_p‖ * (‖matCLM K_x‖ + ‖matCLM (Matrix.diagonal lam)‖ + 1)
    let M_A := ‖matCLM A_p‖ + C_A
    let C_G := 2 * M_B * ‖matCLM R⁻¹‖ * ‖matCLM B_p‖
    let M_G := M_B ^ 2 * ‖matCLM R⁻¹‖
    let K_S2 := 2 * M_A + 2 * M_S2 * M_G
    let C_S2 := (2 * M_S2 * C_A + M_S2 ^ 2 * C_G) * gronwallBound 0 K_S2 1 (t₁ - t₀)
    let K_S1 := M_A + M_S2 * M_G
    let C_S1 := (C_A * M_S1 + (C_S2 * M_G + M_S2 * C_G) * M_S1) *
      gronwallBound 0 K_S1 1 (t₁ - t₀)
    let C_K1 := ‖matCLM R⁻¹‖ * (‖matCLM B_p‖ * M_S2 + M_B * C_S2)
    let C_K0 := ‖matCLM R⁻¹‖ * (‖matCLM B_p‖ * (C_S1 + M_S1) + M_B * C_S1)
    0 ≤ C_S2 ∧ 0 ≤ C_S1 ∧ 0 ≤ C_K1 ∧ 0 ≤ C_K0 ∧
      (∀ τ ∈ Icc t₀ t₁, ‖matCLM (S₂_hat τ - S₂ τ)‖ ≤ C_S2 * δ) ∧
      (∀ τ ∈ Icc t₀ t₁, ‖S₁_hat τ - S₁ τ‖ ≤ C_S1 * δ) ∧
      (∀ τ ∈ Icc t₀ t₁,
        ‖matCLM (ucGainK1 R B_p lam_hat S₂_hat τ - ucGainK1 R B_p lam S₂ τ)‖ ≤ C_K1 * δ) ∧
      (∀ τ ∈ Icc t₀ t₁,
        ‖ucGainK0 R B_p lam_hat S₁_hat τ - ucGainK0 R B_p lam S₁ τ‖ ≤ C_K0 * δ) := by
  intro M_B C_A M_A C_G M_G K_S2 C_S2 K_S1 C_S1 C_K1 C_K0
  rcases hSol with ⟨hSym, hS2_deriv, hS1_deriv, _, hS2_t1, hS1_t1, _⟩
  rcases hSol_hat with ⟨hSym_hat, hS2hat_deriv, hS1hat_deriv, _, hS2hat_t1, hS1hat_t1, _⟩
  have ht1 : t₁ ∈ Icc t₀ t₁ := ⟨ht, le_rfl⟩
  have hMS2 : 0 ≤ M_S2 := (norm_nonneg _).trans (hS2_bound t₁ ht1)
  have hMS1 : 0 ≤ M_S1 := (norm_nonneg _).trans (hS1_bound t₁ ht1)
  have hT : 0 ≤ t₁ - t₀ := sub_nonneg.mpr ht
  have hMB_nn : 0 ≤ M_B := by dsimp only [M_B]; positivity
  have hCA_nn : 0 ≤ C_A := by dsimp only [C_A]; positivity
  have hCG_nn : 0 ≤ C_G := by dsimp only [C_G]; positivity
  have hKS2_nn : 0 ≤ K_S2 := by dsimp only [K_S2]; positivity
  have hKS1_nn : 0 ≤ K_S1 := by dsimp only [K_S1]; positivity
  have hGS2_nn := gronwallBound_zero_one_nonneg hKS2_nn hT
  have hGS1_nn := gronwallBound_zero_one_nonneg hKS1_nn hT
  have hCS2_nn : 0 ≤ C_S2 := by dsimp only [C_S2]; positivity
  have hCS1_nn : 0 ≤ C_S1 := by dsimp only [C_S1]; positivity
  have hCK1_nn : 0 ≤ C_K1 := by dsimp only [C_K1]; positivity
  have hCK0_nn : 0 ≤ C_K0 := by dsimp only [C_K0]; positivity
  set B_eff := effInputMatrix B_p lam
  set B_hat := effInputMatrix B_p lam_hat
  set A_hat := estPlantA A_m B_p lam_hat K_x_hat
  set G := B_eff * R⁻¹ * B_effᵀ
  set G_hat := B_hat * R⁻¹ * B_hatᵀ
  have hΔB : ‖matCLM (B_hat - B_eff)‖ ≤ ‖matCLM B_p‖ * δ := by
    have hsplit : B_hat - B_eff = B_p * (estLambda lam_hat - Matrix.diagonal lam) := by
      ext i j; simp [B_hat, B_eff, effInputMatrix_def, estLambda_def, Matrix.mul_apply,
        Matrix.diagonal_apply, mul_sub]
    rw [hsplit]; exact norm_matCLM_mul2_bound le_rfl (norm_estLambda_sub_le hδ₀ hlam)
  have hBeff_ub : ‖matCLM B_eff‖ ≤ M_B := by dsimp only [M_B]; linarith [norm_nonneg (matCLM B_p)]
  have hBhat_ub : ‖matCLM B_hat‖ ≤ M_B := by
    have h1 := norm_matCLM_add_le B_eff (B_hat - B_eff)
    rw [show B_eff + (B_hat - B_eff) = B_hat by abel] at h1
    have h2 : ‖matCLM B_p‖ * δ ≤ ‖matCLM B_p‖ := by
      simpa using mul_le_mul_of_nonneg_left hδ₁ (norm_nonneg (matCLM B_p))
    dsimp only [M_B]; linarith
  have hΔA : ‖matCLM (A_hat - A_p)‖ ≤ C_A * δ :=
    (norm_estPlantA_sub_le hδ₀ hmatch hKx hlam).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)) hδ₀)
  have hAhat_ub : ‖matCLM A_hat‖ ≤ M_A := by
    have h1 := norm_matCLM_add_le A_p (A_hat - A_p)
    rw [show A_p + (A_hat - A_p) = A_hat by abel] at h1
    have h2 : C_A * δ ≤ C_A := by simpa using mul_le_mul_of_nonneg_left hδ₁ hCA_nn
    dsimp only [M_A]; linarith
  have hG_ub : ‖matCLM G‖ ≤ M_G := by
    have h := norm_matCLM_mul3_bound hBeff_ub (le_rfl : ‖matCLM R⁻¹‖ ≤ _)
      ((norm_matCLM_transpose B_eff).le.trans hBeff_ub)
    dsimp only [M_G]; linarith [show M_B * ‖matCLM R⁻¹‖ * M_B = M_B ^ 2 * ‖matCLM R⁻¹‖ by ring]
  have hGhat_ub : ‖matCLM G_hat‖ ≤ M_G := by
    have h := norm_matCLM_mul3_bound hBhat_ub (le_rfl : ‖matCLM R⁻¹‖ ≤ _)
      ((norm_matCLM_transpose B_hat).le.trans hBhat_ub)
    dsimp only [M_G]; linarith [show M_B * ‖matCLM R⁻¹‖ * M_B = M_B ^ 2 * ‖matCLM R⁻¹‖ by ring]
  have hΔG : ‖matCLM (G_hat - G)‖ ≤ C_G * δ := by
    have hsplit : G_hat - G =
        (B_hat - B_eff) * R⁻¹ * B_hatᵀ + B_eff * R⁻¹ * (B_hat - B_eff)ᵀ := by
      calc G_hat - G
          = (B_hat - B_eff) * R⁻¹ * B_hatᵀ + (B_eff * R⁻¹ * B_hatᵀ - B_eff * R⁻¹ * B_effᵀ) := by
              simp only [G_hat, G]; rw [Matrix.sub_mul, Matrix.sub_mul]; abel
        _ = (B_hat - B_eff) * R⁻¹ * B_hatᵀ + B_eff * R⁻¹ * (B_hat - B_eff)ᵀ := by
              rw [Matrix.transpose_sub, Matrix.mul_sub]
    rw [hsplit]
    have ha := norm_matCLM_mul3_bound hΔB (le_rfl : ‖matCLM R⁻¹‖ ≤ _)
      ((norm_matCLM_transpose B_hat).le.trans hBhat_ub)
    have hb := norm_matCLM_mul3_bound hBeff_ub (le_rfl : ‖matCLM R⁻¹‖ ≤ _)
      ((norm_matCLM_transpose (B_hat - B_eff)).le.trans hΔB)
    dsimp only [C_G]
    linarith [norm_matCLM_add_le ((B_hat - B_eff) * R⁻¹ * B_hatᵀ)
      (B_eff * R⁻¹ * (B_hat - B_eff)ᵀ),
      show ‖matCLM B_p‖ * δ * ‖matCLM R⁻¹‖ * M_B + M_B * ‖matCLM R⁻¹‖ * (‖matCLM B_p‖ * δ) =
        2 * M_B * ‖matCLM R⁻¹‖ * ‖matCLM B_p‖ * δ by ring]
  let E_S2 := (2 * M_S2 * C_A + M_S2 ^ 2 * C_G) * δ
  have hES2_nn : 0 ≤ E_S2 := by dsimp only [E_S2]; positivity
  have hΔS₂ : ∀ τ ∈ Icc t₀ t₁, ‖matCLM (S₂_hat τ - S₂ τ)‖ ≤ C_S2 * δ := by
    have hgron := norm_le_of_backward_deriv_le hKS2_nn hES2_nn
      (g := fun τ ↦ matCLM (S₂_hat τ - S₂ τ))
      (dg := fun τ ↦ matCLM (policyEvalS2RHS Q R A_hat B_p lam_hat
        (ucGainK1 R B_p lam_hat S₂_hat) S₂_hat τ -
        policyEvalS2RHS Q R A_p B_p lam (ucGainK1 R B_p lam S₂) S₂ τ))
      (by rw [sub_eq_zero.mpr (hS2hat_t1.trans hS2_t1.symm)]; ext v i; simp [matCLM_apply])
      (fun τ hτ ↦ by
        rw [matCLM_sub]
        exact ((hasDerivAt_matCLM_comp (hS2hat_deriv τ hτ)).sub
          (hasDerivAt_matCLM_comp (hS2_deriv τ hτ))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ matCLM_sub (S₂_hat s) (S₂ s)))
      (fun τ hτ ↦ by
        rw [ucRiccatiS2RHS_eq hR A_hat B_p lam_hat (hSym_hat τ hτ),
          ucRiccatiS2RHS_eq hR A_p B_p lam (hSym τ hτ)]
        have hcancel :
            (-Q - S₂_hat τ * A_hat - A_hatᵀ * S₂_hat τ + S₂_hat τ * G_hat * S₂_hat τ) -
              (-Q - S₂ τ * A_p - A_pᵀ * S₂ τ + S₂ τ * G * S₂ τ) =
            (-S₂_hat τ * A_hat - A_hatᵀ * S₂_hat τ + S₂_hat τ * G_hat * S₂_hat τ) -
              (-S₂ τ * A_p - A_pᵀ * S₂ τ + S₂ τ * G * S₂ τ) := by
          simp only [sub_eq_add_neg, Matrix.neg_mul]; abel
        change ‖matCLM ((-Q - S₂_hat τ * A_hat - A_hatᵀ * S₂_hat τ +
            S₂_hat τ * G_hat * S₂_hat τ) -
          (-Q - S₂ τ * A_p - A_pᵀ * S₂ τ + S₂ τ * G * S₂ τ))‖ ≤ _
        rw [hcancel]
        exact riccatiS2RHS_diff_bound hAhat_ub hG_ub hGhat_ub
          (hS2_bound τ hτ) (hS2_hat_bound τ hτ) hΔA hΔG)
    exact fun τ hτ ↦ (hgron τ hτ).trans_eq (by dsimp only [E_S2, C_S2]; ring)
  let E_S1 := (C_A * M_S1 + (C_S2 * M_G + M_S2 * C_G) * M_S1) * δ
  have hES1_nn : 0 ≤ E_S1 := by dsimp only [E_S1]; positivity
  have hΔS₁ : ∀ τ ∈ Icc t₀ t₁, ‖S₁_hat τ - S₁ τ‖ ≤ C_S1 * δ := by
    have hgron := norm_le_of_backward_deriv_le hKS1_nn hES1_nn
      (g := fun τ ↦ S₁_hat τ - S₁ τ)
      (dg := fun τ ↦ policyEvalS1RHS Q R A_hat B_p lam_hat x_d
        (ucGainK1 R B_p lam_hat S₂_hat) (ucGainK0 R B_p lam_hat S₁_hat) S₂_hat S₁_hat τ -
        policyEvalS1RHS Q R A_p B_p lam x_d
          (ucGainK1 R B_p lam S₂) (ucGainK0 R B_p lam S₁) S₂ S₁ τ)
      (by simp [hS1hat_t1, hS1_t1])
      (fun τ hτ ↦ (hS1hat_deriv τ hτ).sub (hS1_deriv τ hτ))
      (fun τ hτ ↦ by
        rw [ucRiccatiS1RHS_eq hR A_hat B_p lam_hat x_d (hSym_hat τ hτ),
          ucRiccatiS1RHS_eq hR A_p B_p lam x_d (hSym τ hτ)]
        have hcancel :
            (Q.toEuclideanLin (x_d τ) - A_hatᵀ.toEuclideanLin (S₁_hat τ) +
              (S₂_hat τ * G_hat).toEuclideanLin (S₁_hat τ)) -
            (Q.toEuclideanLin (x_d τ) - A_pᵀ.toEuclideanLin (S₁ τ) +
              (S₂ τ * G).toEuclideanLin (S₁ τ)) =
            (-A_hatᵀ.toEuclideanLin (S₁_hat τ) + (S₂_hat τ * G_hat).toEuclideanLin (S₁_hat τ)) -
              (-A_pᵀ.toEuclideanLin (S₁ τ) + (S₂ τ * G).toEuclideanLin (S₁ τ)) := by abel
        change ‖(Q.toEuclideanLin (x_d τ) - A_hatᵀ.toEuclideanLin (S₁_hat τ) +
            (S₂_hat τ * G_hat).toEuclideanLin (S₁_hat τ)) -
          (Q.toEuclideanLin (x_d τ) - A_pᵀ.toEuclideanLin (S₁ τ) +
            (S₂ τ * G).toEuclideanLin (S₁ τ))‖ ≤ _
        rw [hcancel]
        exact riccatiS1RHS_diff_bound hδ₀ hCA_nn hCG_nn hCS2_nn hAhat_ub hGhat_ub
          (hS2_bound τ hτ) (hS2_hat_bound τ hτ) (hS1_bound τ hτ) hΔA hΔG (hΔS₂ τ hτ))
    exact fun τ hτ ↦ (hgron τ hτ).trans_eq (by dsimp only [E_S1, C_S1]; ring)
  have hΔK₁ : ∀ τ ∈ Icc t₀ t₁,
      ‖matCLM (ucGainK1 R B_p lam_hat S₂_hat τ - ucGainK1 R B_p lam S₂ τ)‖ ≤ C_K1 * δ := by
    intro τ hτ
    have hid : ucGainK1 R B_p lam_hat S₂_hat τ - ucGainK1 R B_p lam S₂ τ =
        -(R⁻¹ * (B_hat - B_eff)ᵀ * S₂_hat τ + R⁻¹ * B_effᵀ * (S₂_hat τ - S₂ τ)) := by
      have h1 : R⁻¹ * B_hatᵀ * S₂_hat τ - R⁻¹ * B_effᵀ * S₂ τ =
          R⁻¹ * (B_hat - B_eff)ᵀ * S₂_hat τ + R⁻¹ * B_effᵀ * (S₂_hat τ - S₂ τ) := by
        conv_lhs =>
          rw [show B_hat = (B_hat - B_eff) + B_eff by abel, Matrix.transpose_add, Matrix.mul_add,
            Matrix.add_mul]
        rw [add_sub_assoc, ← Matrix.mul_sub]
      simp only [ucGainK1_def]
      change -(R⁻¹ * B_hatᵀ * S₂_hat τ) - -(R⁻¹ * B_effᵀ * S₂ τ) = _
      rw [show -(R⁻¹ * B_hatᵀ * S₂_hat τ) - -(R⁻¹ * B_effᵀ * S₂ τ) =
        -(R⁻¹ * B_hatᵀ * S₂_hat τ - R⁻¹ * B_effᵀ * S₂ τ) by abel, h1]
    rw [hid, norm_matCLM_neg]
    have ha := norm_matCLM_mul3_bound (le_rfl : ‖matCLM R⁻¹‖ ≤ _)
      ((norm_matCLM_transpose (B_hat - B_eff)).le.trans hΔB) (hS2_hat_bound τ hτ)
    have hb := norm_matCLM_mul3_bound (le_rfl : ‖matCLM R⁻¹‖ ≤ _)
      ((norm_matCLM_transpose B_eff).le.trans hBeff_ub) (hΔS₂ τ hτ)
    dsimp only [C_K1]
    linarith [norm_matCLM_add_le (R⁻¹ * (B_hat - B_eff)ᵀ * S₂_hat τ)
      (R⁻¹ * B_effᵀ * (S₂_hat τ - S₂ τ)),
      show ‖matCLM R⁻¹‖ * (‖matCLM B_p‖ * δ) * M_S2 + ‖matCLM R⁻¹‖ * M_B * (C_S2 * δ) =
        ‖matCLM R⁻¹‖ * (‖matCLM B_p‖ * M_S2 + M_B * C_S2) * δ by ring]
  have hΔK₀ : ∀ τ ∈ Icc t₀ t₁,
      ‖ucGainK0 R B_p lam_hat S₁_hat τ - ucGainK0 R B_p lam S₁ τ‖ ≤ C_K0 * δ := by
    intro τ hτ
    have hS1hat_ub : ‖S₁_hat τ‖ ≤ C_S1 + M_S1 := by
      have h1 := norm_add_le (S₁_hat τ - S₁ τ) (S₁ τ)
      rw [show (S₁_hat τ - S₁ τ) + S₁ τ = S₁_hat τ by abel] at h1
      have h2 : C_S1 * δ ≤ C_S1 := by simpa using mul_le_mul_of_nonneg_left hδ₁ hCS1_nn
      linarith [hΔS₁ τ hτ, hS1_bound τ hτ]
    have hid : ucGainK0 R B_p lam_hat S₁_hat τ - ucGainK0 R B_p lam S₁ τ =
        -((R⁻¹ * (B_hat - B_eff)ᵀ).toEuclideanLin (S₁_hat τ) +
          (R⁻¹ * B_effᵀ).toEuclideanLin (S₁_hat τ - S₁ τ)) := by
      have h1 : (R⁻¹ * B_hatᵀ).toEuclideanLin (S₁_hat τ) - (R⁻¹ * B_effᵀ).toEuclideanLin (S₁ τ) =
          (R⁻¹ * (B_hat - B_eff)ᵀ).toEuclideanLin (S₁_hat τ) +
            (R⁻¹ * B_effᵀ).toEuclideanLin (S₁_hat τ - S₁ τ) := by
        conv_lhs =>
          rw [show B_hat = (B_hat - B_eff) + B_eff by abel, Matrix.transpose_add, Matrix.mul_add,
            toEuclideanLin_add_apply]
        rw [add_sub_assoc, ← map_sub]
      simp only [ucGainK0_def]
      change -((R⁻¹ * B_hatᵀ).toEuclideanLin (S₁_hat τ)) -
        -((R⁻¹ * B_effᵀ).toEuclideanLin (S₁ τ)) = _
      rw [show -((R⁻¹ * B_hatᵀ).toEuclideanLin (S₁_hat τ)) -
        -((R⁻¹ * B_effᵀ).toEuclideanLin (S₁ τ)) =
        -((R⁻¹ * B_hatᵀ).toEuclideanLin (S₁_hat τ) -
          (R⁻¹ * B_effᵀ).toEuclideanLin (S₁ τ)) by abel, h1]
    rw [hid, norm_neg]
    have ha := (norm_toEuclideanLin_le _ _).trans (mul_le_mul (norm_matCLM_mul2_bound
      (le_rfl : ‖matCLM R⁻¹‖ ≤ _) ((norm_matCLM_transpose (B_hat - B_eff)).le.trans hΔB))
      hS1hat_ub (norm_nonneg _) (by positivity))
    have hb := (norm_toEuclideanLin_le _ _).trans (mul_le_mul (norm_matCLM_mul2_bound
      (le_rfl : ‖matCLM R⁻¹‖ ≤ _) ((norm_matCLM_transpose B_eff).le.trans hBeff_ub))
      (hΔS₁ τ hτ) (norm_nonneg _) (by positivity))
    dsimp only [C_K0]
    linarith [norm_add_le ((R⁻¹ * (B_hat - B_eff)ᵀ).toEuclideanLin (S₁_hat τ))
      ((R⁻¹ * B_effᵀ).toEuclideanLin (S₁_hat τ - S₁ τ)),
      show ‖matCLM R⁻¹‖ * (‖matCLM B_p‖ * δ) * (C_S1 + M_S1) +
        ‖matCLM R⁻¹‖ * M_B * (C_S1 * δ) =
        ‖matCLM R⁻¹‖ * (‖matCLM B_p‖ * (C_S1 + M_S1) + M_B * C_S1) * δ by ring]
  exact ⟨hCS2_nn, hCS1_nn, hCK1_nn, hCK0_nn, hΔS₂, hΔS₁, hΔK₁, hΔK₀⟩

/-- **MPC quadratic cost-to-go optimality gap (`O(δ ^ 2)`)**:
when the certainty-equivalence MPC feedback gains `(K₁_mpc, K₀_mpc)` are within `C_K * δ` of the
unconstrained optimal gains `(ucGainK1 R B_p lam S₂, ucGainK0 R B_p lam S₁)` along a trajectory
`x_mpc` bounded by `M_x` on `[t₁_mpc, t₁_mpc + T]`, the cost gap satisfies
`0 ≤ J_mpc - V^*(x_mpc(t₁_mpc), t₁_mpc) ≤ T * ‖matCLM R‖ * (M_x + 1) ^ 2 * C_K ^ 2 * δ ^ 2`. -/
theorem mpc_optGap_le_sq {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {t₀ t₁_mpc T C_K M_x δ : ℝ}
    {S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ} {S₁ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {S₀ : ℝ → ℝ} {K₁_mpc : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {K₀_mpc : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {x_mpc : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (hT : 0 ≤ T) (hCK : 0 ≤ C_K) (hδ : 0 ≤ δ) (hR : R.PosDef) (hQ : Q.IsSymm)
    (hSol : IsUnconstrainedLQTSol Q_f Q R A_p B_p lam x_d t₀ (t₁_mpc + T) S₂ S₁ S₀)
    (hxd_cont : ContinuousOn x_d (Icc t₀ (t₁_mpc + T)))
    (ht₁_ge : t₀ ≤ t₁_mpc)
    (hK₁_cont : ContinuousOn K₁_mpc (Icc t₁_mpc (t₁_mpc + T)))
    (hK₀_cont : ContinuousOn K₀_mpc (Icc t₁_mpc (t₁_mpc + T)))
    (hx_deriv : ∀ τ ∈ Icc t₁_mpc (t₁_mpc + T),
      HasDerivAt x_mpc
        (linearPlantRHS A_p B_p lam (x_mpc τ) (linearFeedback K₁_mpc K₀_mpc (x_mpc τ) τ)) τ)
    (hK₁_bound : ∀ τ ∈ Icc t₁_mpc (t₁_mpc + T),
      ‖matCLM (K₁_mpc τ - ucGainK1 R B_p lam S₂ τ)‖ ≤ C_K * δ)
    (hK₀_bound : ∀ τ ∈ Icc t₁_mpc (t₁_mpc + T),
      ‖K₀_mpc τ - ucGainK0 R B_p lam S₁ τ‖ ≤ C_K * δ)
    (hx_bound : ∀ τ ∈ Icc t₁_mpc (t₁_mpc + T), ‖x_mpc τ‖ ≤ M_x) :
    0 ≤ lqtCost Q_f Q R x_d t₁_mpc (t₁_mpc + T) x_mpc
          (fun s ↦ linearFeedback K₁_mpc K₀_mpc (x_mpc s) s) -
        quadValue S₂ S₁ S₀ (x_mpc t₁_mpc) t₁_mpc ∧
    lqtCost Q_f Q R x_d t₁_mpc (t₁_mpc + T) x_mpc
          (fun s ↦ linearFeedback K₁_mpc K₀_mpc (x_mpc s) s) -
        quadValue S₂ S₁ S₀ (x_mpc t₁_mpc) t₁_mpc ≤
      T * ‖matCLM R‖ * (M_x + 1) ^ 2 * C_K ^ 2 * δ ^ 2 := by
  have ht : t₀ ≤ t₁_mpc + T := by linarith
  have hτ₀ : t₁_mpc ∈ Icc t₀ (t₁_mpc + T) := ⟨ht₁_ge, le_add_of_nonneg_right hT⟩
  have hsub : Icc t₁_mpc (t₁_mpc + T) ⊆ Icc t₀ (t₁_mpc + T) := Icc_subset_Icc_left ht₁_ge
  have hx_cont : ContinuousOn x_mpc (Icc t₁_mpc (t₁_mpc + T)) :=
    fun τ hτ ↦ (hx_deriv τ hτ).continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn (fun s ↦ linearFeedback K₁_mpc K₀_mpc (x_mpc s) s)
      (Icc t₁_mpc (t₁_mpc + T)) :=
    (ContinuousOn.clm_apply (continuous_matCLM.comp_continuousOn hK₁_cont) hx_cont).add hK₀_cont
  have hlower := quadValue_le_lqtCost_of_isUnconstrainedLQTSol
    ht hR hQ hSol hxd_cont hτ₀ hu_cont hx_deriv
  have hdecomp := lqtCost_eq_quadValue_add_integral_sub_ucOptControl ht hR hQ hSol hxd_cont
    hτ₀ hu_cont hx_deriv
  have hMx : 0 ≤ M_x :=
    (norm_nonneg (x_mpc t₁_mpc)).trans (hx_bound t₁_mpc ⟨le_rfl, le_add_of_nonneg_right hT⟩)
  have hS2_cont : ContinuousOn S₂ (Icc t₁_mpc (t₁_mpc + T)) :=
    continuousOn_matrix_of_hasDerivAt fun τ hτ ↦ hSol.2.1 τ (hsub hτ)
  have hS1_cont : ContinuousOn S₁ (Icc t₁_mpc (t₁_mpc + T)) :=
    fun τ hτ ↦ (hSol.2.2.1 τ (hsub hτ)).continuousAt.continuousWithinAt
  have hu_uc_cont : ContinuousOn (fun τ ↦ ucOptControl R B_p lam S₂ S₁ (x_mpc τ) τ)
      (Icc t₁_mpc (t₁_mpc + T)) :=
    ((ContinuousOn.clm_apply (continuousOn_const (c := matCLM (R⁻¹ * (effInputMatrix B_p lam)ᵀ)))
      (hS1_cont.add (ContinuousOn.clm_apply
        (continuous_matCLM.comp_continuousOn hS2_cont) hx_cont))).neg).congr
      fun τ _ ↦ ucOptControl_eq_neg_inv_mul R B_p lam S₂ S₁ (x_mpc τ) τ
  have hint_res : IntervalIntegrable
      (fun τ ↦ Optimization.weightedNormSq R
        (linearFeedback K₁_mpc K₀_mpc (x_mpc τ) τ - ucOptControl R B_p lam S₂ S₁ (x_mpc τ) τ))
      volume t₁_mpc (t₁_mpc + T) :=
    ((uIcc_of_le (le_add_of_nonneg_right hT)).symm ▸
      ((hu_cont.sub hu_uc_cont).inner
        (ContinuousOn.clm_apply (continuousOn_const (c := matCLM R))
          (hu_cont.sub hu_uc_cont)))).intervalIntegrable
  have hCKδ : 0 ≤ C_K * δ := mul_nonneg hCK hδ
  have hpt : ∀ τ ∈ Icc t₁_mpc (t₁_mpc + T),
      Optimization.weightedNormSq R
        (linearFeedback K₁_mpc K₀_mpc (x_mpc τ) τ - ucOptControl R B_p lam S₂ S₁ (x_mpc τ) τ) ≤
      ‖matCLM R‖ * (M_x + 1) ^ 2 * (C_K * δ) ^ 2 := by
    intro τ hτ
    have hdiff : linearFeedback K₁_mpc K₀_mpc (x_mpc τ) τ -
        ucOptControl R B_p lam S₂ S₁ (x_mpc τ) τ =
        (K₁_mpc τ - ucGainK1 R B_p lam S₂ τ).toEuclideanLin (x_mpc τ) +
          (K₀_mpc τ - ucGainK0 R B_p lam S₁ τ) := by
      rw [linearFeedback_def, ucOptControl_def, linearFeedback_def, toEuclideanLin_sub_apply]; abel
    have hnorm : ‖linearFeedback K₁_mpc K₀_mpc (x_mpc τ) τ -
        ucOptControl R B_p lam S₂ S₁ (x_mpc τ) τ‖ ≤ (M_x + 1) * (C_K * δ) := by
      rw [hdiff]
      have h1 := norm_add_le ((K₁_mpc τ - ucGainK1 R B_p lam S₂ τ).toEuclideanLin (x_mpc τ))
        (K₀_mpc τ - ucGainK0 R B_p lam S₁ τ)
      have h2 := (norm_toEuclideanLin_le (K₁_mpc τ - ucGainK1 R B_p lam S₂ τ) (x_mpc τ)).trans
        (mul_le_mul (hK₁_bound τ hτ) (hx_bound τ hτ) (norm_nonneg _) hCKδ)
      linarith only [h1, h2, hK₀_bound τ hτ,
        show C_K * δ * M_x + C_K * δ = (M_x + 1) * (C_K * δ) by ring]
    calc Optimization.weightedNormSq R
            (linearFeedback K₁_mpc K₀_mpc (x_mpc τ) τ - ucOptControl R B_p lam S₂ S₁ (x_mpc τ) τ)
        ≤ ‖matCLM R‖ * ‖linearFeedback K₁_mpc K₀_mpc (x_mpc τ) τ -
            ucOptControl R B_p lam S₂ S₁ (x_mpc τ) τ‖ ^ 2 := weightedNormSq_le_opNorm_mul_sq R _
      _ ≤ ‖matCLM R‖ * ((M_x + 1) * (C_K * δ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (norm_nonneg _)
      _ = ‖matCLM R‖ * (M_x + 1) ^ 2 * (C_K * δ) ^ 2 := by ring
  have hint_ub := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hT) hint_res
    (intervalIntegrable_const (μ := volume) (c := ‖matCLM R‖ * (M_x + 1) ^ 2 * (C_K * δ) ^ 2)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_ub
  refine ⟨sub_nonneg.mpr hlower, ?_⟩
  have hrew : (t₁_mpc + T - t₁_mpc) * (‖matCLM R‖ * (M_x + 1) ^ 2 * (C_K * δ) ^ 2) =
      T * ‖matCLM R‖ * (M_x + 1) ^ 2 * C_K ^ 2 * δ ^ 2 := by ring
  linarith only [hdecomp, hint_ub, hrew]

/-- **End-to-end MPC quadratic optimality gap directly from parameter error `δ`**: combining
`unconstrainedLQTGain_sensitivity_bounds` and `mpc_optGap_le_sq`, parameter estimation accuracy
`‖matCLM (K̂_x - K_x)‖ ≤ δ` and `|λ̂_i - λ_i| ≤ δ` (`0 ≤ δ ≤ 1`) directly yields
`0 ≤ J_mpc - V^*(x_mpc(t₁_mpc), t₁_mpc) ≤`
`T * ‖matCLM R‖ * (M_x + 1) ^ 2 * (max C_K1 C_K0) ^ 2 * δ ^ 2`
for the certainty-equivalence unconstrained LQT MPC controller. -/
theorem mpc_optGap_le_sq_of_param_bound {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam_hat lam : Fin n_u → ℝ} {K_x_hat K_x : Matrix (Fin n_u) (Fin n_x) ℝ}
    {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {t₀ t₁_mpc T M_S2 M_S1 M_x δ : ℝ}
    {S₂ S₂_hat : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ}
    {S₁ S₁_hat : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {S₀ S₀_hat : ℝ → ℝ}
    {x_mpc : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (ht₁_ge : t₀ ≤ t₁_mpc) (hT : 0 ≤ T) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hR : R.PosDef) (hQ : Q.IsSymm)
    (hmatch : A_p + effInputMatrix B_p lam * K_x = A_m)
    (hKx : ‖matCLM (K_x_hat - K_x)‖ ≤ δ) (hlam : ∀ i, |lam_hat i - lam i| ≤ δ)
    (hSol : IsUnconstrainedLQTSol Q_f Q R A_p B_p lam x_d t₀ (t₁_mpc + T) S₂ S₁ S₀)
    (hSol_hat : IsUnconstrainedLQTSol Q_f Q R
      (estPlantA A_m B_p lam_hat K_x_hat) B_p lam_hat x_d t₀ (t₁_mpc + T) S₂_hat S₁_hat S₀_hat)
    (hS2_bound : ∀ τ ∈ Icc t₀ (t₁_mpc + T), ‖matCLM (S₂ τ)‖ ≤ M_S2)
    (hS2_hat_bound : ∀ τ ∈ Icc t₀ (t₁_mpc + T), ‖matCLM (S₂_hat τ)‖ ≤ M_S2)
    (hS1_bound : ∀ τ ∈ Icc t₀ (t₁_mpc + T), ‖S₁ τ‖ ≤ M_S1)
    (hxd_cont : ContinuousOn x_d (Icc t₀ (t₁_mpc + T)))
    (hx_deriv : ∀ τ ∈ Icc t₁_mpc (t₁_mpc + T),
      HasDerivAt x_mpc
        (linearPlantRHS A_p B_p lam (x_mpc τ)
          (linearFeedback (ucGainK1 R B_p lam_hat S₂_hat)
            (ucGainK0 R B_p lam_hat S₁_hat) (x_mpc τ) τ)) τ)
    (hx_bound : ∀ τ ∈ Icc t₁_mpc (t₁_mpc + T), ‖x_mpc τ‖ ≤ M_x) :
    let M_B := ‖matCLM (effInputMatrix B_p lam)‖ + ‖matCLM B_p‖
    let C_A := ‖matCLM B_p‖ * (‖matCLM K_x‖ + ‖matCLM (Matrix.diagonal lam)‖ + 1)
    let M_A := ‖matCLM A_p‖ + C_A
    let C_G := 2 * M_B * ‖matCLM R⁻¹‖ * ‖matCLM B_p‖
    let M_G := M_B ^ 2 * ‖matCLM R⁻¹‖
    let K_S2 := 2 * M_A + 2 * M_S2 * M_G
    let C_S2 := (2 * M_S2 * C_A + M_S2 ^ 2 * C_G) *
      gronwallBound 0 K_S2 1 ((t₁_mpc + T) - t₀)
    let K_S1 := M_A + M_S2 * M_G
    let C_S1 := (C_A * M_S1 + (C_S2 * M_G + M_S2 * C_G) * M_S1) *
      gronwallBound 0 K_S1 1 ((t₁_mpc + T) - t₀)
    let C_K1 := ‖matCLM R⁻¹‖ * (‖matCLM B_p‖ * M_S2 + M_B * C_S2)
    let C_K0 := ‖matCLM R⁻¹‖ * (‖matCLM B_p‖ * (C_S1 + M_S1) + M_B * C_S1)
    0 ≤ lqtCost Q_f Q R x_d t₁_mpc (t₁_mpc + T) x_mpc
          (fun s ↦ linearFeedback (ucGainK1 R B_p lam_hat S₂_hat)
            (ucGainK0 R B_p lam_hat S₁_hat) (x_mpc s) s) -
        quadValue S₂ S₁ S₀ (x_mpc t₁_mpc) t₁_mpc ∧
    lqtCost Q_f Q R x_d t₁_mpc (t₁_mpc + T) x_mpc
          (fun s ↦ linearFeedback (ucGainK1 R B_p lam_hat S₂_hat)
            (ucGainK0 R B_p lam_hat S₁_hat) (x_mpc s) s) -
        quadValue S₂ S₁ S₀ (x_mpc t₁_mpc) t₁_mpc ≤
      T * ‖matCLM R‖ * (M_x + 1) ^ 2 * (max C_K1 C_K0) ^ 2 * δ ^ 2 := by
  intro M_B C_A M_A C_G M_G K_S2 C_S2 K_S1 C_S1 C_K1 C_K0
  have ht : t₀ ≤ t₁_mpc + T := by linarith
  rcases unconstrainedLQTGain_sensitivity_bounds ht hδ₀ hδ₁ hR hmatch hKx hlam
    hSol hSol_hat hS2_bound hS2_hat_bound hS1_bound with ⟨_, _, hCK1_nn, _, _, _, hΔK₁, hΔK₀⟩
  have hsub : Icc t₁_mpc (t₁_mpc + T) ⊆ Icc t₀ (t₁_mpc + T) := Icc_subset_Icc_left ht₁_ge
  have hS2hat_cont : ContinuousOn S₂_hat (Icc t₁_mpc (t₁_mpc + T)) :=
    continuousOn_matrix_of_hasDerivAt fun τ hτ ↦ hSol_hat.2.1 τ (hsub hτ)
  have hS1hat_cont : ContinuousOn S₁_hat (Icc t₁_mpc (t₁_mpc + T)) :=
    fun τ hτ ↦ (hSol_hat.2.2.1 τ (hsub hτ)).continuousAt.continuousWithinAt
  have hK₁_cont : ContinuousOn (ucGainK1 R B_p lam_hat S₂_hat) (Icc t₁_mpc (t₁_mpc + T)) := by
    let C : Matrix (Fin n_u) (Fin n_x) ℝ := R⁻¹ * (effInputMatrix B_p lam_hat)ᵀ
    have hmul : ContinuousOn (fun τ ↦ C * S₂_hat τ) (Icc t₁_mpc (t₁_mpc + T)) := by
      refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
      change ContinuousOn (fun τ ↦ ∑ k : Fin n_x, C i k * S₂_hat τ k j) (Icc t₁_mpc (t₁_mpc + T))
      refine Finset.induction_on (Finset.univ : Finset (Fin n_x))
        (by simpa using continuousOn_const) fun k S hk ih ↦ ?_
      exact ((continuousOn_const.mul
        ((continuousOn_pi.mp (continuousOn_pi.mp hS2hat_cont k)) j)).add ih).congr
        fun τ _ ↦ Finset.sum_insert hk
    exact hmul.neg.congr fun τ _ ↦ ucGainK1_def R B_p lam_hat S₂_hat τ
  have hK₀_cont : ContinuousOn (ucGainK0 R B_p lam_hat S₁_hat) (Icc t₁_mpc (t₁_mpc + T)) :=
    ((ContinuousOn.clm_apply
      (continuousOn_const (c := matCLM (R⁻¹ * (effInputMatrix B_p lam_hat)ᵀ)))
      hS1hat_cont).neg).congr fun τ _ ↦ ucGainK0_def R B_p lam_hat S₁_hat τ
  exact mpc_optGap_le_sq hT (hCK1_nn.trans (le_max_left C_K1 C_K0)) hδ₀ hR hQ hSol
    hxd_cont ht₁_ge hK₁_cont hK₀_cont hx_deriv
    (fun τ hτ ↦ (hΔK₁ τ (hsub hτ)).trans (mul_le_mul_of_nonneg_right (le_max_left C_K1 C_K0) hδ₀))
    (fun τ hτ ↦ (hΔK₀ τ (hsub hτ)).trans (mul_le_mul_of_nonneg_right (le_max_right C_K1 C_K0) hδ₀))
    hx_bound

/-- **Saturated closed-loop MPC quadratic optimality gap**:
under the assumptions of `mpc_optGap_le_sq_of_param_bound`, when `x_mpc` satisfies the saturated
closed-loop plant `plantRHS A_p B_p lam u_max (x_mpc τ)`
`(ballSat u_max (ucOptControl R B_p lam_hat S₂_hat S₁_hat (x_mpc τ) τ))` and the MPC control
stays within `admissibleBall n_u u_max` on `[t₁_mpc, t₁_mpc + T]`, `ballSat` equals
`ucOptControl` on `[t₁_mpc, t₁_mpc + T]` and the `O(δ ^ 2)` optimality gap holds directly for
the saturated closed-loop trajectory and saturated MPC control. -/
theorem mpc_optGap_le_sq_plantRHS_of_unsaturated {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam_hat lam : Fin n_u → ℝ} {K_x_hat K_x : Matrix (Fin n_u) (Fin n_x) ℝ}
    {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {t₀ t₁_mpc T M_S2 M_S1 M_x u_max δ : ℝ}
    {S₂ S₂_hat : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ}
    {S₁ S₁_hat : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {S₀ S₀_hat : ℝ → ℝ}
    {x_mpc : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (ht₁_ge : t₀ ≤ t₁_mpc) (hT : 0 ≤ T) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hR : R.PosDef) (hQ : Q.IsSymm)
    (hmatch : A_p + effInputMatrix B_p lam * K_x = A_m)
    (hKx : ‖matCLM (K_x_hat - K_x)‖ ≤ δ) (hlam : ∀ i, |lam_hat i - lam i| ≤ δ)
    (hSol : IsUnconstrainedLQTSol Q_f Q R A_p B_p lam x_d t₀ (t₁_mpc + T) S₂ S₁ S₀)
    (hSol_hat : IsUnconstrainedLQTSol Q_f Q R
      (estPlantA A_m B_p lam_hat K_x_hat) B_p lam_hat x_d t₀ (t₁_mpc + T) S₂_hat S₁_hat S₀_hat)
    (hS2_bound : ∀ τ ∈ Icc t₀ (t₁_mpc + T), ‖matCLM (S₂ τ)‖ ≤ M_S2)
    (hS2_hat_bound : ∀ τ ∈ Icc t₀ (t₁_mpc + T), ‖matCLM (S₂_hat τ)‖ ≤ M_S2)
    (hS1_bound : ∀ τ ∈ Icc t₀ (t₁_mpc + T), ‖S₁ τ‖ ≤ M_S1)
    (hxd_cont : ContinuousOn x_d (Icc t₀ (t₁_mpc + T)))
    (hunsat : ∀ τ ∈ Icc t₁_mpc (t₁_mpc + T),
      ‖ucOptControl R B_p lam_hat S₂_hat S₁_hat (x_mpc τ) τ‖ ≤ u_max)
    (hx_deriv : ∀ τ ∈ Icc t₁_mpc (t₁_mpc + T),
      HasDerivAt x_mpc
        (plantRHS A_p B_p lam u_max (x_mpc τ)
          (ballSat u_max (ucOptControl R B_p lam_hat S₂_hat S₁_hat (x_mpc τ) τ))) τ)
    (hx_bound : ∀ τ ∈ Icc t₁_mpc (t₁_mpc + T), ‖x_mpc τ‖ ≤ M_x) :
    let M_B := ‖matCLM (effInputMatrix B_p lam)‖ + ‖matCLM B_p‖
    let C_A := ‖matCLM B_p‖ * (‖matCLM K_x‖ + ‖matCLM (Matrix.diagonal lam)‖ + 1)
    let K_S2 := 2 * (‖matCLM A_p‖ + C_A) + 2 * M_S2 * (M_B ^ 2 * ‖matCLM R⁻¹‖)
    let C_S2 := (2 * M_S2 * C_A + M_S2 ^ 2 * (2 * M_B * ‖matCLM R⁻¹‖ * ‖matCLM B_p‖)) *
      gronwallBound 0 K_S2 1 ((t₁_mpc + T) - t₀)
    let K_S1 := (‖matCLM A_p‖ + C_A) + M_S2 * (M_B ^ 2 * ‖matCLM R⁻¹‖)
    let C_S1 := (C_A * M_S1 + (C_S2 * (M_B ^ 2 * ‖matCLM R⁻¹‖) +
        M_S2 * (2 * M_B * ‖matCLM R⁻¹‖ * ‖matCLM B_p‖)) * M_S1) *
      gronwallBound 0 K_S1 1 ((t₁_mpc + T) - t₀)
    let C_K := max (‖matCLM R⁻¹‖ * (‖matCLM B_p‖ * M_S2 + M_B * C_S2))
      (‖matCLM R⁻¹‖ * (‖matCLM B_p‖ * (C_S1 + M_S1) + M_B * C_S1))
    (∀ τ ∈ Icc t₁_mpc (t₁_mpc + T),
      ballSat u_max (ucOptControl R B_p lam_hat S₂_hat S₁_hat (x_mpc τ) τ) =
        ucOptControl R B_p lam_hat S₂_hat S₁_hat (x_mpc τ) τ) ∧
    0 ≤ lqtCost Q_f Q R x_d t₁_mpc (t₁_mpc + T) x_mpc
          (fun s ↦ ballSat u_max (ucOptControl R B_p lam_hat S₂_hat S₁_hat (x_mpc s) s)) -
        quadValue S₂ S₁ S₀ (x_mpc t₁_mpc) t₁_mpc ∧
    lqtCost Q_f Q R x_d t₁_mpc (t₁_mpc + T) x_mpc
          (fun s ↦ ballSat u_max (ucOptControl R B_p lam_hat S₂_hat S₁_hat (x_mpc s) s)) -
        quadValue S₂ S₁ S₀ (x_mpc t₁_mpc) t₁_mpc ≤
      T * ‖matCLM R‖ * (M_x + 1) ^ 2 * C_K ^ 2 * δ ^ 2 := by
  have hball : ∀ τ ∈ Icc t₁_mpc (t₁_mpc + T),
      ballSat u_max (ucOptControl R B_p lam_hat S₂_hat S₁_hat (x_mpc τ) τ) =
        ucOptControl R B_p lam_hat S₂_hat S₁_hat (x_mpc τ) τ :=
    fun τ hτ ↦ ballSat_of_norm_le (hunsat τ hτ)
  have hx_lin : ∀ τ ∈ Icc t₁_mpc (t₁_mpc + T),
      HasDerivAt x_mpc
        (linearPlantRHS A_p B_p lam (x_mpc τ)
          (linearFeedback (ucGainK1 R B_p lam_hat S₂_hat)
            (ucGainK0 R B_p lam_hat S₁_hat) (x_mpc τ) τ)) τ := by
    intro τ hτ
    have hd := hx_deriv τ hτ
    rw [hball τ hτ, plantRHS_eq_linearPlantRHS_ballSat, hball τ hτ, ucOptControl_def] at hd
    exact hd
  have hlqt_eq :
      lqtCost Q_f Q R x_d t₁_mpc (t₁_mpc + T) x_mpc
        (fun s ↦ ballSat u_max (ucOptControl R B_p lam_hat S₂_hat S₁_hat (x_mpc s) s)) =
      lqtCost Q_f Q R x_d t₁_mpc (t₁_mpc + T) x_mpc
        (fun s ↦ linearFeedback (ucGainK1 R B_p lam_hat S₂_hat)
          (ucGainK0 R B_p lam_hat S₁_hat) (x_mpc s) s) := by
    rw [lqtCost_def, lqtCost_def]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (le_add_of_nonneg_right hT)] at hs
    rw [hball s hs, ucOptControl_def]
  have hgap := mpc_optGap_le_sq_of_param_bound ht₁_ge hT hδ₀ hδ₁ hR hQ hmatch hKx hlam
    hSol hSol_hat hS2_bound hS2_hat_bound hS1_bound hxd_cont hx_lin hx_bound
  dsimp only at hgap ⊢
  rw [← hlqt_eq] at hgap
  exact ⟨hball, hgap⟩

end Papers.arxiv_2303_06221
