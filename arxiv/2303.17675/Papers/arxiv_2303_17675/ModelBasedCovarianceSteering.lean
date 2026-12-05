module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
   "Data-Driven Covariance Steering Control Design", arXiv:2303.17675 (v1),
   https://arxiv.org/abs/2303.17675v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2303_17675.ProblemFormulation

import Mathlib.Analysis.Matrix.Order
import Papers.arxiv_2303_17675.DirectCovarianceSteering
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Model-Based Covariance Steering Reformulations and Schur LMIs (`arXiv:2303.17675v1`, Appendix B)

Formalization of Appendix B (`Derivation of Relaxed Model-Based Covariance Steering`),
equations (B.1)–(B.4), of Joshua Pilipovsky and Panagiotis Tsiotras, *Data-Driven Covariance
Steering Control Design* (`arXiv:2303.17675v1`).

## Main declarations

- `Papers.arxiv_2303_17675.ModelCovUFeasible`,
  `Papers.arxiv_2303_17675.modelCovUCost`,
  `Papers.arxiv_2303_17675.IsModelCovUOptimal`,
  `Papers.arxiv_2303_17675.modelCovUOptVal`,
  `Papers.arxiv_2303_17675.covCost_eq_modelCovUCost_of_eq`,
  `Papers.arxiv_2303_17675.problem2bFeasible_iff_modelCovUFeasible_of_eq`, and
  `Papers.arxiv_2303_17675.problem2bOptVal_eq_modelCovUOptVal`: exact nonlinear reformulation
  of Problem 2b under the change of variables $U_k = K_k \Sigma_k$.
- `Papers.arxiv_2303_17675.ModelCovGamma`,
  `Papers.arxiv_2303_17675.ModelCovLmi1`,
  `Papers.arxiv_2303_17675.ModelCovLmi2`,
  `Papers.arxiv_2303_17675.ModelCovRelaxedFeasible`,
  `Papers.arxiv_2303_17675.ModelCovLmiFeasible`,
  `Papers.arxiv_2303_17675.modelCovLmi1_iff_schur`,
  `Papers.arxiv_2303_17675.modelCovLmi2_iff_schur`,
  `Papers.arxiv_2303_17675.modelCovLmi2_iff_schur_expanded`, and
  `Papers.arxiv_2303_17675.modelCovRelaxedFeasible_iff_lmi_of_posDef`: Schur-complement
  linear matrix inequality (LMI) reformulation of the relaxed model-based covariance steering SDP.
- `Papers.arxiv_2303_17675.modelCovRelaxedCost`,
  `Papers.arxiv_2303_17675.IsModelCovRelaxedOptimal`,
  `Papers.arxiv_2303_17675.modelCovRelaxedOptVal`,
  `Papers.arxiv_2303_17675.convexOn_modelCovRelaxedCost`,
  `Papers.arxiv_2303_17675.convex_modelCovLmiFeasible`,
  `Papers.arxiv_2303_17675.convex_modelCovRelaxedFeasible`,
  `Papers.arxiv_2303_17675.problem2bFeasible_to_modelCovRelaxed`, and
  `Papers.arxiv_2303_17675.modelCovRelaxedOptVal_le_problem2bOptVal`: convexity, relaxation
  soundness, and optimal-value lower bound $J_{\Sigma,\mathrm{rel}}^* \le J_\Sigma^*$.
- `Papers.arxiv_2303_17675.counterexample_eqB1b_missing_transpose`: counterexample to the missing
  right-factor transpose in eq. (B.1b).
- `Papers.arxiv_2303_17675.exists_modelCovOptimal_fin_two`: joint optimality witness for the
  exact and relaxed model-based covariance steering problems on a two-dimensional system.

## Source correspondence

Formalized from `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`):
- Appendix B (`Derivation of Relaxed Model-Based Covariance Steering`), eq. (B.1)–(B.4):
  `ModelCovUFeasible`, `modelCovUCost`, `IsModelCovUOptimal`, `modelCovUOptVal`,
  `covCost_eq_modelCovUCost_of_eq`, `problem2bFeasible_iff_modelCovUFeasible_of_eq`,
  `problem2bOptVal_eq_modelCovUOptVal`, `ModelCovGamma`, `ModelCovLmi1`, `ModelCovLmi2`,
  `ModelCovRelaxedFeasible`, `ModelCovLmiFeasible`, `modelCovLmi1_iff_schur`,
  `modelCovLmi2_iff_schur`, `modelCovLmi2_iff_schur_expanded`,
  `modelCovRelaxedFeasible_iff_lmi_of_posDef`, `modelCovRelaxedCost`, `IsModelCovRelaxedOptimal`,
  `modelCovRelaxedOptVal`, `convexOn_modelCovRelaxedCost`, `convex_modelCovLmiFeasible`,
  `convex_modelCovRelaxedFeasible`, `problem2bFeasible_to_modelCovRelaxed`,
  `modelCovRelaxedOptVal_le_problem2bOptVal`, `counterexample_eqB1b_missing_transpose`,
  `exists_modelCovOptimal_fin_two`.

## Formalization Notes

- In `DataDrivenLouisville.tex` (`arXiv:2303.17675v1`), Appendix B,
  eq. (B.1b), line 646 omits the transpose on the right closed-loop factor $(A + B K_k)$, writing
  $\Sigma_{k+1} = (A + B K_k)\Sigma_k(A + B K_k)$ instead of
  $\Sigma_{k+1} = (A + B K_k)\Sigma_k(A + B K_k)^\top$. Witnessed on a controllable double
  integrator in `Papers.arxiv_2303_17675.counterexample_eqB1b_missing_transpose`.
-/

@[expose] public section

namespace Papers.arxiv_2303_17675

open scoped Matrix

section ModelBasedCovarianceSteering

private lemma posDef_isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    {Sigmak : Matrix n n ℝ} (hSigma : Sigmak.PosDef) : IsUnit Sigmak.det :=
  (Matrix.isUnit_iff_isUnit_det Sigmak).mp hSigma.isUnit

private lemma posDef_transpose_eq {n : Type*} {Sigmak : Matrix n n ℝ} (hSigma : Sigmak.PosDef) :
    Sigmakᵀ = Sigmak := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSigma.isHermitian.eq

private lemma posDef_mul_inv_cancel_right {m n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) : B * A * A⁻¹ = B :=
  Matrix.mul_nonsing_inv_cancel_right A B (posDef_isUnit_det hA)

private lemma posDef_inv_mul_cancel_right {m n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) : B * A⁻¹ * A = B :=
  Matrix.nonsing_inv_mul_cancel_right A B (posDef_isUnit_det hA)

private lemma posSemidef_smul {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {a : ℝ} (ha : 0 ≤ a) : (a • M).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; simpa using congrArg (a * ·) (hM.isHermitian.apply i j)) fun x => ?_
  simpa only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
    mul_nonneg ha (by simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x)

private lemma posDef_convex_combo {ι : Type*} [Finite ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • A + b • B).PosDef := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_smul, zero_add, show b = 1 by linarith, one_smul]; exact hB
  · exact (hA.smul ha_pos).add_posSemidef (posSemidef_smul hB.posSemidef hb)

private lemma fromBlocks_add {p q r s R : Type*} [Add R] (A₁ A₂ : Matrix p r R)
    (B₁ B₂ : Matrix p s R) (C₁ C₂ : Matrix q r R) (D₁ D₂ : Matrix q s R) :
    Matrix.fromBlocks (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) =
      Matrix.fromBlocks A₁ B₁ C₁ D₁ + Matrix.fromBlocks A₂ B₂ C₂ D₂ := by
  ext (i | i) (j | j) <;> rfl

private lemma fromBlocks_smul {p q r s α R : Type*} [SMul α R] (a : α) (A : Matrix p r R)
    (B : Matrix p s R) (C : Matrix q r R) (D : Matrix q s R) :
    Matrix.fromBlocks (a • A) (a • B) (a • C) (a • D) = a • Matrix.fromBlocks A B C D := by
  ext (i | i) (j | j) <;> rfl

open scoped MatrixOrder in
private lemma trace_mul_nonneg {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  have hsqrt : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hsymm : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    have h : (CFC.sqrt B).IsHermitian := by simpa using (CFC.sqrt_nonneg B).1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hpos : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    have h := hA.mul_mul_conjTranspose_same (CFC.sqrt B)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hsymm] at h
  calc
    0 ≤ (CFC.sqrt B * A * CFC.sqrt B).trace :=
      Finset.sum_nonneg fun i _ => by simpa using hpos.diag_nonneg
    _ = (A * (CFC.sqrt B * CFC.sqrt B)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (CFC.sqrt B) (A * CFC.sqrt B), ← Matrix.mul_assoc]
    _ = (A * B).trace := by rw [hsqrt]

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Counterexample on `Fin 2` demonstrating that omitting the transpose on the right closed-loop
factor $(A + B K_k)$ in eq. (B.1b) fails for a controllable LTI pair $(A, B)$ with
$\Sigma_k \succ 0$ when $A + B K_k$ is non-symmetric. -/
theorem counterexample_eqB1b_missing_transpose :
    ∃ (sys : LtiSystem (Fin 2) (Fin 1)) (Sigma : Matrix (Fin 2) (Fin 2) ℝ)
      (K : Matrix (Fin 1) (Fin 2) ℝ),
      Matrix.IsControllable sys.A sys.B ∧ Sigma.PosDef ∧
      (sys.A + sys.B * K)ᵀ ≠ sys.A + sys.B * K ∧
      (sys.A + sys.B * K) * Sigma * (sys.A + sys.B * K) ≠
        (sys.A + sys.B * K) * Sigma * (sys.A + sys.B * K)ᵀ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i = 0 then 1 else if j = 0 then 0 else 1
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ => if i = 0 then 0 else 1
  refine ⟨⟨A, B⟩, 1, 0, ?_, Matrix.PosDef.one,
    fun h => by have h10 := congr_fun (congr_fun h 1) 0; simp [A] at h10,
    fun h => by have h00 := congr_fun (congr_fun h 0) 0; simp [A, Matrix.mul_apply] at h00⟩
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']; intro y
  have h0 := Matrix.pow_mul_mulVec_mem_reachableSubmodule A B 0 (fun _ => 1)
  have h1 := Matrix.pow_mul_mulVec_mem_reachableSubmodule A B 1 (fun _ => 1)
  have hsub := Submodule.sub_mem (Matrix.reachableSubmodule A B) h1 h0
  rw [show (A ^ 1 * B) *ᵥ (fun _ : Fin 1 => (1 : ℝ)) -
      (A ^ 0 * B) *ᵥ (fun _ : Fin 1 => (1 : ℝ)) = Pi.single 0 (1 : ℝ) by
    ext i; fin_cases i <;> simp [A, B, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_two]] at hsub
  rw [show (A ^ 0 * B) *ᵥ (fun _ : Fin 1 => (1 : ℝ)) = Pi.single 1 (1 : ℝ) by
    ext i; fin_cases i <;> simp [A, B, Matrix.mulVec, dotProduct]] at h0
  rw [show y = y 0 • Pi.single (0 : Fin 2) (1 : ℝ) + y 1 • Pi.single (1 : Fin 2) (1 : ℝ) by
    ext i; fin_cases i <;> simp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ (y 0) hsub) (Submodule.smul_mem _ (y 1) h0)

section
variable (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
  (Sigma : ℕ → Matrix n n ℝ) (U : ℕ → Matrix m n ℝ)

/-- Feasibility predicate for the model-based covariance steering problem under the change of
variables $U_k = K_k \Sigma_k$. -/
noncomputable def ModelCovUFeasible [DecidableEq n] : Prop :=
  Sigma 0 = spec.initCov ∧ Sigma spec.horizon = spec.termCov ∧
    ∀ k < spec.horizon, (Sigma k).PosDef ∧
      Sigma (k + 1) = sys.A * Sigma k * sys.Aᵀ + sys.B * U k * sys.Aᵀ +
        sys.A * (U k)ᵀ * sys.Bᵀ + sys.B * U k * (Sigma k)⁻¹ * (U k)ᵀ * sys.Bᵀ
/-- Definitional unfolding of `ModelCovUFeasible`. -/
lemma modelCovUFeasible_def [DecidableEq n] : ModelCovUFeasible sys spec Sigma U =
    (Sigma 0 = spec.initCov ∧ Sigma spec.horizon = spec.termCov ∧ ∀ k < spec.horizon,
      (Sigma k).PosDef ∧ Sigma (k + 1) = sys.A * Sigma k * sys.Aᵀ + sys.B * U k * sys.Aᵀ +
        sys.A * (U k)ᵀ * sys.Bᵀ + sys.B * U k * (Sigma k)⁻¹ * (U k)ᵀ * sys.Bᵀ) := rfl
/-- Characterization of `ModelCovUFeasible`. -/
@[grind =] lemma modelCovUFeasible_iff [DecidableEq n] : ModelCovUFeasible sys spec Sigma U ↔
    Sigma 0 = spec.initCov ∧ Sigma spec.horizon = spec.termCov ∧ ∀ k < spec.horizon,
      (Sigma k).PosDef ∧ Sigma (k + 1) = sys.A * Sigma k * sys.Aᵀ + sys.B * U k * sys.Aᵀ +
        sys.A * (U k)ᵀ * sys.Bᵀ + sys.B * U k * (Sigma k)⁻¹ * (U k)ᵀ * sys.Bᵀ := Iff.rfl

/-- Objective function of the model-based covariance steering problem in $(\Sigma_k, U_k)$
variables: $J_\Sigma(\Sigma, U) = \sum_{k=0}^{N-1} \left(\mathrm{tr}(Q_k \Sigma_k) +
\mathrm{tr}(R_k U_k \Sigma_k^{-1} U_k^\top)\right)$. -/
noncomputable def modelCovUCost [DecidableEq n] : ℝ :=
  ∑ k ∈ Finset.range spec.horizon,
    ((spec.stateWeight k * Sigma k).trace + (spec.ctrlWeight k * U k * (Sigma k)⁻¹ * (U k)ᵀ).trace)
/-- Definitional unfolding of `modelCovUCost`. -/
lemma modelCovUCost_def [DecidableEq n] : modelCovUCost spec Sigma U =
    ∑ k ∈ Finset.range spec.horizon, ((spec.stateWeight k * Sigma k).trace +
      (spec.ctrlWeight k * U k * (Sigma k)⁻¹ * (U k)ᵀ).trace) := rfl

/-- Optimality predicate for the model-based covariance steering problem in $(\Sigma_k, U_k)$
variables. -/
noncomputable def IsModelCovUOptimal [DecidableEq n] : Prop :=
  ModelCovUFeasible sys spec Sigma U ∧ ∀ Sigma' U', ModelCovUFeasible sys spec Sigma' U' →
    modelCovUCost spec Sigma U ≤ modelCovUCost spec Sigma' U'
/-- Definitional unfolding of `IsModelCovUOptimal`. -/
lemma isModelCovUOptimal_def [DecidableEq n] : IsModelCovUOptimal sys spec Sigma U =
    (ModelCovUFeasible sys spec Sigma U ∧ ∀ Sigma' U', ModelCovUFeasible sys spec Sigma' U' →
      modelCovUCost spec Sigma U ≤ modelCovUCost spec Sigma' U') := rfl
/-- Characterization of `IsModelCovUOptimal`. -/
@[grind =] lemma isModelCovUOptimal_iff [DecidableEq n] : IsModelCovUOptimal sys spec Sigma U ↔
    ModelCovUFeasible sys spec Sigma U ∧ ∀ Sigma' U', ModelCovUFeasible sys spec Sigma' U' →
      modelCovUCost spec Sigma U ≤ modelCovUCost spec Sigma' U' := Iff.rfl

/-- Optimal value of the model-based covariance steering problem in $(\Sigma_k, U_k)$ variables. -/
noncomputable def modelCovUOptVal [DecidableEq n] : ℝ :=
  sInf { c : ℝ | ∃ Sigma U, ModelCovUFeasible sys spec Sigma U ∧ c = modelCovUCost spec Sigma U }
/-- Definitional unfolding of `modelCovUOptVal`. -/
lemma modelCovUOptVal_def [DecidableEq n] : modelCovUOptVal sys spec =
    sInf { c : ℝ | ∃ Sigma U, ModelCovUFeasible sys spec Sigma U ∧
      c = modelCovUCost spec Sigma U } := rfl

end

/-- Positive definiteness $\Sigma_k \succ 0$ across $0 \le k \le N$ for `ModelCovUFeasible`. -/
theorem ModelCovUFeasible.posDef [DecidableEq n] {sys : LtiSystem n m}
    {spec : CovarianceSteeringSpec n m} {Sigma : ℕ → Matrix n n ℝ} {U : ℕ → Matrix m n ℝ}
    (h : ModelCovUFeasible sys spec Sigma U) {k : ℕ} (hk : k ≤ spec.horizon) :
    (Sigma k).PosDef := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · exact h.2.1 ▸ spec.termCov_posDef
  · exact (h.2.2 k hk_lt).1

/-- Zero-horizon evaluation of `modelCovUCost`. -/
@[simp, grind =] lemma modelCovUCost_zero_horizon [DecidableEq n]
    (spec : CovarianceSteeringSpec n m) (hN : spec.horizon = 0) (Sigma : ℕ → Matrix n n ℝ)
    (U : ℕ → Matrix m n ℝ) : modelCovUCost spec Sigma U = 0 := by simp [modelCovUCost_def, hN]

private lemma closedLoop_step_eq_u_var [DecidableEq n] (sys : LtiSystem n m)
    {Sigmak : Matrix n n ℝ} (hSigma : Sigmak.PosDef) (Kk Uk : Matrix m n ℝ)
    (hU : Uk = Kk * Sigmak) : (sys.A + sys.B * Kk) * Sigmak * (sys.A + sys.B * Kk)ᵀ =
      sys.A * Sigmak * sys.Aᵀ + sys.B * Uk * sys.Aᵀ +
        sys.A * Ukᵀ * sys.Bᵀ + sys.B * Uk * Sigmak⁻¹ * Ukᵀ * sys.Bᵀ := by
  have hUkT : Sigmak * Kkᵀ = Ukᵀ := by rw [hU, Matrix.transpose_mul, posDef_transpose_eq hSigma]
  have hInv : sys.B * Uk * Sigmak⁻¹ * Ukᵀ = sys.B * Uk * Kkᵀ := by
    rw [← hUkT]; simp only [← Matrix.mul_assoc]
    rw [posDef_inv_mul_cancel_right (sys.B * Uk) hSigma]
  rw [Matrix.add_mul, Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc, ← hU,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hInv]
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Sigmak Kkᵀ, hUkT]; abel

/-- Equality of covariance-steering objectives $J_\Sigma(\Sigma, K) = J_\Sigma(\Sigma, U)$ under
$U_k = K_k \Sigma_k$ when $\Sigma_k \succ 0$ for $k < N$. -/
theorem covCost_eq_modelCovUCost_of_eq [DecidableEq n] (spec : CovarianceSteeringSpec n m)
    (Sigma : ℕ → Matrix n n ℝ) (K U : ℕ → Matrix m n ℝ)
    (hPos : ∀ k < spec.horizon, (Sigma k).PosDef) (hU : ∀ k < spec.horizon, U k = K k * Sigma k) :
    covCost spec Sigma K = modelCovUCost spec Sigma U := by
  rw [covCost_def, modelCovUCost_def]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hklt := Finset.mem_range.mp hk
  have hPosk := hPos k hklt
  have hQ : U k * (Sigma k)⁻¹ * (U k)ᵀ = K k * Sigma k * (K k)ᵀ := by
    rw [hU k hklt, Matrix.transpose_mul, posDef_transpose_eq hPosk, ← Matrix.mul_assoc,
      posDef_mul_inv_cancel_right (K k) hPosk]
  simp only [Matrix.mul_assoc] at hQ ⊢; rw [hQ]

/-- Exact feasibility equivalence between `Problem2bFeasible` and `ModelCovUFeasible` under the
change of variables $U_k = K_k \Sigma_k$. -/
theorem problem2bFeasible_iff_modelCovUFeasible_of_eq [DecidableEq n] (sys : LtiSystem n m)
    (spec : CovarianceSteeringSpec n m) (Sigma : ℕ → Matrix n n ℝ) (K U : ℕ → Matrix m n ℝ)
    (hU : ∀ k < spec.horizon, U k = K k * Sigma k) :
    Problem2bFeasible sys spec Sigma K ↔ ModelCovUFeasible sys spec Sigma U := by
  rw [problem2bFeasible_iff, modelCovUFeasible_iff]
  refine ⟨fun ⟨h0, hN, hstep⟩ => ⟨h0, hN, fun k hk =>
      ⟨Problem2bFeasible.posDef ⟨h0, hN, hstep⟩ hk.le, ?_⟩⟩,
    fun ⟨h0, hN, hstep⟩ => ⟨h0, hN, fun k hk => ?_⟩⟩
  · rw [hstep k hk, closedLoop_step_eq_u_var sys
      (Problem2bFeasible.posDef ⟨h0, hN, hstep⟩ hk.le) (K k) (U k) (hU k hk)]
  · obtain ⟨hPosk, hDyn⟩ := hstep k hk
    rw [hDyn, closedLoop_step_eq_u_var sys hPosk (K k) (U k) (hU k hk)]

/-- Equality of optimal values between `Problem2bFeasible` and `ModelCovUFeasible`. -/
theorem problem2bOptVal_eq_modelCovUOptVal [DecidableEq n]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m) :
    problem2bOptVal sys spec = modelCovUOptVal sys spec := by
  rw [problem2bOptVal_def, modelCovUOptVal_def]; congr 1; ext c; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨Sigma, K, h2b, hc⟩ => ⟨Sigma, fun k => K k * Sigma k,
      (problem2bFeasible_iff_modelCovUFeasible_of_eq sys spec Sigma K _ fun _ _ => rfl).mp h2b,
      hc.trans (covCost_eq_modelCovUCost_of_eq spec Sigma K _
        (fun k hk => Problem2bFeasible.posDef h2b hk.le) fun _ _ => rfl)⟩,
    fun ⟨Sigma, U, hU, hc⟩ => ?_⟩
  let K : ℕ → Matrix m n ℝ := fun k => U k * (Sigma k)⁻¹
  have hEq : ∀ k < spec.horizon, U k = K k * Sigma k := fun k hk =>
    (posDef_inv_mul_cancel_right (U k) (hU.posDef hk.le)).symm
  have h2b := (problem2bFeasible_iff_modelCovUFeasible_of_eq sys spec Sigma K U hEq).mpr hU
  exact ⟨Sigma, K, h2b,
    hc.trans (covCost_eq_modelCovUCost_of_eq spec Sigma K U
      (fun k hk => Problem2bFeasible.posDef h2b hk.le) hEq).symm⟩

section
variable (sys : LtiSystem n m) (Sigma_next Sigma_k : Matrix n n ℝ) (U_k : Matrix m n ℝ)

/-- Linear covariance slack matrix
$\Gamma_k(\Sigma_{k+1}, \Sigma_k, U_k) := \Sigma_{k+1} - A \Sigma_k A^\top - A U_k^\top B^\top -
B U_k A^\top$. -/
def ModelCovGamma : Matrix n n ℝ :=
  Sigma_next - sys.A * Sigma_k * sys.Aᵀ - sys.A * U_kᵀ * sys.Bᵀ - sys.B * U_k * sys.Aᵀ
/-- Definitional unfolding of `ModelCovGamma`. -/
lemma modelCovGamma_def : ModelCovGamma sys Sigma_next Sigma_k U_k =
    Sigma_next - sys.A * Sigma_k * sys.Aᵀ - sys.A * U_kᵀ * sys.Bᵀ - sys.B * U_k * sys.Aᵀ := rfl
/-- Entrywise evaluation of `ModelCovGamma`. -/
@[simp, grind =] lemma modelCovGamma_apply (i j : n) :
    ModelCovGamma sys Sigma_next Sigma_k U_k i j =
      (Sigma_next - sys.A * Sigma_k * sys.Aᵀ - sys.A * U_kᵀ * sys.Bᵀ -
        sys.B * U_k * sys.Aᵀ) i j := rfl

/-- Second block LMI $\begin{bmatrix} \Sigma_k & U_k^\top B^\top \\ B U_k & \Gamma_k \end{bmatrix}
\succeq 0$. -/
def ModelCovLmi2 : Prop :=
  (Matrix.fromBlocks Sigma_k (U_kᵀ * sys.Bᵀ) (sys.B * U_k)
    (ModelCovGamma sys Sigma_next Sigma_k U_k)).PosSemidef
/-- Definitional unfolding of `ModelCovLmi2`. -/
lemma modelCovLmi2_def : ModelCovLmi2 sys Sigma_next Sigma_k U_k =
    (Matrix.fromBlocks Sigma_k (U_kᵀ * sys.Bᵀ) (sys.B * U_k)
      (ModelCovGamma sys Sigma_next Sigma_k U_k)).PosSemidef := rfl
/-- Characterization of `ModelCovLmi2`. -/
@[grind =] lemma modelCovLmi2_iff : ModelCovLmi2 sys Sigma_next Sigma_k U_k ↔
    (Matrix.fromBlocks Sigma_k (U_kᵀ * sys.Bᵀ) (sys.B * U_k)
      (ModelCovGamma sys Sigma_next Sigma_k U_k)).PosSemidef := Iff.rfl

end

private lemma modelCovGamma_add (sys : LtiSystem n m) (Sn₁ Sn₂ S₁ S₂ : Matrix n n ℝ)
    (U₁ U₂ : Matrix m n ℝ) : ModelCovGamma sys (Sn₁ + Sn₂) (S₁ + S₂) (U₁ + U₂) =
      ModelCovGamma sys Sn₁ S₁ U₁ + ModelCovGamma sys Sn₂ S₂ U₂ := by
  simp only [modelCovGamma_def, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]; abel

private lemma modelCovGamma_smul (sys : LtiSystem n m) (a : ℝ) (Sn S : Matrix n n ℝ)
    (U : Matrix m n ℝ) :
    ModelCovGamma sys (a • Sn) (a • S) (a • U) = a • ModelCovGamma sys Sn S U := by
  simp only [modelCovGamma_def, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

section
variable (Sigma_k : Matrix n n ℝ) (U_k : Matrix m n ℝ) (Y_k : Matrix m m ℝ)

/-- First block LMI $\begin{bmatrix} \Sigma_k & U_k^\top \\ U_k & Y_k \end{bmatrix} \succeq 0$. -/
def ModelCovLmi1 : Prop := (Matrix.fromBlocks Sigma_k U_kᵀ U_k Y_k).PosSemidef
omit [Fintype n] [Fintype m] in
/-- Definitional unfolding of `ModelCovLmi1`. -/
lemma modelCovLmi1_def :
    ModelCovLmi1 Sigma_k U_k Y_k = (Matrix.fromBlocks Sigma_k U_kᵀ U_k Y_k).PosSemidef := rfl
omit [Fintype n] [Fintype m] in
/-- Characterization of `ModelCovLmi1`. -/
@[grind =] lemma modelCovLmi1_iff :
    ModelCovLmi1 Sigma_k U_k Y_k ↔ (Matrix.fromBlocks Sigma_k U_kᵀ U_k Y_k).PosSemidef := Iff.rfl

end

omit [Fintype m] in
/-- Schur-complement equivalence for `ModelCovLmi1` when $\Sigma_k \succ 0$. -/
theorem modelCovLmi1_iff_schur [Finite m] [DecidableEq n] {Sigma_k : Matrix n n ℝ}
    (hSigma : Sigma_k.PosDef) (U_k : Matrix m n ℝ) (Y_k : Matrix m m ℝ) :
    ModelCovLmi1 Sigma_k U_k Y_k ↔ (Y_k - U_k * Sigma_k⁻¹ * U_kᵀ).PosSemidef := by
  let instInv := hSigma.isUnit.invertible
  have hBH : (U_kᵀ : Matrix n m ℝ)ᴴ = U_k := by ext i j; simp
  rw [modelCovLmi1_iff, show Matrix.fromBlocks Sigma_k U_kᵀ U_k Y_k =
      Matrix.fromBlocks Sigma_k U_kᵀ (U_kᵀ)ᴴ Y_k by rw [hBH],
    Matrix.PosDef.fromBlocks₁₁ U_kᵀ Y_k hSigma, hBH]

/-- Schur-complement equivalence for `ModelCovLmi2` when $\Sigma_k \succ 0$. -/
theorem modelCovLmi2_iff_schur [DecidableEq n] (sys : LtiSystem n m) (Sigma_next : Matrix n n ℝ)
    {Sigma_k : Matrix n n ℝ} (hSigma : Sigma_k.PosDef) (U_k : Matrix m n ℝ) :
    ModelCovLmi2 sys Sigma_next Sigma_k U_k ↔
      (ModelCovGamma sys Sigma_next Sigma_k U_k -
        (sys.B * U_k) * Sigma_k⁻¹ * (sys.B * U_k)ᵀ).PosSemidef := by
  let instInv := hSigma.isUnit.invertible
  have hBH : (U_kᵀ * sys.Bᵀ : Matrix n n ℝ)ᴴ = sys.B * U_k := by
    ext i j; simp [Matrix.mul_apply, mul_comm]
  rw [modelCovLmi2_iff, show Matrix.fromBlocks Sigma_k (U_kᵀ * sys.Bᵀ) (sys.B * U_k)
      (ModelCovGamma sys Sigma_next Sigma_k U_k) =
      Matrix.fromBlocks Sigma_k (U_kᵀ * sys.Bᵀ) (U_kᵀ * sys.Bᵀ)ᴴ
        (ModelCovGamma sys Sigma_next Sigma_k U_k) by rw [hBH],
    Matrix.PosDef.fromBlocks₁₁ (U_kᵀ * sys.Bᵀ) (ModelCovGamma sys Sigma_next Sigma_k U_k) hSigma,
    hBH, Matrix.transpose_mul]

/-- Expanded Schur-complement form of `ModelCovLmi2` when $\Sigma_k \succ 0$. -/
theorem modelCovLmi2_iff_schur_expanded [DecidableEq n] (sys : LtiSystem n m)
    (Sigma_next : Matrix n n ℝ) {Sigma_k : Matrix n n ℝ} (hSigma : Sigma_k.PosDef)
    (U_k : Matrix m n ℝ) :
    ModelCovLmi2 sys Sigma_next Sigma_k U_k ↔
      (Sigma_next - (sys.A * Sigma_k * sys.Aᵀ + sys.B * U_k * sys.Aᵀ +
        sys.A * U_kᵀ * sys.Bᵀ + sys.B * U_k * Sigma_k⁻¹ * U_kᵀ * sys.Bᵀ)).PosSemidef := by
  rw [modelCovLmi2_iff_schur sys Sigma_next hSigma U_k, modelCovGamma_def, Matrix.transpose_mul,
    show Sigma_next - sys.A * Sigma_k * sys.Aᵀ - sys.A * U_kᵀ * sys.Bᵀ -
      sys.B * U_k * sys.Aᵀ - sys.B * U_k * Sigma_k⁻¹ * (U_kᵀ * sys.Bᵀ) =
      Sigma_next - (sys.A * Sigma_k * sys.Aᵀ + sys.B * U_k * sys.Aᵀ +
        sys.A * U_kᵀ * sys.Bᵀ + sys.B * U_k * Sigma_k⁻¹ * U_kᵀ * sys.Bᵀ) by
      simp only [Matrix.mul_assoc]; abel]

section
variable (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
  (Sigma : ℕ → Matrix n n ℝ) (U : ℕ → Matrix m n ℝ) (Y : ℕ → Matrix m m ℝ)

/-- Feasibility predicate for the Schur-complement relaxed model-based covariance steering SDP. -/
noncomputable def ModelCovRelaxedFeasible [DecidableEq n] : Prop :=
  Sigma 0 = spec.initCov ∧ Sigma spec.horizon = spec.termCov ∧
    ∀ k < spec.horizon, (Sigma k).PosDef ∧
      (Y k - U k * (Sigma k)⁻¹ * (U k)ᵀ).PosSemidef ∧
      (ModelCovGamma sys (Sigma (k + 1)) (Sigma k) (U k) -
        (sys.B * U k) * (Sigma k)⁻¹ * (sys.B * U k)ᵀ).PosSemidef
/-- Definitional unfolding of `ModelCovRelaxedFeasible`. -/
lemma modelCovRelaxedFeasible_def [DecidableEq n] : ModelCovRelaxedFeasible sys spec Sigma U Y =
    (Sigma 0 = spec.initCov ∧ Sigma spec.horizon = spec.termCov ∧ ∀ k < spec.horizon,
      (Sigma k).PosDef ∧ (Y k - U k * (Sigma k)⁻¹ * (U k)ᵀ).PosSemidef ∧
      (ModelCovGamma sys (Sigma (k + 1)) (Sigma k) (U k) -
        (sys.B * U k) * (Sigma k)⁻¹ * (sys.B * U k)ᵀ).PosSemidef) := rfl
/-- Characterization of `ModelCovRelaxedFeasible`. -/
@[grind =] lemma modelCovRelaxedFeasible_iff [DecidableEq n] :
    ModelCovRelaxedFeasible sys spec Sigma U Y ↔ Sigma 0 = spec.initCov ∧
      Sigma spec.horizon = spec.termCov ∧ ∀ k < spec.horizon, (Sigma k).PosDef ∧
        (Y k - U k * (Sigma k)⁻¹ * (U k)ᵀ).PosSemidef ∧
        (ModelCovGamma sys (Sigma (k + 1)) (Sigma k) (U k) -
          (sys.B * U k) * (Sigma k)⁻¹ * (sys.B * U k)ᵀ).PosSemidef := Iff.rfl

/-- Feasibility predicate for the LMI-formulated relaxed model-based covariance steering SDP. -/
def ModelCovLmiFeasible : Prop :=
  Sigma 0 = spec.initCov ∧ Sigma spec.horizon = spec.termCov ∧
    ∀ k < spec.horizon, ModelCovLmi1 (Sigma k) (U k) (Y k) ∧
      ModelCovLmi2 sys (Sigma (k + 1)) (Sigma k) (U k)
/-- Definitional unfolding of `ModelCovLmiFeasible`. -/
lemma modelCovLmiFeasible_def : ModelCovLmiFeasible sys spec Sigma U Y =
    (Sigma 0 = spec.initCov ∧ Sigma spec.horizon = spec.termCov ∧ ∀ k < spec.horizon,
      ModelCovLmi1 (Sigma k) (U k) (Y k) ∧ ModelCovLmi2 sys (Sigma (k + 1)) (Sigma k) (U k)) := rfl
/-- Characterization of `ModelCovLmiFeasible`. -/
@[grind =] lemma modelCovLmiFeasible_iff : ModelCovLmiFeasible sys spec Sigma U Y ↔
    Sigma 0 = spec.initCov ∧ Sigma spec.horizon = spec.termCov ∧ ∀ k < spec.horizon,
      ModelCovLmi1 (Sigma k) (U k) (Y k) ∧ ModelCovLmi2 sys (Sigma (k + 1)) (Sigma k) (U k) :=
  Iff.rfl

/-- Objective function of the relaxed model-based covariance steering SDP:
$\bar{J}_\Sigma(\Sigma, Y) = \sum_{k=0}^{N-1} \left(\mathrm{tr}(Q_k \Sigma_k) +
\mathrm{tr}(R_k Y_k)\right)$. -/
def modelCovRelaxedCost : ℝ :=
  ∑ k ∈ Finset.range spec.horizon,
    ((spec.stateWeight k * Sigma k).trace + (spec.ctrlWeight k * Y k).trace)
/-- Definitional unfolding of `modelCovRelaxedCost`. -/
lemma modelCovRelaxedCost_def : modelCovRelaxedCost spec Sigma Y =
    ∑ k ∈ Finset.range spec.horizon,
      ((spec.stateWeight k * Sigma k).trace + (spec.ctrlWeight k * Y k).trace) := rfl

/-- Optimality predicate for the relaxed model-based covariance steering SDP. -/
noncomputable def IsModelCovRelaxedOptimal [DecidableEq n] : Prop :=
  ModelCovRelaxedFeasible sys spec Sigma U Y ∧
    ∀ Sigma' U' Y', ModelCovRelaxedFeasible sys spec Sigma' U' Y' →
      modelCovRelaxedCost spec Sigma Y ≤ modelCovRelaxedCost spec Sigma' Y'
/-- Definitional unfolding of `IsModelCovRelaxedOptimal`. -/
lemma isModelCovRelaxedOptimal_def [DecidableEq n] :
    IsModelCovRelaxedOptimal sys spec Sigma U Y = (ModelCovRelaxedFeasible sys spec Sigma U Y ∧
      ∀ Sigma' U' Y', ModelCovRelaxedFeasible sys spec Sigma' U' Y' →
        modelCovRelaxedCost spec Sigma Y ≤ modelCovRelaxedCost spec Sigma' Y') := rfl
/-- Characterization of `IsModelCovRelaxedOptimal`. -/
@[grind =] lemma isModelCovRelaxedOptimal_iff [DecidableEq n] :
    IsModelCovRelaxedOptimal sys spec Sigma U Y ↔ ModelCovRelaxedFeasible sys spec Sigma U Y ∧
      ∀ Sigma' U' Y', ModelCovRelaxedFeasible sys spec Sigma' U' Y' →
        modelCovRelaxedCost spec Sigma Y ≤ modelCovRelaxedCost spec Sigma' Y' := Iff.rfl

/-- Optimal value of the relaxed model-based covariance steering SDP. -/
noncomputable def modelCovRelaxedOptVal [DecidableEq n] : ℝ :=
  sInf { c : ℝ | ∃ Sigma U Y, ModelCovRelaxedFeasible sys spec Sigma U Y ∧
    c = modelCovRelaxedCost spec Sigma Y }
/-- Definitional unfolding of `modelCovRelaxedOptVal`. -/
lemma modelCovRelaxedOptVal_def [DecidableEq n] : modelCovRelaxedOptVal sys spec =
    sInf { c : ℝ | ∃ Sigma U Y, ModelCovRelaxedFeasible sys spec Sigma U Y ∧
      c = modelCovRelaxedCost spec Sigma Y } := rfl

end

/-- Positive definiteness $\Sigma_k \succ 0$ across $0 \le k \le N$ for
`ModelCovRelaxedFeasible`. -/
theorem ModelCovRelaxedFeasible.posDef [DecidableEq n] {sys : LtiSystem n m}
    {spec : CovarianceSteeringSpec n m} {Sigma : ℕ → Matrix n n ℝ}
    {U : ℕ → Matrix m n ℝ} {Y : ℕ → Matrix m m ℝ}
    (h : ModelCovRelaxedFeasible sys spec Sigma U Y) {k : ℕ} (hk : k ≤ spec.horizon) :
    (Sigma k).PosDef := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · exact h.2.1 ▸ spec.termCov_posDef
  · exact (h.2.2 k hk_lt).1

/-- Every feasible solution of `ModelCovRelaxedFeasible` satisfies `ModelCovLmiFeasible`. -/
theorem ModelCovRelaxedFeasible.to_lmi [DecidableEq n] {sys : LtiSystem n m}
    {spec : CovarianceSteeringSpec n m} {Sigma : ℕ → Matrix n n ℝ}
    {U : ℕ → Matrix m n ℝ} {Y : ℕ → Matrix m m ℝ}
    (h : ModelCovRelaxedFeasible sys spec Sigma U Y) : ModelCovLmiFeasible sys spec Sigma U Y := by
  refine ⟨h.1, h.2.1, fun k hk => ?_⟩
  obtain ⟨hPosk, hS1, hS2⟩ := h.2.2 k hk
  exact ⟨(modelCovLmi1_iff_schur hPosk (U k) (Y k)).mpr hS1,
    (modelCovLmi2_iff_schur sys (Sigma (k + 1)) hPosk (U k)).mpr hS2⟩

/-- Equivalence between `ModelCovRelaxedFeasible` and `ModelCovLmiFeasible` when
$\Sigma_k \succ 0$ for all $0 \le k < N$. -/
theorem modelCovRelaxedFeasible_iff_lmi_of_posDef [DecidableEq n] (sys : LtiSystem n m)
    (spec : CovarianceSteeringSpec n m) (Sigma : ℕ → Matrix n n ℝ) (U : ℕ → Matrix m n ℝ)
    (Y : ℕ → Matrix m m ℝ) (hPos : ∀ k < spec.horizon, (Sigma k).PosDef) :
    ModelCovRelaxedFeasible sys spec Sigma U Y ↔ ModelCovLmiFeasible sys spec Sigma U Y := by
  refine ⟨ModelCovRelaxedFeasible.to_lmi, fun h => ⟨h.1, h.2.1, fun k hk => ?_⟩⟩
  obtain ⟨hL1, hL2⟩ := h.2.2 k hk
  exact ⟨hPos k hk, (modelCovLmi1_iff_schur (hPos k hk) (U k) (Y k)).mp hL1,
    (modelCovLmi2_iff_schur sys (Sigma (k + 1)) (hPos k hk) (U k)).mp hL2⟩

/-- Zero-horizon evaluation of `modelCovRelaxedCost`. -/
@[simp, grind =] lemma modelCovRelaxedCost_zero_horizon (spec : CovarianceSteeringSpec n m)
    (hN : spec.horizon = 0) (Sigma : ℕ → Matrix n n ℝ) (Y : ℕ → Matrix m m ℝ) :
    modelCovRelaxedCost spec Sigma Y = 0 := by simp [modelCovRelaxedCost_def, hN]

private lemma modelCovRelaxedCost_add (spec : CovarianceSteeringSpec n m)
    (S₁ S₂ : ℕ → Matrix n n ℝ) (Y₁ Y₂ : ℕ → Matrix m m ℝ) :
    modelCovRelaxedCost spec (S₁ + S₂) (Y₁ + Y₂) =
      modelCovRelaxedCost spec S₁ Y₁ + modelCovRelaxedCost spec S₂ Y₂ := by
  simp only [modelCovRelaxedCost_def, Pi.add_apply, Matrix.mul_add, Matrix.trace_add,
    Finset.sum_add_distrib]; ring

private lemma modelCovRelaxedCost_smul (spec : CovarianceSteeringSpec n m) (a : ℝ)
    (Sigma : ℕ → Matrix n n ℝ) (Y : ℕ → Matrix m m ℝ) :
    modelCovRelaxedCost spec (a • Sigma) (a • Y) = a * modelCovRelaxedCost spec Sigma Y := by
  simp only [modelCovRelaxedCost_def, Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_; ring

/-- Convexity of `modelCovRelaxedCost` on the product space of $(\Sigma, Y)$ trajectories. -/
theorem convexOn_modelCovRelaxedCost (spec : CovarianceSteeringSpec n m) :
    ConvexOn ℝ Set.univ (fun p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix m m ℝ) =>
      modelCovRelaxedCost spec p.1 p.2) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ {_ _} _ _ _ => ?_⟩
  change modelCovRelaxedCost spec (_ • p₁.1 + _ • p₂.1) (_ • p₁.2 + _ • p₂.2) ≤
    _ * modelCovRelaxedCost spec p₁.1 p₁.2 + _ * modelCovRelaxedCost spec p₂.1 p₂.2
  rw [modelCovRelaxedCost_add, modelCovRelaxedCost_smul, modelCovRelaxedCost_smul]

/-- Nonnegativity of `modelCovRelaxedCost` along `ModelCovRelaxedFeasible`. -/
theorem modelCovRelaxedCost_nonneg_of_feasible [DecidableEq n] {sys : LtiSystem n m}
    {spec : CovarianceSteeringSpec n m} {Sigma : ℕ → Matrix n n ℝ}
    {U : ℕ → Matrix m n ℝ} {Y : ℕ → Matrix m m ℝ}
    (h : ModelCovRelaxedFeasible sys spec Sigma U Y) :
    0 ≤ modelCovRelaxedCost spec Sigma Y := by
  refine Finset.sum_nonneg fun k hk => add_nonneg ?_ ?_
  · exact trace_mul_nonneg (spec.stateWeight_posSemidef k)
      (h.posDef (Finset.mem_range.mp hk).le).posSemidef
  · obtain ⟨hPosk, hSchur, _⟩ := h.2.2 k (Finset.mem_range.mp hk)
    have hsum := hSchur.add (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc] using hPosk.inv.posSemidef.mul_mul_conjTranspose_same (U k))
    rw [← Matrix.mul_assoc, sub_add_cancel] at hsum
    exact trace_mul_nonneg (spec.ctrlWeight_posSemidef k) hsum

/-- Convexity of the LMI-formulated feasible set `ModelCovLmiFeasible`. -/
theorem convex_modelCovLmiFeasible (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m) :
    Convex ℝ { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix m n ℝ) × (ℕ → Matrix m m ℝ) |
      ModelCovLmiFeasible sys spec p.1 p.2.1 p.2.2 } := by
  rw [convex_iff_add_mem]
  rintro ⟨S₁, U₁, Y₁⟩ ⟨h1_0, h1_N, h1_s⟩ ⟨S₂, U₂, Y₂⟩ ⟨h2_0, h2_N, h2_s⟩ a b ha hb hab
  dsimp only at h1_0 h1_N h1_s h2_0 h2_N h2_s
  refine ⟨?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · change a • S₁ 0 + b • S₂ 0 = spec.initCov; rw [h1_0, h2_0, ← add_smul, hab, one_smul]
  · change a • S₁ spec.horizon + b • S₂ spec.horizon = spec.termCov
    rw [h1_N, h2_N, ← add_smul, hab, one_smul]
  · change ModelCovLmi1 (a • S₁ k + b • S₂ k) (a • U₁ k + b • U₂ k) (a • Y₁ k + b • Y₂ k)
    rw [modelCovLmi1_iff, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      fromBlocks_add, fromBlocks_smul, fromBlocks_smul]
    exact (posSemidef_smul (h1_s k hk).1 ha).add (posSemidef_smul (h2_s k hk).1 hb)
  · change ModelCovLmi2 sys (a • S₁ (k + 1) + b • S₂ (k + 1))
      (a • S₁ k + b • S₂ k) (a • U₁ k + b • U₂ k)
    rw [modelCovLmi2_iff, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, modelCovGamma_add, modelCovGamma_smul, modelCovGamma_smul,
      fromBlocks_add, fromBlocks_smul, fromBlocks_smul]
    exact (posSemidef_smul (h1_s k hk).2 ha).add (posSemidef_smul (h2_s k hk).2 hb)

/-- Convexity of the Schur-complement feasible set `ModelCovRelaxedFeasible`. -/
theorem convex_modelCovRelaxedFeasible [DecidableEq n]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m) :
    Convex ℝ { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix m n ℝ) × (ℕ → Matrix m m ℝ) |
      ModelCovRelaxedFeasible sys spec p.1 p.2.1 p.2.2 } := by
  have hPos : Convex ℝ { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix m n ℝ) × (ℕ → Matrix m m ℝ) |
      ∀ k < spec.horizon, (p.1 k).PosDef } :=
    convex_iff_add_mem.mpr fun _ hp₁ _ hp₂ _ _ ha hb hab k hk =>
      posDef_convex_combo (hp₁ k hk) (hp₂ k hk) ha hb hab
  rw [show { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix m n ℝ) × (ℕ → Matrix m m ℝ) |
      ModelCovRelaxedFeasible sys spec p.1 p.2.1 p.2.2 } =
      { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix m n ℝ) × (ℕ → Matrix m m ℝ) |
        ModelCovLmiFeasible sys spec p.1 p.2.1 p.2.2 } ∩
      { p : (ℕ → Matrix n n ℝ) × (ℕ → Matrix m n ℝ) × (ℕ → Matrix m m ℝ) |
        ∀ k < spec.horizon, (p.1 k).PosDef } by
    ext ⟨Sigma, U, Y⟩; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.to_lmi, fun k hk => h.posDef hk.le⟩, fun ⟨hl, hp⟩ =>
      (modelCovRelaxedFeasible_iff_lmi_of_posDef sys spec Sigma U Y hp).mpr hl⟩]
  exact (convex_modelCovLmiFeasible sys spec).inter hPos

/-- Relaxation soundness: every feasible pair $(\Sigma, K)$ for `Problem2bFeasible` lifts to a
feasible triple $(\Sigma, U, Y)$ for `ModelCovRelaxedFeasible` and `ModelCovLmiFeasible`
achieving the exact same objective value. -/
theorem problem2bFeasible_to_modelCovRelaxed [DecidableEq n] {sys : LtiSystem n m}
    {spec : CovarianceSteeringSpec n m} {Sigma : ℕ → Matrix n n ℝ} {K : ℕ → Matrix m n ℝ}
    (h2b : Problem2bFeasible sys spec Sigma K) :
    let U : ℕ → Matrix m n ℝ := fun k => K k * Sigma k
    let Y : ℕ → Matrix m m ℝ := fun k => U k * (Sigma k)⁻¹ * (U k)ᵀ
    ModelCovRelaxedFeasible sys spec Sigma U Y ∧ ModelCovLmiFeasible sys spec Sigma U Y ∧
      modelCovRelaxedCost spec Sigma Y = covCost spec Sigma K := by
  intro U Y
  have hU :=
    (problem2bFeasible_iff_modelCovUFeasible_of_eq sys spec Sigma K U fun _ _ => rfl).mp h2b
  have hRel : ModelCovRelaxedFeasible sys spec Sigma U Y := ⟨hU.1, hU.2.1, fun k hk => by
    obtain ⟨hPosk, hDyn⟩ := hU.2.2 k hk
    refine ⟨hPosk, by dsimp only [Y]; rw [sub_self]; exact Matrix.PosSemidef.zero, ?_⟩
    rw [modelCovGamma_def, hDyn, show sys.A * Sigma k * sys.Aᵀ + sys.B * U k * sys.Aᵀ +
        sys.A * (U k)ᵀ * sys.Bᵀ + sys.B * U k * (Sigma k)⁻¹ * (U k)ᵀ * sys.Bᵀ -
        sys.A * Sigma k * sys.Aᵀ - sys.A * (U k)ᵀ * sys.Bᵀ - sys.B * U k * sys.Aᵀ -
        (sys.B * U k) * (Sigma k)⁻¹ * (sys.B * U k)ᵀ = 0 by
      rw [Matrix.transpose_mul sys.B (U k)]; simp only [Matrix.mul_assoc]; abel]
    exact Matrix.PosSemidef.zero⟩
  refine ⟨hRel, hRel.to_lmi, ?_⟩
  rw [covCost_eq_modelCovUCost_of_eq spec Sigma K U
    (fun k hk => Problem2bFeasible.posDef h2b hk.le)
    fun _ _ => rfl, modelCovRelaxedCost_def, modelCovUCost_def]
  refine Finset.sum_congr rfl fun k _ => ?_; dsimp only [Y]; simp only [Matrix.mul_assoc]

/-- Lower bound on the optimal covariance-steering cost by the relaxed model-based SDP:
`modelCovRelaxedOptVal sys spec ≤ problem2bOptVal sys spec` whenever `Problem2bFeasible` is
nonempty. -/
theorem modelCovRelaxedOptVal_le_problem2bOptVal [DecidableEq n]
    (sys : LtiSystem n m) (spec : CovarianceSteeringSpec n m)
    (hne : ∃ Sigma K, Problem2bFeasible sys spec Sigma K) :
    modelCovRelaxedOptVal sys spec ≤ problem2bOptVal sys spec := by
  have hB : BddBelow { c : ℝ | ∃ Sigma U Y, ModelCovRelaxedFeasible sys spec Sigma U Y ∧
      c = modelCovRelaxedCost spec Sigma Y } :=
    ⟨0, by rintro c ⟨_, _, _, h, rfl⟩; exact modelCovRelaxedCost_nonneg_of_feasible h⟩
  obtain ⟨Sigma₀, K₀, h₀⟩ := hne
  rw [modelCovRelaxedOptVal_def, problem2bOptVal_def]
  refine le_csInf ⟨covCost spec Sigma₀ K₀, Sigma₀, K₀, h₀, rfl⟩ fun c ⟨Sigma, K, h2b, hc⟩ => ?_
  obtain ⟨hRel, _, hcost⟩ := problem2bFeasible_to_modelCovRelaxed h2b
  exact csInf_le hB ⟨Sigma, _, _, hRel, hc.trans hcost.symm⟩

/-- Joint optimality witness on a two-dimensional discrete-time system: `ModelCovUFeasible`,
`IsModelCovUOptimal`, `ModelCovRelaxedFeasible`, `ModelCovLmiFeasible`, and
`IsModelCovRelaxedOptimal` are jointly inhabited on a non-degenerate system with distinct
initial and terminal covariances. -/
theorem exists_modelCovOptimal_fin_two :
    ∃ (sys : LtiSystem (Fin 2) (Fin 2)) (spec : CovarianceSteeringSpec (Fin 2) (Fin 2))
      (Sigma : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (U_exact U_rel Y_rel : ℕ → Matrix (Fin 2) (Fin 2) ℝ),
      ModelCovUFeasible sys spec Sigma U_exact ∧
        IsModelCovUOptimal sys spec Sigma U_exact ∧
        ModelCovRelaxedFeasible sys spec Sigma U_rel Y_rel ∧
        ModelCovLmiFeasible sys spec Sigma U_rel Y_rel ∧
        IsModelCovRelaxedOptimal sys spec Sigma U_rel Y_rel := by
  let sys : LtiSystem (Fin 2) (Fin 2) := ⟨1, 1⟩
  let μf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let Sigmaf : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  have hSigmaf : Sigmaf.PosDef := Matrix.PosDef.diagonal fun i => by fin_cases i <;> norm_num
  let spec : CovarianceSteeringSpec (Fin 2) (Fin 2) :=
    { horizon := 1, initMean := 0, initCov := 1, initCov_posDef := Matrix.PosDef.one,
      termMean := μf, termCov := Sigmaf, termCov_posDef := hSigmaf,
      stateWeight := fun _ => 1, stateWeight_posSemidef := fun _ => Matrix.PosSemidef.one,
      ctrlWeight := fun _ => 1, ctrlWeight_posDef := fun _ => Matrix.PosDef.one }
  let Sigma : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k => if k = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else Sigmaf
  let U_exact : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => Matrix.diagonal ![1, 2] - 1
  have hUFeas : ModelCovUFeasible sys spec Sigma U_exact := by
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    refine ⟨by simpa [Sigma] using Matrix.PosDef.one, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sys, Sigma, U_exact, Sigmaf, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hUOpt : IsModelCovUOptimal sys spec Sigma U_exact := by
    refine ⟨hUFeas, fun Sigma' U' h' => ?_⟩
    have hcost_exact : modelCovUCost spec Sigma U_exact = 3 := by
      rw [modelCovUCost_def, show spec.horizon = 1 from rfl, Finset.sum_range_one]
      simp [spec, Sigma, U_exact, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
        Matrix.mul_apply]
      norm_num
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1 + U' 0
    have hMMT : M * Mᵀ = Sigmaf := by
      have h1' := (h'.2.2 0 (by simp [spec])).2
      rw [h'.1] at h1'
      have h1'' : M * Mᵀ = Sigma' 1 := by
        calc
          M * Mᵀ = (1 + U' 0) * (1 + U' 0)ᵀ := rfl
          _ = 1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᵀ + 1 * U' 0 * 1ᵀ +
              1 * (U' 0)ᵀ * 1ᵀ +
              1 * U' 0 * (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * (U' 0)ᵀ * 1ᵀ := by
            simp only [inv_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
              Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add]
            abel
          _ = Sigma' 1 := by simpa [sys, spec] using h1'.symm
      exact h1''.trans h'.2.1
    have h00 : M 0 0 * M 0 0 + M 0 1 * M 0 1 = 1 := by
      have h := congrFun (congrFun hMMT 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Sigmaf] using h
    have h11 : M 1 0 * M 1 0 + M 1 1 * M 1 1 = 4 := by
      have h := congrFun (congrFun hMMT 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Sigmaf] using h
    have hU0 : U' 0 = M - 1 := by simp [M]
    have hcost' : modelCovUCost spec Sigma' U' =
        2 + ((M 0 0 - 1) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1 - 1) ^ 2) := by
      rw [modelCovUCost_def, show spec.horizon = 1 from rfl, Finset.sum_range_one, h'.1, hU0]
      simp only [spec, inv_one, Matrix.one_mul, Matrix.trace, Matrix.diag,
        Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.one_apply]
      norm_num
      ring
    rw [hcost_exact, hcost']
    nlinarith [sq_nonneg (M 0 0 - 1), sq_nonneg (M 0 1), sq_nonneg (M 1 0),
      sq_nonneg (M 1 1 - 2)]
  have hRelFeas : ModelCovRelaxedFeasible sys spec Sigma 0 0 := by
    refine ⟨rfl, rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    refine ⟨by simpa [Sigma] using Matrix.PosDef.one, ?_, ?_⟩
    · simp only [Pi.zero_apply, Matrix.zero_mul, sub_zero]
      exact Matrix.PosSemidef.zero
    · have hGamma : ModelCovGamma sys (Sigma 1) (Sigma 0) 0 = Matrix.diagonal ![0, 3] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [ModelCovGamma, sys, Sigma, Sigmaf]
        norm_num
      simp only [Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul, sub_zero, hGamma]
      exact Matrix.PosSemidef.diagonal fun i => by fin_cases i <;> norm_num
  have hLmi : ModelCovLmiFeasible sys spec Sigma 0 0 := hRelFeas.to_lmi
  have hRelOpt : IsModelCovRelaxedOptimal sys spec Sigma 0 0 := by
    refine ⟨hRelFeas, fun Sigma' U' Y' h' => ?_⟩
    have hcost0 : modelCovRelaxedCost spec Sigma 0 = 2 := by
      rw [modelCovRelaxedCost_def, show spec.horizon = 1 from rfl, Finset.sum_range_one]
      simp [spec, Sigma, Matrix.trace, Matrix.diag]
    obtain ⟨hPos0, hSchur1, _⟩ := h'.2.2 0 (by simp [spec])
    have hY0 : (Y' 0).PosSemidef := by
      have hsum := hSchur1.add (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.mul_assoc] using hPos0.inv.posSemidef.mul_mul_conjTranspose_same (U' 0))
      rwa [← Matrix.mul_assoc, sub_add_cancel] at hsum
    have hcost' : modelCovRelaxedCost spec Sigma' Y' = 2 + (Y' 0).trace := by
      rw [modelCovRelaxedCost_def, show spec.horizon = 1 from rfl, Finset.sum_range_one, h'.1]
      simp [spec, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [hcost0, hcost']
    linarith [hY0.trace_nonneg]
  exact ⟨sys, spec, Sigma, U_exact, 0, 0, hUOpt.1, hUOpt, hRelFeas, hLmi, hRelOpt⟩

end ModelBasedCovarianceSteering

end Papers.arxiv_2303_17675
