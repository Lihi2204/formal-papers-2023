module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Srivathsan Amruth, Xin Yee Lam, "A Foray
   into Parallel Optimisation Algorithms for High Dimension Low Sample Space Generalized
   Distance Weighted Discrimination problems", arXiv:2305.12019,
   https://arxiv.org/abs/2305.12019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12019.SgsAdmmAlgorithm
public import PaperLib.Optimization.ADMM.SgsAdmm

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Hilbert-Space Operator Realization and Monotonicity Estimates for Inexact sGS-ADMM

This module bridges the finite-dimensional matrix–vector formulation of Algorithm 1 in
`Papers.arxiv_2305_12019.SgsAdmmAlgorithm` (`\eqref{eq-gen}`, lines 686–853 of
`arXiv:2305.12019`) with the Hilbert-space symmetric Gauss–Seidel (sGS) proximal operator
framework `Optimization.sgsProxOp` from `PaperLib.Optimization.ADMM.SgsAdmm`:

1. **Block Linear Operators (`AlgoX₁`, `AlgoX₂`, `AlgoY`)**: continuous linear maps `algoOpA₁`,
   `algoOpA₂`, `algoOpM₁`, `algoJointA`, and `algoBlockM` realizing `A₁^*`, `A₂^*`, `M₁`, `A^*`,
   and `M`.
2. **Coercivity and Linear-System Residual Bridge**: `algoOpQ₁₁_isSPD`,
   `algoJointA_add_S_coercive`, and `linsys_inner_eq`.
3. **Subproblem Monotonicity & Inexact sGS Perturbation Identity**: `dwd_step2_mono`,
   `dwd_step2_consec_mono`, `sgs_pert_exists`, `barrier_grad_mono`, `rpow_neg_sub_le`, and
   `selfAdjoint_psd_op_norm_sq`.

## Main declarations

* `AlgoX₁`, `AlgoX₂`, `AlgoY`, `algoOpA₁`, `algoOpA₂`, `algoOpM₁`, `algoJointA`, `algoBlockM`.
* `algoOpM₁_sa_psd`, `algoOpQ₁₁_isSPD`, `algoJointA_add_S_coercive`, `linsys_inner_eq`.
* `dwd_step2_mono`, `dwd_step2_consec_mono`, `sgs_pert_exists`.
* `barrier_grad_mono`, `rpow_neg_sub_le`, `selfAdjoint_psd_op_norm_sq`.

## Source correspondence

Read against `HDLSS_DWD.tex` (`arXiv:2305.12019`, Section 3.1,
lines 808–853, and Chen–Sun–Toh `[CST]`).
-/

public section

namespace Papers.arxiv_2305_12019

open Finset Matrix Real Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-- First primal block Hilbert space `X₁ = ℝ^d × ℝ` equipped with the `ℓ²` product norm. -/
abbrev AlgoX₁ (d : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)

/-- Second primal block Hilbert space `X₂ = ℝ^n`. -/
abbrev AlgoX₂ (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Coupling constraint Hilbert space `Y = ℝ^n × ℝ^d` equipped with the `ℓ²` product norm. -/
abbrev AlgoY (d n : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))

/-- First block coupling operator `A₁^* (w, β) = (Zᵀ w + β y, μ w) : X₁ →L[ℝ] Y`. -/
def algoOpA₁ {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) (μ : ℝ) :
    AlgoX₁ d →L[ℝ] AlgoY d n :=
  { toFun := fun x₁ ↦
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ (Zᵀ *ᵥ x₁.fst.ofLp) i + x₁.snd * y i), μ • x₁.fst)
    map_add' := fun a b ↦ by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · apply WithLp.ofLp_injective 2; ext i; simp [Matrix.mulVec_add]; ring
      · simp [smul_add]
    map_smul' := fun c a ↦ by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · apply WithLp.ofLp_injective 2; ext i; simp [Matrix.mulVec_smul]; ring
      · simp [smul_comm c μ]
    cont := by fun_prop }

/-- Second block coupling operator `A₂^* r = (-r, 0) : X₂ →L[ℝ] Y`. -/
def algoOpA₂ (d n : ℕ) : AlgoX₂ n →L[ℝ] AlgoY d n :=
  { toFun := fun r ↦ WithLp.toLp 2 (-r, 0)
    map_add' := fun a b ↦ by apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp [add_comm]
    map_smul' := fun c a ↦ by apply WithLp.ofLp_injective 2; apply Prod.ext <;> simp
    cont := by fun_prop }

/-- Proximal quadratic operator `M₁ (w, β) = (σ T w, 0) : X₁ →L[ℝ] X₁`. -/
def algoOpM₁ {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    AlgoX₁ d →L[ℝ] AlgoX₁ d :=
  { toFun := fun x₁ ↦ WithLp.toLp 2 (σ • WithLp.toLp 2 (T *ᵥ x₁.fst.ofLp), 0)
    map_add' := fun a b ↦ by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · apply WithLp.ofLp_injective 2; ext j; simp [Matrix.mulVec_add]
      · simp
    map_smul' := fun c a ↦ by
      apply WithLp.ofLp_injective 2; apply Prod.ext
      · apply WithLp.ofLp_injective 2; ext j; simp [Matrix.mulVec_smul]; ring
      · simp
    cont := by fun_prop }

/-- Joint primal coupling operator `A^* (x₁, x₂) = A₁^* x₁ + A₂^* x₂ : X₁ × X₂ →L[ℝ] Y`. -/
def algoJointA {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ) (μ : ℝ) :
    WithLp 2 (AlgoX₁ d × AlgoX₂ n) →L[ℝ] AlgoY d n :=
  { toFun := fun x ↦ algoOpA₁ Z y μ x.fst + algoOpA₂ d n x.snd
    map_add' := fun a b ↦ by
      have h1 : (a + b).fst = a.fst + b.fst := rfl
      have h2 : (a + b).snd = a.snd + b.snd := rfl
      rw [h1, h2, map_add, map_add]; abel
    map_smul' := fun c a ↦ by
      have h1 : (c • a).fst = c • a.fst := rfl
      have h2 : (c • a).snd = c • a.snd := rfl
      rw [h1, h2, map_smul, map_smul, RingHom.id_apply, smul_add]
    cont := by fun_prop }

/-- Block proximal operator `M = diag(M₁, 0) : X₁ × X₂ →L[ℝ] X₁ × X₂`. -/
def algoBlockM {d n : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    WithLp 2 (AlgoX₁ d × AlgoX₂ n) →L[ℝ] WithLp 2 (AlgoX₁ d × AlgoX₂ n) :=
  Optimization.blockOp (algoOpM₁ T σ) 0 0 0

@[simp] theorem algoOpA₁_apply {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (μ : ℝ) (x₁ : AlgoX₁ d) :
    algoOpA₁ Z y μ x₁ =
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ (Zᵀ *ᵥ x₁.fst.ofLp) i + x₁.snd * y i), μ • x₁.fst) := by
  rfl

@[simp] theorem algoOpA₂_apply (d n : ℕ) (r : AlgoX₂ n) :
    algoOpA₂ d n r = WithLp.toLp 2 (-r, 0) := by
  rfl

@[simp] theorem algoOpM₁_apply {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x₁ : AlgoX₁ d) :
    algoOpM₁ T σ x₁ = WithLp.toLp 2 (σ • WithLp.toLp 2 (T *ᵥ x₁.fst.ofLp), 0) := by
  rfl

@[simp] theorem algoJointA_apply {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (μ : ℝ) (x : WithLp 2 (AlgoX₁ d × AlgoX₂ n)) :
    algoJointA Z y μ x = algoOpA₁ Z y μ x.fst + algoOpA₂ d n x.snd := by
  rfl

@[simp] theorem algoBlockM_apply {d n : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x : WithLp 2 (AlgoX₁ d × AlgoX₂ n)) :
    algoBlockM T σ x = WithLp.toLp 2 (algoOpM₁ T σ x.fst, 0) := by
  simp [algoBlockM, Optimization.blockOp_def]

private lemma dotProduct_mulVec_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma posSemidef_dotProduct_nonneg {d : ℕ} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : T.PosSemidef) (v : Fin d → ℝ) :
    0 ≤ v ⬝ᵥ (T *ᵥ v) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hT
  simpa using hT.2 v

private lemma dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hle := Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
  exact mul_self_eq_zero.mp (le_antisymm (h ▸ hle) (mul_self_nonneg _))

private lemma sum_sq_toLp_fin {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : Fin n, v i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- `algoOpM₁ T σ` is self-adjoint and positive semidefinite when `T.PosSemidef` and `0 ≤ σ`. -/
theorem algoOpM₁_sa_psd {d : ℕ} {T : Matrix (Fin d) (Fin d) ℝ} (hT : T.PosSemidef)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    IsSelfAdjoint (algoOpM₁ T σ) ∧ ∀ x₁ : AlgoX₁ d, 0 ≤ ⟪x₁, algoOpM₁ T σ x₁⟫ := by
  have hip : ∀ a b : AlgoX₁ d, ⟪a, algoOpM₁ T σ b⟫ = σ * (a.fst.ofLp ⬝ᵥ (T *ᵥ b.fst.ofLp)) := by
    intro a b
    rw [algoOpM₁_apply, WithLp.prod_inner_apply]
    simp only [inner_zero_right, add_zero, real_inner_smul_right]
    rw [PiLp.inner_apply]
    simp only [dotProduct, RCLike.inner_apply, conj_trivial]
    exact congrArg (σ * ·) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun a b ↦ ?_, fun x₁ ↦ ?_⟩
  · change ⟪algoOpM₁ T σ a, b⟫ = ⟪a, algoOpM₁ T σ b⟫
    have hTsymm : Tᵀ = T := by simpa using hT.isHermitian.eq
    rw [real_inner_comm, hip, hip, dotProduct_mulVec_symm T, hTsymm, dotProduct_comm]
  · rw [hip]; exact mul_nonneg hσ (posSemidef_dotProduct_nonneg hT _)

/-- `Q₁₁ = M₁ + σ A₁ A₁^*` is symmetric positive definite when `T.PosSemidef`, `y ≠ 0`, `μ ≠ 0`,
and `0 < σ`. -/
theorem algoOpQ₁₁_isSPD {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T.PosSemidef)
    {y : Fin n → ℝ} (hy : y ≠ 0) {μ σ : ℝ} (hμ : μ ≠ 0) (hσ : 0 < σ) :
    Optimization.IsSPD
      (algoOpM₁ T σ + σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₁ Z y μ))) := by
  obtain ⟨hM_sa, hM_psd⟩ := algoOpM₁_sa_psd hT hσ.le
  have hAtA_sa : IsSelfAdjoint (σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₁ Z y μ))) :=
    IsSelfAdjoint.smul (rfl : star σ = σ)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ by
        change ⟪((algoOpA₁ Z y μ).adjoint.comp (algoOpA₁ Z y μ)) u, v⟫ =
          ⟪u, ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₁ Z y μ)) v⟫
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm])
  refine ⟨hM_sa.add hAtA_sa, fun x₁ hx₁ ↦ ?_⟩
  have hQ_ip : ⟪x₁, (algoOpM₁ T σ + σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₁ Z y μ))) x₁⟫ =
      ⟪x₁, algoOpM₁ T σ x₁⟫ + σ * ‖algoOpA₁ Z y μ x₁‖ ^ 2 := by
    rw [add_apply, smul_apply, inner_add_right, real_inner_smul_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  rw [hQ_ip]
  have h1 := hM_psd x₁
  have h2 : 0 ≤ σ * ‖algoOpA₁ Z y μ x₁‖ ^ 2 := by positivity
  refine lt_of_le_of_ne (by linarith) (fun heq ↦ hx₁ ?_)
  have hA0 : algoOpA₁ Z y μ x₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by linarith)).resolve_left hσ.ne'))
  have hw0 : x₁.fst = 0 := by
    have h2 := congr_arg (fun u : AlgoY d n ↦ u.snd) hA0
    have hz : (0 : AlgoY d n).snd = 0 := rfl
    rw [algoOpA₁_apply, WithLp.toLp_snd, hz, smul_eq_zero] at h2
    exact h2.resolve_left hμ
  have hβ0 : x₁.snd = 0 := by
    have h1' := congr_arg (fun u : AlgoY d n ↦ u.fst) hA0
    have hz : (0 : AlgoY d n).fst = 0 := rfl
    rw [algoOpA₁_apply, WithLp.toLp_fst, hz, hw0] at h1'
    by_contra hβ
    refine hy (funext fun i ↦ ?_)
    have hi := congr_fun (congr_arg WithLp.ofLp h1') i
    simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, Pi.zero_apply, zero_add,
      mul_eq_zero] at hi
    exact hi.resolve_left hβ
  apply WithLp.ofLp_injective 2; exact Prod.ext hw0 hβ0

/-- Coercivity of `σ A A^* + S` on `X₁ × X₂` (`M + S ≻ 0` in CST Proposition 4.2). -/
theorem algoJointA_add_S_coercive {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : T.PosSemidef)
    {y : Fin n → ℝ} (hy : y ≠ 0) {μ σ : ℝ} (hμ : μ ≠ 0) (hσ : 0 < σ) :
    ∃ cPos : ℝ, 0 < cPos ∧ ∀ x : WithLp 2 (AlgoX₁ d × AlgoX₂ n),
      cPos * ‖x‖ ^ 2 ≤
        σ * ‖algoJointA Z y μ x‖ ^ 2 +
          ⟪x, Optimization.sgsProxOp
            (algoOpM₁ T σ + σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₁ Z y μ)))
            (σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₂ d n))) x⟫ := by
  set Q₁₁ := algoOpM₁ T σ + σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₁ Z y μ))
  set Q₁₂ := σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₂ d n))
  set S := Optimization.sgsProxOp Q₁₁ Q₁₂
  set A := algoJointA Z y μ
  have hQ₁₁ := algoOpQ₁₁_isSPD Z hT hy hμ hσ
  have hS_sa := Optimization.isSelfAdjoint_sgsProxOp hQ₁₁ Q₁₂
  have hS_psd := Optimization.inner_sgsProxOp_nonneg hQ₁₁ Q₁₂
  have hAtA_sa : IsSelfAdjoint (σ • (A.adjoint.comp A)) :=
    IsSelfAdjoint.smul (rfl : star σ = σ)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ by
        change ⟪(A.adjoint.comp A) u, v⟫ = ⟪u, (A.adjoint.comp A) v⟫
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm])
  set P := σ • (A.adjoint.comp A) + S
  have hP_ip : ∀ x, ⟪x, P x⟫ = σ * ‖A x‖ ^ 2 + ⟪x, S x⟫ := fun x ↦ by
    rw [add_apply, smul_apply, inner_add_right, real_inner_smul_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  have hP_spd : Optimization.IsSPD P := by
    refine ⟨hAtA_sa.add hS_sa, fun x hx ↦ ?_⟩
    rw [hP_ip]
    have h1 : 0 ≤ σ * ‖A x‖ ^ 2 := by positivity
    have h2 := hS_psd x
    refine lt_of_le_of_ne (by linarith) (fun heq ↦ hx ?_)
    have hAx0 : A x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith)).resolve_left hσ.ne'))
    have hSx0 : ⟪x, S x⟫ = 0 := by linarith
    have hw0 : x.fst.fst = 0 := by
      have h2 := congr_arg (fun u : AlgoY d n ↦ u.snd) hAx0
      have hz : (0 : AlgoY d n).snd = 0 := rfl
      have hadd : (algoOpA₁ Z y μ x.fst + algoOpA₂ d n x.snd).snd =
          (algoOpA₁ Z y μ x.fst).snd + (algoOpA₂ d n x.snd).snd := rfl
      rw [algoJointA_apply, hadd, algoOpA₁_apply, algoOpA₂_apply, WithLp.toLp_snd,
        WithLp.toLp_snd, hz] at h2
      change μ • x.fst.fst + 0 = 0 at h2
      rw [add_zero, smul_eq_zero] at h2
      exact h2.resolve_left hμ
    have hr_eq : x.snd = x.fst.snd • WithLp.toLp 2 y := by
      have h1 := congr_arg (fun u : AlgoY d n ↦ u.fst) hAx0
      have hz : (0 : AlgoY d n).fst = 0 := rfl
      have hadd : (algoOpA₁ Z y μ x.fst + algoOpA₂ d n x.snd).fst =
          (algoOpA₁ Z y μ x.fst).fst + (algoOpA₂ d n x.snd).fst := rfl
      have hw0' : x.fst.ofLp.1 = 0 := hw0
      rw [algoJointA_apply, hadd, algoOpA₁_apply, algoOpA₂_apply, WithLp.toLp_fst,
        WithLp.toLp_fst, hz, hw0'] at h1
      apply WithLp.ofLp_injective 2; ext i
      have hi := congr_fun (congr_arg WithLp.ofLp h1) i
      simp only [WithLp.toLp_fst, WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_zero,
        WithLp.ofLp_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Matrix.mulVec_zero,
        Pi.zero_apply, zero_add, smul_eq_mul] at hi ⊢
      linarith
    have hQ12_zero : Q₁₂ x.snd = 0 := by
      rw [Optimization.inner_sgsProxOp_eq] at hSx0
      by_contra h0
      have hpos := (Optimization.isSPD_spdInv hQ₁₁).2 _ h0
      change 0 < ⟪Q₁₂ x.ofLp.2, (Optimization.spdInv Q₁₁) (Q₁₂ x.ofLp.2)⟫ at hpos
      linarith
    have hβ0 : x.fst.snd = 0 := by
      let eβ : AlgoX₁ d := WithLp.toLp 2 (0, 1)
      have hip := congr_arg (fun v : AlgoX₁ d ↦ ⟪eβ, v⟫) hQ12_zero
      rw [inner_zero_right] at hip
      dsimp only [Q₁₂] at hip
      rw [smul_apply, real_inner_smul_right, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right] at hip
      have heβ_ip : ⟪algoOpA₁ Z y μ eβ, algoOpA₂ d n x.snd⟫ = -(x.fst.snd * (y ⬝ᵥ y)) := by
        rw [algoOpA₁_apply, algoOpA₂_apply, WithLp.prod_inner_apply]
        simp only [eβ, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_zero, Matrix.mulVec_zero,
          Pi.zero_apply, one_mul, zero_add, smul_zero, inner_zero_right, add_zero, hr_eq]
        rw [PiLp.inner_apply]
        simp only [WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, dotProduct, Finset.mul_sum,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heβ_ip, mul_neg, neg_eq_zero, mul_eq_zero, mul_eq_zero] at hip
      rcases hip with hσ0 | hβ | hyy
      · exact (hσ.ne' hσ0).elim
      · exact hβ
      · exact (hy ((dotProduct_self_eq_zero_iff y).mp hyy)).elim
    have hr0 : x.ofLp.2 = 0 := by
      change x.snd = 0
      rw [hr_eq, hβ0, zero_smul]
    apply WithLp.ofLp_injective 2
    exact Prod.ext (WithLp.ofLp_injective 2 (Prod.ext hw0 hβ0)) hr0
  obtain ⟨cPos, hcPos, hcoerc⟩ := hP_spd.exists_coercive
  exact ⟨cPos, hcPos, fun x ↦ by linarith [hcoerc x, hP_ip x]⟩

/-- Inner-product identity relating the `X₁` block stationarity residual to the matrix residual
`A [w; β] - h̄^k`. -/
theorem linsys_inner_eq {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (T : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ) {μ σ : ℝ} (hσ : σ ≠ 0)
    (r ξ α : Fin n → ℝ) (wk uk ρk w : EuclideanSpace ℝ (Fin d)) (β : ℝ) (v₁ : AlgoX₁ d) :
    let Q₁₁ := algoOpM₁ T σ + σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₁ Z y μ))
    let Q₁₂ := σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₂ d n))
    let b₁ := algoOpM₁ T σ (WithLp.toLp 2 (wk, 0)) +
      (algoOpA₁ Z y μ).adjoint
        (WithLp.toLp 2 (WithLp.toLp 2 α, ρk) +
          σ • WithLp.toLp 2 (-WithLp.toLp 2 ξ, μ • uk))
    ⟪v₁, Q₁₁ (WithLp.toLp 2 (w, β)) + Q₁₂ (WithLp.toLp 2 r) - b₁⟫ =
      σ * (linsysVec v₁.fst v₁.snd ⬝ᵥ
        (algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec w β -
          linsysRhs Z (μ • 1) T y σ r ξ α wk uk ρk)) := by
  dsimp only
  let x₁ : AlgoX₁ d := WithLp.toLp 2 (w, β)
  let x₂ : AlgoX₂ n := WithLp.toLp 2 r
  let z : AlgoY d n := WithLp.toLp 2 (WithLp.toLp 2 α, ρk)
  let yk : AlgoY d n := WithLp.toLp 2 (-WithLp.toLp 2 ξ, μ • uk)
  have hQ₁₁ : ⟪v₁, (algoOpM₁ T σ + σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₁ Z y μ))) x₁⟫ =
      ⟪v₁, algoOpM₁ T σ x₁⟫ + σ * ⟪algoOpA₁ Z y μ v₁, algoOpA₁ Z y μ x₁⟫ := by
    rw [add_apply, smul_apply, inner_add_right, real_inner_smul_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have hQ₁₂ : ⟪v₁, (σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₂ d n))) x₂⟫ =
      σ * ⟪algoOpA₁ Z y μ v₁, algoOpA₂ d n x₂⟫ := by
    rw [smul_apply, real_inner_smul_right, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  have hb₁ : ⟪v₁, algoOpM₁ T σ (WithLp.toLp 2 (wk, 0)) + (algoOpA₁ Z y μ).adjoint (z + σ • yk)⟫ =
      ⟪v₁, algoOpM₁ T σ (WithLp.toLp 2 (wk, 0))⟫ + ⟪algoOpA₁ Z y μ v₁, z + σ • yk⟫ := by
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  rw [inner_sub_right, inner_add_right, hQ₁₁, hQ₁₂, hb₁]
  have hT_ip : ⟪v₁, algoOpM₁ T σ x₁⟫ - ⟪v₁, algoOpM₁ T σ (WithLp.toLp 2 (wk, 0))⟫ =
      σ * (v₁.fst.ofLp ⬝ᵥ (T *ᵥ w.ofLp - T *ᵥ wk.ofLp)) := by
    rw [algoOpM₁_apply, algoOpM₁_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [x₁, WithLp.toLp_fst, inner_zero_right, add_zero, real_inner_smul_right]
    rw [PiLp.inner_apply, PiLp.inner_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    simp only [dotProduct, RCLike.inner_apply, conj_trivial, Pi.sub_apply, WithLp.fst]
    exact congrArg (σ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hA_ip : σ * ⟪algoOpA₁ Z y μ v₁, algoOpA₁ Z y μ x₁⟫ +
      σ * ⟪algoOpA₁ Z y μ v₁, algoOpA₂ d n x₂⟫ - ⟪algoOpA₁ Z y μ v₁, z + σ • yk⟫ =
      σ * (⟪algoOpA₁ Z y μ v₁, algoOpA₁ Z y μ x₁ + algoOpA₂ d n x₂ - σ⁻¹ • z - yk⟫) := by
    rw [← mul_add, ← inner_add_right, ← smul_inv_smul₀ hσ z, ← smul_add,
      real_inner_smul_right, ← mul_sub, ← inner_sub_right]
    congr 2
    rw [smul_inv_smul₀ hσ, sub_sub]
  have hres_ip : ⟪algoOpA₁ Z y μ v₁, algoOpA₁ Z y μ x₁ + algoOpA₂ d n x₂ - σ⁻¹ • z - yk⟫ =
      ((fun i ↦ (Zᵀ *ᵥ v₁.fst.ofLp) i + v₁.snd * y i) ⬝ᵥ
        (fun i ↦ (Zᵀ *ᵥ w.ofLp) i + β * y i - r i - σ⁻¹ * α i + ξ i)) +
      (μ • v₁.fst.ofLp) ⬝ᵥ (μ • w.ofLp - (σ⁻¹ • ρk).ofLp - μ • uk.ofLp) := by
    rw [algoOpA₁_apply, algoOpA₁_apply, algoOpA₂_apply, WithLp.prod_inner_apply]
    simp only [z, yk, x₁, x₂, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_add,
      WithLp.ofLp_sub, WithLp.ofLp_smul,
      Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Prod.snd_add, Prod.snd_sub, Prod.smul_snd]
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_neg,
      WithLp.ofLp_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
      Pi.zero_apply, smul_eq_mul, dotProduct, RCLike.inner_apply, conj_trivial]
    congr 1
    · refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinl : ∀ j : Fin d,
      (algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec w β) (Sum.inl j) =
        ((Z * Zᵀ + (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ 2 + T) *ᵥ w.ofLp) j +
          β * (Z *ᵥ y) j := by
    intro j
    rw [algoLinsysMatrix_def]
    simp [linsysVec_inl, linsysVec_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; ring
  have hinr : (algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec w β) (Sum.inr ()) =
      ((Z *ᵥ y) ⬝ᵥ w.ofLp) + (y ⬝ᵥ y) * β := by
    rw [algoLinsysMatrix_def]
    simp [linsysVec_inl, linsysVec_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hrhs_dot : linsysVec v₁.fst v₁.snd ⬝ᵥ
      (algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec w β -
        linsysRhs Z (μ • 1) T y σ r ξ α wk uk ρk) =
      (v₁.fst.ofLp ⬝ᵥ (T *ᵥ w.ofLp - T *ᵥ wk.ofLp)) +
      ((fun i ↦ (Zᵀ *ᵥ v₁.fst.ofLp) i + v₁.snd * y i) ⬝ᵥ
        (fun i ↦ (Zᵀ *ᵥ w.ofLp) i + β * y i - r i - σ⁻¹ * α i + ξ i)) +
      (μ • v₁.fst.ofLp) ⬝ᵥ (μ • w.ofLp - (σ⁻¹ • ρk).ofLp - μ • uk.ofLp) := by
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [Fintype.univ_punit, Finset.sum_singleton, Pi.sub_apply, linsysVec_inl,
      linsysVec_inr]
    have hD2 : ∀ u : EuclideanSpace ℝ (Fin d),
        ((μ • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ 2) *ᵥ u.ofLp = (μ ^ 2) • u.ofLp := fun u ↦ by
      rw [sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← sq,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have hZ_dot : ((fun i ↦ (Zᵀ *ᵥ v₁.fst.ofLp) i + v₁.snd * y i) ⬝ᵥ
        (fun i ↦ (Zᵀ *ᵥ w.ofLp) i + β * y i - r i - σ⁻¹ * α i + ξ i)) =
        (v₁.fst.ofLp ⬝ᵥ ((Z * Zᵀ) *ᵥ w.ofLp + β • (Z *ᵥ y) +
          Z *ᵥ (fun i ↦ ξ i - r i - σ⁻¹ * α i))) +
        v₁.snd * (((Z *ᵥ y) ⬝ᵥ w.ofLp) + (y ⬝ᵥ y) * β +
          (y ⬝ᵥ (fun i ↦ ξ i - r i - σ⁻¹ * α i))) := by
      set rhs_i : Fin n → ℝ := fun i ↦ (Zᵀ *ᵥ w.ofLp) i + β * y i - r i - σ⁻¹ * α i + ξ i
      have hrhs_eq : rhs_i = Zᵀ *ᵥ w.ofLp + β • y + (fun i ↦ ξ i - r i - σ⁻¹ * α i) := by
        ext i; simp [rhs_i]; ring
      change ((Zᵀ *ᵥ v₁.fst.ofLp) + v₁.snd • y) ⬝ᵥ rhs_i = _
      rw [hrhs_eq, add_dotProduct, smul_dotProduct, smul_eq_mul,
        dotProduct_comm (Zᵀ *ᵥ v₁.fst.ofLp) _,
        dotProduct_mulVec_symm Zᵀ _ v₁.fst.ofLp,
        dotProduct_comm _ v₁.fst.ofLp,
        Matrix.transpose_transpose, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec, dotProduct_add, dotProduct_add,
        dotProduct_smul, smul_eq_mul,
        dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_mulVec_symm Zᵀ y w.ofLp, Matrix.transpose_transpose]
      ring
    have hμ_dot : (μ • v₁.fst.ofLp) ⬝ᵥ (μ • w.ofLp - (σ⁻¹ • ρk).ofLp - μ • uk.ofLp) =
        v₁.fst.ofLp ⬝ᵥ ((μ ^ 2) • w.ofLp - (μ ^ 2) • uk.ofLp -
          (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ (σ⁻¹ • ρk).ofLp) := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hZ_dot, hμ_dot]
    change (v₁.fst.ofLp ⬝ᵥ fun j ↦ (algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec w β) (Sum.inl j) -
        linsysRhs Z (μ • 1) T y σ r ξ α wk uk ρk (Sum.inl j)) +
      v₁.snd * ((algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec w β) (Sum.inr ()) -
        linsysRhs Z (μ • 1) T y σ r ξ α wk uk ρk (Sum.inr ())) = _
    have htop : (fun j ↦ (algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec w β) (Sum.inl j) -
        linsysRhs Z (μ • 1) T y σ r ξ α wk uk ρk (Sum.inl j)) =
        (T *ᵥ w.ofLp - T *ᵥ wk.ofLp) +
        ((Z * Zᵀ) *ᵥ w.ofLp + β • (Z *ᵥ y) + Z *ᵥ (fun i ↦ ξ i - r i - σ⁻¹ * α i)) +
        ((μ ^ 2) • w.ofLp - (μ ^ 2) • uk.ofLp -
          (μ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ (σ⁻¹ • ρk).ofLp) := by
      ext j; rw [hinl j, linsysRhs_def]
      simp only [Sum.elim_inl, hD2, Pi.add_apply, Pi.sub_apply, Matrix.add_mulVec,
        Pi.neg_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; ring
    rw [htop, hinr, linsysRhs_def]
    simp only [Sum.elim_inr, dotProduct_add]; ring
  have hsplit_lhs :
      (⟪v₁, algoOpM₁ T σ x₁⟫ + σ * ⟪algoOpA₁ Z y μ v₁, algoOpA₁ Z y μ x₁⟫ +
        σ * ⟪algoOpA₁ Z y μ v₁, algoOpA₂ d n x₂⟫) -
      (⟪v₁, algoOpM₁ T σ (WithLp.toLp 2 (wk, 0))⟫ + ⟪algoOpA₁ Z y μ v₁, z + σ • yk⟫) =
      (⟪v₁, algoOpM₁ T σ x₁⟫ - ⟪v₁, algoOpM₁ T σ (WithLp.toLp 2 (wk, 0))⟫) +
      (σ * ⟪algoOpA₁ Z y μ v₁, algoOpA₁ Z y μ x₁⟫ +
        σ * ⟪algoOpA₁ Z y μ v₁, algoOpA₂ d n x₂⟫ - ⟪algoOpA₁ Z y μ v₁, z + σ • yk⟫) := by ring
  have hfn : (fun i ↦ (Zᵀ *ᵥ w.ofLp) i + β * y i - r i - σ⁻¹ * α i + ξ i) =
      (fun i ↦ -(σ⁻¹ * α i) + (Zᵀ *ᵥ w.ofLp) i + β * y i - r i + ξ i) := by ext i; ring
  have hfn1 : (fun i ↦ (Zᵀ *ᵥ v₁.fst.ofLp) i + v₁.snd * y i) =
      (fun i ↦ v₁.snd * y i + (Zᵀ *ᵥ v₁.fst.ofLp) i) := by ext i; ring
  have hfn2 : (fun i ↦ -(σ⁻¹ * α i) + (Zᵀ *ᵥ w.ofLp) i + β * y i - r i + ξ i) =
      (fun i ↦ -(σ⁻¹ * α i) + β * y i + (Zᵀ *ᵥ w.ofLp) i - r i + ξ i) := by ext i; ring
  rw [hfn, smul_dotProduct, smul_eq_mul] at hres_ip
  rw [hsplit_lhs, hT_ip, hA_ip, hres_ip, hrhs_dot, smul_dotProduct, smul_eq_mul,
    hfn1, hfn2]; ring

/-- Monotonicity of the barrier gradient `-q / r^(q + 1)` on `(0, ∞)`. -/
theorem barrier_grad_mono {q a b : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (-(q / a ^ (q + 1)) - -(q / b ^ (q + 1))) * (a - b) := by
  have hq1 : 0 ≤ q + 1 := by linarith
  rcases le_total a b with hab | hba
  · have hdiv := div_le_div_of_nonneg_left hq.le (Real.rpow_pos_of_pos ha _)
      (Real.rpow_le_rpow ha.le hab hq1)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hdiv := div_le_div_of_nonneg_left hq.le (Real.rpow_pos_of_pos hb _)
      (Real.rpow_le_rpow hb.le hba hq1)
    exact mul_nonneg (by linarith) (by linarith)

/-- Strict positivity of `1 + τ - τ²` on `(0, (1 + √5) / 2)`. -/
theorem golden_quad_pos_dwd {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < (1 + Real.sqrt 5) / 2) :
    0 < 1 + τ - τ ^ 2 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hgt1 : 1 < Real.sqrt 5 := by nlinarith
  have h2 : (τ - 1 / 2) ^ 2 < (Real.sqrt 5 / 2) ^ 2 := sq_lt_sq.mpr (by
    rw [abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 5 / 2)]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩)
  nlinarith

private lemma step2UpdateXi_subgrad_le {d n : ℕ} {C σ : ℝ} (hσ : 0 < σ) (e : Fin n → ℝ)
    (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (rNext : Fin n → ℝ) (wNext : EuclideanSpace ℝ (Fin d)) (βNext : ℝ)
    (αCurr ξ' : Fin n → ℝ) (hξ' : ξ' ∈ nonnegOrthant n) :
    let ξNext := step2UpdateXi C σ e Z y rNext wNext βNext αCurr
    0 ≤ ∑ i : Fin n,
      (C * e i - (αCurr i - σ * ((Zᵀ *ᵥ wNext.ofLp) i + βNext * y i + ξNext i - rNext i))) *
        (ξ' i - ξNext i) := by
  dsimp only
  rw [mem_nonnegOrthant_iff] at hξ'
  refine Finset.sum_nonneg fun i _ ↦ ?_
  set ai := rNext i - (Zᵀ *ᵥ wNext.ofLp) i - βNext * y i + σ⁻¹ * αCurr i - σ⁻¹ * C * e i
  have h1 : C * e i - (αCurr i - σ * ((Zᵀ *ᵥ wNext.ofLp) i + βNext * y i +
      step2UpdateXi C σ e Z y rNext wNext βNext αCurr i - rNext i)) =
      σ * (step2UpdateXi C σ e Z y rNext wNext βNext αCurr i - ai) := by
    dsimp only [ai]; field_simp [hσ.ne']; ring
  rw [h1, step2UpdateXi_apply]
  rcases le_total ai 0 with hai | hai
  · rw [max_eq_left hai]
    exact mul_nonneg (mul_nonneg hσ.le (by linarith)) (by linarith [hξ' i])
  · rw [max_eq_right hai, sub_self, mul_zero, zero_mul]

/-- Step 2 monotonicity with respect to a KKT saddle point `(y*, z*)`. -/
theorem dwd_step2_mono {d n : ℕ} {q C μ σ : ℝ} (hσ : 0 < σ) (hμ : μ ≠ 0)
    {e : Fin n → ℝ} {Z : Matrix (Fin d) (Fin n) ℝ} {y : Fin n → ℝ}
    {rS ξS : Fin n → ℝ} {wS uS : EuclideanSpace ℝ (Fin d)} {βS : ℝ}
    {αS : Fin n → ℝ} {ρS : EuclideanSpace ℝ (Fin d)}
    (hkk : IsReformulatedKKT q C e Z (μ • 1) y rS ξS wS uS βS αS ρS)
    {rNext ξNext αCurr : Fin n → ℝ} {wNext uNext ρCurr : EuclideanSpace ℝ (Fin d)} {βNext : ℝ}
    (hu_upd : uNext = step2UpdateU σ μ wNext ρCurr)
    (hξ_upd : ξNext = step2UpdateXi C σ e Z y rNext wNext βNext αCurr) :
    let xNext : WithLp 2 (AlgoX₁ d × AlgoX₂ n) :=
      WithLp.toLp 2 (WithLp.toLp 2 (wNext, βNext), WithLp.toLp 2 rNext)
    let yNext : AlgoY d n := WithLp.toLp 2 (-WithLp.toLp 2 ξNext, μ • uNext)
    let zCurr : AlgoY d n := WithLp.toLp 2 (WithLp.toLp 2 αCurr, ρCurr)
    let yS : AlgoY d n := WithLp.toLp 2 (-WithLp.toLp 2 ξS, μ • uS)
    let zS : AlgoY d n := WithLp.toLp 2 (WithLp.toLp 2 αS, ρS)
    0 ≤ ⟪-(zCurr - σ • (algoJointA Z y μ xNext - yNext)) + zS, yNext - yS⟫ := by
  dsimp only
  rw [isReformulatedKKT_def, isReformulatedFeasible_iff_isPrimalFeasible hμ,
    isPrimalFeasible_def] at hkk
  rcases hkk with ⟨⟨hwuS, _, hwS_norm, hξS_nn, _⟩, _, _, hαS_le, hcompS, _, _, hnorm_uS⟩
  have huS : uS ∈ unitBallSet d := mem_unitBallSet_iff.mpr (hwuS ▸ hwS_norm)
  have hξS : ξS ∈ nonnegOrthant n := mem_nonnegOrthant_iff.mpr hξS_nn
  have hDρS : (μ • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ *ᵥ ρS.ofLp = μ • ρS.ofLp := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [WithLp.prod_inner_apply]
  simp only [algoJointA_apply, algoOpA₁_apply, algoOpA₂_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Prod.fst_sub, Prod.snd_sub, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_neg,
    WithLp.ofLp_add]
  have hsum_ξ : 0 ≤ ⟪(-((WithLp.toLp 2 αCurr, ρCurr) -
        σ • ((WithLp.toLp 2 fun i ↦ (Zᵀ *ᵥ wNext.ofLp) i + βNext * y i, μ • wNext) +
          (-WithLp.toLp 2 rNext, 0) - (-WithLp.toLp 2 ξNext, μ • uNext))) +
      (WithLp.toLp 2 αS, ρS)).1,
      -WithLp.toLp 2 ξNext - -WithLp.toLp 2 ξS⟫ := by
    rw [PiLp.inner_apply]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_neg, WithLp.ofLp_add,
      Prod.fst_add, Prod.fst_sub, Prod.fst_neg, Prod.smul_fst, Pi.sub_apply, Pi.smul_apply,
      Pi.neg_apply, Pi.add_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have hsub := step2UpdateXi_subgrad_le (C := C) hσ e Z y rNext wNext βNext αCurr ξS hξS
    dsimp only at hsub; rw [← hξ_upd] at hsub
    have hcomp_sum : ∑ i : Fin n, (C * e i - αS i) * (ξS i - ξNext i) ≤ 0 := by
      have hξNext_nn : ∀ i, 0 ≤ ξNext i := fun i ↦ by
        rw [hξ_upd]
        exact mem_nonnegOrthant_iff.mp
          (step2UpdateXi_mem_nonnegOrthant C σ e Z y rNext wNext βNext αCurr) i
      have hle : 0 ≤ ∑ i : Fin n, (C * e i - αS i) * ξNext i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hαS_le i)) (hξNext_nn i)
      have hsplit : ∑ i : Fin n, (C * e i - αS i) * (ξS i - ξNext i) =
          (∑ i : Fin n, (C * e i - αS i) * ξS i) - ∑ i : Fin n, (C * e i - αS i) * ξNext i := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit, hcompS, zero_sub, neg_nonpos]
      exact hle
    have heq : ∑ i : Fin n, (-ξNext i - -ξS i) *
        (-(αCurr i - σ * ((Zᵀ *ᵥ wNext.ofLp) i + βNext * y i + -rNext i - -ξNext i)) + αS i) =
        (∑ i : Fin n, (C * e i - (αCurr i - σ * ((Zᵀ *ᵥ wNext.ofLp) i + βNext * y i +
          ξNext i - rNext i))) * (ξS i - ξNext i)) -
        ∑ i : Fin n, (C * e i - αS i) * (ξS i - ξNext i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsub' : 0 ≤ ∑ i : Fin n, (C * e i - (αCurr i - σ * ((Zᵀ *ᵥ wNext.ofLp) i +
        βNext * y i + ξNext i - rNext i))) * (ξS i - ξNext i) := hsub
    rw [heq]
    exact sub_nonneg.mpr (hcomp_sum.trans hsub')
  have hu_ip : 0 ≤ ⟪-(ρCurr - σ • (μ • wNext - μ • uNext)) + ρS, μ • uNext - μ • uS⟫ := by
    set gk : EuclideanSpace ℝ (Fin d) := wNext - (σ * μ)⁻¹ • ρCurr
    have hgk_eq : -(ρCurr - σ • (μ • wNext - μ • uNext)) = (σ * μ) • (gk - uNext) := by
      apply WithLp.ofLp_injective 2; ext j
      simp only [WithLp.ofLp_neg, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.neg_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gk]
      field_simp [hσ.ne', hμ]; ring
    rw [hgk_eq, ← smul_sub μ, inner_add_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right]
    have hproj : 0 ≤ (σ * μ ^ 2) * ⟪gk - uNext, uNext - uS⟫ := by
      refine mul_nonneg (by positivity) ?_
      rw [hu_upd]; dsimp only [gk]
      have hstep_u := step2UpdateU_inner_le σ μ wNext ρCurr huS
      rw [← neg_sub (step2UpdateU σ μ wNext ρCurr) uS, inner_neg_right] at hstep_u
      linarith
    have hnorm_u_term : 0 ≤ μ * ⟪ρS, uNext - uS⟫ := by
      have hu_mem : uNext ∈ unitBallSet d := hu_upd ▸ step2UpdateU_mem_unitBallSet σ μ wNext ρCurr
      have hle := hnorm_uS uNext hu_mem
      have hvec : WithLp.toLp 2 ((μ • (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ *ᵥ ρS.ofLp) = μ • ρS := by
        apply WithLp.ofLp_injective 2; exact hDρS
      rwa [hvec, real_inner_smul_left] at hle
    have hlin_comb : (σ * μ) * (μ * ⟪gk - uNext, uNext - uS⟫) + μ * ⟪ρS, uNext - uS⟫ =
        (σ * μ ^ 2) * ⟪gk - uNext, uNext - uS⟫ + μ * ⟪ρS, uNext - uS⟫ := by ring
    linarith
  have hsum_u : 0 ≤
      ⟪(-((WithLp.toLp 2 αCurr, ρCurr) -
            σ •
              ((WithLp.toLp 2 fun i ↦ (Zᵀ *ᵥ wNext.ofLp) i + βNext * y i, μ • wNext) +
                (-WithLp.toLp 2 rNext, 0) -
                (-WithLp.toLp 2 ξNext, μ • uNext))) +
          (WithLp.toLp 2 αS, ρS)).2,
        μ • uNext - μ • uS⟫ := by
    have h2 : (-((WithLp.toLp 2 αCurr, ρCurr) -
            σ •
              ((WithLp.toLp 2 fun i ↦ (Zᵀ *ᵥ wNext.ofLp) i + βNext * y i, μ • wNext) +
                (-WithLp.toLp 2 rNext, 0) -
                (-WithLp.toLp 2 ξNext, μ • uNext))) +
          (WithLp.toLp 2 αS, ρS)).2 =
        -(ρCurr - σ • (μ • wNext - μ • uNext)) + ρS := by
      simp only [Prod.snd_add, Prod.snd_sub, Prod.snd_neg, Prod.smul_snd, add_zero]
    rw [h2]; exact hu_ip
  exact add_nonneg hsum_ξ hsum_u

/-- Consecutive-step monotonicity of the Step 2 subproblem updates. -/
theorem dwd_step2_consec_mono {d n : ℕ} {C μ σ : ℝ} (hσ : 0 < σ) (hμ : μ ≠ 0)
    {e : Fin n → ℝ} {Z : Matrix (Fin d) (Fin n) ℝ} {y : Fin n → ℝ}
    {r₁ ξ₁ α₀ r₂ ξ₂ α₁ : Fin n → ℝ}
    {w₁ u₁ ρ₀ w₂ u₂ ρ₁ : EuclideanSpace ℝ (Fin d)} {β₁ β₂ : ℝ}
    (hu₁ : u₁ = step2UpdateU σ μ w₁ ρ₀)
    (hξ₁ : ξ₁ = step2UpdateXi C σ e Z y r₁ w₁ β₁ α₀)
    (hu₂ : u₂ = step2UpdateU σ μ w₂ ρ₁)
    (hξ₂ : ξ₂ = step2UpdateXi C σ e Z y r₂ w₂ β₂ α₁) :
    let x₁ : WithLp 2 (AlgoX₁ d × AlgoX₂ n) :=
      WithLp.toLp 2 (WithLp.toLp 2 (w₁, β₁), WithLp.toLp 2 r₁)
    let x₂ : WithLp 2 (AlgoX₁ d × AlgoX₂ n) :=
      WithLp.toLp 2 (WithLp.toLp 2 (w₂, β₂), WithLp.toLp 2 r₂)
    let y₁ : AlgoY d n := WithLp.toLp 2 (-WithLp.toLp 2 ξ₁, μ • u₁)
    let y₂ : AlgoY d n := WithLp.toLp 2 (-WithLp.toLp 2 ξ₂, μ • u₂)
    let z₀ : AlgoY d n := WithLp.toLp 2 (WithLp.toLp 2 α₀, ρ₀)
    let z₁ : AlgoY d n := WithLp.toLp 2 (WithLp.toLp 2 α₁, ρ₁)
    0 ≤ ⟪(z₁ - σ • (algoJointA Z y μ x₂ - y₂)) - (z₀ - σ • (algoJointA Z y μ x₁ - y₁)),
      y₁ - y₂⟫ := by
  dsimp only
  rw [WithLp.prod_inner_apply]
  simp only [algoJointA_apply, algoOpA₁_apply, algoOpA₂_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
    WithLp.ofLp_add, Prod.snd_add, add_zero]
  have hsum_ξ : 0 ≤ ⟪WithLp.toLp 2 α₁ -
        σ • (((WithLp.toLp 2 fun i ↦ (Zᵀ *ᵥ w₂.ofLp) i + β₂ * y i, μ • w₂) +
          (-WithLp.toLp 2 r₂, 0)).1 - -WithLp.toLp 2 ξ₂) -
      (WithLp.toLp 2 α₀ -
        σ • (((WithLp.toLp 2 fun i ↦ (Zᵀ *ᵥ w₁.ofLp) i + β₁ * y i, μ • w₁) +
          (-WithLp.toLp 2 r₁, 0)).1 - -WithLp.toLp 2 ξ₁)),
      -WithLp.toLp 2 ξ₁ - -WithLp.toLp 2 ξ₂⟫ := by
    rw [PiLp.inner_apply]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_neg, WithLp.ofLp_add, Prod.fst_add,
      Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.add_apply, smul_eq_mul, RCLike.inner_apply,
      conj_trivial]
    have h1 := step2UpdateXi_subgrad_le (C := C) hσ e Z y r₁ w₁ β₁ α₀ ξ₂
      (hξ₂ ▸ step2UpdateXi_mem_nonnegOrthant C σ e Z y r₂ w₂ β₂ α₁)
    have h2 := step2UpdateXi_subgrad_le (C := C) hσ e Z y r₂ w₂ β₂ α₁ ξ₁
      (hξ₁ ▸ step2UpdateXi_mem_nonnegOrthant C σ e Z y r₁ w₁ β₁ α₀)
    dsimp only at h1 h2; rw [← hξ₁] at h1; rw [← hξ₂] at h2
    have heq : ∑ i : Fin n, (-ξ₁ i - -ξ₂ i) *
        ((α₁ i - σ * ((Zᵀ *ᵥ w₂.ofLp) i + β₂ * y i + -r₂ i - -ξ₂ i)) -
          (α₀ i - σ * ((Zᵀ *ᵥ w₁.ofLp) i + β₁ * y i + -r₁ i - -ξ₁ i))) =
        (∑ i : Fin n, (C * e i - (α₀ i - σ * ((Zᵀ *ᵥ w₁.ofLp) i + β₁ * y i +
          ξ₁ i - r₁ i))) * (ξ₂ i - ξ₁ i)) +
        ∑ i : Fin n, (C * e i - (α₁ i - σ * ((Zᵀ *ᵥ w₂.ofLp) i + β₂ * y i +
          ξ₂ i - r₂ i))) * (ξ₁ i - ξ₂ i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hu_ip : 0 ≤ ⟪(ρ₁ - σ • (μ • w₂ - μ • u₂)) - (ρ₀ - σ • (μ • w₁ - μ • u₁)),
      μ • u₁ - μ • u₂⟫ := by
    set g₁ : EuclideanSpace ℝ (Fin d) := w₁ - (σ * μ)⁻¹ • ρ₀
    set g₂ : EuclideanSpace ℝ (Fin d) := w₂ - (σ * μ)⁻¹ • ρ₁
    have hdiff : (ρ₁ - σ • (μ • w₂ - μ • u₂)) - (ρ₀ - σ • (μ • w₁ - μ • u₁)) =
        (σ * μ) • ((g₁ - u₁) - (g₂ - u₂)) := by
      apply WithLp.ofLp_injective 2; ext j
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        g₁, g₂]
      field_simp [hσ.ne', hμ]; ring
    rw [hdiff, ← smul_sub μ, real_inner_smul_left, real_inner_smul_right, inner_sub_left]
    have h1 : ⟪g₁ - u₁, u₂ - u₁⟫ ≤ 0 := by
      rw [hu₁]; exact step2UpdateU_inner_le σ μ w₁ ρ₀
        (hu₂ ▸ step2UpdateU_mem_unitBallSet σ μ w₂ ρ₁)
    have h2 : ⟪g₂ - u₂, u₁ - u₂⟫ ≤ 0 := by
      rw [hu₂]; exact step2UpdateU_inner_le σ μ w₂ ρ₁
        (hu₁ ▸ step2UpdateU_mem_unitBallSet σ μ w₁ ρ₀)
    have hsum_u : 0 ≤ (σ * μ ^ 2) * (⟪g₁ - u₁, u₁ - u₂⟫ - ⟪g₂ - u₂, u₁ - u₂⟫) := by
      refine mul_nonneg (by positivity) ?_
      have h1' : ⟪g₁ - u₁, u₁ - u₂⟫ = -⟪g₁ - u₁, u₂ - u₁⟫ := by rw [← inner_neg_right, neg_sub]
      linarith
    have hlin : (σ * μ) * (μ * (⟪g₁ - u₁, u₁ - u₂⟫ - ⟪g₂ - u₂, u₁ - u₂⟫)) =
        (σ * μ ^ 2) * (⟪g₁ - u₁, u₁ - u₂⟫ - ⟪g₂ - u₂, u₁ - u₂⟫) := by ring
    linarith
  linarith

private lemma sgs_pert_step1a_1c {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (T : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ) (hy : y ≠ 0) {μ σ : ℝ} (hμ : μ ≠ 0)
    (hσ : 0 < σ) (hT : T.PosSemidef) (ε : ℝ) (hε_nn : 0 ≤ ε)
    (r_k r_next ξ_k α_k : Fin n → ℝ) (w_k w_next u_k ρ_k wBar : EuclideanSpace ℝ (Fin d))
    (_β_k β_next βBar : ℝ)
    (h1a : ‖WithLp.toLp 2 (linsysRhs Z (μ • 1) T y σ r_k ξ_k α_k w_k u_k ρ_k -
      algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec wBar βBar)‖ ≤ ε)
    (h1c : ‖WithLp.toLp 2 (linsysRhs Z (μ • 1) T y σ r_next ξ_k α_k w_k u_k ρ_k -
      algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec w_next β_next)‖ ≤ 5 * ε) :
    let A₁ := algoOpA₁ Z y μ
    let A₂ := algoOpA₂ d n
    let M₁ := algoOpM₁ T σ
    let Q₁₁ := M₁ + σ • (A₁.adjoint.comp A₁)
    let Q₁₂ := σ • (A₁.adjoint.comp A₂)
    let b₁ : AlgoX₁ d := M₁ (WithLp.toLp 2 (w_k, 0)) +
      A₁.adjoint (WithLp.toLp 2 (WithLp.toLp 2 α_k, ρ_k) +
        σ • WithLp.toLp 2 (-WithLp.toLp 2 ξ_k, μ • u_k))
    ∃ δ1a δ1c : AlgoX₁ d,
      ‖δ1a‖ ≤ ε ∧ ‖δ1c‖ ≤ 5 * ε ∧
      Q₁₁ (WithLp.toLp 2 (w_next, β_next)) + Q₁₂ (WithLp.toLp 2 r_next) - b₁ = σ • δ1c ∧
      WithLp.toLp 2 (wBar, βBar) =
        WithLp.toLp 2 (w_next, β_next) +
          Optimization.spdInv Q₁₁ (Q₁₂ (WithLp.toLp 2 r_next - WithLp.toLp 2 r_k)) +
          σ • Optimization.spdInv Q₁₁ (δ1a - δ1c) := by
  dsimp only
  set A₁ := algoOpA₁ Z y μ
  set A₂ := algoOpA₂ d n
  set M₁ := algoOpM₁ T σ
  set Q₁₁ := M₁ + σ • (A₁.adjoint.comp A₁)
  set Q₁₂ := σ • (A₁.adjoint.comp A₂)
  let b₁ : AlgoX₁ d := M₁ (WithLp.toLp 2 (w_k, 0)) +
    A₁.adjoint (WithLp.toLp 2 (WithLp.toLp 2 α_k, ρ_k) +
      σ • WithLp.toLp 2 (-WithLp.toLp 2 ξ_k, μ • u_k))
  have hQ₁₁ : Optimization.IsSPD Q₁₁ := algoOpQ₁₁_isSPD Z hT hy hμ hσ
  let v1a : Fin d ⊕ Unit → ℝ :=
    algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec wBar βBar -
      linsysRhs Z (μ • 1) T y σ r_k ξ_k α_k w_k u_k ρ_k
  let v1c : Fin d ⊕ Unit → ℝ :=
    algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec w_next β_next -
      linsysRhs Z (μ • 1) T y σ r_next ξ_k α_k w_k u_k ρ_k
  let δ1a : AlgoX₁ d := WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ v1a (Sum.inl j)), v1a (Sum.inr ()))
  let δ1c : AlgoX₁ d := WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ v1c (Sum.inl j)), v1c (Sum.inr ()))
  have hnorm_eq : ∀ (v : Fin d ⊕ Unit → ℝ),
      ‖(WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ v (Sum.inl j)), v (Sum.inr ())) : AlgoX₁ d)‖ ^ 2 =
        ‖WithLp.toLp 2 (-v)‖ ^ 2 := fun v ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [sum_sq_toLp_fin]
    conv_rhs => rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    rw [Fintype.sum_sum_type]
    simp only [Fintype.univ_punit, Finset.sum_singleton, Pi.neg_apply,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, ← sq, sq_abs]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · ring
  have hδ1a : ‖δ1a‖ ≤ ε := by
    have hsq := hnorm_eq v1a
    have hneg : -v1a = linsysRhs Z (μ • 1) T y σ r_k ξ_k α_k w_k u_k ρ_k -
        algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec wBar βBar := by ext x; simp [v1a]
    have h1a_sq : ‖WithLp.toLp 2 (linsysRhs Z (μ • 1) T y σ r_k ξ_k α_k w_k u_k ρ_k -
        algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec wBar βBar)‖ ^ 2 ≤ ε ^ 2 := by
      nlinarith [h1a, norm_nonneg (WithLp.toLp 2
        (linsysRhs Z (μ • 1) T y σ r_k ξ_k α_k w_k u_k ρ_k -
          algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec wBar βBar))]
    rw [hneg] at hsq; dsimp only [δ1a]; nlinarith [norm_nonneg δ1a, hε_nn]
  have hδ1c : ‖δ1c‖ ≤ 5 * ε := by
    have hsq := hnorm_eq v1c
    have hneg : -v1c = linsysRhs Z (μ • 1) T y σ r_next ξ_k α_k w_k u_k ρ_k -
        algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec w_next β_next := by ext x; simp [v1c]
    have h1c_sq : ‖WithLp.toLp 2 (linsysRhs Z (μ • 1) T y σ r_next ξ_k α_k w_k u_k ρ_k -
        algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec w_next β_next)‖ ^ 2 ≤ (5 * ε) ^ 2 := by
      nlinarith [h1c, norm_nonneg (WithLp.toLp 2
        (linsysRhs Z (μ • 1) T y σ r_next ξ_k α_k w_k u_k ρ_k -
          algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec w_next β_next))]
    rw [hneg] at hsq; dsimp only [δ1c]; nlinarith [norm_nonneg δ1c, hε_nn]
  have heq : ∀ (r' : Fin n → ℝ) (w' : EuclideanSpace ℝ (Fin d)) (β' : ℝ)
      (v : Fin d ⊕ Unit → ℝ) (δv : AlgoX₁ d),
      v = algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec w' β' -
        linsysRhs Z (μ • 1) T y σ r' ξ_k α_k w_k u_k ρ_k →
      δv = WithLp.toLp 2 (WithLp.toLp 2 (fun j ↦ v (Sum.inl j)), v (Sum.inr ())) →
      Q₁₁ (WithLp.toLp 2 (w', β')) + Q₁₂ (WithLp.toLp 2 r') - b₁ = σ • δv := by
    intro r' w' β' v δv hv hδv
    refine ext_inner_left ℝ fun v₁ ↦ ?_
    rw [linsys_inner_eq Z T y hσ.ne' r' ξ_k α_k w_k u_k ρ_k w' β' v₁, ← hv, hδv,
      real_inner_smul_right, WithLp.prod_inner_apply, dotProduct, Fintype.sum_sum_type]
    simp only [Fintype.univ_punit, Finset.sum_singleton, linsysVec_inl, linsysVec_inr,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    congr 1; congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · exact mul_comm _ _
  have heq1a := heq r_k wBar βBar v1a δ1a rfl rfl
  have heq1c := heq r_next w_next β_next v1c δ1c rfl rfl
  refine ⟨δ1a, δ1c, hδ1a, hδ1c, heq1c, ?_⟩
  apply hQ₁₁.injective
  rw [map_add, map_add, map_smul, Optimization.apply_spdInv hQ₁₁,
    Optimization.apply_spdInv hQ₁₁, map_sub, smul_sub]
  have hsub : Q₁₁ (WithLp.toLp 2 (wBar, βBar)) - Q₁₁ (WithLp.toLp 2 (w_next, β_next)) =
      Q₁₂ (WithLp.toLp 2 r_next) - Q₁₂ (WithLp.toLp 2 r_k) + (σ • δ1a - σ • δ1c) := by
    calc Q₁₁ (WithLp.toLp 2 (wBar, βBar)) - Q₁₁ (WithLp.toLp 2 (w_next, β_next))
        = (Q₁₁ (WithLp.toLp 2 (wBar, βBar)) + Q₁₂ (WithLp.toLp 2 r_k) - b₁) -
            (Q₁₁ (WithLp.toLp 2 (w_next, β_next)) + Q₁₂ (WithLp.toLp 2 r_next) - b₁) +
            (Q₁₂ (WithLp.toLp 2 r_next) - Q₁₂ (WithLp.toLp 2 r_k)) := by abel
      _ = Q₁₂ (WithLp.toLp 2 r_next) - Q₁₂ (WithLp.toLp 2 r_k) + (σ • δ1a - σ • δ1c) := by
            rw [heq1a, heq1c]; abel
  exact sub_eq_iff_eq_add.mp (by
    calc Q₁₁ (WithLp.toLp 2 (wBar, βBar)) - (σ • δ1a - σ • δ1c)
        = Q₁₁ (WithLp.toLp 2 (w_next, β_next)) +
            (Q₁₁ (WithLp.toLp 2 (wBar, βBar)) - Q₁₁ (WithLp.toLp 2 (w_next, β_next))) -
            (σ • δ1a - σ • δ1c) := by abel
      _ = Q₁₁ (WithLp.toLp 2 (w_next, β_next)) +
            (Q₁₂ (WithLp.toLp 2 r_next) - Q₁₂ (WithLp.toLp 2 r_k)) := by rw [hsub]; abel)

private lemma sgs_pert_step1b {d n : ℕ} (hn : 0 < n) {q : ℝ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin n → ℝ) {μ σ : ℝ} (hσ : 0 < σ) (ε : ℝ) (hε_nn : 0 ≤ ε)
    (r_next ξ_k α_k : Fin n → ℝ) (u_k ρ_k wBar : EuclideanSpace ℝ (Fin d)) (βBar : ℝ)
    (h1b : ∀ i : Fin n, 0 < r_next i ∧
      |-(q / (r_next i) ^ (q + 1)) +
        σ * (r_next i - ((Zᵀ *ᵥ wBar.ofLp) i + βBar * y i + ξ_k i - σ⁻¹ * α_k i))| ≤
        ε / Real.sqrt n) :
    let A₁ := algoOpA₁ Z y μ
    let A₂ := algoOpA₂ d n
    let Q₁₂ := σ • (A₁.adjoint.comp A₂)
    let Q₂₂ := σ • ContinuousLinearMap.id ℝ (AlgoX₂ n)
    let gradP : AlgoX₂ n := WithLp.toLp 2 (fun i ↦ -(q / (r_next i) ^ (q + 1)))
    ∃ δ1b : AlgoX₂ n,
      ‖δ1b‖ ≤ ε ∧
      gradP + Q₂₂ (WithLp.toLp 2 r_next) + Q₁₂.adjoint (WithLp.toLp 2 (wBar, βBar)) -
        A₂.adjoint (WithLp.toLp 2 (WithLp.toLp 2 α_k, ρ_k) +
          σ • WithLp.toLp 2 (-WithLp.toLp 2 ξ_k, μ • u_k)) = δ1b := by
  dsimp only
  let δ1b : AlgoX₂ n := WithLp.toLp 2 fun i ↦
    -(q / (r_next i) ^ (q + 1)) +
      σ * (r_next i - ((Zᵀ *ᵥ wBar.ofLp) i + βBar * y i + ξ_k i - σ⁻¹ * α_k i))
  refine ⟨δ1b, ?_, ?_⟩
  · have hsq : ‖δ1b‖ ^ 2 ≤ ε ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      calc ∑ i : Fin n, ⟪δ1b.ofLp i, δ1b.ofLp i⟫
          ≤ ∑ _i : Fin n, (ε / Real.sqrt n) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simp only [RCLike.inner_apply, conj_trivial, ← sq]
            exact sq_le_sq.mpr (by
              have := (h1b i).2
              rwa [abs_of_nonneg (div_nonneg hε_nn (Real.sqrt_nonneg _))])
        _ = (n : ℝ) * (ε ^ 2 / (Real.sqrt n) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
        _ = ε ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg n)]
            field_simp [Nat.cast_ne_zero.mpr hn.ne']
    nlinarith [norm_nonneg δ1b, hε_nn]
  · refine ext_inner_left ℝ fun v₂ ↦ ?_
    have hQ₁₂_ip : ⟪v₂, (σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₂ d n))).adjoint
        (WithLp.toLp 2 (wBar, βBar))⟫ =
        σ * ⟪algoOpA₂ d n v₂, algoOpA₁ Z y μ (WithLp.toLp 2 (wBar, βBar))⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_right, smul_apply, real_inner_smul_left,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rw [inner_sub_right, inner_add_right, inner_add_right, hQ₁₂_ip,
      ContinuousLinearMap.adjoint_inner_right]
    simp only [algoOpA₂_apply, algoOpA₁_apply, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, WithLp.prod_inner_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      inner_zero_left, add_zero, δ1b]
    rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    simp only [WithLp.ofLp_neg, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.neg_apply,
      RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hz : ((WithLp.toLp 2 α_k, ρ_k) + σ • (-WithLp.toLp 2 ξ_k, μ • u_k)).1.ofLp i =
        α_k i - σ * ξ_k i := by
      simp [sub_eq_add_neg]
    rw [hz]
    simp only [RCLike.inner_apply, conj_trivial]
    field_simp [hσ.ne']; ring

private lemma sgs_pert_adj_split {d n : ℕ} (Z : Matrix (Fin d) (Fin n) ℝ) (y : Fin n → ℝ)
    (μ σ : ℝ) (x : WithLp 2 (AlgoX₁ d × AlgoX₂ n)) (ynext zk : AlgoY d n) :
    (algoJointA Z y μ).adjoint (zk - σ • (algoJointA Z y μ x - ynext)) =
      WithLp.toLp 2
        ((algoOpA₁ Z y μ).adjoint (zk + σ • ynext) -
            σ • (algoOpA₁ Z y μ).adjoint (algoJointA Z y μ x),
         (algoOpA₂ d n).adjoint (zk + σ • ynext) -
            σ • (algoOpA₂ d n).adjoint (algoJointA Z y μ x)) := by
  refine ext_inner_left ℝ fun u ↦ ?_
  conv_lhs => rw [ContinuousLinearMap.adjoint_inner_right, algoJointA_apply, inner_add_left]
  conv_rhs => rw [WithLp.prod_inner_apply]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, WithLp.fst, WithLp.snd]
  ring

private lemma sub_sub_of_add_five_rev {G : Type*} [AddCommGroup G] {a b c d e rhs : G}
    (h : (d + e) + ((a + b) + c) = rhs) :
    b + d = rhs - (e + a) - c := by
  have hreord : ((b + d) + c) + (e + a) = (d + e) + ((a + b) + c) := by ac_rfl
  rw [← h, ← hreord, add_sub_cancel_right, add_sub_cancel_right]

/-- Perturbed sGS proximal optimality identity (`(M + S)(x^{k+1} - x^k) + ∇p(r^{k+1}) =
A^* (z^k - σ (A x^{k+1} - y^k)) + δ^k` with `‖δ^k‖ ≤ C_δ ε_k`). -/
theorem sgs_pert_exists {d n : ℕ} (hn : 0 < n) {q : ℝ} (Z : Matrix (Fin d) (Fin n) ℝ)
    (T : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → ℝ) (hy : y ≠ 0) {μ σ : ℝ} (hμ : μ ≠ 0)
    (hσ : 0 < σ) (ε : ℕ → ℝ) (hε_nn : ∀ k : ℕ, 0 ≤ ε k)
    (r ξ α : ℕ → Fin n → ℝ) (w u ρ : ℕ → EuclideanSpace ℝ (Fin d)) (β : ℕ → ℝ)
    (hT : T.PosSemidef)
    (hstep : ∀ k : ℕ, ∃ (wBar : EuclideanSpace ℝ (Fin d)) (βBar : ℝ),
      ‖WithLp.toLp 2 (linsysRhs Z (μ • 1) T y σ (r k) (ξ k) (α k) (w k) (u k) (ρ k) -
        algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec wBar βBar)‖ ≤ ε k ∧
      (∀ i : Fin n, 0 < r (k + 1) i ∧
        |-(q / (r (k + 1) i) ^ (q + 1)) +
          σ * (r (k + 1) i -
            ((Zᵀ *ᵥ wBar.ofLp) i + βBar * y i + ξ k i - σ⁻¹ * α k i))| ≤
          ε k / Real.sqrt n) ∧
      ‖WithLp.toLp 2 (linsysRhs Z (μ • 1) T y σ (r (k + 1)) (ξ k) (α k) (w k) (u k) (ρ k) -
        algoLinsysMatrix Z (μ • 1) T y *ᵥ linsysVec (w (k + 1)) (β (k + 1)))‖ ≤ 5 * ε k) :
    let Q₁₁ := algoOpM₁ T σ + σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₁ Z y μ))
    let Q₁₂ := σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₂ d n))
    ∃ Cδ : ℝ, 0 ≤ Cδ ∧ ∀ k : ℕ, ∃ δ : WithLp 2 (AlgoX₁ d × AlgoX₂ n),
      ‖δ‖ ≤ Cδ * ε k ∧
      (@algoBlockM d n T σ + Optimization.sgsProxOp Q₁₁ Q₁₂)
        (WithLp.toLp 2 (WithLp.toLp 2 (w (k + 1), β (k + 1)), WithLp.toLp 2 (r (k + 1))) -
          WithLp.toLp 2 (WithLp.toLp 2 (w k, β k), WithLp.toLp 2 (r k))) +
        WithLp.toLp 2 (0, WithLp.toLp 2 (fun i ↦ -(q / (r (k + 1) i) ^ (q + 1)))) =
        (algoJointA Z y μ).adjoint
          (WithLp.toLp 2 (WithLp.toLp 2 (α k), ρ k) -
            σ • (algoJointA Z y μ
              (WithLp.toLp 2 (WithLp.toLp 2 (w (k + 1), β (k + 1)), WithLp.toLp 2 (r (k + 1)))) -
              WithLp.toLp 2 (-WithLp.toLp 2 (ξ k), μ • u k))) + δ := by
  dsimp only
  set Q₁₁ := algoOpM₁ T σ + σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₁ Z y μ))
  set Q₁₂ := σ • ((algoOpA₁ Z y μ).adjoint.comp (algoOpA₂ d n))
  let A₁ := algoOpA₁ Z y μ
  let A₂ := algoOpA₂ d n
  let M₁ := algoOpM₁ T σ
  let Q₂₂ := σ • ContinuousLinearMap.id ℝ (AlgoX₂ n)
  let A := algoJointA Z y μ
  have hQ₁₁ : Optimization.IsSPD Q₁₁ := algoOpQ₁₁_isSPD Z hT hy hμ hσ
  let Op12 := Q₁₂.adjoint.comp (Optimization.spdInv Q₁₁)
  refine ⟨5 * σ + (1 + 6 * σ * ‖Op12‖), by positivity, fun k ↦ ?_⟩
  obtain ⟨wBar, βBar, h1a, h1b, h1c⟩ := hstep k
  obtain ⟨δ1a, δ1c, hδ1a_norm, hδ1c_norm, heq1c, hxBar⟩ :=
    sgs_pert_step1a_1c Z T y hy hμ hσ hT (ε k) (hε_nn k) (r k) (r (k + 1)) (ξ k) (α k)
      (w k) (w (k + 1)) (u k) (ρ k) wBar (β k) (β (k + 1)) βBar h1a h1c
  obtain ⟨δ1b, hδ1b_norm, hstep1b_op⟩ :=
    sgs_pert_step1b hn Z y hσ (ε k) (hε_nn k) (r (k + 1)) (ξ k) (α k) (u k) (ρ k)
      wBar βBar h1b
  let x₁Seq : ℕ → AlgoX₁ d := fun m ↦ WithLp.toLp 2 (w m, β m)
  let x₂Seq : ℕ → AlgoX₂ n := fun m ↦ WithLp.toLp 2 (r m)
  let xSeq : ℕ → WithLp 2 (AlgoX₁ d × AlgoX₂ n) := fun m ↦ WithLp.toLp 2 (x₁Seq m, x₂Seq m)
  let ySeq : ℕ → AlgoY d n := fun m ↦ WithLp.toLp 2 (-WithLp.toLp 2 (ξ m), μ • u m)
  let zSeq : ℕ → AlgoY d n := fun m ↦ WithLp.toLp 2 (WithLp.toLp 2 (α m), ρ m)
  let gradP : ℕ → AlgoX₂ n := fun m ↦ WithLp.toLp 2 (fun i ↦ -(q / (r m i) ^ (q + 1)))
  let δ₂ : AlgoX₂ n := δ1b - σ • Op12 (δ1a - δ1c)
  let δ : WithLp 2 (AlgoX₁ d × AlgoX₂ n) := WithLp.toLp 2 (σ • δ1c, δ₂)
  refine ⟨δ, ?_, ?_⟩
  · have hδ₂ : ‖δ₂‖ ≤ (1 + 6 * σ * ‖Op12‖) * ε k := by
      calc ‖δ₂‖ ≤ ‖δ1b‖ + ‖σ • Op12 (δ1a - δ1c)‖ := norm_sub_le _ _
        _ ≤ ε k + σ * (‖Op12‖ * (‖δ1a‖ + ‖δ1c‖)) := by
            rw [norm_smul, Real.norm_of_nonneg hσ.le]; gcongr
            exact (Op12.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
              (norm_nonneg _))
        _ ≤ ε k + σ * (‖Op12‖ * (ε k + 5 * ε k)) := by gcongr
        _ = (1 + 6 * σ * ‖Op12‖) * ε k := by ring
    have hδ_tri : ‖δ‖ ≤ ‖σ • δ1c‖ + ‖δ₂‖ := by
      have hsq : ‖δ‖ ^ 2 = ‖σ • δ1c‖ ^ 2 + ‖δ₂‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 δ
      nlinarith [norm_nonneg δ, norm_nonneg (σ • δ1c), norm_nonneg δ₂]
    calc ‖δ‖ ≤ σ * ‖δ1c‖ + ‖δ₂‖ := by rwa [norm_smul, Real.norm_of_nonneg hσ.le] at hδ_tri
      _ ≤ σ * (5 * ε k) + (1 + 6 * σ * ‖Op12‖) * ε k := by gcongr
      _ = (5 * σ + (1 + 6 * σ * ‖Op12‖)) * ε k := by ring
  · have hM₁_diff : M₁ (x₁Seq (k + 1)) - M₁ (WithLp.toLp 2 (w k, 0)) =
        M₁ (x₁Seq (k + 1) - x₁Seq k) := by
      rw [← map_sub]; apply WithLp.ofLp_injective 2; apply Prod.ext <;> rfl
    apply WithLp.ofLp_injective 2
    rw [sgs_pert_adj_split Z y μ σ (xSeq (k + 1)) (ySeq k) (zSeq k)]
    apply Prod.ext
    · simp only [add_apply, algoBlockM_apply, WithLp.ofLp_add, Prod.fst_add, δ]
      have hS_fst : ((Optimization.sgsProxOp Q₁₁ Q₁₂) (xSeq (k + 1) - xSeq k)).ofLp.1 = 0 :=
        Optimization.sgsProxOp_apply_fst Q₁₁ Q₁₂ (xSeq (k + 1) - xSeq k)
      rw [add_zero, hS_fst, add_zero]
      let b₁ : AlgoX₁ d := M₁ (WithLp.toLp 2 (w k, 0)) + A₁.adjoint (zSeq k + σ • ySeq k)
      have h1 : (M₁ + σ • (A₁.adjoint.comp A₁)) (x₁Seq (k + 1)) +
          (σ • (A₁.adjoint.comp A₂)) (x₂Seq (k + 1)) = σ • δ1c + b₁ :=
        sub_eq_iff_eq_add.mp heq1c
      have hQ_exp : (M₁ + σ • (A₁.adjoint.comp A₁)) (x₁Seq (k + 1)) +
          (σ • (A₁.adjoint.comp A₂)) (x₂Seq (k + 1)) =
          M₁ (x₁Seq (k + 1)) + σ • A₁.adjoint (A (xSeq (k + 1))) := by
        rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, algoJointA_apply, map_add, smul_add, add_assoc]
        rfl
      dsimp only [b₁] at h1; rw [hQ_exp] at h1
      have hsub1 : M₁ (x₁Seq (k + 1)) - M₁ (WithLp.toLp 2 (w k, 0)) =
          A₁.adjoint (zSeq k + σ • ySeq k) - σ • A₁.adjoint (A (xSeq (k + 1))) + σ • δ1c := by
        calc M₁ (x₁Seq (k + 1)) - M₁ (WithLp.toLp 2 (w k, 0))
            = (M₁ (x₁Seq (k + 1)) + σ • A₁.adjoint (A (xSeq (k + 1)))) -
                M₁ (WithLp.toLp 2 (w k, 0)) - σ • A₁.adjoint (A (xSeq (k + 1))) := by abel
          _ = A₁.adjoint (zSeq k + σ • ySeq k) - σ • A₁.adjoint (A (xSeq (k + 1))) + σ • δ1c := by
              rw [h1]; abel
      rw [hM₁_diff] at hsub1
      exact hsub1
    · simp only [add_apply, algoBlockM_apply, zero_add, WithLp.ofLp_add, Prod.snd_add,
        δ, δ₂, Op12, ContinuousLinearMap.comp_apply]
      have hQ₁₂_adj : ∀ u : AlgoX₁ d, Q₁₂.adjoint u = σ • A₂.adjoint (A₁ u) := by
        intro u
        refine ext_inner_left ℝ fun v ↦ ?_
        dsimp only [Q₁₂]
        rw [ContinuousLinearMap.adjoint_inner_right, smul_apply, ContinuousLinearMap.comp_apply,
          real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
          real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
      have hS_snd : ((Optimization.sgsProxOp Q₁₁ Q₁₂) (xSeq (k + 1) - xSeq k)).ofLp.2 =
          Q₁₂.adjoint (Optimization.spdInv Q₁₁ (Q₁₂ (x₂Seq (k + 1) - x₂Seq k))) :=
        Optimization.sgsProxOp_apply_snd Q₁₁ Q₁₂ (xSeq (k + 1) - xSeq k)
      have h1b0 : gradP (k + 1) + Q₂₂ (x₂Seq (k + 1)) +
          Q₁₂.adjoint (WithLp.toLp 2 (wBar, βBar)) =
          δ1b + A₂.adjoint (zSeq k + σ • ySeq k) :=
        sub_eq_iff_eq_add.mp hstep1b_op
      have hmap : Q₁₂.adjoint (WithLp.toLp 2 (wBar, βBar)) =
          Q₁₂.adjoint (x₁Seq (k + 1)) +
          ((Optimization.sgsProxOp Q₁₁ Q₁₂) (xSeq (k + 1) - xSeq k)).ofLp.2 +
          Q₁₂.adjoint (σ • Optimization.spdInv Q₁₁ (δ1a - δ1c)) := by
        rw [hxBar, map_add, map_add, ← hS_snd]
      have h1b' : (gradP (k + 1) + Q₂₂ (x₂Seq (k + 1))) +
          (σ • A₂.adjoint (A₁ (x₁Seq (k + 1))) +
            ((Optimization.sgsProxOp Q₁₁ Q₁₂) (xSeq (k + 1) - xSeq k)).ofLp.2 +
            σ • (σ • A₂.adjoint (A₁ (Optimization.spdInv Q₁₁ (δ1a - δ1c))))) =
          δ1b + A₂.adjoint (zSeq k + σ • ySeq k) := by
        have hx := h1b0
        rw [hmap, hQ₁₂_adj (x₁Seq (k + 1)), hQ₁₂_adj (σ • Optimization.spdInv Q₁₁ (δ1a - δ1c)),
          map_smul, map_smul] at hx
        exact hx
      have hQ2_exp : Q₂₂ (x₂Seq (k + 1)) + σ • A₂.adjoint (A₁ (x₁Seq (k + 1))) =
          σ • A₂.adjoint (A (xSeq (k + 1))) := by
        dsimp only [Q₂₂, A₁, A₂, A]
        rw [smul_apply, ContinuousLinearMap.id_apply, algoJointA_apply, map_add, smul_add]
        refine ext_inner_left ℝ fun v₂ ↦ ?_
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          ContinuousLinearMap.adjoint_inner_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_inner_right]
        simp only [algoOpA₂_apply, WithLp.prod_inner_apply, inner_zero_left, add_zero,
          inner_neg_left, inner_neg_right, neg_neg]
        dsimp only [xSeq]
        simp only [WithLp.toLp_fst, WithLp.toLp_snd]
        ring
      rw [hQ₁₂_adj, sub_add_sub_comm, sub_add_eq_sub_sub, ← hQ2_exp,
        add_comm (A₂.adjoint (zSeq k + σ • ySeq k))]
      dsimp only [xSeq, x₁Seq, x₂Seq] at h1b'
      exact sub_sub_of_add_five_rev h1b'

/-- Subgradient lower bound for the convex barrier `t ↦ t^(-q)` on `(0, ∞)`. -/
theorem rpow_neg_sub_le {q a b : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    a ^ (-q) - b ^ (-q) ≤ (-(q / a ^ (q + 1))) * (a - b) := by
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hexp : (-q * Real.log (b / a)) + 1 ≤ Real.exp (-q * Real.log (b / a)) :=
    Real.add_one_le_exp _
  have hrpow : Real.exp (-q * Real.log (b / a)) = (b / a) ^ (-q) := by
    rw [Real.rpow_def_of_pos (div_pos hb ha) (-q), mul_comm]
  have h1 : 1 - q * (b / a - 1) ≤ (b / a) ^ (-q) := by
    have hmul : -q * (b / a - 1) ≤ -q * Real.log (b / a) :=
      mul_le_mul_of_nonpos_left hlog (by linarith)
    linarith
  have ha_pos : 0 < a ^ (-q) := Real.rpow_pos_of_pos ha _
  have hmul2 := mul_le_mul_of_nonneg_right h1 ha_pos.le
  have hba : (b / a) ^ (-q) * a ^ (-q) = b ^ (-q) := by
    rw [Real.div_rpow hb.le ha.le, div_mul_cancel₀ _ ha_pos.ne']
  have hda : (b / a - 1) * a ^ (-q) = (b - a) / a ^ (q + 1) := by
    rw [sub_mul, one_mul, div_mul_eq_mul_div, Real.rpow_neg ha.le, Real.rpow_add ha,
      Real.rpow_one]
    field_simp [ha.ne', (Real.rpow_pos_of_pos ha q).ne']
  rw [hba, sub_mul, one_mul, mul_assoc, hda] at hmul2
  have hring : a ^ (-q) - q * ((b - a) / a ^ (q + 1)) =
      a ^ (-q) + (q / a ^ (q + 1)) * (a - b) := by ring
  linarith

/-- Self-adjoint positive semidefinite operator norm inequality `‖P v‖² ≤ ‖P‖ ⟪v, P v⟫`. -/
theorem selfAdjoint_psd_op_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {P : E →L[ℝ] E} (hsa : IsSelfAdjoint P)
    (hpsd : ∀ x : E, 0 ≤ ⟪x, P x⟫) (v : E) :
    ‖P v‖ ^ 2 ≤ ‖P‖ * ⟪v, P v⟫ := by
  by_cases hP : ‖P‖ = 0
  · have hPv : P v = 0 := norm_le_zero_iff.mp ((P.le_opNorm v).trans (by simp [hP]))
    simp [hP, hPv]
  · have hP_pos : 0 < ‖P‖ := lt_of_le_of_ne (norm_nonneg P) (Ne.symm hP)
    let t : ℝ := 1 / ‖P‖
    have ht_pos : 0 < t := by positivity
    have h0 := hpsd (v - t • P v)
    have hcomm : ⟪P v, P v⟫ = ⟪v, P (P v)⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq]
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      ← hcomm, real_inner_self_eq_norm_sq] at h0
    have hPP : ⟪P v, P (P v)⟫ ≤ ‖P‖ * ‖P v‖ ^ 2 := by
      calc ⟪P v, P (P v)⟫ ≤ ‖P v‖ * ‖P (P v)‖ := real_inner_le_norm _ _
        _ ≤ ‖P v‖ * (‖P‖ * ‖P v‖) := mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _)
        _ = ‖P‖ * ‖P v‖ ^ 2 := by ring
    have hle : 2 * t * ‖P v‖ ^ 2 ≤ ⟪v, P v⟫ + t ^ 2 * ‖P‖ * ‖P v‖ ^ 2 := by
      nlinarith [sq_nonneg t]
    have hmul := mul_le_mul_of_nonneg_left hle hP_pos.le
    have ht1 : ‖P‖ * (2 * t) = 2 := by dsimp only [t]; field_simp [hP]
    have ht2 : ‖P‖ * (t ^ 2 * ‖P‖) = 1 := by dsimp only [t]; field_simp [hP]
    nlinarith [sq_nonneg ‖P v‖]

end

end Papers.arxiv_2305_12019
