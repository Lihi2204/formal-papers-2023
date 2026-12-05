module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Winfried Lohmiller, Philipp Gassert,
   Jean-Jacques Slotine, "MinMax Networks", arXiv:2306.09253 (v1),
   https://arxiv.org/abs/2306.09253v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_09253.Defs
public import Papers.arxiv_2306_09253.ConstrainedStep
public import Papers.arxiv_2306_09253.ConstrainedContraction
public import Papers.arxiv_2306_09253.MinMaxSpectral
public import Papers.arxiv_2306_09253.MinMaxNetwork
public import Papers.arxiv_2306_09253.MinMaxConvergence
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Joint Non-Vacuity Witnesses for Theorems 1 and 2

This module formalizes non-degenerate joint non-vacuity witnesses for Theorem 1
(`discrete_constrained_contraction_metric`, `discrete_constrained_contraction`, and
`discrete_unconstrained_metric_lower_bound`) and Theorem 2
(`minmax_constrained_learning_convergence`) from Lohmiller, Gassert, and Slotine, "MinMax Networks"
(`arXiv:2306.09253v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09253.contraction_theorems_joint_witness`: 2D non-isotropic metric-orthogonal
  active-constraint witness with non-eigenvector constraint normal `g` invoking
  `discrete_constrained_contraction_metric`.
- `Papers.arxiv_2306_09253.euclidean_and_two_sided_metric_witness`: paired Euclidean
  active-constraint witness invoking `discrete_constrained_contraction` and non-scalar two-sided
  `IsTangentMetricContracting` witness invoking `discrete_unconstrained_metric_lower_bound` and
  `discrete_constrained_contraction_metric`.
- `Papers.arxiv_2306_09253.minmax_learning_joint_witness`: `N = 1`, `M = 4` augmented-input
  active-constraint witness (`∀ m, xMeas m 0 = 1`) invoking
  `minmax_constrained_learning_convergence` with exponential parameter and quadratic-cost decay.
-/

public section

namespace Papers.arxiv_2306_09253

open scoped RealInnerProductSpace Matrix

/-- Non-degenerate 2D metric-orthogonal active-constraint witness with non-scalar metric
`M = diag(1, 4)` and non-eigenvector constraint normal `g = (1, 1)` invoking
`discrete_constrained_contraction_metric`. -/
theorem contraction_theorems_joint_witness :
    let M : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![(1 : ℝ), 4]
    let g : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ WithLp.toLp 2 ![(1 : ℝ), 1]
    let h : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun x _ ↦ (1 / 2 : ℝ) • x + WithLp.toLp 2 ![(1 : ℝ), 1 / 4]
    let x₁ : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k, -(1 / 2 : ℝ) ^ k]
    let x₂ : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if k = 0 then WithLp.toLp 2 ![(-2 : ℝ), -1 / 2] else 0
    (∀ i : ℕ, (M i).PosDef) ∧
    M 0 ≠ 1 ∧
    (∀ r : ℝ, Matrix.toEuclideanLin (M 1)⁻¹ (g 1 0) ≠ r • g 1 0) ∧
    x₁ 0 ≠ x₂ 0 ∧
    IsFeasibleState g h 0 (x₁ 0) ∧
    IsFeasibleState g h 0 (x₂ 0) ∧
    (∀ i z, IsFeasibleState g h i z →
      IsTangentMetricUpperContracting g M (fderiv ℝ (fun w ↦ f w i) z)
        i (activeConstraints g h i z) (1 / 2)) ∧
    (∀ i : ℕ, ∃ (A : Finset (Fin 1)) (lam : Fin 1 → ℝ),
      A = {0} ∧ lam 0 = -1 ∧ lam 0 < 0 ∧
      IsMetricConstrainedStep M f g h i (x₁ i) (x₁ (i + 1)) A lam) ∧
    (∀ i : ℕ, ∃ (A : Finset (Fin 1)) (lam : Fin 1 → ℝ),
      IsMetricConstrainedStep M f g h i (x₂ i) (x₂ (i + 1)) A lam) ∧
    (∀ k : ℕ, Real.sqrt ⟪x₁ k - x₂ k, Matrix.toEuclideanLin (M k) (x₁ k - x₂ k)⟫ ≤
      (1 / 2 : ℝ) ^ k *
        Real.sqrt ⟪x₁ 0 - x₂ 0, Matrix.toEuclideanLin (M 0) (x₁ 0 - x₂ 0)⟫) := by
  intro M g h f x₁ x₂
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1 / 4]
  have hM_pd : ∀ i : ℕ, (M i).PosDef := fun _ ↦
    Matrix.posDef_diagonal_iff.mpr fun j ↦ by fin_cases j <;> norm_num
  have hM_ne : M 0 ≠ 1 := by
    intro hEq
    have h11 := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 1) hEq
    simp [M] at h11
  have hMinv : ∀ i : ℕ, (M (i + 1))⁻¹ = Matrix.diagonal ![(1 : ℝ), 1 / 4] := fun _ ↦
    Matrix.inv_eq_right_inv (by
      ext a b; fin_cases a <;> fin_cases b <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two])
  have hMinv_g : ∀ i : ℕ,
      Matrix.toEuclideanLin (M (i + 1))⁻¹ (g (i + 1) 0) =
        WithLp.toLp 2 ![(1 : ℝ), 1 / 4] := by
    intro i; rw [hMinv i]; ext j
    fin_cases j <;> simp [g, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hg_not_eig : ∀ r : ℝ, Matrix.toEuclideanLin (M 1)⁻¹ (g 1 0) ≠ r • g 1 0 := by
    intro r hEq
    rw [hMinv_g 0] at hEq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hEq
    simp [g] at h0 h1
    linarith
  have hx_ne : x₁ 0 ≠ x₂ 0 := by
    intro hEq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    simp [x₁, x₂] at h0
    linarith
  have hx₁₀ : IsFeasibleState g h 0 (x₁ 0) := by
    rw [isFeasibleState_iff]; intro l; fin_cases l
    simp [g, h, x₁, PiLp.inner_apply, Fin.sum_univ_two]
  have hx₂₀ : IsFeasibleState g h 0 (x₂ 0) := by
    rw [isFeasibleState_iff]; intro l; fin_cases l
    simp [g, h, x₂, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hf_fderiv : ∀ (i : ℕ) (z : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun w ↦ f w i) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _) z := fun _ z ↦
    ((hasFDerivAt_id z).const_smul (1 / 2 : ℝ)).add_const c
  have hJ_M : ∀ (i : ℕ) (z : EuclideanSpace ℝ (Fin 2)), IsFeasibleState g h i z →
      IsTangentMetricUpperContracting g M (fderiv ℝ (fun w ↦ f w i) z)
        i (activeConstraints g h i z) (1 / 2) := by
    intro i z _; rw [isTangentMetricUpperContracting_iff]; intro dx _
    rw [(hf_fderiv i z).fderiv]
    simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.smul_apply, LinearMap.id_apply, map_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    exact le_of_eq (by ring)
  have htraj₁_ext : ∀ i : ℕ, ∃ (A : Finset (Fin 1)) (lam : Fin 1 → ℝ),
      A = {0} ∧ lam 0 = -1 ∧ lam 0 < 0 ∧
      IsMetricConstrainedStep M f g h i (x₁ i) (x₁ (i + 1)) A lam := by
    intro i
    refine ⟨{0}, fun _ ↦ -1, rfl, rfl, by norm_num, (isMetricConstrainedStep_iff ..).mpr
      ⟨?_, ?_, ?_, fun _ _ ↦ by norm_num,
       fun l hl ↦ absurd (Finset.mem_singleton.mpr (Subsingleton.elim l 0)) hl⟩⟩
    · rw [Finset.sum_singleton, hMinv_g i]
      ext j; fin_cases j <;> simp [f, x₁, pow_succ']
    · rw [isFeasibleState_iff]; intro l; fin_cases l
      simp [g, h, x₁, PiLp.inner_apply, Fin.sum_univ_two]
    · intro l hl; rcases Finset.mem_singleton.mp hl with rfl
      simp [mem_activeConstraints_iff, linearConstraintVal_apply, g, h, x₁, PiLp.inner_apply,
        Fin.sum_univ_two]
  have htraj₂_M : ∀ i : ℕ, ∃ (A : Finset (Fin 1)) (lam : Fin 1 → ℝ),
      IsMetricConstrainedStep M f g h i (x₂ i) (x₂ (i + 1)) A lam := by
    intro i; cases i with
    | zero =>
      refine ⟨∅, fun _ ↦ 0, (isMetricConstrainedStep_iff ..).mpr ⟨?_, ?_,
        fun _ hl ↦ absurd hl (Finset.notMem_empty _),
        fun _ hl ↦ absurd hl (Finset.notMem_empty _), fun _ _ ↦ rfl⟩⟩
      · ext j; fin_cases j <;> simp [f, x₂]; norm_num
      · rw [isFeasibleState_iff]; intro l; fin_cases l; simp [x₂, h]
    | succ i =>
      refine ⟨{0}, fun _ ↦ -1, (isMetricConstrainedStep_iff ..).mpr ⟨?_, ?_, ?_,
        fun _ _ ↦ by norm_num,
        fun l hl ↦ absurd (Finset.mem_singleton.mpr (Subsingleton.elim l 0)) hl⟩⟩
      · rw [Finset.sum_singleton, hMinv_g (i + 1)]
        ext j; fin_cases j <;> simp [f, x₂]
      · rw [isFeasibleState_iff]; intro l; fin_cases l; simp [x₂, h]
      · intro l hl; rcases Finset.mem_singleton.mp hl with rfl
        simp [mem_activeConstraints_iff, linearConstraintVal_apply, x₂, h]
  exact ⟨hM_pd, hM_ne, hg_not_eig, hx_ne, hx₁₀, hx₂₀, hJ_M, htraj₁_ext, htraj₂_M,
    discrete_constrained_contraction_metric (by norm_num : (0 : ℝ) ≤ 1 / 2) hM_pd
      (fun i z _ ↦ (hf_fderiv i z).differentiableAt) hJ_M hx₁₀ hx₂₀
      (fun i ↦ let ⟨A, lam, _, _, _, hs⟩ := htraj₁_ext i; ⟨A, lam, hs⟩) htraj₂_M⟩

/-- Paired positive witnesses for Euclidean constrained contraction
(`discrete_constrained_contraction`) and two-sided non-scalar metric contraction
(`IsTangentMetricContracting`, `discrete_unconstrained_metric_lower_bound`, and
`discrete_constrained_contraction_metric`). -/
theorem euclidean_and_two_sided_metric_witness :
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun x _ ↦ (1 / 2 : ℝ) • x + WithLp.toLp 2 ![(0 : ℝ), 1]
    let g₁ : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ WithLp.toLp 2 ![(0 : ℝ), 1]
    let h₁ : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    let x₁ : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k, 0]
    let x₂ : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if k = 0 then WithLp.toLp 2 ![(0 : ℝ), -2] else 0
    let M : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![(1 : ℝ), 4]
    let f₂ : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun x _ ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) * x 0, (1 / 4 : ℝ) * x 1]
    let g₂ : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let h₂ : ℕ → Fin 1 → ℝ := fun _ _ ↦ -1
    let u₁ : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k, (1 / 4 : ℝ) ^ k]
    let u₂ : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    (x₁ 0 ≠ x₂ 0 ∧
      IsFeasibleState g₁ h₁ 0 (x₁ 0) ∧
      IsFeasibleState g₁ h₁ 0 (x₂ 0) ∧
      (∀ i z, IsFeasibleState g₁ h₁ i z →
        IsTangentMetricUpperContracting g₁ (fun _ ↦ 1) (fderiv ℝ (fun w ↦ f₁ w i) z)
          i (activeConstraints g₁ h₁ i z) (1 / 2)) ∧
      (∀ i : ℕ, ∃ (A : Finset (Fin 1)) (lam : Fin 1 → ℝ),
        A = {0} ∧ lam 0 = -1 ∧ lam 0 < 0 ∧
        IsConstrainedStep f₁ g₁ h₁ i (x₁ i) (x₁ (i + 1)) A lam) ∧
      (∀ i : ℕ, ∃ (A : Finset (Fin 1)) (lam : Fin 1 → ℝ),
        IsConstrainedStep f₁ g₁ h₁ i (x₂ i) (x₂ (i + 1)) A lam) ∧
      (∀ k : ℕ, ‖x₁ k - x₂ k‖ ≤ (1 / 2 : ℝ) ^ k * ‖x₁ 0 - x₂ 0‖)) ∧
    ((∀ i : ℕ, (M i).PosDef) ∧
      M 0 ≠ 1 ∧
      u₁ 0 ≠ u₂ 0 ∧
      (∀ i z, IsFeasibleState g₂ h₂ i z →
        IsTangentMetricContracting g₂ M (fderiv ℝ (fun w ↦ f₂ w i) z)
          i (activeConstraints g₂ h₂ i z) (1 / 4) (1 / 2)) ∧
      (∀ k : ℕ,
        (1 / 4 : ℝ) ^ k *
          Real.sqrt ⟪u₁ 0 - u₂ 0, Matrix.toEuclideanLin (M 0) (u₁ 0 - u₂ 0)⟫ ≤
        Real.sqrt ⟪u₁ k - u₂ k, Matrix.toEuclideanLin (M k) (u₁ k - u₂ k)⟫) ∧
      (∀ k : ℕ,
        Real.sqrt ⟪u₁ k - u₂ k, Matrix.toEuclideanLin (M k) (u₁ k - u₂ k)⟫ ≤
        (1 / 2 : ℝ) ^ k *
          Real.sqrt ⟪u₁ 0 - u₂ 0, Matrix.toEuclideanLin (M 0) (u₁ 0 - u₂ 0)⟫)) := by
  intro f₁ g₁ h₁ x₁ x₂ M f₂ g₂ h₂ u₁ u₂
  let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hf₁_fderiv : ∀ (i : ℕ) (z : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun w ↦ f₁ w i) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _) z := fun _ z ↦
    ((hasFDerivAt_id z).const_smul (1 / 2 : ℝ)).add_const c₁
  have hJ₁ : ∀ (i : ℕ) (z : EuclideanSpace ℝ (Fin 2)), IsFeasibleState g₁ h₁ i z →
      IsTangentMetricUpperContracting g₁ (fun _ ↦ 1) (fderiv ℝ (fun w ↦ f₁ w i) z)
        i (activeConstraints g₁ h₁ i z) (1 / 2) := by
    intro i z _; rw [isTangentMetricUpperContracting_iff]; intro dx _
    rw [(hf₁_fderiv i z).fderiv, Matrix.toLpLin_one, LinearMap.id_apply]
    simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    exact le_of_eq (by ring)
  have hx_ne : x₁ 0 ≠ x₂ 0 := by
    intro hEq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    simp [x₁, x₂] at h0
  have hx₁₀ : IsFeasibleState g₁ h₁ 0 (x₁ 0) := by
    rw [isFeasibleState_iff]; intro l; fin_cases l
    simp [g₁, h₁, x₁, PiLp.inner_apply, Fin.sum_univ_two]
  have hx₂₀ : IsFeasibleState g₁ h₁ 0 (x₂ 0) := by
    rw [isFeasibleState_iff]; intro l; fin_cases l
    simp [g₁, h₁, x₂, PiLp.inner_apply, Fin.sum_univ_two]
  have htraj₁_euc : ∀ i : ℕ, ∃ (A : Finset (Fin 1)) (lam : Fin 1 → ℝ),
      A = {0} ∧ lam 0 = -1 ∧ lam 0 < 0 ∧
      IsConstrainedStep f₁ g₁ h₁ i (x₁ i) (x₁ (i + 1)) A lam := by
    intro i
    refine ⟨{0}, fun _ ↦ -1, rfl, rfl, by norm_num, (isConstrainedStep_iff ..).mpr
      ⟨?_, ?_, ?_, fun _ _ ↦ by norm_num,
       fun l hl ↦ absurd (Finset.mem_singleton.mpr (Subsingleton.elim l 0)) hl⟩⟩
    · ext j; fin_cases j <;> simp [f₁, g₁, x₁, pow_succ']
    · rw [isFeasibleState_iff]; intro l; fin_cases l
      simp [g₁, h₁, x₁, PiLp.inner_apply, Fin.sum_univ_two]
    · intro l hl; rcases Finset.mem_singleton.mp hl with rfl
      simp [mem_activeConstraints_iff, linearConstraintVal_apply, g₁, h₁, x₁, PiLp.inner_apply,
        Fin.sum_univ_two]
  have htraj₂_euc : ∀ i : ℕ, ∃ (A : Finset (Fin 1)) (lam : Fin 1 → ℝ),
      IsConstrainedStep f₁ g₁ h₁ i (x₂ i) (x₂ (i + 1)) A lam := by
    intro i; cases i with
    | zero =>
      refine ⟨∅, fun _ ↦ 0, (isConstrainedStep_iff ..).mpr ⟨?_, ?_,
        fun _ hl ↦ absurd hl (Finset.notMem_empty _),
        fun _ hl ↦ absurd hl (Finset.notMem_empty _), fun _ _ ↦ rfl⟩⟩
      · ext j; fin_cases j <;> simp [f₁, x₂]
      · rw [isFeasibleState_iff]; intro l; fin_cases l; simp [x₂, h₁]
    | succ i =>
      refine ⟨{0}, fun _ ↦ -1, (isConstrainedStep_iff ..).mpr ⟨?_, ?_, ?_, fun _ _ ↦ by norm_num,
        fun l hl ↦ absurd (Finset.mem_singleton.mpr (Subsingleton.elim l 0)) hl⟩⟩
      · ext j; fin_cases j <;> simp [f₁, g₁, x₂]
      · rw [isFeasibleState_iff]; intro l; fin_cases l; simp [x₂, h₁]
      · intro l hl; rcases Finset.mem_singleton.mp hl with rfl
        simp [mem_activeConstraints_iff, linearConstraintVal_apply, x₂, h₁]
  have hM_pd : ∀ i : ℕ, (M i).PosDef := fun _ ↦
    Matrix.posDef_diagonal_iff.mpr fun j ↦ by fin_cases j <;> norm_num
  have hM_ne : M 0 ≠ 1 := by
    intro hEq
    have h11 := congr_arg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 1) hEq
    simp [M] at h11
  have hu_ne : u₁ 0 ≠ u₂ 0 := by
    intro hEq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    simp [u₁, u₂] at h0
  let Llin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanLin (Matrix.diagonal ![(1 / 2 : ℝ), 1 / 4])
  let Lclm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Llin.toContinuousLinearMap
  have hL_eq : ∀ (i : ℕ) (w : EuclideanSpace ℝ (Fin 2)), f₂ w i = Lclm w := by
    intro _ w; ext j
    fin_cases j <;> simp [f₂, Lclm, Llin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hf₂_fderiv : ∀ (i : ℕ) (z : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun w ↦ f₂ w i) Lclm z := fun i z ↦ by
    have hfn : (fun w ↦ f₂ w i) = (fun w ↦ Lclm w) := funext (hL_eq i)
    rw [hfn]; exact Lclm.hasFDerivAt
  have hJ₂_all : ∀ (i : ℕ) (A : Finset (Fin 1)),
      IsTangentMetricContracting g₂ M Llin i A (1 / 4) (1 / 2) := by
    intro i A; rw [isTangentMetricContracting_iff]; intro dx _
    have hdxM : ⟪dx, Matrix.toEuclideanLin (M i) dx⟫ = dx 0 ^ 2 + 4 * dx 1 ^ 2 := by
      simp [M, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      ring
    have hLdxM : ⟪Llin dx, Matrix.toEuclideanLin (M (i + 1)) (Llin dx)⟫ =
        (1 / 4 : ℝ) * dx 0 ^ 2 + (1 / 4 : ℝ) * dx 1 ^ 2 := by
      simp [M, Llin, PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal]
      ring
    rw [hdxM, hLdxM]
    constructor <;> nlinarith [sq_nonneg (dx 0), sq_nonneg (dx 1)]
  have hJ₂ : ∀ (i : ℕ) (z : EuclideanSpace ℝ (Fin 2)), IsFeasibleState g₂ h₂ i z →
      IsTangentMetricContracting g₂ M (fderiv ℝ (fun w ↦ f₂ w i) z)
        i (activeConstraints g₂ h₂ i z) (1 / 4) (1 / 2) := by
    intro i z _; rw [(hf₂_fderiv i z).fderiv]; exact hJ₂_all i _
  have hfeas₂_all : ∀ (i : ℕ) (z : EuclideanSpace ℝ (Fin 2)), IsFeasibleState g₂ h₂ i z := by
    intro i z; rw [isFeasibleState_iff]; intro l; simp [g₂, h₂]
  have hu₁_step : ∀ i : ℕ, u₁ (i + 1) = f₂ (u₁ i) i := by
    intro i; ext j; fin_cases j <;> simp [f₂, u₁, pow_succ']
  have hu₂_step : ∀ i : ℕ, u₂ (i + 1) = f₂ (u₂ i) i := by
    intro i; ext j; fin_cases j <;> simp [f₂, u₂]
  have htwo := discrete_unconstrained_metric_lower_bound
    (M := M) (f := f₂) (g := g₂) (J := fun _ ↦ Llin) (b := fun _ ↦ 0) (A := fun _ ↦ ∅)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun i ↦ (hM_pd i).posSemidef)
    (fun i x ↦ by rw [hL_eq i x, add_zero]; rfl)
    (fun i ↦ hJ₂_all i ∅) hu₁_step hu₂_step
    (fun i ↦ (mem_activeTangentSubspace_iff g₂ i ∅ _).mpr fun _ hl ↦
      absurd hl (Finset.notMem_empty _))
  have hJ₂_upper : ∀ (i : ℕ) (z : EuclideanSpace ℝ (Fin 2)), IsFeasibleState g₂ h₂ i z →
      IsTangentMetricUpperContracting g₂ M (fderiv ℝ (fun w ↦ f₂ w i) z)
        i (activeConstraints g₂ h₂ i z) (1 / 2) := by
    intro i z hz; rw [isTangentMetricUpperContracting_iff]; intro dx hdx
    exact ((isTangentMetricContracting_iff ..).mp (hJ₂ i z hz) dx hdx).2
  have hu₁_mstep : ∀ i : ℕ, ∃ (A : Finset (Fin 1)) (lam : Fin 1 → ℝ),
      IsMetricConstrainedStep M f₂ g₂ h₂ i (u₁ i) (u₁ (i + 1)) A lam := fun i ↦
    ⟨∅, fun _ ↦ 0, (isMetricConstrainedStep_iff ..).mpr ⟨by simp [hu₁_step i], hfeas₂_all _ _,
      fun _ hl ↦ absurd hl (Finset.notMem_empty _),
      fun _ hl ↦ absurd hl (Finset.notMem_empty _), fun _ _ ↦ rfl⟩⟩
  have hu₂_mstep : ∀ i : ℕ, ∃ (A : Finset (Fin 1)) (lam : Fin 1 → ℝ),
      IsMetricConstrainedStep M f₂ g₂ h₂ i (u₂ i) (u₂ (i + 1)) A lam := fun i ↦
    ⟨∅, fun _ ↦ 0, (isMetricConstrainedStep_iff ..).mpr ⟨by simp [hu₂_step i], hfeas₂_all _ _,
      fun _ hl ↦ absurd hl (Finset.notMem_empty _),
      fun _ hl ↦ absurd hl (Finset.notMem_empty _), fun _ _ ↦ rfl⟩⟩
  exact ⟨⟨hx_ne, hx₁₀, hx₂₀, hJ₁, htraj₁_euc, htraj₂_euc,
      discrete_constrained_contraction (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (fun i z _ ↦ (hf₁_fderiv i z).differentiableAt) hJ₁ hx₁₀ hx₂₀
        (fun i ↦ let ⟨A, lam, _, _, _, hs⟩ := htraj₁_euc i; ⟨A, lam, hs⟩) htraj₂_euc⟩,
    ⟨hM_pd, hM_ne, hu_ne, hJ₂, fun k ↦ (htwo k).1,
      discrete_constrained_contraction_metric (by norm_num : (0 : ℝ) ≤ 1 / 2) hM_pd
        (fun i z _ ↦ (hf₂_fderiv i z).differentiableAt) hJ₂_upper (hfeas₂_all 0 _)
        (hfeas₂_all 0 _) hu₁_mstep hu₂_mstep⟩⟩

/-- Genuine augmented-input active-constraint witness for Theorem 2
(`minmax_constrained_learning_convergence`): for a 2-piece `min` MinMax network
(`N = 1`, `J = 1`, `K = ![2]`, `M = 4`) with distinct augmented inputs
${\bf x}_0 = (1, 2)$, ${\bf x}_1 = (1, -2)$, ${\bf x}_2 = (1, 1)$, ${\bf x}_3 = (1, -1)$
(`∀ m, xMeas m 0 = 1`), $y_m = 1$, $\alpha = (1/4, 1/4, 1/2, 1/2)$,
$k^*(m, 0) = 0$ for $m \in \{0, 1\}$ and $k^*(m, 0) = 1$ for $m \in \{2, 3\}$, and tied edge
trajectory $w_0^i = w_1^i = (1 - (11/16)^i, 0)$ starting from $w_0^0 = w_1^0 = 0$:
1. At every step $i$, `EdgeStayFeasible` holds and `IsConstrainedMinMaxStep` holds with nonempty
   active set $A = \{l_2, l_3\}$ and $\lambda_l = -\frac{3}{32}(11/16)^i < 0$ on $A$;
2. `‖paramContractionOp K xMeas α kStar‖ ≤ 7 / 8 < 1`;
3. Invoking `minmax_constrained_learning_convergence` directly yields exponential parameter
   contraction at rate `(7 / 8) ^ k` and quadratic-cost decay at rate `(7 / 8) ^ (2 * k)`. -/
theorem minmax_learning_joint_witness :
    let K : Fin 1 → ℕ := ![2]
    let kind : Fin 1 → NeuronKind := ![.minNeuron]
    let xMeas : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 2], WithLp.toLp 2 ![(1 : ℝ), -2],
        WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(1 : ℝ), -1]]
    let yMeas : Fin 4 → ℝ := ![1, 1, 1, 1]
    let α : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 2, 1 / 2]
    let kStar : Fin 4 → (j : Fin 1) → Fin (K j) := fun m j ↦
      ⟨if m.val < 2 then 0 else 1, by fin_cases j; dsimp [K]; split_ifs <;> omega⟩
    let W : ℕ → (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun i _ _ ↦ WithLp.toLp 2 ![(1 - (11 / 16 : ℝ) ^ i), 0]
    let WStar : (j : Fin 1) → Fin (K j) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    (∀ m : Fin 4, xMeas m 0 = 1) ∧
    W 0 0 ⟨0, by dsimp [K]; omega⟩ = 0 ∧
    W 0 0 ⟨1, by dsimp [K]; omega⟩ = 0 ∧
    (∀ i : ℕ, ∀ m : Fin 4, ∀ j : Fin 1,
      EdgeStayFeasible (kind j) (W i j) (xMeas m) (kStar m j)) ∧
    (∀ i : ℕ, ∃ (A : Finset (EdgeConstraintIdx K 4 kStar))
        (lam : EdgeConstraintIdx K 4 kStar → ℝ),
      A.Nonempty ∧ (∀ l ∈ A, lam l < 0) ∧
      IsConstrainedStep
        (fun v t ↦ fixedPieceUnconstrainedStep K ((fun _ ↦ xMeas) t) ((fun _ ↦ yMeas) t)
          ((fun _ ↦ α) t) kStar v)
        (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) i
        (paramPack (W i)) (paramPack (W (i + 1))) A lam) ∧
    (∀ i : ℕ, IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar i (W i) (W (i + 1))) ∧
    ‖paramContractionOp K xMeas α kStar‖ ≤ 7 / 8 ∧
    (∀ k : ℕ, ‖paramPack (W k) - paramPack WStar‖ ≤
      (7 / 8 : ℝ) ^ k * ‖paramPack (W 0) - paramPack WStar‖) ∧
    (∀ k : ℕ, @quadraticCost 1 1 4 K
      (fun j ↦ by fin_cases j; dsimp [K]; infer_instance) kind (W k) xMeas yMeas α ≤
      ‖paramPack (W 0) - paramPack WStar‖ ^ 2 * (7 / 8 : ℝ) ^ (2 * k)) := by
  intro K kind xMeas yMeas α kStar W WStar
  have : ∀ j, NeZero (K j) := fun j ↦ by fin_cases j; dsimp [K]; infer_instance
  let l₂ : EdgeConstraintIdx K 4 kStar := ⟨(2, ⟨0, ⟨0, by dsimp [K]; omega⟩⟩), by decide⟩
  let l₃ : EdgeConstraintIdx K 4 kStar := ⟨(3, ⟨0, ⟨0, by dsimp [K]; omega⟩⟩), by decide⟩
  have hl_ne : l₂ ≠ l₃ := by
    intro h; have := congr_arg (fun l ↦ l.1.1) h; simp [l₂, l₃] at this
  have hx_aug : ∀ m : Fin 4, xMeas m 0 = 1 := fun m ↦ by fin_cases m <;> rfl
  have hfeas_const : ∀ (c : ℝ) (m : Fin 4) (j : Fin 1),
      EdgeStayFeasible (kind j) (fun _ : Fin (K j) ↦ WithLp.toLp 2 ![c, 0])
        (xMeas m) (kStar m j) := fun c m j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    dsimp only [kind, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    rw [edgeStayFeasible_min_iff]; intro k; simp
  have hnet_const : ∀ (c : ℝ) (m : Fin 4),
      networkEval K kind (fun _ _ ↦ WithLp.toLp 2 ![c, 0]) (xMeas m) = c := fun c m ↦ by
    have hact : ∀ j : Fin 1, IsActiveBasicIndex (kind j)
        (fun _ : Fin (K j) ↦ WithLp.toLp 2 ![c, 0]) (xMeas m) (kStar m j) := fun j ↦
      (edgeStayFeasible_iff_isActiveBasicIndex ..).mp (hfeas_const c m j)
    rw [← sum_inner_activationVec_eq_networkEval hact, Fin.sum_univ_one,
      Finset.sum_eq_single_of_mem (kStar m 0) (Finset.mem_univ _)
        (fun k _ hk ↦ by simp [activationVec_of_ne hk]), activationVec_self]
    fin_cases m <;> simp [xMeas, PiLp.inner_apply, Fin.sum_univ_two]
  have hstep_ext : ∀ i : ℕ, ∃ (A : Finset (EdgeConstraintIdx K 4 kStar))
      (lam : EdgeConstraintIdx K 4 kStar → ℝ),
      A.Nonempty ∧ (∀ l ∈ A, lam l < 0) ∧
      IsConstrainedStep
        (fun v t ↦ fixedPieceUnconstrainedStep K ((fun _ ↦ xMeas) t) ((fun _ ↦ yMeas) t)
          ((fun _ ↦ α) t) kStar v)
        (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar) (fun _ _ ↦ 0) i
        (paramPack (W i)) (paramPack (W (i + 1))) A lam := by
    intro i
    let A : Finset (EdgeConstraintIdx K 4 kStar) := {l₂, l₃}
    let lam : EdgeConstraintIdx K 4 kStar → ℝ :=
      fun l ↦ if l ∈ A then -(3 / 32 : ℝ) * (11 / 16 : ℝ) ^ i else 0
    have hlam_neg : ∀ l ∈ A, lam l < 0 := fun l hl ↦ by
      simp only [lam, hl, ↓reduceIte]
      exact mul_neg_of_neg_of_pos (by norm_num) (by positivity)
    refine ⟨A, lam, ⟨l₂, Finset.mem_insert_self l₂ {l₃}⟩, hlam_neg,
      (isConstrainedStep_iff ..).mpr
        ⟨?_, (isFeasibleState_edgeConstraintNormal_iff K kind (fun _ ↦ xMeas) kStar
          (i + 1) (W (i + 1))).mpr (hfeas_const _), ?_,
        fun l hl ↦ (hlam_neg l hl).le,
        fun l hl ↦ by simp [lam, hl]⟩⟩
    · have hact : ∀ m j, IsActiveBasicIndex (kind j) (W i j) (xMeas m) (kStar m j) :=
        fun m j ↦ (edgeStayFeasible_iff_isActiveBasicIndex ..).mp (hfeas_const _ m j)
      rw [show fixedPieceUnconstrainedStep K xMeas yMeas α kStar (paramPack (W i)) =
        paramPack (unconstrainedGradStep K kind xMeas yMeas α kStar (W i)) from
        (paramPack_unconstrainedGradStep_eq_fixedPiece K kind xMeas yMeas α kStar (W i)
          hact).symm, Finset.sum_pair hl_ne]
      let diff := paramPack (W (i + 1)) -
        (paramPack (unconstrainedGradStep K kind xMeas yMeas α kStar (W i)) +
          (lam l₂ • edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar (i + 1) l₂ +
           lam l₃ • edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar (i + 1) l₃))
      suffices hinner : ∀ v : EuclideanSpace ℝ (ParamIdx K 1), ⟪v, diff⟫ = 0 from
        sub_eq_zero.mp (inner_self_eq_zero.mp (hinner diff))
      intro v; rw [inner_sub_right, inner_add_right, inner_add_right, inner_smul_right,
        inner_smul_right,
        real_inner_comm (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar (i + 1) l₂) v,
        real_inner_comm (edgeConstraintNormal K kind (fun _ ↦ xMeas) kStar (i + 1) l₃) v,
        inner_edgeConstraintNormal, inner_edgeConstraintNormal, inner_paramUnpack_eq_sum,
        inner_paramUnpack_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one]
      dsimp only [kind, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      have hpair : (Finset.univ : Finset (Fin (K 0))) = {0, ⟨1, by dsimp [K]; omega⟩} := by
        ext k; fin_cases k <;> simp
      have hsum2 : ∀ f : Fin (K 0) → ℝ,
          (∑ k : Fin (K 0), f k) = f 0 + f ⟨1, by dsimp [K]; omega⟩ := fun f ↦ by
        rw [hpair, Finset.sum_pair (Fin.ne_of_val_ne (by simp))]
      have hlam2 : lam l₂ = -(3 / 32 : ℝ) * (11 / 16 : ℝ) ^ i := by
        simp [lam, A]
      have hlam3 : lam l₃ = -(3 / 32 : ℝ) * (11 / 16 : ℝ) ^ i := by
        simp [lam, A]
      rw [hsum2, hsum2, hlam2, hlam3]
      simp [W, unconstrainedGradStep_apply, Fin.sum_univ_four,
        activationVec_apply, xMeas, α, yMeas, kStar, l₂, l₃, PiLp.inner_apply, Fin.sum_univ_two,
        pow_succ']; ring
    · intro l hl
      rw [mem_activeConstraints_iff, linearConstraintVal_apply, add_zero,
        inner_edgeConstraintNormal_paramPack]
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · simp [kind, W, xMeas, kStar, l₂]
      · rcases Finset.mem_singleton.mp hl' with rfl
        simp [kind, W, xMeas, kStar, l₃]
  have hop : ‖paramContractionOp K xMeas α kStar‖ ≤ 7 / 8 := by
    rw [ContinuousLinearMap.opNorm_le_iff (by norm_num)]; intro v
    let k1 : Fin (K 0) := ⟨1, by dsimp [K]; omega⟩
    have hpair : (Finset.univ : Finset (Fin (K 0))) = {0, k1} := by
      ext k; fin_cases k <;> simp [k1]
    have hsum_param : ∀ f : ParamIdx K 1 → ℝ,
        (∑ p : ParamIdx K 1, f p) =
          f ⟨0, (0, 0)⟩ + f ⟨0, (0, 1)⟩ + (f ⟨0, (k1, 0)⟩ + f ⟨0, (k1, 1)⟩) := fun f ↦ by
      rw [Fintype.sum_sigma, Fin.sum_univ_one]
      simp only [Fintype.sum_prod_type]
      rw [hpair, Finset.sum_pair (Fin.ne_of_val_ne (by simp [k1])),
        Fin.sum_univ_two, Fin.sum_univ_two]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, hsum_param, hsum_param]
    simp only [Real.norm_eq_abs, sq_abs]
    have hv00 : (paramContractionOp K xMeas α kStar v) ⟨0, (0, 0)⟩ =
        (7 / 8 : ℝ) * v ⟨0, (0, 0)⟩ := by
      rw [paramContractionOp_apply, PiLp.sub_apply, Fin.sum_univ_four]
      simp only [inner_activationParamVec_eq_sum]
      simp [α, xMeas, kStar, PiLp.inner_apply, Fin.sum_univ_two, Fin.ext_iff]; ring
    have hv01 : (paramContractionOp K xMeas α kStar v) ⟨0, (0, 1)⟩ =
        (1 / 2 : ℝ) * v ⟨0, (0, 1)⟩ := by
      rw [paramContractionOp_apply, PiLp.sub_apply, Fin.sum_univ_four]
      simp only [inner_activationParamVec_eq_sum]
      simp [α, xMeas, kStar, PiLp.inner_apply, Fin.sum_univ_two, Fin.ext_iff]; ring
    have hv10 : (paramContractionOp K xMeas α kStar v) ⟨0, (k1, 0)⟩ =
        (1 / 2 : ℝ) * v ⟨0, (k1, 0)⟩ := by
      rw [paramContractionOp_apply, PiLp.sub_apply, Fin.sum_univ_four]
      simp only [inner_activationParamVec_eq_sum]
      simp [α, xMeas, kStar, k1, PiLp.inner_apply, Fin.sum_univ_two, Fin.ext_iff]; ring
    have hv11 : (paramContractionOp K xMeas α kStar v) ⟨0, (k1, 1)⟩ =
        (1 / 2 : ℝ) * v ⟨0, (k1, 1)⟩ := by
      rw [paramContractionOp_apply, PiLp.sub_apply, Fin.sum_univ_four]
      simp only [inner_activationParamVec_eq_sum]
      simp [α, xMeas, kStar, k1, PiLp.inner_apply, Fin.sum_univ_two, Fin.ext_iff]; ring
    rw [hv00, hv01, hv10, hv11]
    have hnn : 0 ≤ v ⟨0, (0, 0)⟩ ^ 2 + v ⟨0, (0, 1)⟩ ^ 2 +
        (v ⟨0, (k1, 0)⟩ ^ 2 + v ⟨0, (k1, 1)⟩ ^ 2) := by positivity
    have hsq : ((7 / 8 : ℝ) * v ⟨0, (0, 0)⟩) ^ 2 + ((1 / 2 : ℝ) * v ⟨0, (0, 1)⟩) ^ 2 +
        (((1 / 2 : ℝ) * v ⟨0, (k1, 0)⟩) ^ 2 + ((1 / 2 : ℝ) * v ⟨0, (k1, 1)⟩) ^ 2) ≤
        ((7 / 8 : ℝ) * Real.sqrt (v ⟨0, (0, 0)⟩ ^ 2 + v ⟨0, (0, 1)⟩ ^ 2 +
          (v ⟨0, (k1, 0)⟩ ^ 2 + v ⟨0, (k1, 1)⟩ ^ 2))) ^ 2 := by
      nlinarith [Real.sq_sqrt hnn, sq_nonneg (v ⟨0, (0, 1)⟩), sq_nonneg (v ⟨0, (k1, 0)⟩),
        sq_nonneg (v ⟨0, (k1, 1)⟩)]
    calc Real.sqrt (((7 / 8 : ℝ) * v ⟨0, (0, 0)⟩) ^ 2 + ((1 / 2 : ℝ) * v ⟨0, (0, 1)⟩) ^ 2 +
            (((1 / 2 : ℝ) * v ⟨0, (k1, 0)⟩) ^ 2 + ((1 / 2 : ℝ) * v ⟨0, (k1, 1)⟩) ^ 2))
        ≤ Real.sqrt (((7 / 8 : ℝ) * Real.sqrt (v ⟨0, (0, 0)⟩ ^ 2 + v ⟨0, (0, 1)⟩ ^ 2 +
            (v ⟨0, (k1, 0)⟩ ^ 2 + v ⟨0, (k1, 1)⟩ ^ 2))) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = _ := Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  obtain ⟨WStar', ⟨_, _, hconv, _, _⟩, _⟩ :=
    minmax_constrained_learning_convergence K kind xMeas yMeas α kStar
      (by norm_num) (by norm_num) hop
  have hstepStar : ∀ i : ℕ, IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas)
      (fun _ ↦ α) kStar i WStar WStar := by
    intro i
    refine (isConstrainedMinMaxStep_iff ..).mpr ⟨∅, fun _ ↦ 0, (isConstrainedStep_iff ..).mpr ⟨?_,
      (isFeasibleState_edgeConstraintNormal_iff K kind (fun _ ↦ xMeas) kStar (i + 1) WStar).mpr
        (hfeas_const 1),
      fun _ hl ↦ absurd hl (Finset.notMem_empty _),
      fun _ hl ↦ absurd hl (Finset.notMem_empty _), fun _ _ ↦ rfl⟩⟩
    have hactS : ∀ m j, IsActiveBasicIndex (kind j) (WStar j) (xMeas m) (kStar m j) :=
      fun m j ↦ (edgeStayFeasible_iff_isActiveBasicIndex ..).mp (hfeas_const 1 m j)
    simp only [Finset.sum_empty, add_zero]
    rw [← paramPack_unconstrainedGradStep_eq_fixedPiece K kind xMeas yMeas α kStar WStar hactS]
    apply congr_arg paramPack; funext j k; ext r
    fin_cases j; fin_cases k <;> fin_cases r <;>
      (rw [unconstrainedGradStep_apply, Fin.sum_univ_four,
        hnet_const 1 0, hnet_const 1 1, hnet_const 1 2, hnet_const 1 3];
        simp [activationVec_apply, WStar, xMeas, α, yMeas, kStar])
  have hWStar_eq : WStar' = WStar := by
    have h1 := (hconv (fun _ ↦ WStar) (hfeas_const 1) hstepStar).1 1
    simp only [pow_one] at h1
    have h0 : ‖paramPack WStar - paramPack WStar'‖ = 0 := by
      nlinarith [norm_nonneg (paramPack WStar - paramPack WStar')]
    simpa only [paramUnpack_paramPack] using
      (congr_arg paramUnpack (sub_eq_zero.mp (norm_le_zero_iff.mp h0.le))).symm
  have htraj : ∀ i, IsConstrainedMinMaxStep K kind (fun _ ↦ xMeas) (fun _ ↦ yMeas) (fun _ ↦ α)
      kStar i (W i) (W (i + 1)) := fun i ↦
    let ⟨A, lam, _, _, hs⟩ := hstep_ext i
    (isConstrainedMinMaxStep_iff ..).mpr ⟨A, lam, hs⟩
  obtain ⟨hparam, hcost⟩ := hconv W (hfeas_const _) htraj
  rw [hWStar_eq] at hparam hcost
  refine ⟨hx_aug,
    by ext r; fin_cases r <;> simp [W],
    by ext r; fin_cases r <;> simp [W],
    fun i ↦ hfeas_const _, hstep_ext, htraj, hop, hparam, hcost (by
      rw [quadraticCost_apply, Fin.sum_univ_four,
        hnet_const 1 0, hnet_const 1 1, hnet_const 1 2, hnet_const 1 3]
      simp [yMeas])⟩

end Papers.arxiv_2306_09253
