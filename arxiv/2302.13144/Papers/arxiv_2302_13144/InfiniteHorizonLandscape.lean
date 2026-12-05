module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyuan Zhang, Tamer Başar, "Revisiting
   LQR Control from the Perspective of Receding-Horizon Policy Gradient", arXiv:2302.13144,
   https://arxiv.org/abs/2302.13144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.Perturbation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2302_13144.Formulation
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.PencilInertia
import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Section 2.1 Policy-Gradient Optimization Landscape for Infinite-Horizon LQR

Formalization of the Section 2.1 infinite-horizon LQR policy-gradient landscape properties stated
in `formulation.tex`, line 23 (`arXiv:2302.13144`, Jan. 2024);
policy-gradient descent stability preservation and global convergence are formalized in the
companion module `Papers.arxiv_2302_13144.InfiniteHorizonDescent`:
1. **Openness and continuous closed-loop covariance**: `isOpen_stabilizingPolicies`,
   `closedLoopCov`, `steinLinearMap_closedLoopCov`, `infLqrCost_eq_trace_closedLoopCov`,
   `continuousAt_closedLoopCov`, `continuousAt_closedLoopLyap`, `continuousAt_infLqrCost`.
2. **Differential calculus and global gradient domination**: `infLqrGrad`,
   `infLqrCost_sub_eq_trace`, `hasFDerivAt_infLqrCost`, `hasGradientAt_infLqrCost`,
   `infLqrCost_sub_opt_le_sq_frobenius_norm_grad`, and unique stationary point
   `infLqrGrad_eq_zero_iff`.
3. **Coercivity, compact sublevel sets, boundary blowup, and nonconvexity**:
   `norm_sq_le_of_infLqrCost_le`, `isClosed_infLqrCost_sublevel`, `isCompact_infLqrCost_sublevel`,
   `tendsto_infLqrCost_boundary`, and `exists_not_convexOn_stabilizingPolicies_fin_two`.

## Main declarations

- `Papers.arxiv_2302_13144.closedLoopCov`, `Papers.arxiv_2302_13144.isOpen_stabilizingPolicies`,
  `Papers.arxiv_2302_13144.continuousAt_closedLoopCov`,
  `Papers.arxiv_2302_13144.continuousAt_closedLoopLyap`,
  `Papers.arxiv_2302_13144.continuousAt_infLqrCost`,
  `Papers.arxiv_2302_13144.infLqrCost_eq_trace_closedLoopCov`,
  `Papers.arxiv_2302_13144.infLqrGrad`, `Papers.arxiv_2302_13144.infLqrCost_sub_eq_trace`,
  `Papers.arxiv_2302_13144.hasFDerivAt_infLqrCost`,
  `Papers.arxiv_2302_13144.hasGradientAt_infLqrCost`,
  `Papers.arxiv_2302_13144.infLqrCost_sub_opt_le_sq_frobenius_norm_grad`,
  `Papers.arxiv_2302_13144.infLqrGrad_eq_zero_iff`,
  `Papers.arxiv_2302_13144.norm_sq_le_of_infLqrCost_le`,
  `Papers.arxiv_2302_13144.isClosed_infLqrCost_sublevel`,
  `Papers.arxiv_2302_13144.isCompact_infLqrCost_sublevel`,
  `Papers.arxiv_2302_13144.tendsto_infLqrCost_boundary`,
  `Papers.arxiv_2302_13144.exists_not_convexOn_stabilizingPolicies_fin_two`.

## Source correspondence

In `formulation.tex` (`arXiv:2302.13144`, Section 2.1, line 23):
nonconvexity, coercivity, global gradient domination, and stationary-point uniqueness of
infinite-horizon LQR policy gradient.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2302_13144

section PrivateHelpers

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma isHermitian_smul_one {n : Type*} [DecidableEq n] (c : ℝ) :
    (c • (1 : Matrix n n ℝ)).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr <| by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases h : i = j <;> simp [h, eq_comm]

private lemma trace_mul_nonneg_of_posSemidef {n : Type*} [Fintype n]
    {M₁ M₂ : Matrix n n ℝ} (h₁ : M₁.PosSemidef) (h₂ : M₂.PosSemidef) :
    0 ≤ (M₁ * M₂).trace := by
  classical
  set C := CFC.sqrt M₂
  have hCsymm : Cᵀ = C := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M₂)).isHermitian.isSymm.eq
  have hC : C * Cᵀ = M₂ := by rw [hCsymm]; exact CFC.sqrt_mul_sqrt_self M₂ h₂.nonneg
  have htr : (M₁ * M₂).trace = (Cᵀ * M₁ * C).trace := by
    rw [← hC, ← Matrix.mul_assoc M₁ C Cᵀ, Matrix.trace_mul_cycle]
  rw [htr, Matrix.trace]
  exact Finset.sum_nonneg fun _ _ ↦ (posSemidef_transpose_mul_mul C h₁).diag_nonneg

private lemma dotProduct_self_nonneg' {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma rayleigh_dotProduct_bridge {k : Type*} [Fintype k] [DecidableEq k]
    (W : Matrix k k ℝ) (x : k → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x ∧
      ⟪WithLp.toLp 2 x, W.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = x ⬝ᵥ (W *ᵥ x) := by
  have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hinner : ⟪WithLp.toLp 2 x, W.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = x ⬝ᵥ (W *ᵥ x) := by
    simpa only [Matrix.toEuclideanCLM_apply] using
      Matrix.inner_toEuclideanCLM W (WithLp.toLp 2 x) (WithLp.toLp 2 x)
  exact ⟨hnorm, hinner⟩

private lemma eigenvalues₀_last_pos_frob {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {W : Matrix k k ℝ} (hW : W.PosDef) :
    0 < hW.isHermitian.eigenvalues₀
      ⟨Fintype.card k - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [← hW.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hW.eigenvalues_pos _

private lemma eigenvalues₀_last_smul_one_le {k : Type*} [Fintype k] [DecidableEq k] [Nonempty k]
    {W : Matrix k k ℝ} (hW : W.PosDef) :
    (W - hW.isHermitian.eigenvalues₀
        ⟨Fintype.card k - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ • 1).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hW.isHermitian.sub (isHermitian_smul_one _), fun x ↦ ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  have hr := hW.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (WithLp.toLp 2 x)
  obtain ⟨hnorm, hinner⟩ := rayleigh_dotProduct_bridge W x
  rw [hnorm, hinner] at hr; simpa only [star_trivial] using hr

private lemma continuousAt_finset_sum_fun {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) {x₀ : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum_range {X : Type*} [TopologicalSpace X] (f : ℕ → X → ℝ)
    (hf : ∀ t, Continuous (f t)) (N : ℕ) :
    Continuous (fun x ↦ ∑ t ∈ Finset.range N, f t x) := by
  induction N with
  | zero => simp [continuous_const]
  | succ N ih => simp only [Finset.sum_range_succ]; exact ih.add (hf N)

end PrivateHelpers

section OpenAndCovariance

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Closed-loop state covariance matrix
$\Sigma_K = \sum_{t=0}^\infty (A - B K)^t \Sigma_0 ((A - B K)^\top)^t$. -/
noncomputable def closedLoopCov (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (S₀ : Matrix n n ℝ) (K : Matrix m n ℝ) : Matrix n n ℝ :=
  Matrix.steinSeries (A - B * K)ᵀ S₀

/-- Definitional series formula for `closedLoopCov`. -/
theorem closedLoopCov_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (S₀ : Matrix n n ℝ) (K : Matrix m n ℝ) :
    closedLoopCov A B S₀ K = Matrix.steinSeries (A - B * K)ᵀ S₀ := rfl

/-- For `K ∈ stabilizingPolicies A B`, `closedLoopCov A B S₀ K` solves the dual Stein
equation `closedLoopCov A B S₀ K - (A - B * K) * closedLoopCov A B S₀ K * (A - B * K)ᵀ = S₀`. -/
theorem steinLinearMap_closedLoopCov {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (S₀ : Matrix n n ℝ) {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    Matrix.steinLinearMap (A - B * K)ᵀ (closedLoopCov A B S₀ K) = S₀ :=
  (mem_stabilizingPolicies_iff.mp hK).transpose.steinLinearMap_steinSeries S₀

/-- Symmetry of `closedLoopCov A B S₀ K` when `S₀` is symmetric and `K` is stabilizing. -/
theorem isSymm_closedLoopCov {A : Matrix n n ℝ} {B : Matrix n m ℝ} {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.IsSymm) {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    (closedLoopCov A B S₀ K).IsSymm :=
  (mem_stabilizingPolicies_iff.mp hK).transpose.isSymm_steinSeries hS₀

/-- Positive semidefiniteness of `closedLoopCov A B S₀ K` when `S₀.PosSemidef`. -/
theorem posSemidef_closedLoopCov {A : Matrix n n ℝ} {B : Matrix n m ℝ} {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    (closedLoopCov A B S₀ K).PosSemidef :=
  (mem_stabilizingPolicies_iff.mp hK).transpose.posSemidef_steinSeries hS₀

/-- Lower Loewner dominance `closedLoopCov A B S₀ K - S₀ ≥ 0` when `S₀.PosSemidef`. -/
theorem posSemidef_closedLoopCov_sub {A : Matrix n n ℝ} {B : Matrix n m ℝ} {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    (closedLoopCov A B S₀ K - S₀).PosSemidef :=
  (mem_stabilizingPolicies_iff.mp hK).transpose.posSemidef_steinSeries_sub_self hS₀

/-- Positive definiteness of `closedLoopCov A B S₀ K` when `S₀.PosDef`. -/
theorem posDef_closedLoopCov {A : Matrix n n ℝ} {B : Matrix n m ℝ} {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosDef) {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    (closedLoopCov A B S₀ K).PosDef :=
  (mem_stabilizingPolicies_iff.mp hK).transpose.posDef_steinSeries hS₀

/-- Dual trace identity
`infLqrCost A B Q R S₀ K = ((Q + Kᵀ * R * K) * closedLoopCov A B S₀ K).trace`
for any stabilizing policy `K ∈ stabilizingPolicies A B`. -/
theorem infLqrCost_eq_trace_closedLoopCov (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S₀ : Matrix n n ℝ) {K : Matrix m n ℝ}
    (hK : K ∈ stabilizingPolicies A B) :
    infLqrCost A B Q R S₀ K = ((Q + Kᵀ * R * K) * closedLoopCov A B S₀ K).trace := by
  set M := A - B * K
  set P := closedLoopLyap A B Q R K
  set SigmaK := closedLoopCov A B S₀ K
  have hP : P - Mᵀ * P * M = Q + Kᵀ * R * K := by
    simpa only [P, M, Matrix.steinLinearMap_apply] using steinLinearMap_closedLoopLyap Q R hK
  have hSigma : SigmaK - M * SigmaK * Mᵀ = S₀ := by
    simpa only [SigmaK, M, Matrix.steinLinearMap_apply, Matrix.transpose_transpose] using
      steinLinearMap_closedLoopCov S₀ hK
  rw [infLqrCost_eq_trace_closedLoopLyap A B Q R S₀ hK, ← hSigma, ← hP]
  have hcyc : (P * (M * SigmaK * Mᵀ)).trace = (Mᵀ * P * M * SigmaK).trace := by
    calc (P * (M * SigmaK * Mᵀ)).trace
        = (((P * M) * SigmaK) * Mᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Mᵀ * (P * M) * SigmaK).trace := Matrix.trace_mul_cycle (P * M) SigmaK Mᵀ
      _ = (Mᵀ * P * M * SigmaK).trace := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.trace_sub, hcyc, ← Matrix.trace_sub, ← Matrix.sub_mul]

section ScopedL2OpenHelper

open scoped Matrix.Norms.L2Operator

private lemma eigenvalues₀_last_pos' [Nonempty n] {W : Matrix n n ℝ} (hW : W.PosDef) :
    0 < hW.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [← hW.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hW.eigenvalues_pos _

private lemma l2_opNorm_entry_bound {M : Matrix m n ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hM : ∀ i j, |M i j| ≤ δ) :
    ‖M‖ ≤ √((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * δ := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have heval : ∀ i : m,
      (((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
          LinearMap.toContinuousLinearMap M) x) i = ∑ j : n, M i j * x j := by
    intro i
    rw [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toEuclideanLin_eq_toLin_orthonormal]
    simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsq :
      ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
          LinearMap.toContinuousLinearMap M) x‖ ^ 2 ≤
        (√((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * δ * ‖x‖) ^ 2 := by
    have hmul : (√((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * δ * ‖x‖) ^ 2 =
        (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * δ ^ 2 * ‖x‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    rw [hmul, EuclideanSpace.real_norm_sq_eq]
    have hx2 : ∑ j : n, x j ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
    calc ∑ i : m, (((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
              LinearMap.toContinuousLinearMap M) x i) ^ 2
        = ∑ i : m, (∑ j : n, M i j * x j) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
            rw [heval i]
      _ ≤ ∑ i : m, (∑ j : n, M i j ^ 2) * (∑ j : n, x j ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ ≤ ∑ _i : m, ((Fintype.card n : ℝ) * δ ^ 2) * ‖x‖ ^ 2 := by
            rw [hx2]
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            calc ∑ j : n, M i j ^ 2
                ≤ ∑ _j : n, δ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
                    rw [← sq_abs (M i j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
              _ = (Fintype.card n : ℝ) * δ ^ 2 := by simp
      _ = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * δ ^ 2 * ‖x‖ ^ 2 := by simp [mul_assoc]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma weightedOpNorm_lt_one_of_isSchurStable [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsSchurStable) :
    ∃ P : Matrix n n ℝ, P.PosDef ∧ Matrix.weightedOpNorm P M < 1 := by
  set P := Matrix.steinSeries M 1
  have hP : P.PosDef := hM.posDef_steinSeries Matrix.PosDef.one
  have hstein := hM.steinLinearMap_steinSeries 1
  rw [Matrix.steinLinearMap_apply] at hstein
  have hMPM : Mᵀ * P * M = P - 1 := by rw [← hstein]; abel
  set S := CFC.sqrt P
  have hS := hP.posDef_cfcSqrt.1
  have hS_symm : Sᵀ = S := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)).isHermitian.isSymm.eq
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := hS.inv.isHermitian.isSymm.eq
  have hS_sq : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hSinv_sq : S⁻¹ * S⁻¹ = P⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    have hSinvS : S⁻¹ * S = 1 :=
      Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit)
    rw [← hS_sq, Matrix.mul_assoc S⁻¹ S⁻¹ (S * S), ← Matrix.mul_assoc S⁻¹ S S, hSinvS,
      Matrix.one_mul, hSinvS]
  have hSinv_mul : S⁻¹ * P * S⁻¹ = 1 := by
    calc S⁻¹ * P * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) := by rw [← hS_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit),
            Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit),
            Matrix.one_mul]
  set W := S * M * S⁻¹
  have hWtW : Wᵀ * W = 1 - P⁻¹ := by
    calc Wᵀ * W
        = (S⁻¹)ᵀ * Mᵀ * Sᵀ * S * M * S⁻¹ := by
            dsimp [W]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S⁻¹ * (Mᵀ * P * M) * S⁻¹ := by
          rw [hSinv_symm, hS_symm]; simp only [Matrix.mul_assoc, hS_sq]
      _ = S⁻¹ * (P - 1) * S⁻¹ := by rw [hMPM]
      _ = 1 - P⁻¹ := by simp [Matrix.mul_sub, Matrix.sub_mul, hSinv_mul, hSinv_sq]
  have hWtW_psd : (Wᵀ * W).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self W
  set c := hP.inv.isHermitian.eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hc_pos : 0 < c := eigenvalues₀_last_pos' hP.inv
  have hquad : ∀ x : n → ℝ, x ⬝ᵥ ((Wᵀ * W) *ᵥ x) ≤ (1 - c) * (x ⬝ᵥ x) := fun x ↦ by
    have hr := hP.inv.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin
      (WithLp.toLp 2 x)
    have hnorm2 : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
      simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
    have hinner : ⟪WithLp.toLp 2 x, P⁻¹.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ = x ⬝ᵥ (P⁻¹ *ᵥ x) := by
      simpa only [Matrix.toEuclideanCLM_apply] using
        Matrix.inner_toEuclideanCLM P⁻¹ (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    rw [hnorm2, hinner] at hr
    rw [hWtW, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    linarith
  have h1c_nonneg : 0 ≤ 1 - c := by
    obtain ⟨i⟩ := ‹Nonempty n›
    set e : n → ℝ := Pi.single i 1
    have h0 : 0 ≤ e ⬝ᵥ ((Wᵀ * W) *ᵥ e) := by
      simpa only [star_trivial] using hWtW_psd.dotProduct_mulVec_nonneg e
    have h1 := hquad e
    rw [show e ⬝ᵥ e = 1 by simp [e], mul_one] at h1
    exact h0.trans h1
  have hW_sq : ‖W‖ ^ 2 ≤ 1 - c := by
    rw [show ‖W‖ ^ 2 = ‖Wᵀ * W‖ by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self W,
        Matrix.conjTranspose_eq_transpose_of_trivial]]
    exact Matrix.l2_opNorm_le_of_posSemidef_quad hWtW_psd h1c_nonneg hquad
  exact ⟨P, hP, by simpa [Matrix.weightedOpNorm_def] using
    lt_of_pow_lt_pow_left₀ 2 zero_le_one (by linarith : ‖W‖ ^ 2 < 1 ^ 2)⟩

private lemma exists_entry_ball_isSchurStable
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    (hK : (A - B * K).IsSchurStable) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K' : Matrix m n ℝ, (∀ i j, |K' i j - K i j| < δ) →
      (A - B * K').IsSchurStable := by
  classical
  by_cases hn : Nonempty n
  · obtain ⟨P, hP, hwop⟩ := weightedOpNorm_lt_one_of_isSchurStable hK
    set η : ℝ := 1 - Matrix.weightedOpNorm P (A - B * K)
    have hη : 0 < η := sub_pos.mpr hwop
    have hκ : 0 < √P.l2CondNumber :=
      Real.sqrt_pos.mpr (zero_lt_one.trans_le (Matrix.one_le_l2CondNumber hP.isUnit))
    set s : ℝ := √((Fintype.card m : ℝ) * (Fintype.card n : ℝ))
    set C : ℝ := √P.l2CondNumber * (‖B‖ + 1) * (s + 1)
    have hC : 0 < C := by positivity
    refine ⟨η / C, div_pos hη hC, fun K' hK' ↦ ?_⟩
    have hdiff : ‖K' - K‖ ≤ s * (η / C) := l2_opNorm_entry_bound (div_pos hη hC).le
      fun i j ↦ (hK' i j).le
    have hpert : √P.l2CondNumber * ‖B‖ * ‖K' - K‖ < η := by
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      have hB0 : 0 ≤ ‖B‖ := norm_nonneg _
      have hdiv : 0 < η / C := div_pos hη hC
      calc √P.l2CondNumber * ‖B‖ * ‖K' - K‖
          ≤ √P.l2CondNumber * ‖B‖ * (s * (η / C)) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ < √P.l2CondNumber * (‖B‖ + 1) * ((s + 1) * (η / C)) := by nlinarith [mul_pos hκ hdiv]
        _ = η := by dsimp [C]; field_simp [hC.ne']
    exact (Matrix.isSchurStable_closedLoop_of_l2_opNorm_sub A B K K' hP hpert).2
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact ⟨1, zero_lt_one, fun K' _ ↦ Matrix.isSchurStable_of_isEmpty (A - B * K')⟩

end ScopedL2OpenHelper

/-- **Openness of the stabilizing policy set**: `stabilizingPolicies A B` is an open subset of
`Matrix m n ℝ`. -/
theorem isOpen_stabilizingPolicies (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsOpen (stabilizingPolicies A B) := by
  classical
  refine isOpen_iff_mem_nhds.mpr fun K hK ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := exists_entry_ball_isSchurStable (mem_stabilizingPolicies_iff.mp hK)
  have hopen : IsOpen {K' : Matrix m n ℝ | ∀ i j, |K' i j - K i j| < δ} := by
    rw [show {K' : Matrix m n ℝ | ∀ i j, |K' i j - K i j| < δ} =
        ⋂ i ∈ (Finset.univ : Finset m), ⋂ j ∈ (Finset.univ : Finset n),
          {K' : Matrix m n ℝ | |K' i j - K i j| < δ} by ext; simp]
    refine isOpen_biInter_finset fun i _ ↦ isOpen_biInter_finset fun j _ ↦ ?_
    have hcont_ij : Continuous (fun K' : Matrix m n ℝ ↦ K' i j) := continuous_apply_apply i j
    exact isOpen_lt (hcont_ij.sub continuous_const).abs continuous_const
  have hmem : K ∈ {K' : Matrix m n ℝ | ∀ i j, |K' i j - K i j| < δ} := fun i j ↦ by
    simpa only [sub_self, abs_zero] using hδ
  exact mem_nhds_iff.mpr ⟨{K' : Matrix m n ℝ | ∀ i j, |K' i j - K i j| < δ},
    fun K' hK' ↦ mem_stabilizingPolicies_iff.mpr (hball K' hK'), hopen, hmem⟩

end OpenAndCovariance

section SteinOperatorMatrix

variable {n : Type*} [DecidableEq n]

/-- Kronecker-representation matrix of `Matrix.steinLinearMap M` acting on `Function.uncurry P`. -/
def steinOperatorMatrix (M : Matrix n n ℝ) : Matrix (n × n) (n × n) ℝ :=
  Matrix.of fun ij ab ↦ (if ij = ab then 1 else 0) - M ab.1 ij.1 * M ab.2 ij.2

/-- Matrix-literal definitional formula for `steinOperatorMatrix`. -/
theorem steinOperatorMatrix_def (M : Matrix n n ℝ) :
    steinOperatorMatrix M =
      Matrix.of fun ij ab ↦ (if ij = ab then 1 else 0) - M ab.1 ij.1 * M ab.2 ij.2 := rfl

/-- Entrywise evaluation of `steinOperatorMatrix`. -/
@[simp, grind =] lemma steinOperatorMatrix_apply (M : Matrix n n ℝ) (ij ab : n × n) :
    steinOperatorMatrix M ij ab = (if ij = ab then 1 else 0) - M ab.1 ij.1 * M ab.2 ij.2 := rfl

/-- Continuity of `steinOperatorMatrix`. -/
theorem continuous_steinOperatorMatrix :
    Continuous (steinOperatorMatrix (n := n)) :=
  continuous_matrix fun ij ab ↦ Continuous.sub continuous_const
    ((continuous_apply_apply ab.1 ij.1).mul (continuous_apply_apply ab.2 ij.2))

section
variable [Fintype n]

private lemma steinOperatorMatrix_mulVec_uncurry (M P : Matrix n n ℝ) :
    steinOperatorMatrix M *ᵥ Function.uncurry (α := n) (β := n) P =
      Function.uncurry (α := n) (β := n) (Matrix.steinLinearMap M P) := by
  ext ⟨i, j⟩
  simp only [steinOperatorMatrix_apply, Matrix.mulVec, dotProduct,
    Matrix.steinLinearMap_apply, Fintype.sum_prod_type]
  have huncurry : ∀ (X : Matrix n n ℝ) (x y : n), Function.uncurry X (x, y) = X x y :=
    fun _ _ _ ↦ rfl
  simp_rw [huncurry, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have hdiag : (∑ x : n, ∑ y : n, if (i, j) = (x, y) then P x y else 0) = P i j := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hx (Prod.ext_iff.mp h).1.symm)
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hdiag]; change P i j - ∑ x : n, ∑ y : n, M x i * M y j * P x y = (P - Mᵀ * P * M) i j
  rw [Matrix.sub_apply]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Invertibility of `steinOperatorMatrix M` whenever `M.IsSchurStable`. -/
theorem isUnit_steinOperatorMatrix {M : Matrix n n ℝ} (hM : M.IsSchurStable) :
    IsUnit (steinOperatorMatrix M) := by
  let N : Matrix (n × n) (n × n) ℝ :=
    Matrix.of fun ab cd ↦ Matrix.steinSeries M (Matrix.single cd.1 cd.2 1) ab.1 ab.2
  have hmul : steinOperatorMatrix M * N = 1 := by
    ext ⟨i, j⟩ ⟨c, d⟩
    have hcol : (steinOperatorMatrix M * N) (i, j) (c, d) =
        (steinOperatorMatrix M *ᵥ Function.uncurry (α := n) (β := n)
          (Matrix.steinSeries M (Matrix.single c d (1 : ℝ)))) (i, j) := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, N, Matrix.of_apply]
      rfl
    rw [hcol, steinOperatorMatrix_mulVec_uncurry, hM.steinLinearMap_steinSeries]
    change (Matrix.single c d (1 : ℝ)) i j = (1 : Matrix (n × n) (n × n) ℝ) (i, j) (c, d)
    rw [Matrix.single, Matrix.of_apply, Matrix.one_apply]
    by_cases h1 : i = c <;> by_cases h2 : j = d <;> simp [h1, h2, eq_comm]
  have hdet : (steinOperatorMatrix M).det * N.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr ⟨⟨_, _, hdet,
    mul_comm (steinOperatorMatrix M).det N.det ▸ hdet⟩, rfl⟩

/-- Nonvanishing determinant of `steinOperatorMatrix M` whenever `M.IsSchurStable`. -/
theorem det_steinOperatorMatrix_ne_zero {M : Matrix n n ℝ} (hM : M.IsSchurStable) :
    (steinOperatorMatrix M).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_steinOperatorMatrix hM)).ne_zero

/-- Explicit matrix-inverse representation of `Matrix.steinSeries M Q` for Schur-stable `M`. -/
theorem steinSeries_eq_inv_steinOperatorMatrix {M : Matrix n n ℝ} (hM : M.IsSchurStable)
    (Q : Matrix n n ℝ) :
    Matrix.steinSeries M Q =
      Matrix.of (Function.curry ((steinOperatorMatrix M)⁻¹ *ᵥ Function.uncurry Q)) := by
  have hinv_mul : (steinOperatorMatrix M)⁻¹ * steinOperatorMatrix M = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_steinOperatorMatrix hM))
  have hlin : Function.uncurry (α := n) (β := n)
        (Matrix.steinLinearMap M (Matrix.steinSeries M Q)) =
      steinOperatorMatrix M *ᵥ Function.uncurry (α := n) (β := n) (Matrix.steinSeries M Q) :=
    (steinOperatorMatrix_mulVec_uncurry M (Matrix.steinSeries M Q)).symm
  have hmul : (steinOperatorMatrix M)⁻¹ *ᵥ Function.uncurry (α := n) (β := n) Q =
      Function.uncurry (α := n) (β := n) (Matrix.steinSeries M Q) := by
    calc (steinOperatorMatrix M)⁻¹ *ᵥ Function.uncurry (α := n) (β := n) Q
        = (steinOperatorMatrix M)⁻¹ *ᵥ
            (steinOperatorMatrix M *ᵥ
              Function.uncurry (α := n) (β := n) (Matrix.steinSeries M Q)) := by
            rw [← hlin, hM.steinLinearMap_steinSeries]
      _ = ((steinOperatorMatrix M)⁻¹ * steinOperatorMatrix M) *ᵥ
            Function.uncurry (α := n) (β := n) (Matrix.steinSeries M Q) :=
            Matrix.mulVec_mulVec _ _ _
      _ = Function.uncurry (α := n) (β := n) (Matrix.steinSeries M Q) := by
            rw [hinv_mul, Matrix.one_mulVec]
  ext i j
  exact (congrFun hmul (i, j)).symm

end

end SteinOperatorMatrix

section ContinuousCost

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma continuousAt_steinSeries_of_isSchurStable
    {X : Type*} [TopologicalSpace X] {f : X → Matrix n n ℝ} {g : X → Matrix n n ℝ}
    {x₀ : X} (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) (hstab : (f x₀).IsSchurStable) :
    ContinuousAt (fun x ↦ Matrix.steinSeries (f x) (g x)) x₀ := by
  have hcont_inv : ContinuousAt (fun x ↦ (steinOperatorMatrix (f x))⁻¹) x₀ :=
    (continuous_steinOperatorMatrix.continuousAt.comp hf).matrix_inv
      (det_steinOperatorMatrix_ne_zero hstab)
  have hev : ∀ᶠ x in 𝓝 x₀, (f x).IsSchurStable := by
    have hopen : IsOpen {M : Matrix n n ℝ | M.IsSchurStable} := by
      have heq : {M : Matrix n n ℝ | M.IsSchurStable} =
          (fun M : Matrix n n ℝ ↦ -M) ⁻¹' stabilizingPolicies (0 : Matrix n n ℝ) 1 := by
        ext M; simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_stabilizingPolicies_iff,
          zero_sub, Matrix.one_mul, neg_neg]
      rw [heq]; exact (isOpen_stabilizingPolicies 0 1).preimage continuous_neg
    exact hf.eventually (hopen.mem_nhds hstab)
  have hmap : ContinuousAt (fun x ↦ Matrix.of (Function.curry ((steinOperatorMatrix (f x))⁻¹ *ᵥ
      Function.uncurry (g x)))) x₀ := by
    refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
    change ContinuousAt (fun x ↦ ((steinOperatorMatrix (f x))⁻¹ *ᵥ
      Function.uncurry (g x)) (i, j)) x₀
    simp only [Matrix.mulVec, dotProduct]
    exact continuousAt_finset_sum_fun Finset.univ _ fun ab _ ↦
      ((continuous_apply_apply (i, j) ab).continuousAt.comp hcont_inv).mul
        ((continuous_apply_apply ab.1 ab.2).continuousAt.comp hg)
  exact hmap.congr_of_eventuallyEq
    (by filter_upwards [hev] with x hx; exact steinSeries_eq_inv_steinOperatorMatrix hx (g x))

/-- Continuity of `closedLoopCov A B S₀` at every stabilizing policy. -/
theorem continuousAt_closedLoopCov (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S₀ : Matrix n n ℝ)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    ContinuousAt (closedLoopCov A B S₀) K :=
  continuousAt_steinSeries_of_isSchurStable
    (((continuous_const.sub
      (continuous_const.matrix_mul continuous_id)).matrix_transpose).continuousAt)
    continuousAt_const (mem_stabilizingPolicies_iff.mp hK).transpose

/-- Continuity of `closedLoopLyap A B Q R` at every stabilizing policy. -/
theorem continuousAt_closedLoopLyap (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    ContinuousAt (closedLoopLyap A B Q R) K := by
  have hQKR : Continuous (fun K' : Matrix m n ℝ ↦ Q + K'ᵀ * R * K') :=
    continuous_const.add ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id)
  exact continuousAt_steinSeries_of_isSchurStable
    (continuous_const.sub (continuous_const.matrix_mul continuous_id)).continuousAt
    hQKR.continuousAt (mem_stabilizingPolicies_iff.mp hK)

/-- Continuity of `infLqrCost A B Q R S₀` at every stabilizing policy. -/
theorem continuousAt_infLqrCost (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (S₀ : Matrix n n ℝ) {K : Matrix m n ℝ}
    (hK : K ∈ stabilizingPolicies A B) :
    ContinuousAt (infLqrCost A B Q R S₀) K := by
  have hev : ∀ᶠ K' in 𝓝 K, K' ∈ stabilizingPolicies A B :=
    (isOpen_stabilizingPolicies A B).mem_nhds hK
  have htrace : ContinuousAt (fun K' ↦ (closedLoopLyap A B Q R K' * S₀).trace) K :=
    continuousAt_finset_sum_fun Finset.univ
      (fun i K' ↦ (closedLoopLyap A B Q R K' * S₀) i i) fun i _ ↦
        (continuous_apply_apply i i).continuousAt.comp
          ((continuousAt_closedLoopLyap A B Q R hK).mul continuousAt_const)
  exact htrace.congr_of_eventuallyEq (by
    filter_upwards [hev] with K' hK'
    exact infLqrCost_eq_trace_closedLoopLyap A B Q R S₀ hK')

end ContinuousCost

section DifferentialAndPL

open scoped Matrix.Norms.Frobenius

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Frobenius-space policy gradient of `infLqrCost`:
`∇J_∞(K) = 2 ((R + Bᵀ P_K B) K - Bᵀ P_K A) Σ_K`. -/
noncomputable def infLqrGrad (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S₀ : Matrix n n ℝ) (K : Matrix m n ℝ) :
    Matrix m n ℝ :=
  (2 : ℝ) •
    (((R + Bᵀ * closedLoopLyap A B Q R K * B) * K -
      Bᵀ * closedLoopLyap A B Q R K * A) * closedLoopCov A B S₀ K)

/-- Definitional formula for `infLqrGrad`. -/
theorem infLqrGrad_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (S₀ : Matrix n n ℝ) (K : Matrix m n ℝ) :
    infLqrGrad A B Q R S₀ K =
      (2 : ℝ) •
        (((R + Bᵀ * closedLoopLyap A B Q R K * B) * K -
          Bᵀ * closedLoopLyap A B Q R K * A) * closedLoopCov A B S₀ K) := rfl

/-- **Infinite-horizon LQR cost-difference lemma (Fazel et al.)**: for symmetric `Q, R, S₀` and
`K, K' ∈ stabilizingPolicies A B`,
`J_∞(K') - J_∞(K) = 2 tr((K' - K)ᵀ E_K Σ_{K'}) + tr((K' - K)ᵀ (R + Bᵀ P_K B) (K' - K) Σ_{K'})`. -/
theorem infLqrCost_sub_eq_trace (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hS₀ : S₀.IsSymm)
    {K K' : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B)
    (hK' : K' ∈ stabilizingPolicies A B) :
    infLqrCost A B Q R S₀ K' - infLqrCost A B Q R S₀ K =
      2 * ((K' - K)ᵀ *
        ((R + Bᵀ * closedLoopLyap A B Q R K * B) * K -
          Bᵀ * closedLoopLyap A B Q R K * A) * closedLoopCov A B S₀ K').trace +
      ((K' - K)ᵀ * (R + Bᵀ * closedLoopLyap A B Q R K * B) * (K' - K) *
        closedLoopCov A B S₀ K').trace := by
  set P := closedLoopLyap A B Q R K
  set Sigma' := closedLoopCov A B S₀ K'
  set M := A - B * K
  set M' := A - B * K'
  set Δ := K' - K
  set E := (R + Bᵀ * P * B) * K - Bᵀ * P * A
  set S := R + Bᵀ * P * B
  have hP_symm : P.IsSymm := isSymm_closedLoopLyap hQ hR hK
  have hSigma'_symm : Sigma'.IsSymm := isSymm_closedLoopCov hS₀ hK'
  have hP_stein : P - Mᵀ * P * M = Q + Kᵀ * R * K := by
    simpa only [P, M, Matrix.steinLinearMap_apply] using steinLinearMap_closedLoopLyap Q R hK
  have hSigma'_stein : Sigma' - M' * Sigma' * M'ᵀ = S₀ := by
    simpa only [Sigma', M', Matrix.steinLinearMap_apply, Matrix.transpose_transpose] using
      steinLinearMap_closedLoopCov S₀ hK'
  have hcyc_P : (P * (M' * Sigma' * M'ᵀ)).trace = (M'ᵀ * P * M' * Sigma').trace := by
    calc (P * (M' * Sigma' * M'ᵀ)).trace
        = (((P * M') * Sigma') * M'ᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (M'ᵀ * (P * M') * Sigma').trace := Matrix.trace_mul_cycle (P * M') Sigma' M'ᵀ
      _ = (M'ᵀ * P * M' * Sigma').trace := by simp only [Matrix.mul_assoc]
  have hP_s0 : (P * S₀).trace = (P * Sigma').trace - (M'ᵀ * P * M' * Sigma').trace := by
    calc (P * S₀).trace = (P * (Sigma' - M' * Sigma' * M'ᵀ)).trace := by rw [hSigma'_stein]
      _ = (P * Sigma').trace - (P * (M' * Sigma' * M'ᵀ)).trace := by
          rw [Matrix.mul_sub, Matrix.trace_sub]
      _ = (P * Sigma').trace - (M'ᵀ * P * M' * Sigma').trace := by rw [hcyc_P]
  have hJdiff : infLqrCost A B Q R S₀ K' - infLqrCost A B Q R S₀ K =
      ((Q + K'ᵀ * R * K' + M'ᵀ * P * M' - P) * Sigma').trace := by
    rw [infLqrCost_eq_trace_closedLoopCov A B Q R S₀ hK',
      infLqrCost_eq_trace_closedLoopLyap A B Q R S₀ hK]
    change ((Q + K'ᵀ * R * K') * Sigma').trace - (P * S₀).trace = _
    rw [hP_s0]
    simp only [← Matrix.trace_sub, ← Matrix.sub_mul]
    congr 2; abel
  have hK'eq : K' = K + Δ := by dsimp [Δ]; abel
  have hM'eq : M' = M - B * Δ := by dsimp [M', M, Δ]; rw [Matrix.mul_sub]; abel
  have hE_eq : E = R * K - Bᵀ * P * M := by
    dsimp [E, M]; simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hE_tr : Eᵀ = Kᵀ * R - Mᵀ * P * B := by
    dsimp [E]; rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hR.eq, hP_symm.eq]
    dsimp [M]; simp only [Matrix.mul_add, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.sub_mul, Matrix.mul_assoc]; abel
  have hquad_mat : Q + K'ᵀ * R * K' + M'ᵀ * P * M' - P =
      Δᵀ * E + Eᵀ * Δ + Δᵀ * S * Δ := by
    have h1 : Q + K'ᵀ * R * K' + M'ᵀ * P * M' - P =
        (K'ᵀ * R * K' - Kᵀ * R * K) + (M'ᵀ * P * M' - Mᵀ * P * M) := by
      have h0 : Q + Kᵀ * R * K + Mᵀ * P * M - P = 0 := by rw [← hP_stein]; abel
      calc Q + K'ᵀ * R * K' + M'ᵀ * P * M' - P
          = (Q + Kᵀ * R * K + Mᵀ * P * M - P) +
              ((K'ᵀ * R * K' - Kᵀ * R * K) + (M'ᵀ * P * M' - Mᵀ * P * M)) := by abel
        _ = (K'ᵀ * R * K' - Kᵀ * R * K) + (M'ᵀ * P * M' - Mᵀ * P * M) := by rw [h0, zero_add]
    rw [h1, hK'eq, hM'eq]
    nth_rewrite 1 [hE_eq]
    rw [hE_tr]
    dsimp [S]
    simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have htr_sym : (Eᵀ * Δ * Sigma').trace = (Δᵀ * E * Sigma').trace := by
    calc (Eᵀ * Δ * Sigma').trace
        = ((Eᵀ * Δ * Sigma')ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Sigma'ᵀ * Δᵀ * Eᵀᵀ).trace := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Sigma' * (Δᵀ * E)).trace := by
            rw [hSigma'_symm.eq, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Δᵀ * E * Sigma').trace := Matrix.trace_mul_comm Sigma' (Δᵀ * E)
  rw [hJdiff, hquad_mat]
  simp only [Matrix.add_mul, Matrix.trace_add]
  rw [htr_sym]
  simp only [Matrix.mul_assoc]
  ring

/-- **Fréchet differentiability of `infLqrCost`**: at every `K ∈ stabilizingPolicies A B`,
`infLqrCost A B Q R S₀` is Fréchet differentiable in the Frobenius inner product space with
gradient `infLqrGrad A B Q R S₀ K`. -/
theorem hasFDerivAt_infLqrCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hS₀ : S₀.IsSymm)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    HasFDerivAt (infLqrCost A B Q R S₀)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun H : Matrix m n ℝ ↦ ((infLqrGrad A B Q R S₀ K)ᵀ * H).trace
           map_add' := fun H₁ H₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
           map_smul' := fun c H ↦ by
             rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul] } :
          Matrix m n ℝ →ₗ[ℝ] ℝ)) K := by
  refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
  set P := closedLoopLyap A B Q R K
  set SigmaK := closedLoopCov A B S₀ K
  set E := (R + Bᵀ * P * B) * K - Bᵀ * P * A
  set S := R + Bᵀ * P * B
  have h0 : ContinuousAt (fun H : Matrix m n ℝ ↦ K + H) 0 := continuousAt_const.add continuousAt_id
  have hopen : ∀ᶠ H in 𝓝 (0 : Matrix m n ℝ), K + H ∈ stabilizingPolicies A B :=
    h0.eventually ((isOpen_stabilizingPolicies A B).mem_nhds (by simpa only [add_zero] using hK))
  have hSigma_cont :
      Tendsto (fun H : Matrix m n ℝ ↦ closedLoopCov A B S₀ (K + H)) (𝓝 0) (𝓝 SigmaK) :=
    (continuousAt_closedLoopCov A B S₀ hK).tendsto.comp (by simpa [add_zero] using h0.tendsto)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ H in 𝓝 (0 : Matrix m n ℝ),
      2 * ‖E‖ * ‖closedLoopCov A B S₀ (K + H) - SigmaK‖ ≤ c / 2 := by
    have ht :
        Tendsto (fun H : Matrix m n ℝ ↦ 2 * ‖E‖ * ‖closedLoopCov A B S₀ (K + H) - SigmaK‖)
          (𝓝 0) (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using
        (tendsto_const_nhds (x := 2 * ‖E‖)).mul
          ((hSigma_cont.sub (tendsto_const_nhds (x := SigmaK))).norm)
    exact ht (Iic_mem_nhds (by linarith))
  have h2 : ∀ᶠ H in 𝓝 (0 : Matrix m n ℝ),
      ‖S‖ * ‖closedLoopCov A B S₀ (K + H)‖ * ‖H‖ ≤ c / 2 := by
    have ht : Tendsto (fun H : Matrix m n ℝ ↦ ‖S‖ * ‖closedLoopCov A B S₀ (K + H)‖ * ‖H‖)
        (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, norm_zero, mul_zero] using
        (((tendsto_const_nhds (x := ‖S‖)).mul hSigma_cont.norm).mul continuousAt_id.norm)
    exact ht (Iic_mem_nhds (by linarith))
  filter_upwards [hopen, h1, h2] with H hKH h1H h2H
  have hsub := infLqrCost_sub_eq_trace A B hQ hR hS₀ hK hKH
  rw [add_sub_cancel_left] at hsub
  have hinner : ((infLqrGrad A B Q R S₀ K)ᵀ * H).trace = 2 * (Hᵀ * E * SigmaK).trace := by
    change (((2 : ℝ) • (E * SigmaK))ᵀ * H).trace = 2 * (Hᵀ * E * SigmaK).trace
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    calc ((E * SigmaK)ᵀ * H).trace
        = (((E * SigmaK)ᵀ * H)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Hᵀ * E * SigmaK).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hdiff : infLqrCost A B Q R S₀ (K + H) - infLqrCost A B Q R S₀ K -
      ((infLqrGrad A B Q R S₀ K)ᵀ * H).trace =
      2 * (Hᵀ * (E * (closedLoopCov A B S₀ (K + H) - SigmaK))).trace +
        (Hᵀ * (S * H * closedLoopCov A B S₀ (K + H))).trace := by
    change infLqrCost A B Q R S₀ (K + H) - infLqrCost A B Q R S₀ K =
      2 * (Hᵀ * E * closedLoopCov A B S₀ (K + H)).trace +
        (Hᵀ * S * H * closedLoopCov A B S₀ (K + H)).trace at hsub
    rw [hsub, hinner]
    simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    ring
  have htrace_le : ∀ X Y : Matrix m n ℝ, ‖(Xᵀ * Y).trace‖ ≤ ‖X‖ * ‖Y‖ := fun X Y ↦ by
    rw [show (Xᵀ * Y).trace = ⟪X, Y⟫_ℝ by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]]
    exact abs_real_inner_le_norm X Y
  have hterm1 : ‖2 * (Hᵀ * (E * (closedLoopCov A B S₀ (K + H) - SigmaK))).trace‖ ≤
      (2 * ‖E‖ * ‖closedLoopCov A B S₀ (K + H) - SigmaK‖) * ‖H‖ := by
    rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
    calc 2 * ‖(Hᵀ * (E * (closedLoopCov A B S₀ (K + H) - SigmaK))).trace‖
        ≤ 2 * (‖H‖ * ‖E * (closedLoopCov A B S₀ (K + H) - SigmaK)‖) :=
          mul_le_mul_of_nonneg_left (htrace_le H _) (by norm_num)
      _ ≤ 2 * (‖H‖ * (‖E‖ * ‖closedLoopCov A B S₀ (K + H) - SigmaK‖)) := by
          gcongr; exact Matrix.frobenius_norm_mul E _
      _ = (2 * ‖E‖ * ‖closedLoopCov A B S₀ (K + H) - SigmaK‖) * ‖H‖ := by ring
  have hterm2 : ‖(Hᵀ * (S * H * closedLoopCov A B S₀ (K + H))).trace‖ ≤
      (‖S‖ * ‖closedLoopCov A B S₀ (K + H)‖ * ‖H‖) * ‖H‖ := by
    calc ‖(Hᵀ * (S * H * closedLoopCov A B S₀ (K + H))).trace‖
        ≤ ‖H‖ * ‖S * H * closedLoopCov A B S₀ (K + H)‖ := htrace_le H _
      _ ≤ ‖H‖ * (‖S * H‖ * ‖closedLoopCov A B S₀ (K + H)‖) := by
          gcongr; exact Matrix.frobenius_norm_mul _ _
      _ ≤ ‖H‖ * ((‖S‖ * ‖H‖) * ‖closedLoopCov A B S₀ (K + H)‖) := by
          gcongr; exact Matrix.frobenius_norm_mul S H
      _ = (‖S‖ * ‖closedLoopCov A B S₀ (K + H)‖ * ‖H‖) * ‖H‖ := by ring
  change ‖infLqrCost A B Q R S₀ (K + H) - infLqrCost A B Q R S₀ K -
      ((infLqrGrad A B Q R S₀ K)ᵀ * H).trace‖ ≤ c * ‖H‖
  rw [hdiff]
  calc ‖2 * (Hᵀ * (E * (closedLoopCov A B S₀ (K + H) - SigmaK))).trace +
        (Hᵀ * (S * H * closedLoopCov A B S₀ (K + H))).trace‖
      ≤ ‖2 * (Hᵀ * (E * (closedLoopCov A B S₀ (K + H) - SigmaK))).trace‖ +
          ‖(Hᵀ * (S * H * closedLoopCov A B S₀ (K + H))).trace‖ := norm_add_le _ _
    _ ≤ (2 * ‖E‖ * ‖closedLoopCov A B S₀ (K + H) - SigmaK‖) * ‖H‖ +
          (‖S‖ * ‖closedLoopCov A B S₀ (K + H)‖ * ‖H‖) * ‖H‖ := add_le_add hterm1 hterm2
    _ ≤ (c / 2) * ‖H‖ + (c / 2) * ‖H‖ := by gcongr
    _ = c * ‖H‖ := by ring

/-- **Frobenius inner-product gradient of `infLqrCost`**: at every `K ∈ stabilizingPolicies A B`,
`infLqrCost A B Q R S₀` has Hilbert-space gradient `infLqrGrad A B Q R S₀ K`. -/
theorem hasGradientAt_infLqrCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hS₀ : S₀.IsSymm)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    HasGradientAt (infLqrCost A B Q R S₀) (infLqrGrad A B Q R S₀ K) K := by
  have hfd := hasFDerivAt_infLqrCost A B hQ hR hS₀ hK
  refine hasGradientAt_iff_hasFDerivAt.mpr <|
    @HasFDerivAt.of_isLittleO ℝ _ (Matrix m n ℝ) _ Matrix.frobeniusInnerProductSpace.toNormedSpace
      ℝ _ _ (infLqrCost A B Q R S₀)
      (InnerProductSpace.toDual ℝ (Matrix m n ℝ) (infLqrGrad A B Q R S₀ K)) K ?_
  refine hfd.isLittleO.congr_left fun x' ↦ ?_
  rw [InnerProductSpace.toDual_apply_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

private lemma smul_one_sub_posSemidef_of_eigenvalues₀_zero [Nonempty n] {W : Matrix n n ℝ}
    (hW : W.PosSemidef) :
    (hW.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ • 1 - W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_smul_one _).sub hW.isHermitian, fun x ↦ ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  have hr := hW.isHermitian.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (WithLp.toLp 2 x)
  obtain ⟨hnorm, hinner⟩ := rayleigh_dotProduct_bridge W x
  rw [hnorm, hinner] at hr; simpa only [star_trivial] using hr

private lemma inv_smul_one_sub_inv_posSemidef [DecidableEq m] [Nonempty m] {S R : Matrix m m ℝ}
    (hS : S.PosDef) (hR : R.PosDef) (hSR : (S - R).PosSemidef) :
    ((hR.isHermitian.eigenvalues₀
        ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ • 1 - S⁻¹).PosSemidef := by
  set rmin := hR.isHermitian.eigenvalues₀
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hrmin : 0 < rmin := eigenvalues₀_last_pos_frob hR
  set C := CFC.sqrt S
  have hC := hS.posDef_cfcSqrt.1
  have hCsymm : Cᵀ = C := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.isSymm.eq
  have hCinv_symm : (C⁻¹)ᵀ = C⁻¹ := hC.inv.isHermitian.isSymm.eq
  have hC_sq : C * C = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hCinv_sq : C⁻¹ * C⁻¹ = S⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    have hCinvC : C⁻¹ * C = 1 :=
      Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)
    rw [← hC_sq, Matrix.mul_assoc C⁻¹ C⁻¹ (C * C), ← Matrix.mul_assoc C⁻¹ C C, hCinvC,
      Matrix.one_mul, hCinvC]
  have hSr : (S - rmin • 1).PosSemidef := by
    rw [show S - rmin • 1 = (S - R) + (R - rmin • 1) by abel]
    exact hSR.add (eigenvalues₀_last_smul_one_le hR)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_smul_one _).sub hS.inv.isHermitian, fun u ↦ ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  simp only [star_trivial]
  set w := C⁻¹ *ᵥ u
  have hu : C *ᵥ w = u := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit), Matrix.one_mulVec]
  have hLHS : u ⬝ᵥ (S⁻¹ *ᵥ u) = w ⬝ᵥ w := by
    calc u ⬝ᵥ (S⁻¹ *ᵥ u)
        = u ⬝ᵥ (C⁻¹ *ᵥ w) := by rw [← hCinv_sq, Matrix.mulVec_mulVec]
      _ = (u ᵥ* C⁻¹) ⬝ᵥ w := Matrix.dotProduct_mulVec u C⁻¹ w
      _ = (C⁻¹ᵀ *ᵥ u) ⬝ᵥ w := by rw [Matrix.mulVec_transpose]
      _ = w ⬝ᵥ w := by rw [hCinv_symm]
  have hRHS : u ⬝ᵥ u = w ⬝ᵥ (S *ᵥ w) := by
    calc u ⬝ᵥ u
        = (C *ᵥ w) ⬝ᵥ (C *ᵥ w) := by rw [hu]
      _ = (Cᵀ *ᵥ w) ⬝ᵥ (C *ᵥ w) := by rw [hCsymm]
      _ = (w ᵥ* C) ⬝ᵥ (C *ᵥ w) := by rw [Matrix.mulVec_transpose]
      _ = w ⬝ᵥ (C *ᵥ (C *ᵥ w)) := (Matrix.dotProduct_mulVec w C (C *ᵥ w)).symm
      _ = w ⬝ᵥ (S *ᵥ w) := by rw [Matrix.mulVec_mulVec, hC_sq]
  have hquad : rmin * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S *ᵥ w) := by
    have hq := hSr.dotProduct_mulVec_nonneg w
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
    exact hq
  rw [hLHS, hRHS]
  exact (le_inv_mul_iff₀ hrmin).mpr (mul_comm rmin _ ▸ hquad)

private lemma sq_sub_smul_one_posSemidef [Nonempty n] {SigmaK S₀ : Matrix n n ℝ}
    (hSigmaK : SigmaK.PosSemidef) (hS₀ : S₀.PosDef) (hdiff : (SigmaK - S₀).PosSemidef) :
    (SigmaK * SigmaK - (hS₀.isHermitian.eigenvalues₀
        ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ^ 2 • 1).PosSemidef := by
  set smin := hS₀.isHermitian.eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hsmin : 0 < smin := eigenvalues₀_last_pos_frob hS₀
  have hSigmasymm : SigmaKᵀ = SigmaK := hSigmaK.isHermitian.isSymm.eq
  have hSigma_lo : (SigmaK - smin • 1).PosSemidef := by
    rw [show SigmaK - smin • 1 = (SigmaK - S₀) + (S₀ - smin • 1) by abel]
    exact hdiff.add (eigenvalues₀_last_smul_one_le hS₀)
  have hSigmasq_psd : (SigmaK * SigmaK).PosSemidef := by
    nth_rewrite 1 [← hSigmasymm]
    simpa only [Matrix.mul_one] using posSemidef_transpose_mul_mul SigmaK
      (Matrix.PosDef.one.posSemidef : (1 : Matrix n n ℝ).PosSemidef)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hSigmasq_psd.isHermitian.sub (isHermitian_smul_one _), fun x ↦ ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  simp only [star_trivial]
  have h1 : smin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (SigmaK *ᵥ x) := by
    have hq := hSigma_lo.dotProduct_mulVec_nonneg x
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] at hq; exact hq
  have hcs : x ⬝ᵥ (SigmaK *ᵥ x) ≤ √(x ⬝ᵥ x) * √((SigmaK *ᵥ x) ⬝ᵥ (SigmaK *ᵥ x)) := by
    have h2 := abs_real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 (SigmaK *ᵥ x))
    have hnx : ‖WithLp.toLp 2 x‖ = √(x ⬝ᵥ x) := by
      simpa [dotProduct, sq] using EuclideanSpace.norm_eq (WithLp.toLp 2 x)
    have hnSx : ‖WithLp.toLp 2 (SigmaK *ᵥ x)‖ = √((SigmaK *ᵥ x) ⬝ᵥ (SigmaK *ᵥ x)) := by
      simpa [dotProduct, sq] using EuclideanSpace.norm_eq (WithLp.toLp 2 (SigmaK *ᵥ x))
    have hin : ⟪WithLp.toLp 2 x, WithLp.toLp 2 (SigmaK *ᵥ x)⟫_ℝ = x ⬝ᵥ (SigmaK *ᵥ x) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hnx, hnSx, hin] at h2; exact (le_abs_self _).trans h2
  have hSsq : (SigmaK *ᵥ x) ⬝ᵥ (SigmaK *ᵥ x) = x ⬝ᵥ ((SigmaK * SigmaK) *ᵥ x) := by
    nth_rewrite 1 [← hSigmasymm]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [hSsq] at hcs
  have hsq : (smin * (x ⬝ᵥ x)) ^ 2 ≤ (√(x ⬝ᵥ x) * √(x ⬝ᵥ ((SigmaK * SigmaK) *ᵥ x))) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hsmin.le (dotProduct_self_nonneg' x)) (h1.trans hcs) 2
  have hx0 : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg' x
  have hSx0 : 0 ≤ x ⬝ᵥ ((SigmaK * SigmaK) *ᵥ x) := by
    simpa only [star_trivial] using hSigmasq_psd.dotProduct_mulVec_nonneg x
  rw [mul_pow, mul_pow, Real.sq_sqrt hx0, Real.sq_sqrt hSx0] at hsq
  by_cases hxx : x ⬝ᵥ x = 0
  · rw [hxx, mul_zero]; exact hSx0
  · have hxx_pos : 0 < x ⬝ᵥ x := lt_of_le_of_ne hx0 (Ne.symm hxx)
    exact le_of_mul_le_mul_right (by linarith :
      smin ^ 2 * (x ⬝ᵥ x) * (x ⬝ᵥ x) ≤ (x ⬝ᵥ ((SigmaK * SigmaK) *ᵥ x)) * (x ⬝ᵥ x)) hxx_pos

/-- **Global gradient domination (Polyak–Łojasiewicz inequality) for infinite-horizon LQR**:
when `[Nonempty n]`, `[Nonempty m]`, `Q.PosDef`, `R.PosDef`, `S₀.PosDef`, `Pstar.PosDef`
solves the DARE, and `K ∈ stabilizingPolicies A B`,
`J_∞(K) - J_∞(K*) ≤ (λ_max(Σ_{K*}) / (4 λ_min(R) λ_min(S₀)²)) ‖∇J_∞(K)‖_F²`. -/
theorem infLqrCost_sub_opt_le_sq_frobenius_norm_grad [DecidableEq m] [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ Pstar : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hS₀ : S₀.PosDef) (hPstar : Pstar.PosDef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    infLqrCost A B Q R S₀ K - infLqrCost A B Q R S₀ (Matrix.lqrGain A B R Pstar) ≤
      ((posDef_closedLoopCov hS₀ (lqrGain_mem_stabilizingPolicies_of_dare
            hQ hR hPstar.posSemidef hdare)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
        (4 *
          hR.isHermitian.eigenvalues₀
            ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
          (hS₀.isHermitian.eigenvalues₀
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) ^ 2)) *
        ‖infLqrGrad A B Q R S₀ K‖ ^ 2 := by
  set Kstar := Matrix.lqrGain A B R Pstar
  have hKstar := lqrGain_mem_stabilizingPolicies_of_dare hQ hR hPstar.posSemidef hdare
  set Sigmastar := closedLoopCov A B S₀ Kstar
  set SigmaK := closedLoopCov A B S₀ K
  have hSigmastar := posDef_closedLoopCov hS₀ hKstar
  have hSigmaK := posDef_closedLoopCov hS₀ hK
  set P := closedLoopLyap A B Q R K
  have hP := posDef_closedLoopLyap hQ hR.posSemidef hK
  set S := R + Bᵀ * P * B
  have hS : S.PosDef := hR.add_posSemidef (posSemidef_transpose_mul_mul B hP.posSemidef)
  set E := S * K - Bᵀ * P * A
  set Δ := Kstar - K
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := hS.inv.isHermitian.isSymm.eq
  have hSigmastar_symm : Sigmastarᵀ = Sigmastar := hSigmastar.isHermitian.isSymm.eq
  have hSigmaK_symm : SigmaKᵀ = SigmaK := hSigmaK.isHermitian.isSymm.eq
  have hdiff := infLqrCost_sub_eq_trace A B hQ.isHermitian.isSymm hR.isHermitian.isSymm
    hS₀.isHermitian.isSymm hK hKstar
  set U := Δ + S⁻¹ * E
  have hSinvS : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit)
  have hSSinv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit)
  have hcomp : Uᵀ * S * U = Δᵀ * S * Δ + Δᵀ * E + Eᵀ * Δ + Eᵀ * S⁻¹ * E := by
    dsimp only [U]
    rw [Matrix.transpose_add, Matrix.transpose_mul, hSinv_symm]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S⁻¹ S Δ, hSinvS, Matrix.one_mul,
      ← Matrix.mul_assoc S S⁻¹ E, hSSinv, Matrix.one_mul]
    abel
  have hU_nonneg : 0 ≤ ((Uᵀ * S * U) * Sigmastar).trace :=
    trace_mul_nonneg_of_posSemidef (posSemidef_transpose_mul_mul U hS.posSemidef)
      hSigmastar.posSemidef
  have hEtr : (Eᵀ * Δ * Sigmastar).trace = (Δᵀ * E * Sigmastar).trace := by
    calc (Eᵀ * Δ * Sigmastar).trace
        = ((Eᵀ * Δ * Sigmastar)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Sigmastar * (Δᵀ * E)).trace := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc, hSigmastar_symm,
              Matrix.transpose_transpose]
      _ = (Δᵀ * E * Sigmastar).trace := Matrix.trace_mul_comm Sigmastar (Δᵀ * E)
  have hJ_le_tr : infLqrCost A B Q R S₀ K - infLqrCost A B Q R S₀ Kstar ≤
      ((Eᵀ * S⁻¹ * E) * Sigmastar).trace := by
    rw [hcomp] at hU_nonneg
    simp only [Matrix.add_mul, Matrix.trace_add] at hU_nonneg
    rw [hEtr] at hU_nonneg
    change infLqrCost A B Q R S₀ Kstar - infLqrCost A B Q R S₀ K =
      2 * (Δᵀ * E * Sigmastar).trace + (Δᵀ * S * Δ * Sigmastar).trace at hdiff
    simp only [Matrix.mul_assoc] at hU_nonneg hdiff ⊢
    linarith
  set σmax := hSigmastar.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set rmin := hR.isHermitian.eigenvalues₀
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set smin := hS₀.isHermitian.eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hrmin : 0 < rmin := eigenvalues₀_last_pos_frob hR
  have hsmin : 0 < smin := eigenvalues₀_last_pos_frob hS₀
  have hstep1 : ((Eᵀ * S⁻¹ * E) * Sigmastar).trace ≤ σmax * (Eᵀ * S⁻¹ * E).trace := by
    have hpos := trace_mul_nonneg_of_posSemidef
      (posSemidef_transpose_mul_mul E hS.inv.posSemidef)
      (smul_one_sub_posSemidef_of_eigenvalues₀_zero hSigmastar.posSemidef)
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, sub_nonneg] at hpos
    exact hpos
  have hstep2 : (Eᵀ * S⁻¹ * E).trace ≤ rmin⁻¹ * (Eᵀ * E).trace := by
    have hSR : (S - R).PosSemidef := by
      rw [show S - R = Bᵀ * P * B by dsimp [S]; abel]
      exact posSemidef_transpose_mul_mul B hP.posSemidef
    have htr := (posSemidef_transpose_mul_mul E
      (inv_smul_one_sub_inv_posSemidef hS hR hSR)).trace_nonneg
    have hmat : Eᵀ * (rmin⁻¹ • (1 : Matrix m m ℝ) - S⁻¹) = rmin⁻¹ • Eᵀ - Eᵀ * S⁻¹ := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    rw [hmat, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      sub_nonneg] at htr
    exact htr
  have hstep3 : smin ^ 2 * (Eᵀ * E).trace ≤ ‖E * SigmaK‖ ^ 2 := by
    have hpos := trace_mul_nonneg_of_posSemidef
      (posSemidef_transpose_mul_mul E
        (Matrix.PosDef.one.posSemidef : (1 : Matrix m m ℝ).PosSemidef))
      (sq_sub_smul_one_posSemidef hSigmaK.posSemidef hS₀
        (posSemidef_closedLoopCov_sub hS₀.posSemidef hK))
    have htr_eq : ((Eᵀ * (1 : Matrix m m ℝ) * E) *
        (SigmaK * SigmaK - smin ^ 2 • (1 : Matrix n n ℝ))).trace =
        ((E * SigmaK)ᵀ * (E * SigmaK)).trace - smin ^ 2 * (Eᵀ * E).trace := by
      rw [Matrix.mul_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
        Matrix.trace_smul, smul_eq_mul]
      congr 1
      calc ((Eᵀ * E) * (SigmaK * SigmaK)).trace
          = (Eᵀ * E * SigmaK * SigmaK).trace := by simp only [Matrix.mul_assoc]
        _ = (SigmaK * (Eᵀ * E * SigmaK)).trace := Matrix.trace_mul_comm _ SigmaK
        _ = ((SigmaK * Eᵀ) * (E * SigmaK)).trace := by simp only [Matrix.mul_assoc]
        _ = ((E * SigmaK)ᵀ * (E * SigmaK)).trace := by rw [Matrix.transpose_mul, hSigmaK_symm]
    have hnorm_eq : ((E * SigmaK)ᵀ * (E * SigmaK)).trace = ‖E * SigmaK‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [htr_eq, hnorm_eq, sub_nonneg] at hpos
    exact hpos
  have hgrad_norm : ‖infLqrGrad A B Q R S₀ K‖ ^ 2 = 4 * ‖E * SigmaK‖ ^ 2 := by
    change ‖(2 : ℝ) • (E * SigmaK)‖ ^ 2 = 4 * ‖E * SigmaK‖ ^ 2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; norm_num
  have h4 : (Eᵀ * E).trace ≤ (1 / (4 * smin ^ 2)) * ‖infLqrGrad A B Q R S₀ K‖ ^ 2 := by
    rw [hgrad_norm]
    have hsmin2 : 0 < smin ^ 2 := sq_pos_of_pos hsmin
    calc (Eᵀ * E).trace
        = (smin ^ 2)⁻¹ * (smin ^ 2 * (Eᵀ * E).trace) := by field_simp [hsmin2.ne']
      _ ≤ (smin ^ 2)⁻¹ * ‖E * SigmaK‖ ^ 2 := mul_le_mul_of_nonneg_left hstep3 (by positivity)
      _ = (1 / (4 * smin ^ 2)) * (4 * ‖E * SigmaK‖ ^ 2) := by field_simp [hsmin2.ne']
  have hsigmamax_nonneg : 0 ≤ σmax := hSigmastar.posSemidef.eigenvalues₀_nonneg _
  calc infLqrCost A B Q R S₀ K - infLqrCost A B Q R S₀ Kstar
      ≤ ((Eᵀ * S⁻¹ * E) * Sigmastar).trace := hJ_le_tr
    _ ≤ σmax * (Eᵀ * S⁻¹ * E).trace := hstep1
    _ ≤ σmax * (rmin⁻¹ * (Eᵀ * E).trace) := mul_le_mul_of_nonneg_left hstep2 hsigmamax_nonneg
    _ ≤ σmax * (rmin⁻¹ * ((1 / (4 * smin ^ 2)) * ‖infLqrGrad A B Q R S₀ K‖ ^ 2)) := by gcongr
    _ = (σmax / (4 * rmin * smin ^ 2)) * ‖infLqrGrad A B Q R S₀ K‖ ^ 2 := by ring

/-- **Unique stationary point**: for any stabilizing policy `K ∈ stabilizingPolicies A B`,
`infLqrGrad A B Q R S₀ K = 0` if and only if `K = Matrix.lqrGain A B R Pstar`. -/
theorem infLqrGrad_eq_zero_iff [DecidableEq m] [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ Pstar : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hS₀ : S₀.PosDef) (hPstar : Pstar.PosDef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    infLqrGrad A B Q R S₀ K = 0 ↔ K = Matrix.lqrGain A B R Pstar := by
  refine ⟨fun hgrad ↦ ?_, fun hKeq ↦ ?_⟩
  · have hpl := infLqrCost_sub_opt_le_sq_frobenius_norm_grad A B hQ hR hS₀ hPstar hdare hK
    rw [hgrad, norm_zero, zero_pow two_ne_zero, mul_zero, sub_nonpos] at hpl
    exact (infLqrCost_eq_opt_iff hQ hR hS₀ hPstar hdare hK).mp
      (le_antisymm hpl (infLqrCost_opt_le hQ hR hS₀.posSemidef hPstar hdare hK))
  · subst hKeq
    rw [infLqrGrad_def, closedLoopLyap_lqrGain_of_dare hQ hR hPstar.posSemidef hdare]
    have hmul := Matrix.lqrControlHessian_mul_lqrGain A B
      (Matrix.isUnit_lqrControlHessian B hR hPstar.posSemidef)
    rw [Matrix.lqrControlHessian_def] at hmul
    rw [hmul, sub_self, Matrix.zero_mul, smul_zero]

end DifferentialAndPL

section CoercivityCompactnessAndGD

open scoped Matrix.Norms.Frobenius

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Coercivity norm bound for `infLqrCost`**: when `[Nonempty n]`, `[Nonempty m]`, `Q.PosDef`,
`R.PosDef`, `S₀.PosDef`, and `K ∈ stabilizingPolicies A B`,
`‖K‖_F² ≤ J_∞(K) / (λ_min(R) λ_min(S₀))`. -/
theorem norm_sq_le_of_infLqrCost_le [DecidableEq m] [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hS₀ : S₀.PosDef)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) :
    ‖K‖ ^ 2 ≤ infLqrCost A B Q R S₀ K /
      (hR.isHermitian.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
        hS₀.isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  set rmin := hR.isHermitian.eigenvalues₀
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set smin := hS₀.isHermitian.eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hrmin : 0 < rmin := eigenvalues₀_last_pos_frob hR
  have hsmin : 0 < smin := eigenvalues₀_last_pos_frob hS₀
  set SigmaK := closedLoopCov A B S₀ K
  have hSigmaK := posDef_closedLoopCov hS₀ hK
  have hKRK : (Kᵀ * R * K).PosSemidef := posSemidef_transpose_mul_mul K hR.posSemidef
  have hdiff : ((Q + Kᵀ * R * K) * SigmaK - (Kᵀ * R * K) * S₀) =
      Q * SigmaK + (Kᵀ * R * K) * (SigmaK - S₀) := by
    simp only [Matrix.add_mul, Matrix.mul_sub]; abel
  have h1 : ((Kᵀ * R * K) * S₀).trace ≤ infLqrCost A B Q R S₀ K := by
    rw [infLqrCost_eq_trace_closedLoopCov A B Q R S₀ hK, ← sub_nonneg, ← Matrix.trace_sub, hdiff,
      Matrix.trace_add]
    exact add_nonneg (trace_mul_nonneg_of_posSemidef hQ.posSemidef hSigmaK.posSemidef)
      (trace_mul_nonneg_of_posSemidef hKRK (posSemidef_closedLoopCov_sub hS₀.posSemidef hK))
  have h2 : smin * (Kᵀ * R * K).trace ≤ ((Kᵀ * R * K) * S₀).trace := by
    have hpos := trace_mul_nonneg_of_posSemidef hKRK (eigenvalues₀_last_smul_one_le hS₀)
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, sub_nonneg] at hpos
    exact hpos
  have h3 : rmin * (Kᵀ * K).trace ≤ (Kᵀ * R * K).trace := by
    have hpos := (posSemidef_transpose_mul_mul K (eigenvalues₀_last_smul_one_le hR)).trace_nonneg
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_nonneg] at hpos
    exact hpos
  have hnorm : (Kᵀ * K).trace = ‖K‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hnorm] at h3
  have hcomb : rmin * smin * ‖K‖ ^ 2 ≤ infLqrCost A B Q R S₀ K := by nlinarith
  exact (le_div_iff₀ (mul_pos hrmin hsmin)).mpr (by linarith)

private lemma sum_frobenius_norm_sq_pow_le_of_infLqrCost [Nonempty n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hS₀ : S₀.PosDef)
    {K : Matrix m n ℝ} (hK : K ∈ stabilizingPolicies A B) (N : ℕ) :
    (∑ t ∈ Finset.range N, ‖(A - B * K) ^ t‖ ^ 2) ≤
      infLqrCost A B Q R S₀ K /
        (hQ.isHermitian.eigenvalues₀
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
          hS₀.isHermitian.eigenvalues₀
            ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  set M := A - B * K
  set qmin := hQ.isHermitian.eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set smin := hS₀.isHermitian.eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hqmin : 0 < qmin := eigenvalues₀_last_pos_frob hQ
  have hsmin : 0 < smin := eigenvalues₀_last_pos_frob hS₀
  let f : ℕ → ℝ := fun t ↦ ((M ^ t)ᵀ * (Q + Kᵀ * R * K) * (M ^ t) * S₀).trace
  have hf_nonneg : ∀ t : ℕ, 0 ≤ f t := fun t ↦
    trace_mul_nonneg_of_posSemidef (posSemidef_transpose_mul_mul (M ^ t)
      (hQ.add_posSemidef (posSemidef_transpose_mul_mul K hR.posSemidef)).posSemidef)
      hS₀.posSemidef
  have hf_lb : ∀ t : ℕ, qmin * smin * ‖M ^ t‖ ^ 2 ≤ f t := fun t ↦ by
    set X := (M ^ t)ᵀ * (Q + Kᵀ * R * K) * (M ^ t)
    have hX : X.PosSemidef := posSemidef_transpose_mul_mul (M ^ t)
      (hQ.add_posSemidef (posSemidef_transpose_mul_mul K hR.posSemidef)).posSemidef
    have hs : smin * X.trace ≤ (X * S₀).trace := by
      have hpos := trace_mul_nonneg_of_posSemidef hX (eigenvalues₀_last_smul_one_le hS₀)
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
        smul_eq_mul, sub_nonneg] at hpos; exact hpos
    have hq : qmin * ((M ^ t)ᵀ * (M ^ t)).trace ≤ X.trace := by
      have hQRQ : (Q + Kᵀ * R * K - qmin • 1).PosSemidef := by
        rw [show Q + Kᵀ * R * K - qmin • 1 = (Q - qmin • 1) + Kᵀ * R * K by abel]
        exact (eigenvalues₀_last_smul_one_le hQ).add (posSemidef_transpose_mul_mul K hR.posSemidef)
      have htr := (posSemidef_transpose_mul_mul (M ^ t) hQRQ).trace_nonneg
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, sub_nonneg] at htr
      exact htr
    have hnorm : ((M ^ t)ᵀ * (M ^ t)).trace = ‖M ^ t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hnorm] at hq
    exact (mul_le_mul_of_nonneg_left hq hsmin.le).trans_eq' (by ring) |>.trans hs
  have hf_sum : Summable f := by
    have hsum := (mem_stabilizingPolicies_iff.mp hK).hasSum_steinSeries (Q + Kᵀ * R * K)
    let L : Matrix n n ℝ →L[ℝ] ℝ :=
      ⟨{ toFun := fun X ↦ (X * S₀).trace
         map_add' := fun X₁ X₂ ↦ by rw [Matrix.add_mul, Matrix.trace_add]
         map_smul' := fun c X ↦ by rw [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] },
        LinearMap.continuous_of_finiteDimensional _⟩
    exact (L.hasSum hsum).summable.congr fun t ↦ by simp [f, L, M, Matrix.transpose_pow]
  have hsum_le : ∑ t ∈ Finset.range N, f t ≤ infLqrCost A B Q R S₀ K := by
    rw [infLqrCost_def]
    exact hf_sum.sum_le_tsum (Finset.range N) fun t _ ↦ hf_nonneg t
  have h1 : qmin * smin * (∑ t ∈ Finset.range N, ‖M ^ t‖ ^ 2) ≤ infLqrCost A B Q R S₀ K := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun t _ ↦ hf_lb t).trans hsum_le
  exact (le_div_iff₀ (mul_pos hqmin hsmin)).mpr (by linarith)

/-- **Closedness of sublevel sets of `infLqrCost` inside `Matrix m n ℝ`**: for every `c : ℝ`,
`{K ∈ stabilizingPolicies A B | infLqrCost A B Q R S₀ K ≤ c}` is closed in `Matrix m n ℝ`. -/
theorem isClosed_infLqrCost_sublevel [Nonempty n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hS₀ : S₀.PosDef) (c : ℝ) :
    IsClosed {K ∈ stabilizingPolicies A B | infLqrCost A B Q R S₀ K ≤ c} := by
  set S := {K ∈ stabilizingPolicies A B | infLqrCost A B Q R S₀ K ≤ c}
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun K hK_clos ↦ ?_) subset_closure
  have : (𝓝[S] K).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hK_clos
  set denom := hQ.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
    hS₀.isHermitian.eigenvalues₀
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hpart : ∀ N : ℕ, (∑ t ∈ Finset.range N, ‖(A - B * K) ^ t‖ ^ 2) ≤ c / denom := by
    intro N
    have hcont : Continuous
        (fun K' : Matrix m n ℝ ↦ ∑ t ∈ Finset.range N, ‖(A - B * K') ^ t‖ ^ 2) :=
      continuous_sum_range (fun t K' ↦ ‖(A - B * K') ^ t‖ ^ 2)
        (fun t ↦ (((continuous_const.sub
          (continuous_const.matrix_mul continuous_id)).pow t).norm).pow 2) N
    refine le_of_tendsto (hcont.continuousAt.continuousWithinAt (s := S)).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with K' hK'
    exact (sum_frobenius_norm_sq_pow_le_of_infLqrCost A B hQ hR hS₀ hK'.1 N).trans
      (div_le_div_of_nonneg_right hK'.2 (mul_pos (eigenvalues₀_last_pos_frob hQ)
        (eigenvalues₀_last_pos_frob hS₀)).le)
  have hsumm : Summable (fun t : ℕ ↦ ‖(A - B * K) ^ t‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart
  have hnorm0 : Tendsto (fun t : ℕ ↦ ‖(A - B * K) ^ t‖) atTop (𝓝 0) := by
    have hsq0 := hsumm.tendsto_atTop_zero
    have hsqrt : Tendsto (fun t : ℕ ↦ √(‖(A - B * K) ^ t‖ ^ 2)) atTop (𝓝 √0) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hK_mem : K ∈ stabilizingPolicies A B :=
    Matrix.isSchurStable_iff.mpr (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0)
  have hJ_le : infLqrCost A B Q R S₀ K ≤ c := by
    have hcwa : ContinuousWithinAt (infLqrCost A B Q R S₀) S K :=
      (continuousAt_infLqrCost A B Q R S₀ hK_mem).continuousWithinAt
    refine le_of_tendsto hcwa.tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with K' hK'
    exact hK'.2
  exact ⟨hK_mem, hJ_le⟩

/-- **Compactness of sublevel sets of `infLqrCost`**: for every `c : ℝ`,
`{K ∈ stabilizingPolicies A B | infLqrCost A B Q R S₀ K ≤ c}` is compact in `Matrix m n ℝ`. -/
theorem isCompact_infLqrCost_sublevel [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hS₀ : S₀.PosDef) (c : ℝ) :
    IsCompact {K ∈ stabilizingPolicies A B | infLqrCost A B Q R S₀ K ≤ c} := by
  classical
  set rmin := hR.isHermitian.eigenvalues₀
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  set smin := hS₀.isHermitian.eigenvalues₀
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hdenom : 0 < rmin * smin := mul_pos (eigenvalues₀_last_pos_frob hR)
    (eigenvalues₀_last_pos_frob hS₀)
  refine IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : Matrix m n ℝ) √(max c 0 / (rmin * smin)))
    (isClosed_infLqrCost_sublevel A B hQ hR hS₀ c) fun K hK ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖K‖ ^ 2 ≤ max c 0 / (rmin * smin) :=
    (norm_sq_le_of_infLqrCost_le A B hQ hR hS₀ hK.1).trans
      (div_le_div_of_nonneg_right (hK.2.trans (le_max_left c 0)) hdenom.le)
  exact Real.le_sqrt_of_sq_le hsq

/-- **Boundary blowup and coercivity at infinity**: `infLqrCost A B Q R S₀ K → ∞` both as `K`
approaches any non-stabilizing policy `K₀ ∉ stabilizingPolicies A B` from within
`stabilizingPolicies A B` and along `cocompact (Matrix m n ℝ) ⊓ 𝓟 (stabilizingPolicies A B)`. -/
theorem tendsto_infLqrCost_boundary [Nonempty n] [Nonempty m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {S₀ : Matrix n n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hS₀ : S₀.PosDef) :
    (∀ K₀ ∉ stabilizingPolicies A B,
        Tendsto (infLqrCost A B Q R S₀) (𝓝 K₀ ⊓ 𝓟 (stabilizingPolicies A B)) atTop) ∧
      Tendsto (infLqrCost A B Q R S₀)
        (cocompact (Matrix m n ℝ) ⊓ 𝓟 (stabilizingPolicies A B)) atTop := by
  refine ⟨fun K₀ hK₀ ↦ Filter.tendsto_atTop.mpr fun C ↦ ?_,
    Filter.tendsto_atTop.mpr fun C ↦ ?_⟩
  · set S := {K ∈ stabilizingPolicies A B | infLqrCost A B Q R S₀ K ≤ C}
    have hSc_open : IsOpen Sᶜ := (isClosed_infLqrCost_sublevel A B hQ hR hS₀ C).isOpen_compl
    have hK₀_mem : K₀ ∈ Sᶜ := fun h ↦ hK₀ h.1
    filter_upwards [Filter.inter_mem_inf (hSc_open.mem_nhds hK₀_mem)
      (Filter.mem_principal_self (stabilizingPolicies A B))] with K ⟨hKS, hK⟩
    by_contra! hlt
    exact hKS ⟨hK, hlt.le⟩
  · set S := {K ∈ stabilizingPolicies A B | infLqrCost A B Q R S₀ K ≤ C}
    have hSc_mem : Sᶜ ∈ cocompact (Matrix m n ℝ) :=
      (isCompact_infLqrCost_sublevel A B hQ hR hS₀ C).compl_mem_cocompact
    filter_upwards [Filter.inter_mem_inf hSc_mem
      (Filter.mem_principal_self (stabilizingPolicies A B))] with K ⟨hKS, hK⟩
    by_contra! hlt
    exact hKS ⟨hK, hlt.le⟩

/-- **Nonconvexity of the infinite-horizon stabilizing policy domain and objective**: on `Fin 2`
with `(A, B, Q, R, S₀) = (0, 1, 1, 1, 1)`, neither `stabilizingPolicies A B` nor `infLqrCost` (even
restricted to a convex line segment strictly inside `stabilizingPolicies A B`) is convex. -/
theorem exists_not_convexOn_stabilizingPolicies_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    ¬ Convex ℝ (stabilizingPolicies A B) ∧
      ∃ K₁ K₂ : Matrix (Fin 2) (Fin 2) ℝ,
        segment ℝ K₁ K₂ ⊆ stabilizingPolicies A B ∧
        ¬ ConvexOn ℝ (segment ℝ K₁ K₂) (infLqrCost A B Q R S₀) ∧
        ¬ ConvexOn ℝ (stabilizingPolicies A B) (infLqrCost A B Q R S₀) := by
  intro A B Q R S₀
  let K₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 0, 0]
  let K₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 2, 0]
  have hK₁ : K₁ ∈ stabilizingPolicies A B := by
    rw [mem_stabilizingPolicies_iff]
    refine IsNilpotent.isSchurStable ⟨2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K₁, Matrix.mul_apply, sq]
  have hK₂ : K₂ ∈ stabilizingPolicies A B := by
    rw [mem_stabilizingPolicies_iff]
    refine IsNilpotent.isSchurStable ⟨2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K₂, Matrix.mul_apply, sq]
  have hnot_conv_dom : ¬ Convex ℝ (stabilizingPolicies A B) := by
    intro hconv
    have hmid_mem : (1 / 2 : ℝ) • K₁ + (1 / 2 : ℝ) • K₂ ∈ stabilizingPolicies A B :=
      hconv hK₁ hK₂ (by norm_num) (by norm_num) (by norm_num)
    have hsq_one : (A - B * ((1 / 2 : ℝ) • K₁ + (1 / 2 : ℝ) • K₂)) ^ 2 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K₁, K₂, Matrix.mul_apply, sq]
    have heven :
        ∀ m : ℕ, (A - B * ((1 / 2 : ℝ) • K₁ + (1 / 2 : ℝ) • K₂)) ^ (2 * m) = 1 := fun m ↦ by
      rw [pow_mul, hsq_one, one_pow]
    have htend := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (Matrix.isSchurStable_iff.mp hmid_mem) 0) 0
    have htend_even : Tendsto (fun m : ℕ ↦
        ((A - B * ((1 / 2 : ℝ) • K₁ + (1 / 2 : ℝ) • K₂)) ^ (2 * m)) 0 0) atTop (𝓝 0) :=
      htend.comp (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩)
    have hconst : (fun m : ℕ ↦ ((A - B * ((1 / 2 : ℝ) • K₁ + (1 / 2 : ℝ) • K₂)) ^ (2 * m)) 0 0) =
        fun _ ↦ 1 := funext fun m ↦ by rw [heven m]; simp
    rw [hconst] at htend_even
    exact one_ne_zero (tendsto_const_nhds_iff.mp htend_even)
  let K₁' : Matrix (Fin 2) (Fin 2) ℝ := !![0, 3 / 2; 0, 0]
  let K₂' : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 3 / 2, 0]
  have hseg : segment ℝ K₁' K₂' ⊆ stabilizingPolicies A B := by
    intro K hK
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hK
    set M := A - B * (a • K₁' + b • K₂')
    set c : ℝ := a * b * (9 / 4)
    have hM_sq : M ^ 2 = c • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, c, A, B, K₁', K₂', Matrix.mul_apply, sq] <;> ring
    have hc_nonneg : 0 ≤ c := mul_nonneg (mul_nonneg ha hb) (by norm_num)
    have hab_le : 4 * (a * b) ≤ 1 := by nlinarith [sq_nonneg (a - b)]
    have hc_le : c ≤ 9 / 16 := by dsimp [c]; linarith
    have hpow_even : ∀ k : ℕ, M ^ (2 * k) = c ^ k • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun k ↦ by
      rw [pow_mul, hM_sq, smul_pow, one_pow]
    have hpow_odd : ∀ k : ℕ, M ^ (2 * k + 1) = c ^ k • M := fun k ↦ by
      rw [pow_succ, hpow_even k, Matrix.smul_mul, Matrix.one_mul]
    have hM00 : M 0 0 = 0 := by simp [M, A, B, K₁', K₂']
    have hM01 : M 0 1 = -(a * (3 / 2)) := by simp [M, A, B, K₁', K₂']
    have hM10 : M 1 0 = -(b * (3 / 2)) := by simp [M, A, B, K₁', K₂']
    have hM11 : M 1 1 = 0 := by simp [M, A, B, K₁', K₂']
    have hM_entry : ∀ i j : Fin 2, |M i j| ≤ 3 / 2 := fun i j ↦ by
      have ha1 : a ≤ 1 := by linarith
      have hb1 : b ≤ 1 := by linarith
      fin_cases i <;> fin_cases j
      · change |M 0 0| ≤ 3 / 2; rw [hM00, abs_zero]; norm_num
      · change |M 0 1| ≤ 3 / 2
        rw [hM01, abs_neg, abs_of_nonneg (mul_nonneg ha (by norm_num))]; nlinarith
      · change |M 1 0| ≤ 3 / 2
        rw [hM10, abs_neg, abs_of_nonneg (mul_nonneg hb (by norm_num))]; nlinarith
      · change |M 1 1| ≤ 3 / 2; rw [hM11, abs_zero]; norm_num
    have hpow_bd : ∀ (i j : Fin 2) (t : ℕ), ‖(M ^ t) i j‖ ≤ 2 * (3 / 4 : ℝ) ^ t := fun i j t ↦ by
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul, hpow_even k, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (pow_nonneg hc_nonneg k)]
        have h1 : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
          fin_cases i <;> fin_cases j <;> norm_num
        calc c ^ k * |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j|
            ≤ (9 / 16 : ℝ) ^ k * 1 := mul_le_mul (pow_le_pow_left₀ hc_nonneg hc_le k) h1
                (abs_nonneg _) (by positivity)
          _ = (3 / 4 : ℝ) ^ (2 * k) := by
              rw [mul_one, pow_mul, show ((3 / 4 : ℝ) ^ 2) = 9 / 16 by norm_num]
          _ ≤ 2 * (3 / 4 : ℝ) ^ (2 * k) := by
              have hp : 0 ≤ (3 / 4 : ℝ) ^ (2 * k) := by positivity
              linarith
      · rw [hpow_odd k, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (pow_nonneg hc_nonneg k)]
        calc c ^ k * |M i j|
            ≤ (9 / 16 : ℝ) ^ k * (3 / 2) := mul_le_mul (pow_le_pow_left₀ hc_nonneg hc_le k)
                (hM_entry i j) (abs_nonneg _) (by positivity)
          _ = 2 * (3 / 4 : ℝ) ^ (2 * k + 1) := by
              rw [pow_succ, pow_mul, show ((3 / 4 : ℝ) ^ 2) = 9 / 16 by norm_num]; ring
    rw [mem_stabilizingPolicies_iff, Matrix.isSchurStable_iff]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    refine squeeze_zero_norm (fun t ↦ hpow_bd i j t) ?_
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (2 : ℝ)
  have hK₁'_mem : K₁' ∈ stabilizingPolicies A B := hseg (left_mem_segment ℝ K₁' K₂')
  have hK₂'_mem : K₂' ∈ stabilizingPolicies A B := hseg (right_mem_segment ℝ K₁' K₂')
  let Kmid' : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • K₁' + (1 / 2 : ℝ) • K₂'
  have hmid'_seg : Kmid' ∈ segment ℝ K₁' K₂' :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hmid'_mem : Kmid' ∈ stabilizingPolicies A B := hseg hmid'_seg
  have hcost1 : infLqrCost A B Q R S₀ K₁' = 13 / 2 := by
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 11 / 2]
    have hstein : Matrix.steinLinearMap (A - B * K₁') P₁ = Q + K₁'ᵀ * R * K₁' := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.steinLinearMap_apply, A, B, Q, R, K₁', P₁, Matrix.mul_apply]; norm_num
    have hP1 : closedLoopLyap A B Q R K₁' = P₁ :=
      ((mem_stabilizingPolicies_iff.mp hK₁'_mem).eq_steinSeries_of_steinLinearMap_eq hstein).symm
    rw [infLqrCost_eq_trace_closedLoopLyap A B Q R S₀ hK₁'_mem, hP1]
    simp [S₀, P₁, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
  have hcost2 : infLqrCost A B Q R S₀ K₂' = 13 / 2 := by
    let P₂ : Matrix (Fin 2) (Fin 2) ℝ := !![11 / 2, 0; 0, 1]
    have hstein : Matrix.steinLinearMap (A - B * K₂') P₂ = Q + K₂'ᵀ * R * K₂' := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.steinLinearMap_apply, A, B, Q, R, K₂', P₂, Matrix.mul_apply]; norm_num
    have hP2 : closedLoopLyap A B Q R K₂' = P₂ :=
      ((mem_stabilizingPolicies_iff.mp hK₂'_mem).eq_steinSeries_of_steinLinearMap_eq hstein).symm
    rw [infLqrCost_eq_trace_closedLoopLyap A B Q R S₀ hK₂'_mem, hP2]
    simp [S₀, P₂, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; norm_num
  have hcost_mid : infLqrCost A B Q R S₀ Kmid' = 50 / 7 := by
    let Pm : Matrix (Fin 2) (Fin 2) ℝ := (25 / 7 : ℝ) • 1
    have hstein : Matrix.steinLinearMap (A - B * Kmid') Pm = Q + Kmid'ᵀ * R * Kmid' := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.steinLinearMap_apply, A, B, Q, R, Kmid', K₁', K₂', Pm, Matrix.mul_apply] <;>
        norm_num
    have hPm : closedLoopLyap A B Q R Kmid' = Pm :=
      ((mem_stabilizingPolicies_iff.mp hmid'_mem).eq_steinSeries_of_steinLinearMap_eq hstein).symm
    rw [infLqrCost_eq_trace_closedLoopLyap A B Q R S₀ hmid'_mem, hPm]
    simp [S₀, Pm, Matrix.trace, Matrix.diag_apply]; norm_num
  have hnot_seg : ¬ ConvexOn ℝ (segment ℝ K₁' K₂') (infLqrCost A B Q R S₀) := by
    intro hc
    have hle := hc.2 (left_mem_segment ℝ K₁' K₂') (right_mem_segment ℝ K₁' K₂')
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    change infLqrCost A B Q R S₀ Kmid' ≤
      (1 / 2 : ℝ) * infLqrCost A B Q R S₀ K₁' + (1 / 2 : ℝ) * infLqrCost A B Q R S₀ K₂' at hle
    rw [hcost_mid, hcost1, hcost2] at hle
    norm_num at hle
  have hnot_dom : ¬ ConvexOn ℝ (stabilizingPolicies A B) (infLqrCost A B Q R S₀) :=
    fun hc ↦ hnot_conv_dom hc.1
  exact ⟨hnot_conv_dom, K₁', K₂', hseg, hnot_seg, hnot_dom⟩

end CoercivityCompactnessAndGD

end Papers.arxiv_2302_13144
