module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Briant, Paul Mycek, Mayeul
   Destouches, Olivier Goux, Serge Gratton, Selime Gürol, Ehouarn Simon, Anthony T. Weaver, "A
   filtered multilevel Monte Carlo method for estimating the expectation of cell-centered
   discretized random fields", arXiv:2311.06069, https://arxiv.org/abs/2311.06069, DOI:
   https://doi.org/10.1615/Int.J.UncertaintyQuantification.2025057754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06069.FactoredMatrixTransfer
public import Papers.arxiv_2311_06069.GridHartley1D

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral MLMC Variance Analysis and Galerkin Coarse-Grid Optimality

Formalization of Sections 3.1 and 3.4 together with Appendices D–E of Briant et al.
(`arXiv:2311.06069`):
- Linear MLMC estimator `linearMLMCEstimator`, its equivalence with matrix-induced
  `mlmcTransferredEstimator`, and weighted-Frobenius variance reduction
  `weightedVecVariance_linearMLMCEstimator_eq_frob`.
- Cell-centered Hartley diagonalization of symmetric circulant simulators
  (`circulant_eq_cellHartleyMatrix_mul_diagonal_eig`), two-level spectral block matrix
  `twoLevelBlockMatrix`, block decomposition, and two-level variance reduction
  `twoLevel_variance_circulant_frob`.
- Galerkin coarse-grid operator `galerkinCoarseOp`, Pythagorean decomposition and global uniqueness
  (`galerkinOpt_isMin_and_unique`, `galerkinCoarseOp_isMin_and_unique`), Galerkin spectral
  blocks, and sharp damping extremizer bounds (`hartleyDampingCoeff_sq_mul_add_le_quarter`,
  `abs_hartleyDampingCoeff_cube_mul_add_le`).

## Source correspondence

- `body-final.tex`:
  - Sec. 3.1: `linearMLMCLevelTerm`, `linearMLMCEstimator`,
    `transferredMatrixSim`, `mlmcTransferredEstimator_matrix_eq_linearMLMCEstimator`,
    `weightedVecVariance_linearMLMCEstimator_eq`, `weightedVecVariance_linearMLMCEstimator_eq_frob`.
  - Sec. 3.4: `symmCirculantHartleyEig`,
    `circulant_eq_cellHartleyMatrix_mul_diagonal_eig`, `twoLevelBlockMatrix`,
    `prolong_mul_hartley_diag_mul_restrict`, `twoLevelBlockMatrix_eq_fromBlocks`,
    `twoLevel_circulant_frob`, `twoLevel_variance_circulant_frob`, `galerkinCoarseOp`,
    `galerkinEigenvalues`, `galerkinCoarseOp_diag_hartley`, `twoLevelBlockMatrix_galerkin_blocks`,
    `hartleyDampingCoeff_pow_four_le_one`, `hartleyDampingCoeff_sq_mul_add_le_quarter`,
    `hartleyDampingCoeff_sq_mul_add_eq_quarter`, `abs_hartleyDampingCoeff_cube_mul_add_le`,
    `abs_hartleyDampingCoeff_mul_add_cube_le`, `abs_hartleyDampingCoeff_cube_mul_add_attain`,
    `abs_hartleyDampingCoeff_mul_add_cube_attain`.
- `appendices.tex`:
  - App. D:
    `circulant_eq_cellHartleyMatrix_mul_diagonal_eig`.
  - App. E (`\label{app:galerkin}` / `\label{sec:annex_galerkin}`): `galerkinOpt_pythagorean`,
    `weightedFrobeniusNormSq_prolong_mul_restrict`, `galerkinOpt_isMin_and_unique`,
    `galerkinOpt_gram_uniqueness`, `galerkinCoarseOp_isMin_and_unique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06069

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace MatrixOrder

/-! ### Section 3.1: Linear Simulators and Weighted Frobenius Variance -/

section LinearMLMCVariance

/-- Level-`ℓ` linear MLMC difference operator: `F 0` at `ℓ = 0`, `F ℓ - F (ℓ - 1)` for `ℓ ≥ 1`. -/
def linearMLMCLevelTerm {nL : ℕ} (F : ℕ → Matrix (Fin nL) (Fin nL) ℝ) (ℓ : ℕ) :
    Matrix (Fin nL) (Fin nL) ℝ :=
  if ℓ = 0 then F 0 else F ℓ - F (ℓ - 1)

lemma linearMLMCLevelTerm_def {nL : ℕ} (F : ℕ → Matrix (Fin nL) (Fin nL) ℝ) (ℓ : ℕ) :
    linearMLMCLevelTerm F ℓ = if ℓ = 0 then F 0 else F ℓ - F (ℓ - 1) := rfl

@[simp, grind =] theorem linearMLMCLevelTerm_zero {nL : ℕ}
    (F : ℕ → Matrix (Fin nL) (Fin nL) ℝ) : linearMLMCLevelTerm F 0 = F 0 := rfl

@[simp, grind =] theorem linearMLMCLevelTerm_succ {nL : ℕ}
    (F : ℕ → Matrix (Fin nL) (Fin nL) ℝ) (ℓ : ℕ) :
    linearMLMCLevelTerm F (ℓ + 1) = F (ℓ + 1) - F ℓ := rfl

theorem linearMLMCLevelTerm_of_pos {nL : ℕ} (F : ℕ → Matrix (Fin nL) (Fin nL) ℝ) {ℓ : ℕ}
    (hℓ : 0 < ℓ) : linearMLMCLevelTerm F ℓ = F ℓ - F (ℓ - 1) := by
  simp [linearMLMCLevelTerm_def, hℓ.ne']

/-- Multi-level Monte Carlo estimator for linear simulators `x ↦ F ℓ *ᵥ x`. -/
noncomputable def linearMLMCEstimator {Ω : Type*} {nL : ℕ} (F : ℕ → Matrix (Fin nL) (Fin nL) ℝ)
    (L : ℕ) (M : ℕ → ℕ) (X : ℕ → ℕ → Ω → Fin nL → ℝ) (ω : Ω) : Fin nL → ℝ :=
  ∑ ℓ ∈ Finset.range (L + 1),
    (M ℓ : ℝ)⁻¹ • ∑ i ∈ Finset.range (M ℓ), (linearMLMCLevelTerm F ℓ *ᵥ X ℓ i ω)

lemma linearMLMCEstimator_def {Ω : Type*} {nL : ℕ} (F : ℕ → Matrix (Fin nL) (Fin nL) ℝ) (L : ℕ)
    (M : ℕ → ℕ) (X : ℕ → ℕ → Ω → Fin nL → ℝ) (ω : Ω) :
    linearMLMCEstimator F L M X ω = ∑ ℓ ∈ Finset.range (L + 1),
      (M ℓ : ℝ)⁻¹ • ∑ i ∈ Finset.range (M ℓ), (linearMLMCLevelTerm F ℓ *ᵥ X ℓ i ω) := rfl

/-- Transferred matrix operator $\mathbf{F}_\ell = \mathbf{P}_\ell^L \tilde{\mathbf{F}}_\ell
\mathbf{R}_L^\ell$ for $\ell \le L$, padded by `0` for $\ell > L$. -/
def transferredMatrixSim {n : ℕ → ℕ}
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ)
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ)
    (F_tilde : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ) (L ℓ : ℕ) :
    Matrix (Fin (n L)) (Fin (n L)) ℝ :=
  if h : ℓ ≤ L then
    composedProlongationMat P_mat ℓ L h * F_tilde ℓ * composedRestrictionMat R_mat ℓ L h
  else 0

lemma transferredMatrixSim_def {n : ℕ → ℕ}
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ)
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ)
    (F_tilde : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ) (L ℓ : ℕ) :
    transferredMatrixSim P_mat R_mat F_tilde L ℓ =
      if h : ℓ ≤ L then
        composedProlongationMat P_mat ℓ L h * F_tilde ℓ * composedRestrictionMat R_mat ℓ L h
      else 0 := rfl

@[simp, grind =] theorem transferredMatrixSim_of_le {n : ℕ → ℕ}
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ)
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ)
    (F_tilde : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ) {L ℓ : ℕ} (hℓ : ℓ ≤ L) :
    transferredMatrixSim P_mat R_mat F_tilde L ℓ =
      composedProlongationMat P_mat ℓ L hℓ * F_tilde ℓ * composedRestrictionMat R_mat ℓ L hℓ := by
  simp [transferredMatrixSim_def, hℓ]

private lemma composedRestriction_stepRestrictionCLM {n : ℕ → ℕ}
    {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ} [∀ m, Fact (W m).PosDef]
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ')
    (u : WeightedVec (W ℓ')) :
    (composedRestriction (H := fun m ↦ WeightedVec (W m))
      (fun m ↦ (WeightedVec.stepRestrictionCLM R_mat m : _ → _)) ℓ ℓ' h u).toEuclidean.ofLp =
      composedRestrictionMat R_mat ℓ ℓ' h *ᵥ u.toEuclidean.ofLp := by
  induction ℓ', h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [composedRestriction_step_right _ hk (Nat.le_succ_of_le hk),
      composedRestrictionMat_step_right R_mat hk (Nat.le_succ_of_le hk), ih,
      WeightedVec.stepRestrictionCLM_def, WeightedVec.matrixCLM_ofLp, Matrix.mulVec_mulVec]

/-- Matrix-induced `mlmcTransferredEstimator` on `WeightedVec` with linear simulators
$\tilde{f}_k(\mathbf{x}_k) = \tilde{\mathbf{F}}_k \mathbf{x}_k$ coincides coordinatewise with
`linearMLMCEstimator` for $\mathbf{F}_\ell = \mathbf{P}_\ell^L \tilde{\mathbf{F}}_\ell
\mathbf{R}_L^\ell$. -/
theorem mlmcTransferredEstimator_matrix_eq_linearMLMCEstimator {Ω : Type*} {n : ℕ → ℕ}
    {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ} [∀ m, Fact (W m).PosDef]
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ)
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ)
    (F_tilde : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ) (L : ℕ) (M : ℕ → ℕ)
    (X : ℕ → ℕ → Ω → WeightedVec (W L)) (ω : Ω) :
    (mlmcTransferredEstimator (H := fun m ↦ WeightedVec (W m)) L
      (fun m ↦ (WeightedVec.stepProlongationCLM P_mat m : _ → _))
      (fun m ↦ (WeightedVec.stepRestrictionCLM R_mat m : _ → _)) M
      (fun k u ↦ WeightedVec.matrixCLM (W₀ := W k) (W₁ := W k) (F_tilde k) u) X ω).toEuclidean.ofLp
        = linearMLMCEstimator (transferredMatrixSim P_mat R_mat F_tilde L) L M
          (fun ℓ i ω' ↦ (X ℓ i ω').toEuclidean.ofLp) ω := by
  have hsim : ∀ {ℓ : ℕ} (hℓ : ℓ ≤ L) (u : WeightedVec (W L)),
      (transferredLevelSimulator (H := fun m ↦ WeightedVec (W m))
        (fun m ↦ (WeightedVec.stepProlongationCLM P_mat m : _ → _))
        (fun m ↦ (WeightedVec.stepRestrictionCLM R_mat m : _ → _)) L
        (fun k u ↦ WeightedVec.matrixCLM (W₀ := W k) (W₁ := W k) (F_tilde k) u)
        ℓ u).toEuclidean.ofLp =
        transferredMatrixSim P_mat R_mat F_tilde L ℓ *ᵥ u.toEuclidean.ofLp := by
    intro ℓ hℓ u
    rw [transferredLevelSimulator_of_le _ _ hℓ, transferredSimulator_def,
      congrArg WithLp.ofLp (composedProlongation_stepProlongationCLM P_mat hℓ _),
      show ∀ (M : Matrix (Fin (n L)) (Fin (n ℓ)) ℝ) (v : EuclideanSpace ℝ (Fin (n ℓ))),
        (M.toEuclideanLin v).ofLp = M *ᵥ v.ofLp from fun _ _ ↦ rfl,
      WeightedVec.matrixCLM_ofLp, composedRestriction_stepRestrictionCLM R_mat hℓ u,
      transferredMatrixSim_of_le _ _ _ hℓ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [mlmcTransferredEstimator_def, mlmcConsistentEstimator_def,
    hilbertRandomMLMCEstimator_apply]
  change (WeightedVec.linearEquivEuclidean (W L)
    (∑ ℓ ∈ Finset.range (L + 1), (M ℓ : ℝ)⁻¹ • ∑ i ∈ Finset.range (M ℓ),
      consistentLevelDiff _ X ℓ i ω)).ofLp = _
  rw [map_sum, WithLp.ofLp_sum, linearMLMCEstimator_def]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓL : ℓ ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  rw [map_smul, map_sum, WithLp.ofLp_smul, WithLp.ofLp_sum]
  refine congrArg ((M ℓ : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [WeightedVec.linearEquivEuclidean_apply]
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · rw [consistentLevelDiff_zero, linearMLMCLevelTerm_zero]; exact hsim hℓL _
  · rw [consistentLevelDiff_of_pos _ _ (Nat.pos_of_ne_zero hℓ0), WeightedVec.sub_toEuclidean,
      WithLp.ofLp_sub, linearMLMCLevelTerm_of_pos _ (Nat.pos_of_ne_zero hℓ0),
      Matrix.sub_mulVec, hsim hℓL _, hsim ((Nat.sub_le _ _).trans hℓL) _]

private noncomputable def toEuclideanMulVecCLM {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : (n → ℝ) →L[ℝ] EuclideanSpace ℝ m :=
  ((WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap.comp
    (Matrix.mulVecLin A)).toContinuousLinearMap

private lemma toEuclideanMulVecCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) : toEuclideanMulVecCLM A x = WithLp.toLp 2 (A *ᵥ x) := rfl

private noncomputable def mulVecCLM {m n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    (n → ℝ) →L[ℝ] (m → ℝ) :=
  (Matrix.mulVecLin A).toContinuousLinearMap

private lemma weightedVecVariance_linear_eq_trace {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Matrix (Fin m) (Fin m) ℝ)
    (F : Matrix (Fin m) (Fin n) ℝ) {X : Ω → Fin n → ℝ} (hX : MemLp X 2 μ) :
    weightedVecVariance W (fun ω ↦ F *ᵥ X ω) μ =
      ∫ ω, weightedVecNormSq W (F *ᵥ centeredRV X μ ω) ∂μ := by
  have hcomm : ∫ ω', F *ᵥ X ω' ∂μ = F *ᵥ ∫ ω', X ω' ∂μ :=
    (mulVecCLM F).integral_comp_comm (hX.integrable one_le_two)
  rw [weightedVecVariance_def]
  congr 1; funext ω
  rw [centeredRV_def, hcomm, centeredRV_def, Matrix.mulVec_sub]

/-- Variance decomposition of the MLMC estimator for linear simulators in `W`-weighted norm. -/
theorem weightedVecVariance_linearMLMCEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {nL : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Matrix (Fin nL) (Fin nL) ℝ} (hW : W.PosSemidef)
    (F : ℕ → Matrix (Fin nL) (Fin nL) ℝ) (L : ℕ) (M : ℕ → ℕ) (hM : ∀ ℓ ≤ L, 0 < M ℓ)
    {X_L : Ω → Fin nL → ℝ} (hX_L : MemLp X_L 2 μ) {X : ℕ → ℕ → Ω → Fin nL → ℝ}
    (hX_indep : (↑((Finset.range (L + 1)).sigma (fun ℓ ↦ Finset.range (M ℓ))) :
      Set (Σ _ : ℕ, ℕ)).Pairwise (fun p q ↦ IndepFun (X p.1 p.2) (X q.1 q.2) μ))
    (hX_ident : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_L μ μ) :
    weightedVecVariance W (linearMLMCEstimator F L M X) μ =
      (M 0 : ℝ)⁻¹ * ∫ ω, weightedVecNormSq W (F 0 *ᵥ centeredRV X_L μ ω) ∂μ +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1), (M ℓ : ℝ)⁻¹ *
          ∫ ω, weightedVecNormSq W ((F ℓ - F (ℓ - 1)) *ᵥ centeredRV X_L μ ω) ∂μ := by
  let V := CFC.sqrt W; have hV : V * Vᵀ = W := hW.sqrt_mul_transpose_sqrt
  have hX_mem : ∀ ℓ ≤ L, ∀ i < M ℓ, MemLp (X ℓ i) 2 μ := fun ℓ hℓ i hi ↦
    (hX_ident ℓ hℓ i hi).memLp_iff.mpr hX_L
  let T : ℕ → (Fin nL → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin nL) :=
    fun ℓ ↦ toEuclideanMulVecCLM (Vᵀ * linearMLMCLevelTerm F ℓ)
  let Y : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin nL) := fun ℓ i ω ↦ T ℓ (X ℓ i ω)
  let Vℓ : ℕ → ℝ := fun ℓ ↦ hilbertVariance (fun ω ↦ T ℓ (X_L ω)) μ
  have hT_apply : ∀ ℓ x, T ℓ x = WithLp.toLp 2 (Vᵀ *ᵥ (linearMLMCLevelTerm F ℓ *ᵥ x)) := by
    intro ℓ x; simp only [T, toEuclideanMulVecCLM_apply, Matrix.mulVec_mulVec]
  have hEst : (fun ω ↦ WithLp.toLp 2 (Vᵀ *ᵥ linearMLMCEstimator F L M X ω)) =
      hilbertRandomMLMCEstimator (L + 1) M Y := by
    funext ω; apply WithLp.ofLp_injective 2
    simp only [linearMLMCEstimator_def, hilbertRandomMLMCEstimator_apply, Y, hT_apply,
      Matrix.mulVec_sum, Matrix.mulVec_smul, WithLp.ofLp_sum, WithLp.ofLp_smul]
  have hEst_int : Integrable (linearMLMCEstimator F L M X) μ := by
    rw [show linearMLMCEstimator F L M X =
        ∑ p ∈ (Finset.range (L + 1)).sigma (fun ℓ ↦ Finset.range (M ℓ)),
          fun ω ↦ (M p.1 : ℝ)⁻¹ • (linearMLMCLevelTerm F p.1 *ᵥ X p.1 p.2 ω) by
      ext ω i; simp only [linearMLMCEstimator_def, Finset.sum_apply, Finset.sum_sigma,
        Pi.smul_apply, Finset.smul_sum]]
    refine integrable_finsetSum' _ fun p hp ↦ ?_
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
    exact (((mulVecCLM (linearMLMCLevelTerm F p.1)).comp_memLp'
      (hX_mem p.1 (Nat.lt_succ_iff.mp hp.1) p.2 hp.2)).integrable one_le_two).smul (M p.1 : ℝ)⁻¹
  have hY_var : ∀ ℓ ≤ L, ∀ i < M ℓ, hilbertVariance (Y ℓ i) μ = Vℓ ℓ := fun ℓ hℓ i hi ↦ by
    have hId := (hX_ident ℓ hℓ i hi).comp (T ℓ).continuous.measurable
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin nL) ↦
        ‖y - ∫ ω', T ℓ (X_L ω') ∂μ‖ ^ 2) := by fun_prop
    rw [hilbertVariance_apply, show ∫ ω', T ℓ (X ℓ i ω') ∂μ = ∫ ω', T ℓ (X_L ω') ∂μ from
      hId.integral_eq]
    exact (hId.comp hc.measurable).integral_eq
  rw [weightedVecVariance_eq_hilbertVariance hV hEst_int, hEst,
    hilbertVariance_hilbertRandomMLMCEstimator_succ_eq_split (Y := Y) (V := Vℓ) hM
      (fun ℓ hℓ i hi ↦ (T ℓ).comp_memLp' (hX_mem ℓ hℓ i hi))
      (fun p hp q hq hpq ↦ (hX_indep hp hq hpq).comp
        (T p.1).continuous.measurable (T q.1).continuous.measurable) hY_var]
  have hterm : ∀ ℓ : ℕ,
      Vℓ ℓ = ∫ ω, weightedVecNormSq W (linearMLMCLevelTerm F ℓ *ᵥ centeredRV X_L μ ω) ∂μ := by
    intro ℓ
    have hint_lvl : Integrable (fun ω ↦ linearMLMCLevelTerm F ℓ *ᵥ X_L ω) μ :=
      ((mulVecCLM (linearMLMCLevelTerm F ℓ)).comp_memLp' hX_L).integrable one_le_two
    have hVℓ : Vℓ ℓ = hilbertVariance
        (fun ω ↦ WithLp.toLp 2 (Vᵀ *ᵥ (linearMLMCLevelTerm F ℓ *ᵥ X_L ω))) μ := by
      simp only [Vℓ, hT_apply]
    rw [hVℓ, ← weightedVecVariance_eq_hilbertVariance hV hint_lvl,
      weightedVecVariance_linear_eq_trace W (linearMLMCLevelTerm F ℓ) hX_L]
  rw [hterm 0, linearMLMCLevelTerm_zero, div_eq_inv_mul]; congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_; rw [Finset.mem_Ico] at hℓ
  rw [hterm ℓ, linearMLMCLevelTerm_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), div_eq_inv_mul]

/-- Frobenius-norm form of `weightedVecVariance_linearMLMCEstimator_eq`. -/
theorem weightedVecVariance_linearMLMCEstimator_eq_frob {Ω : Type*} [MeasurableSpace Ω] {nL k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Matrix (Fin nL) (Fin nL) ℝ} (hW : W.PosSemidef)
    (F : ℕ → Matrix (Fin nL) (Fin nL) ℝ) (L : ℕ) (M : ℕ → ℕ) (hM : ∀ ℓ ≤ L, 0 < M ℓ)
    {X_L : Ω → Fin nL → ℝ} (hX_L : MemLp X_L 2 μ) {X : ℕ → ℕ → Ω → Fin nL → ℝ}
    (hX_indep : (↑((Finset.range (L + 1)).sigma (fun ℓ ↦ Finset.range (M ℓ))) :
      Set (Σ _ : ℕ, ℕ)).Pairwise (fun p q ↦ IndepFun (X p.1 p.2) (X q.1 q.2) μ))
    (hX_ident : ∀ ℓ ≤ L, ∀ i < M ℓ, IdentDistrib (X ℓ i) X_L μ μ)
    {G_half : Matrix (Fin nL) (Fin k) ℝ} (hG : G_half * G_halfᵀ = covarianceMatrix X_L μ) :
    weightedVecVariance W (linearMLMCEstimator F L M X) μ =
      (M 0 : ℝ)⁻¹ * weightedFrobeniusNormSq W (F 0 * G_half) +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1), (M ℓ : ℝ)⁻¹ *
          weightedFrobeniusNormSq W ((F ℓ - F (ℓ - 1)) * G_half) := by
  have hXdot : MemLp (centeredRV X_L μ) 2 μ := hX_L.sub (memLp_const _)
  rw [weightedVecVariance_linearMLMCEstimator_eq hW F L M hM hX_L hX_indep hX_ident,
    integral_weightedVecNormSq_mulVec_eq_weightedFrobeniusNormSq W (F 0) hXdot hG]
  congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by
    rw [integral_weightedVecNormSq_mulVec_eq_weightedFrobeniusNormSq W (F ℓ - F (ℓ - 1)) hXdot hG]

end LinearMLMCVariance

/-! ### Section 3.4 & Appendices D–E: Spectral Block Matrix and Galerkin Optimality -/

section TwoLevelMLMCAndGalerkin

/-- Normalized Hartley eigenvalues $\lambda_k = n^{-1}(\sqrt{n}(\check{\mathbf{H}}_c
\mathbf{a})_k)$ giving $\mathrm{Circ}(\mathbf{a}) = \mathbf{H}_n \mathbf{\Lambda}
\mathbf{H}_n^\top$. -/
noncomputable def symmCirculantHartleyEig {n : ℕ} (a : Fin n → ℝ) (k : Fin n) : ℝ :=
  (n : ℝ)⁻¹ * (Real.sqrt n * (Matrix.nodeCosMatrix n *ᵥ a) k)

theorem symmCirculantHartleyEig_def {n : ℕ} (a : Fin n → ℝ) (k : Fin n) :
    symmCirculantHartleyEig a k = (n : ℝ)⁻¹ * (Real.sqrt n * (Matrix.nodeCosMatrix n *ᵥ a) k) := rfl

/-- Cell-centered Hartley diagonalization of symmetric circulant matrices (Appendix D). -/
theorem circulant_eq_cellHartleyMatrix_mul_diagonal_eig {n : ℕ} [NeZero n] {a : Fin n → ℝ}
    (ha : (Matrix.circulant a).IsSymm) :
    Matrix.circulant a = Matrix.cellHartleyMatrix n *
      Matrix.diagonal (symmCirculantHartleyEig a) * (Matrix.cellHartleyMatrix n)ᵀ := by
  rw [Matrix.circulant_eq_cellHartleyMatrix_mul_diagonal_mul_transpose ha,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl

/-- Two-level spectral block matrix $\mathbf{M} = \mathbf{C}^\top \mathbf{\Lambda}_0 \mathbf{C}
\in \mathbb{R}^{2 n_0 \times 2 n_0}$. -/
noncomputable def twoLevelBlockMatrix (n₀ : ℕ) (lam₀ : Fin n₀ → ℝ) :
    Matrix (Fin (2 * n₀)) (Fin (2 * n₀)) ℝ :=
  (hartleyBlockCoupling n₀)ᵀ * Matrix.diagonal lam₀ * hartleyBlockCoupling n₀

theorem twoLevelBlockMatrix_def (n₀ : ℕ) (lam₀ : Fin n₀ → ℝ) : twoLevelBlockMatrix n₀ lam₀ =
    (hartleyBlockCoupling n₀)ᵀ * Matrix.diagonal lam₀ * hartleyBlockCoupling n₀ := rfl

/-- Spectral decomposition $\mathbf{P}(\mathbf{H}_0 \mathbf{\Lambda}_0 \mathbf{H}_0^\top)
\mathbf{R} = \mathbf{H}_1 \mathbf{M} \mathbf{H}_1^\top$. -/
theorem prolong_mul_hartley_diag_mul_restrict (n₀ : ℕ) (lam₀ : Fin n₀ → ℝ) :
    gridProlongation1D n₀ * (Matrix.cellHartleyMatrix n₀ * Matrix.diagonal lam₀ *
        (Matrix.cellHartleyMatrix n₀)ᵀ) * gridRestriction1D n₀ =
      Matrix.cellHartleyMatrix (2 * n₀) * twoLevelBlockMatrix n₀ lam₀ *
        (Matrix.cellHartleyMatrix (2 * n₀))ᵀ := by
  calc gridProlongation1D n₀ * (Matrix.cellHartleyMatrix n₀ * Matrix.diagonal lam₀ *
          (Matrix.cellHartleyMatrix n₀)ᵀ) * gridRestriction1D n₀
      = (gridProlongation1D n₀ * Matrix.cellHartleyMatrix n₀) * Matrix.diagonal lam₀ *
          ((Matrix.cellHartleyMatrix n₀)ᵀ * gridRestriction1D n₀) := by simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [prolong_mul_cellHartleyMatrix, transpose_cellHartleyMatrix_mul_restrict,
          twoLevelBlockMatrix_def]; simp only [Matrix.mul_assoc]

/-- Explicit $2 \times 2$ diagonal-block form of `twoLevelBlockMatrix`. -/
theorem twoLevelBlockMatrix_eq_fromBlocks (n₀ : ℕ) (lam₀ : Fin n₀ → ℝ) :
    Matrix.reindex (finTwoMulEquivSum n₀) (finTwoMulEquivSum n₀) (twoLevelBlockMatrix n₀ lam₀) =
      Matrix.fromBlocks (Matrix.diagonal fun k ↦ hartleyDampingCoeff n₀ k.1 ^ 2 * lam₀ k)
        (Matrix.diagonal fun k ↦
          -hartleyDampingCoeff n₀ k.1 * hartleyDampingCoeff n₀ (n₀ + k.1) * lam₀ k)
        (Matrix.diagonal fun k ↦
          -hartleyDampingCoeff n₀ k.1 * hartleyDampingCoeff n₀ (n₀ + k.1) * lam₀ k)
        (Matrix.diagonal fun k ↦ hartleyDampingCoeff n₀ (n₀ + k.1) ^ 2 * lam₀ k) := by
  rw [twoLevelBlockMatrix_def, hartleyBlockCoupling_def,
    rowDiagPair_transpose_mul_diagonal_mul_eq_fromBlocks]
  congr 1 <;> congr 1 <;> ext k <;> ring

/-- Generic two-level weighted-Frobenius variance reduction lemma for symmetric circulant models
sharing a spectral block matrix `M`. -/
theorem twoLevel_circulant_frob {n₀ k : ℕ} (hn₀ : 0 < n₀)
    {a₀ : Fin n₀ → ℝ} (ha₀ : (Matrix.circulant a₀).IsSymm)
    {a₁ : Fin (2 * n₀) → ℝ} (ha₁ : (Matrix.circulant a₁).IsSymm)
    (P : Matrix (Fin (2 * n₀)) (Fin n₀) ℝ) (R : Matrix (Fin n₀) (Fin (2 * n₀)) ℝ)
    (M : Matrix (Fin (2 * n₀)) (Fin (2 * n₀)) ℝ)
    (hPMR : P * (Matrix.cellHartleyMatrix n₀ * Matrix.diagonal (symmCirculantHartleyEig a₀) *
      (Matrix.cellHartleyMatrix n₀)ᵀ) * R =
        Matrix.cellHartleyMatrix (2 * n₀) * M * (Matrix.cellHartleyMatrix (2 * n₀))ᵀ)
    (G_half : Matrix (Fin (2 * n₀)) (Fin k) ℝ) (c₀ c₁ : ℝ) :
    let F₀ := P * Matrix.circulant a₀ * R; let F₁ := Matrix.circulant a₁
    let H₁ := Matrix.cellHartleyMatrix (2 * n₀)
    let Λ₁ := Matrix.diagonal (symmCirculantHartleyEig a₁)
    c₀ * weightedFrobeniusNormSq (uniformGramMatrix (2 * n₀)) (F₀ * G_half) +
        c₁ * weightedFrobeniusNormSq (uniformGramMatrix (2 * n₀)) ((F₁ - F₀) * G_half) =
      c₀ * weightedFrobeniusNormSq 1 (M * H₁ᵀ * G_half) +
        c₁ * weightedFrobeniusNormSq 1 ((Λ₁ - M) * H₁ᵀ * G_half) := by
  have : NeZero n₀ := ⟨hn₀.ne'⟩; have : NeZero (2 * n₀) := ⟨by omega⟩; dsimp only
  set H₁ := Matrix.cellHartleyMatrix (2 * n₀)
  set Λ₁ := Matrix.diagonal (symmCirculantHartleyEig a₁)
  have hQ₁ := cellHartleyMatrix_mul_uniformGramMatrix_mul_transpose (2 * n₀)
  have hQ₂ := cellHartleyMatrix_transpose_mul_uniformGramMatrix_mul (2 * n₀)
  have hV := uniformGramFactor_mul_transpose (2 * n₀)
  have hF₀ : P * Matrix.circulant a₀ * R = H₁ * M * H₁ᵀ := by
    rw [circulant_eq_cellHartleyMatrix_mul_diagonal_eig ha₀]; exact hPMR
  have hdiff : Matrix.circulant a₁ - P * Matrix.circulant a₀ * R = H₁ * (Λ₁ - M) * H₁ᵀ := by
    rw [hF₀, circulant_eq_cellHartleyMatrix_mul_diagonal_eig ha₁, ← Matrix.sub_mul,
      ← Matrix.mul_sub]
  rw [hdiff, hF₀]; simp only [Matrix.mul_assoc]
  rw [(weightedFrobeniusNormSq_orthog_proj hV hQ₁ hQ₂ (M * (H₁ᵀ * G_half))).2.2.2,
    (weightedFrobeniusNormSq_orthog_proj hV hQ₁ hQ₂ ((Λ₁ - M) * (H₁ᵀ * G_half))).2.2.2]

/-- Two-level weighted-Frobenius variance reduction for unfiltered symmetric circulant models. -/
theorem twoLevel_variance_circulant_frob {n₀ k : ℕ} (hn₀ : 0 < n₀)
    {a₀ : Fin n₀ → ℝ} (ha₀ : (Matrix.circulant a₀).IsSymm)
    {a₁ : Fin (2 * n₀) → ℝ} (ha₁ : (Matrix.circulant a₁).IsSymm)
    (G_half : Matrix (Fin (2 * n₀)) (Fin k) ℝ) (c₀ c₁ : ℝ) :
    let F₀ := gridProlongation1D n₀ * Matrix.circulant a₀ * gridRestriction1D n₀
    let F₁ := Matrix.circulant a₁; let H₁ := Matrix.cellHartleyMatrix (2 * n₀)
    let M := twoLevelBlockMatrix n₀ (symmCirculantHartleyEig a₀)
    let Λ₁ := Matrix.diagonal (symmCirculantHartleyEig a₁)
    c₀ * weightedFrobeniusNormSq (uniformGramMatrix (2 * n₀)) (F₀ * G_half) +
        c₁ * weightedFrobeniusNormSq (uniformGramMatrix (2 * n₀)) ((F₁ - F₀) * G_half) =
      c₀ * weightedFrobeniusNormSq 1 (M * H₁ᵀ * G_half) +
        c₁ * weightedFrobeniusNormSq 1 ((Λ₁ - M) * H₁ᵀ * G_half) :=
  twoLevel_circulant_frob hn₀ ha₀ ha₁ (gridProlongation1D n₀) (gridRestriction1D n₀)
    (twoLevelBlockMatrix n₀ (symmCirculantHartleyEig a₀))
    (prolong_mul_hartley_diag_mul_restrict n₀ (symmCirculantHartleyEig a₀)) G_half c₀ c₁

/-- Galerkin coarse-grid operator $\frac{1}{4} \mathbf{R} \tilde{\mathbf{F}}_1 \mathbf{P}$. -/
noncomputable def galerkinCoarseOp {n₀ n₁ : ℕ} (F₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (P : Matrix (Fin n₁) (Fin n₀) ℝ) (R : Matrix (Fin n₀) (Fin n₁) ℝ) :
    Matrix (Fin n₀) (Fin n₀) ℝ :=
  (1 / 4 : ℝ) • (R * F₁ * P)

theorem galerkinCoarseOp_def {n₀ n₁ : ℕ} (F₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (P : Matrix (Fin n₁) (Fin n₀) ℝ) (R : Matrix (Fin n₀) (Fin n₁) ℝ) :
    galerkinCoarseOp F₁ P R = (1 / 4 : ℝ) • (R * F₁ * P) := rfl

/-- Appendix E Pythagorean orthogonal decomposition for the Galerkin least-squares problem. -/
theorem galerkinOpt_pythagorean {n₀ n₁ : ℕ} (A₁ : Matrix (Fin n₁) (Fin n₁) ℝ)
    (A₀ : Matrix (Fin n₀) (Fin n₀) ℝ) {P : Matrix (Fin n₁) (Fin n₀) ℝ}
    {R : Matrix (Fin n₀) (Fin n₁) ℝ} {r : ℝ} (hR : R = Pᵀ)
    (hPP : Pᵀ * P = r • (1 : Matrix (Fin n₀) (Fin n₀) ℝ)) (hr : r ≠ 0) :
    let A₀Star := (r⁻¹ ^ 2) • (R * A₁ * P)
    weightedFrobeniusNormSq (uniformGramMatrix n₁) (A₁ - P * A₀ * R) =
      weightedFrobeniusNormSq (uniformGramMatrix n₁) (A₁ - P * A₀Star * R) +
        weightedFrobeniusNormSq (uniformGramMatrix n₁) (P * (A₀Star - A₀) * R) := by
  subst hR; dsimp only; set A₀Star := (r⁻¹ ^ 2) • (Pᵀ * A₁ * P)
  set E := A₁ - P * A₀Star * Pᵀ; set D := P * (A₀Star - A₀) * Pᵀ
  have hnormal : Pᵀ * E * P = 0 := by
    simp only [E, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]
    calc Pᵀ * A₁ * P - Pᵀ * P * A₀Star * Pᵀ * P
        = Pᵀ * A₁ * P - (Pᵀ * P) * A₀Star * (Pᵀ * P) := by simp only [Matrix.mul_assoc]
      _ = Pᵀ * A₁ * P - (r * r⁻¹ ^ 2 * r) • (Pᵀ * A₁ * P) := by
          rw [hPP]; simp only [A₀Star, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            Matrix.mul_one, smul_smul, Matrix.mul_assoc]; congr 2; ring
      _ = 0 := by rw [show r * r⁻¹ ^ 2 * r = 1 by field_simp [hr], one_smul, sub_self]
  have hc₁ : (Eᵀ * D).trace = 0 := by
    rw [show Eᵀ * D = (Eᵀ * P) * ((A₀Star - A₀) * Pᵀ) by simp only [D, Matrix.mul_assoc],
      Matrix.trace_mul_cycle, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ,
      show Pᵀ * Eᵀ * P = (Pᵀ * E * P)ᵀ by simp [Matrix.transpose_mul, Matrix.mul_assoc],
      hnormal, Matrix.transpose_zero, Matrix.mul_zero, Matrix.trace_zero]
  have hc₂ : (Dᵀ * E).trace = 0 := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hc₁]
  rw [show A₁ - P * A₀ * Pᵀ = E + D by simp only [E, D]; rw [Matrix.mul_sub, Matrix.sub_mul]; abel,
    uniformGramMatrix_def, weightedFrobeniusNormSq_smul_left, weightedFrobeniusNormSq_smul_left,
    weightedFrobeniusNormSq_smul_left, show weightedFrobeniusNormSq 1 (E + D) =
      weightedFrobeniusNormSq 1 E + weightedFrobeniusNormSq 1 D by
      simp only [weightedFrobeniusNormSq_def, Matrix.mul_one, Matrix.transpose_add, Matrix.add_mul,
        Matrix.mul_add, Matrix.trace_add, hc₁, hc₂, add_zero, zero_add], mul_add]

/-- Scaling identity `‖P * Δ * R‖_{F, I}^2 = r^2 ‖Δ‖_{F, I}^2` when `R = Pᵀ` and `Pᵀ P = r I`. -/
theorem weightedFrobeniusNormSq_prolong_mul_restrict {n₀ n₁ : ℕ}
    {P : Matrix (Fin n₁) (Fin n₀) ℝ} {R : Matrix (Fin n₀) (Fin n₁) ℝ} {r : ℝ}
    (hR : R = Pᵀ) (hPP : Pᵀ * P = r • (1 : Matrix (Fin n₀) (Fin n₀) ℝ))
    (Δ : Matrix (Fin n₀) (Fin n₀) ℝ) :
    weightedFrobeniusNormSq (1 : Matrix (Fin n₁) (Fin n₁) ℝ) (P * Δ * R) =
      r ^ 2 * weightedFrobeniusNormSq (1 : Matrix (Fin n₀) (Fin n₀) ℝ) Δ := by
  subst hR; rw [weightedFrobeniusNormSq_def, Matrix.mul_one]
  calc ((P * Δ * Pᵀ)ᵀ * (P * Δ * Pᵀ)).trace
      = ((P * Δᵀ) * (Pᵀ * P) * (Δ * Pᵀ)).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = r * ((Δ * Pᵀ) * (P * Δᵀ)).trace := by
          rw [hPP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
            Matrix.trace_mul_comm]
    _ = r * ((Δ * (Pᵀ * P)) * Δᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = r ^ 2 * weightedFrobeniusNormSq 1 Δ := by
        rw [hPP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
          Matrix.trace_mul_comm, weightedFrobeniusNormSq_def, Matrix.mul_one]; ring

/-- Global optimality and strict uniqueness of `(r⁻¹ ^ 2) • (R * A₁ * P)` for `R = Pᵀ` and
`Pᵀ * P = r • 1` (`r > 0`). -/
theorem galerkinOpt_isMin_and_unique {n₀ n₁ : ℕ} (hn₁ : 0 < n₁)
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₀ : Matrix (Fin n₀) (Fin n₀) ℝ)
    {P : Matrix (Fin n₁) (Fin n₀) ℝ} {R : Matrix (Fin n₀) (Fin n₁) ℝ} {r : ℝ}
    (hR : R = Pᵀ) (hPP : Pᵀ * P = r • (1 : Matrix (Fin n₀) (Fin n₀) ℝ)) (hr : 0 < r) :
    let A₀Star := (r⁻¹ ^ 2) • (R * A₁ * P)
    weightedFrobeniusNormSq (uniformGramMatrix n₁) (A₁ - P * A₀Star * R) ≤
        weightedFrobeniusNormSq (uniformGramMatrix n₁) (A₁ - P * A₀ * R) ∧
      (weightedFrobeniusNormSq (uniformGramMatrix n₁) (A₁ - P * A₀ * R) =
          weightedFrobeniusNormSq (uniformGramMatrix n₁) (A₁ - P * A₀Star * R) ↔ A₀ = A₀Star) := by
  dsimp only; let A₀Star := (r⁻¹ ^ 2) • (R * A₁ * P)
  have hpyth := galerkinOpt_pythagorean A₁ A₀ hR hPP hr.ne'; dsimp only at hpyth
  have hnonneg : 0 ≤ weightedFrobeniusNormSq (uniformGramMatrix n₁) (P * (A₀Star - A₀) * R) :=
    weightedFrobeniusNormSq_nonneg_of_posSemidef
      (by have : NeZero n₁ := ⟨hn₁.ne'⟩; exact (posDef_uniformGramMatrix n₁).posSemidef) _
  refine ⟨by linarith, fun heq ↦ ?_, fun h ↦ by subst h; simp⟩
  simp only [uniformGramMatrix_def, weightedFrobeniusNormSq_smul_left,
    weightedFrobeniusNormSq_prolong_mul_restrict hR hPP,
    weightedFrobeniusNormSq_one_eq_frobenius_norm_sq] at hpyth heq
  have hc : (0 : ℝ) < (n₁ : ℝ)⁻¹ * r ^ 2 :=
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn₁)) (sq_pos_of_pos hr)
  have h0 : (n₁ : ℝ)⁻¹ * r ^ 2 * ‖A₀Star - A₀‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp h0).resolve_left hc.ne')))).symm

/-- Appendix E specialization to `n₁, n₀ > 0` and `Pᵀ * W₁ * P = W₀`. -/
theorem galerkinOpt_gram_uniqueness {n₀ n₁ : ℕ} (hn₀ : 0 < n₀) (hn₁ : 0 < n₁)
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℝ) {P : Matrix (Fin n₁) (Fin n₀) ℝ}
    {R : Matrix (Fin n₀) (Fin n₁) ℝ} (hR : R = Pᵀ)
    (hPW : Pᵀ * uniformGramMatrix n₁ * P = uniformGramMatrix n₀) :
    let A₀Star := (((n₀ : ℝ) / (n₁ : ℝ)) ^ 2) • (R * A₁ * P)
    ∀ A₀ : Matrix (Fin n₀) (Fin n₀) ℝ,
      weightedFrobeniusNormSq (uniformGramMatrix n₁) (A₁ - P * A₀Star * R) ≤
          weightedFrobeniusNormSq (uniformGramMatrix n₁) (A₁ - P * A₀ * R) ∧
        (weightedFrobeniusNormSq (uniformGramMatrix n₁) (A₁ - P * A₀ * R) =
            weightedFrobeniusNormSq (uniformGramMatrix n₁) (A₁ - P * A₀Star * R) ↔
          A₀ = A₀Star) := by
  have hn₁R : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
  have hPP : Pᵀ * P = ((n₁ : ℝ) / (n₀ : ℝ)) • (1 : Matrix (Fin n₀) (Fin n₀) ℝ) := by
    have h1 := congrArg (fun M ↦ (n₁ : ℝ) • M) hPW
    rw [uniformGramMatrix_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ hn₁R, one_smul, uniformGramMatrix_def, smul_smul, ← div_eq_mul_inv] at h1
    exact h1
  dsimp only; intro A₀
  simpa only [show (((n₁ : ℝ) / (n₀ : ℝ))⁻¹) ^ 2 = ((n₀ : ℝ) / (n₁ : ℝ)) ^ 2 by rw [inv_div]] using
    galerkinOpt_isMin_and_unique hn₁ A₁ A₀ hR hPP
      (div_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₀))

/-- Two-level 1D specialization: `galerkinCoarseOp F₁ P R` is the unique global minimizer. -/
theorem galerkinCoarseOp_isMin_and_unique {n₀ : ℕ} (hn₀ : 0 < n₀)
    (F₁ : Matrix (Fin (2 * n₀)) (Fin (2 * n₀)) ℝ) (A₀ : Matrix (Fin n₀) (Fin n₀) ℝ) :
    let P := gridProlongation1D n₀; let R := gridRestriction1D n₀
    let F₀Star := galerkinCoarseOp F₁ P R
    weightedFrobeniusNormSq (uniformGramMatrix (2 * n₀)) (F₁ - P * F₀Star * R) ≤
        weightedFrobeniusNormSq (uniformGramMatrix (2 * n₀)) (F₁ - P * A₀ * R) ∧
      (weightedFrobeniusNormSq (uniformGramMatrix (2 * n₀)) (F₁ - P * A₀ * R) =
          weightedFrobeniusNormSq (uniformGramMatrix (2 * n₀)) (F₁ - P * F₀Star * R) ↔
        A₀ = F₀Star) := by
  have hPP : (gridProlongation1D n₀)ᵀ * gridProlongation1D n₀ =
      (2 : ℝ) • (1 : Matrix (Fin n₀) (Fin n₀) ℝ) := by
    rw [transpose_gridProlongation1D, gridRestriction1D_mul_gridProlongation1D]
  dsimp only; rw [galerkinCoarseOp_def, show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 by norm_num]
  exact galerkinOpt_isMin_and_unique (by omega) F₁ A₀ (transpose_gridProlongation1D n₀).symm hPP
    (by norm_num)

/-- Generic Hartley diagonalization of `galerkinCoarseOp` under `rowDiagPair` transfer relations. -/
theorem galerkin_diag_hartley_step (n₀ : ℕ) (P : Matrix (Fin (2 * n₀)) (Fin n₀) ℝ)
    (R : Matrix (Fin n₀) (Fin (2 * n₀)) ℝ) (d₁ d₂ : Fin n₀ → ℝ) (lam₁ : Fin (2 * n₀) → ℝ)
    (hR : R * Matrix.cellHartleyMatrix (2 * n₀) =
      (2 : ℝ) • (Matrix.cellHartleyMatrix n₀ * rowDiagPair n₀ d₁ d₂))
    (hP : (Matrix.cellHartleyMatrix (2 * n₀))ᵀ * P =
      (2 : ℝ) • ((rowDiagPair n₀ d₁ d₂)ᵀ * (Matrix.cellHartleyMatrix n₀)ᵀ)) :
    galerkinCoarseOp (Matrix.cellHartleyMatrix (2 * n₀) * Matrix.diagonal lam₁ *
        (Matrix.cellHartleyMatrix (2 * n₀))ᵀ) P R =
      Matrix.cellHartleyMatrix n₀ * Matrix.diagonal (fun k ↦
          d₁ k ^ 2 * lam₁ (lowerHalfIdx n₀ k) + d₂ k ^ 2 * lam₁ (upperHalfIdx n₀ k)) *
        (Matrix.cellHartleyMatrix n₀)ᵀ := by
  rw [galerkinCoarseOp_def, show R * (Matrix.cellHartleyMatrix (2 * n₀) * Matrix.diagonal lam₁ *
      (Matrix.cellHartleyMatrix (2 * n₀))ᵀ) * P = (R * Matrix.cellHartleyMatrix (2 * n₀)) *
      Matrix.diagonal lam₁ * ((Matrix.cellHartleyMatrix (2 * n₀))ᵀ * P) by
    simp only [Matrix.mul_assoc], hR, hP]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [show (1 / 4 : ℝ) * (2 * 2) = 1 by norm_num, one_smul]
  calc Matrix.cellHartleyMatrix n₀ * (rowDiagPair n₀ d₁ d₂ * (Matrix.diagonal lam₁ *
        ((rowDiagPair n₀ d₁ d₂)ᵀ * (Matrix.cellHartleyMatrix n₀)ᵀ)))
      = Matrix.cellHartleyMatrix n₀ * ((rowDiagPair n₀ d₁ d₂ * Matrix.diagonal lam₁ *
          (rowDiagPair n₀ d₁ d₂)ᵀ) * (Matrix.cellHartleyMatrix n₀)ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.cellHartleyMatrix n₀ * ((Matrix.diagonal fun k ↦
          d₁ k ^ 2 * lam₁ (lowerHalfIdx n₀ k) + d₂ k ^ 2 * lam₁ (upperHalfIdx n₀ k)) *
        (Matrix.cellHartleyMatrix n₀)ᵀ) := by rw [rowDiagPair_mul_diagonal_mul_transpose]
    _ = _ := rfl

/-- Generic block formulas for `(rowDiagPair)ᵀ * diag lam₀ * rowDiagPair` with Galerkin
eigenvalues `lam₀ k = d₁ k ^ 2 * lam₁ k + d₂ k ^ 2 * lam₁ (n₀ + k)`. -/
theorem rowDiagPair_galerkin_blocks (n₀ : ℕ) (d₁ d₂ : Fin n₀ → ℝ) (lam₁ : Fin (2 * n₀) → ℝ) :
    let lam₀ := fun k ↦ d₁ k ^ 2 * lam₁ ⟨k.1, by omega⟩ + d₂ k ^ 2 * lam₁ ⟨n₀ + k.1, by omega⟩
    let M := (rowDiagPair n₀ d₁ d₂)ᵀ * Matrix.diagonal lam₀ * rowDiagPair n₀ d₁ d₂
    M.submatrix (lowerHalfIdx n₀) (lowerHalfIdx n₀) = Matrix.diagonal (fun k ↦
        d₁ k ^ 4 * lam₁ ⟨k.1, by omega⟩ + d₁ k ^ 2 * d₂ k ^ 2 * lam₁ ⟨n₀ + k.1, by omega⟩) ∧
      M.submatrix (upperHalfIdx n₀) (upperHalfIdx n₀) = Matrix.diagonal (fun k ↦
        d₂ k ^ 4 * lam₁ ⟨n₀ + k.1, by omega⟩ + d₁ k ^ 2 * d₂ k ^ 2 * lam₁ ⟨k.1, by omega⟩) ∧
      M.submatrix (lowerHalfIdx n₀) (upperHalfIdx n₀) = Matrix.diagonal (fun k ↦
        d₁ k ^ 3 * d₂ k * lam₁ ⟨k.1, by omega⟩ + d₁ k * d₂ k ^ 3 * lam₁ ⟨n₀ + k.1, by omega⟩) := by
  have hl : ∀ i j, rowDiagPair n₀ d₁ d₂ j (lowerHalfIdx n₀ i) = if i = j then d₁ j else 0 :=
    fun i j ↦ by simp only [lowerHalfIdx_apply, rowDiagPair_apply_lower]
  have hu : ∀ i j, rowDiagPair n₀ d₁ d₂ j (upperHalfIdx n₀ i) = if i = j then d₂ j else 0 :=
    fun i j ↦ by simp only [upperHalfIdx_apply, rowDiagPair_apply_upper]
  refine ⟨by rw [rowDiagPair_submatrix_diagonal _ _ _ _ _ _ d₁ d₁ hl hl]; congr 1; ext k; ring,
    by rw [rowDiagPair_submatrix_diagonal _ _ _ _ _ _ d₂ d₂ hu hu]; congr 1; ext k; ring,
    by rw [rowDiagPair_submatrix_diagonal _ _ _ _ _ _ d₁ d₂ hl hu]; congr 1; ext k; ring⟩

/-- Galerkin coarse eigenvalues $\lambda_k^0 = c_k^2 \lambda_k^1 + c_{n_0+k}^2
\lambda_{n_0+k}^1$. -/
noncomputable def galerkinEigenvalues (n₀ : ℕ) (lam₁ : Fin (2 * n₀) → ℝ) : Fin n₀ → ℝ :=
  fun k ↦ hartleyDampingCoeff n₀ k.1 ^ 2 * lam₁ (lowerHalfIdx n₀ k) +
    hartleyDampingCoeff n₀ (n₀ + k.1) ^ 2 * lam₁ (upperHalfIdx n₀ k)

theorem galerkinEigenvalues_def (n₀ : ℕ) (lam₁ : Fin (2 * n₀) → ℝ) (k : Fin n₀) :
    galerkinEigenvalues n₀ lam₁ k = hartleyDampingCoeff n₀ k.1 ^ 2 * lam₁ ⟨k.1, by omega⟩ +
      hartleyDampingCoeff n₀ (n₀ + k.1) ^ 2 * lam₁ ⟨n₀ + k.1, by omega⟩ := rfl

/-- Hartley diagonalization of the Galerkin coarse-grid operator. -/
theorem galerkinCoarseOp_diag_hartley (n₀ : ℕ) (lam₁ : Fin (2 * n₀) → ℝ) :
    galerkinCoarseOp (Matrix.cellHartleyMatrix (2 * n₀) * Matrix.diagonal lam₁ *
        (Matrix.cellHartleyMatrix (2 * n₀))ᵀ) (gridProlongation1D n₀) (gridRestriction1D n₀) =
      Matrix.cellHartleyMatrix n₀ * Matrix.diagonal (galerkinEigenvalues n₀ lam₁) *
        (Matrix.cellHartleyMatrix n₀)ᵀ := by
  rw [galerkin_diag_hartley_step n₀ (gridProlongation1D n₀) (gridRestriction1D n₀)
    (fun k ↦ hartleyDampingCoeff n₀ k.1) (fun k ↦ -hartleyDampingCoeff n₀ (n₀ + k.1)) lam₁
    (restrict_mul_cellHartleyMatrix n₀) (transpose_cellHartleyMatrix_mul_prolong n₀)]
  congr 3; ext k; rw [galerkinEigenvalues_def, lowerHalfIdx_apply, upperHalfIdx_apply]; ring

/-- Galerkin blocks of `twoLevelBlockMatrix` expressed in terms of fine eigenvalues `lam₁`. -/
theorem twoLevelBlockMatrix_galerkin_blocks (n₀ : ℕ) (lam₁ : Fin (2 * n₀) → ℝ) :
    let lam₀ := galerkinEigenvalues n₀ lam₁; let M := twoLevelBlockMatrix n₀ lam₀
    M.submatrix (lowerHalfIdx n₀) (lowerHalfIdx n₀) = Matrix.diagonal (fun k ↦
        hartleyDampingCoeff n₀ k.1 ^ 4 * lam₁ ⟨k.1, by omega⟩ +
          hartleyDampingCoeff n₀ k.1 ^ 2 * hartleyDampingCoeff n₀ (n₀ + k.1) ^ 2 *
            lam₁ ⟨n₀ + k.1, by omega⟩) ∧
      M.submatrix (upperHalfIdx n₀) (upperHalfIdx n₀) = Matrix.diagonal (fun k ↦
        hartleyDampingCoeff n₀ (n₀ + k.1) ^ 4 * lam₁ ⟨n₀ + k.1, by omega⟩ +
          hartleyDampingCoeff n₀ k.1 ^ 2 * hartleyDampingCoeff n₀ (n₀ + k.1) ^ 2 *
            lam₁ ⟨k.1, by omega⟩) ∧
      M.submatrix (lowerHalfIdx n₀) (upperHalfIdx n₀) = Matrix.diagonal (fun k ↦
        -(hartleyDampingCoeff n₀ k.1 ^ 3 * hartleyDampingCoeff n₀ (n₀ + k.1)) *
            lam₁ ⟨k.1, by omega⟩ -
          hartleyDampingCoeff n₀ k.1 * hartleyDampingCoeff n₀ (n₀ + k.1) ^ 3 *
            lam₁ ⟨n₀ + k.1, by omega⟩) := by
  have h := rowDiagPair_galerkin_blocks n₀ (fun k ↦ hartleyDampingCoeff n₀ k.1)
    (fun k ↦ -hartleyDampingCoeff n₀ (n₀ + k.1)) lam₁
  dsimp only at h ⊢; rw [twoLevelBlockMatrix_def, hartleyBlockCoupling_def]
  have hlam : galerkinEigenvalues n₀ lam₁ = fun k ↦ hartleyDampingCoeff n₀ k.1 ^ 2 *
      lam₁ ⟨k.1, by omega⟩ + (-hartleyDampingCoeff n₀ (n₀ + k.1)) ^ 2 *
      lam₁ ⟨n₀ + k.1, by omega⟩ := by
    ext k; rw [galerkinEigenvalues_def, neg_sq]
  rw [hlam]; refine ⟨?_, ?_, ?_⟩
  · rw [h.1]; congr 1; ext k; ring
  · rw [h.2.1]; congr 1; ext k; ring
  · rw [h.2.2]; congr 1; ext k; ring

/-- Uniform bound `c_k^4 ≤ 1` for the diagonal Galerkin damping factors. -/
theorem hartleyDampingCoeff_pow_four_le_one (n₀ k : ℕ) : hartleyDampingCoeff n₀ k ^ 4 ≤ 1 := by
  have hc := abs_hartleyDampingCoeff_le_one n₀ k
  have hsq : hartleyDampingCoeff n₀ k ^ 2 ≤ 1 := by
    nlinarith [sq_abs (hartleyDampingCoeff n₀ k), abs_nonneg (hartleyDampingCoeff n₀ k)]
  nlinarith [sq_nonneg (hartleyDampingCoeff n₀ k)]

/-- Sharp bound $c_k^2 c_{n_0+k}^2 \le 1/4$ (and hence $< 1$) on the spurious diagonal damping
factors. -/
theorem hartleyDampingCoeff_sq_mul_add_le_quarter {n₀ : ℕ} (hn₀ : 0 < n₀) (k : ℕ) :
    hartleyDampingCoeff n₀ k ^ 2 * hartleyDampingCoeff n₀ (n₀ + k) ^ 2 ≤ (1 / 4 : ℝ) := by
  have := hartleyDampingCoeff_sq_add_add_sq hn₀ k
  nlinarith [sq_nonneg (hartleyDampingCoeff n₀ k ^ 2 - hartleyDampingCoeff n₀ (n₀ + k) ^ 2)]

/-- Strict bound $c_k^2 c_{n_0+k}^2 < 1$ on the spurious diagonal damping factors. -/
theorem hartleyDampingCoeff_sq_mul_add_lt_one {n₀ : ℕ} (hn₀ : 0 < n₀) (k : ℕ) :
    hartleyDampingCoeff n₀ k ^ 2 * hartleyDampingCoeff n₀ (n₀ + k) ^ 2 < 1 :=
  (hartleyDampingCoeff_sq_mul_add_le_quarter hn₀ k).trans_lt (by norm_num)

/-- Attainment of the maximum $1/4$ of $c_k^2 c_{n_0+k}^2$ at $k = n_0/2$ and $k = 3 n_0/2$
($n_1/4$ and $3 n_1/4$ for $n_1 = 2 n_0$) whenever $2 \mid n_0$. -/
theorem hartleyDampingCoeff_sq_mul_add_eq_quarter {n₀ : ℕ} (hn₀ : 0 < n₀) (h2 : 2 ∣ n₀) :
    hartleyDampingCoeff n₀ (n₀ / 2) ^ 2 * hartleyDampingCoeff n₀ (n₀ + n₀ / 2) ^ 2 = (1 / 4 : ℝ) ∧
      hartleyDampingCoeff n₀ (3 * n₀ / 2) ^ 2 * hartleyDampingCoeff n₀ (n₀ + 3 * n₀ / 2) ^ 2 =
        (1 / 4 : ℝ) := by
  rcases h2 with ⟨m, rfl⟩
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : hartleyDampingCoeff (2 * m) (2 * m / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [show 2 * m / 2 = m by omega, hartleyDampingCoeff_def,
      show (m : ℝ) * Real.pi / (2 * ((2 * m : ℕ) : ℝ)) = Real.pi / 4 by
        push_cast; field_simp [hm]; ring, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hc2 : hartleyDampingCoeff (2 * m) (3 * (2 * m) / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [show 3 * (2 * m) / 2 = 3 * m by omega, hartleyDampingCoeff_def,
      show ((3 * m : ℕ) : ℝ) * Real.pi / (2 * ((2 * m : ℕ) : ℝ)) = Real.pi - Real.pi / 4 by
        push_cast; field_simp [hm]; ring, Real.cos_pi_sub, Real.cos_pi_div_four, neg_sq, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hs1 := hartleyDampingCoeff_sq_add_add_sq hn₀ (2 * m / 2)
  have hs2 := hartleyDampingCoeff_sq_add_add_sq hn₀ (3 * (2 * m) / 2)
  rw [hc1] at hs1; rw [hc2] at hs2
  exact ⟨by rw [hc1]; linarith, by rw [hc2]; linarith⟩

private lemma poly_sq_cube_mul_one_sub_le (x : ℝ) : x ^ 3 * (1 - x) ≤ (27 / 256 : ℝ) := by
  have h := mul_nonneg (sq_nonneg (x - 3 / 4)) (by nlinarith [sq_nonneg (x + 1 / 4)] :
    0 ≤ x ^ 2 + x / 2 + 3 / 16)
  linarith

/-- Sharp analytic bound $|c_k^3 c_{n_0+k}| \le 3\sqrt{3}/16$ on the off-diagonal Galerkin
damping factor. -/
theorem abs_hartleyDampingCoeff_cube_mul_add_le {n₀ : ℕ} (hn₀ : 0 < n₀) (k : ℕ) :
    |hartleyDampingCoeff n₀ k ^ 3 * hartleyDampingCoeff n₀ (n₀ + k)| ≤ 3 * Real.sqrt 3 / 16 := by
  have hsum := hartleyDampingCoeff_sq_add_add_sq hn₀ k
  have hb : hartleyDampingCoeff n₀ (n₀ + k) ^ 2 = 1 - hartleyDampingCoeff n₀ k ^ 2 := by linarith
  have hsq : (hartleyDampingCoeff n₀ k ^ 3 * hartleyDampingCoeff n₀ (n₀ + k)) ^ 2 ≤
      (3 * Real.sqrt 3 / 16) ^ 2 := by
    rw [show (hartleyDampingCoeff n₀ k ^ 3 * hartleyDampingCoeff n₀ (n₀ + k)) ^ 2 =
        (hartleyDampingCoeff n₀ k ^ 2) ^ 3 * hartleyDampingCoeff n₀ (n₀ + k) ^ 2 by ring, hb,
      show (3 * Real.sqrt 3 / 16 : ℝ) ^ 2 = 27 / 256 by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    exact poly_sq_cube_mul_one_sub_le _
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

/-- Sharp analytic bound $|c_k c_{n_0+k}^3| \le 3\sqrt{3}/16$ on the conjugate off-diagonal
Galerkin damping factor. -/
theorem abs_hartleyDampingCoeff_mul_add_cube_le {n₀ : ℕ} (hn₀ : 0 < n₀) (k : ℕ) :
    |hartleyDampingCoeff n₀ k * hartleyDampingCoeff n₀ (n₀ + k) ^ 3| ≤ 3 * Real.sqrt 3 / 16 := by
  have hsum := hartleyDampingCoeff_sq_add_add_sq hn₀ k
  have ha : hartleyDampingCoeff n₀ k ^ 2 = 1 - hartleyDampingCoeff n₀ (n₀ + k) ^ 2 := by linarith
  have hsq : (hartleyDampingCoeff n₀ k * hartleyDampingCoeff n₀ (n₀ + k) ^ 3) ^ 2 ≤
      (3 * Real.sqrt 3 / 16) ^ 2 := by
    rw [show (hartleyDampingCoeff n₀ k * hartleyDampingCoeff n₀ (n₀ + k) ^ 3) ^ 2 =
        (hartleyDampingCoeff n₀ (n₀ + k) ^ 2) ^ 3 * hartleyDampingCoeff n₀ k ^ 2 by ring, ha,
      show (3 * Real.sqrt 3 / 16 : ℝ) ^ 2 = 27 / 256 by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
    exact poly_sq_cube_mul_one_sub_le _
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

/-- Exact attainment of the off-diagonal extremum $3\sqrt{3}/16$ at $k = n_0/3$ ($\theta = \pi/6$)
and $k = 5 n_0/3$ ($\theta = 5\pi/6$) when $3 \mid n_0$. -/
theorem abs_hartleyDampingCoeff_cube_mul_add_attain {n₀ : ℕ} (hn₀ : 0 < n₀) (h3 : 3 ∣ n₀) :
    -(hartleyDampingCoeff n₀ (n₀ / 3) ^ 3 * hartleyDampingCoeff n₀ (n₀ + n₀ / 3)) =
        3 * Real.sqrt 3 / 16 ∧
      |hartleyDampingCoeff n₀ (5 * n₀ / 3) ^ 3 * hartleyDampingCoeff n₀ (n₀ + 5 * n₀ / 3)| =
        3 * Real.sqrt 3 / 16 := by
  rcases h3 with ⟨m, rfl⟩
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : hartleyDampingCoeff (3 * m) (3 * m / 3) = Real.sqrt 3 / 2 := by
    rw [show 3 * m / 3 = m by omega, hartleyDampingCoeff_def,
      show (m : ℝ) * Real.pi / (2 * ((3 * m : ℕ) : ℝ)) = Real.pi / 6 by
        push_cast; field_simp [hm]; ring, Real.cos_pi_div_six]
  have hs1 : hartleyDampingCoeff (3 * m) (3 * m + 3 * m / 3) = -(1 / 2 : ℝ) := by
    rw [show 3 * m / 3 = m by omega, hartleyDampingCoeff_add_self hn₀,
      show (m : ℝ) * Real.pi / (2 * ((3 * m : ℕ) : ℝ)) = Real.pi / 6 by
        push_cast; field_simp [hm]; ring, Real.sin_pi_div_six]
  have h5 : hartleyDampingCoeff (3 * m) (5 * (3 * m) / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 5 * (3 * m) / 3 = 5 * m by omega, hartleyDampingCoeff_def,
      show ((5 * m : ℕ) : ℝ) * Real.pi / (2 * ((3 * m : ℕ) : ℝ)) = Real.pi - Real.pi / 6 by
        push_cast; field_simp [hm]; ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hs5 : hartleyDampingCoeff (3 * m) (3 * m + 5 * (3 * m) / 3) = -(1 / 2 : ℝ) := by
    rw [show 5 * (3 * m) / 3 = 5 * m by omega, hartleyDampingCoeff_add_self hn₀,
      show ((5 * m : ℕ) : ℝ) * Real.pi / (2 * ((3 * m : ℕ) : ℝ)) = Real.pi - Real.pi / 6 by
        push_cast; field_simp [hm]; ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  refine ⟨?_, ?_⟩
  · rw [h1, hs1]
    calc -((Real.sqrt 3 / 2) ^ 3 * -(1 / 2)) = (Real.sqrt 3 ^ 2) * Real.sqrt 3 / 16 := by ring
      _ = 3 * Real.sqrt 3 / 16 := by rw [Real.sq_sqrt (by norm_num)]
  · rw [h5, hs5]
    have heq : (-(Real.sqrt 3 / 2)) ^ 3 * -(1 / 2 : ℝ) = 3 * Real.sqrt 3 / 16 := by
      calc (-(Real.sqrt 3 / 2)) ^ 3 * -(1 / 2 : ℝ) = (Real.sqrt 3 ^ 2) * Real.sqrt 3 / 16 := by
            ring
        _ = 3 * Real.sqrt 3 / 16 := by rw [Real.sq_sqrt (by norm_num)]
    rw [heq, abs_of_nonneg (by positivity)]

/-- Exact attainment of the conjugate off-diagonal extremum $3\sqrt{3}/16$ at $k = 2 n_0/3$
($\theta = \pi/3$) and $k = 4 n_0/3$ ($\theta = 2\pi/3$) when $3 \mid n_0$. -/
theorem abs_hartleyDampingCoeff_mul_add_cube_attain {n₀ : ℕ} (hn₀ : 0 < n₀) (h3 : 3 ∣ n₀) :
    -(hartleyDampingCoeff n₀ (2 * n₀ / 3) * hartleyDampingCoeff n₀ (n₀ + 2 * n₀ / 3) ^ 3) =
        3 * Real.sqrt 3 / 16 ∧
      |hartleyDampingCoeff n₀ (4 * n₀ / 3) * hartleyDampingCoeff n₀ (n₀ + 4 * n₀ / 3) ^ 3| =
        3 * Real.sqrt 3 / 16 := by
  rcases h3 with ⟨m, rfl⟩
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : hartleyDampingCoeff (3 * m) (2 * (3 * m) / 3) = 1 / 2 := by
    rw [show 2 * (3 * m) / 3 = 2 * m by omega, hartleyDampingCoeff_def,
      show ((2 * m : ℕ) : ℝ) * Real.pi / (2 * ((3 * m : ℕ) : ℝ)) = Real.pi / 3 by
        push_cast; field_simp [hm], Real.cos_pi_div_three]
  have hs2 : hartleyDampingCoeff (3 * m) (3 * m + 2 * (3 * m) / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 2 * (3 * m) / 3 = 2 * m by omega, hartleyDampingCoeff_add_self hn₀,
      show ((2 * m : ℕ) : ℝ) * Real.pi / (2 * ((3 * m : ℕ) : ℝ)) = Real.pi / 3 by
        push_cast; field_simp [hm], Real.sin_pi_div_three]
  have h4 : hartleyDampingCoeff (3 * m) (4 * (3 * m) / 3) = -(1 / 2 : ℝ) := by
    rw [show 4 * (3 * m) / 3 = 4 * m by omega, hartleyDampingCoeff_def,
      show ((4 * m : ℕ) : ℝ) * Real.pi / (2 * ((3 * m : ℕ) : ℝ)) = Real.pi - Real.pi / 3 by
        push_cast; field_simp [hm]; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs4 : hartleyDampingCoeff (3 * m) (3 * m + 4 * (3 * m) / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * (3 * m) / 3 = 4 * m by omega, hartleyDampingCoeff_add_self hn₀,
      show ((4 * m : ℕ) : ℝ) * Real.pi / (2 * ((3 * m : ℕ) : ℝ)) = Real.pi - Real.pi / 3 by
        push_cast; field_simp [hm]; ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  refine ⟨?_, ?_⟩
  · rw [h2, hs2]
    calc -((1 / 2) * (-(Real.sqrt 3 / 2)) ^ 3) = (Real.sqrt 3 ^ 2) * Real.sqrt 3 / 16 := by ring
      _ = 3 * Real.sqrt 3 / 16 := by rw [Real.sq_sqrt (by norm_num)]
  · rw [h4, hs4]
    have heq : -(1 / 2 : ℝ) * (-(Real.sqrt 3 / 2)) ^ 3 = 3 * Real.sqrt 3 / 16 := by
      calc -(1 / 2 : ℝ) * (-(Real.sqrt 3 / 2)) ^ 3 = (Real.sqrt 3 ^ 2) * Real.sqrt 3 / 16 := by
            ring
        _ = 3 * Real.sqrt 3 / 16 := by rw [Real.sq_sqrt (by norm_num)]
    rw [heq, abs_of_nonneg (by positivity)]

end TwoLevelMLMCAndGalerkin

end Papers.arxiv_2311_06069
