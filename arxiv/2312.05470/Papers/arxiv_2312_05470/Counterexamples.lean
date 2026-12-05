/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Taihei Oki, Shinsaku Sakaue,
   "Rate Constant Matrix Contraction Method for Stiff Master Equations with Detailed Balance",
   arXiv:2312.05470, https://arxiv.org/abs/2312.05470, DOI: https://doi.org/10.1137/24m1668639.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GershgorinRadius
public import PaperLib.Analysis.Matrix.LogDetSubmodular
public import Papers.arxiv_2312_05470.ContractionMatrix
public import Papers.arxiv_2312_05470.OptimalTime
public import Papers.arxiv_2312_05470.OptimalTimeOptimality
public import Papers.arxiv_2312_05470.RateConstantMatrix
public import Papers.arxiv_2312_05470.WeightedNorms
public import Papers.arxiv_2312_05470.WeightedSpace
public import Papers.arxiv_2312_05470.WeightedSpectrum

/-!
# Verified Source Discrepancy Witnesses and Counterexamples

Constructs self-contained counterexamples on genuine `Fin 2` and `Fin 3` rate constant matrices
and positive parameters (`a = 1`, `b = 4`), demonstrating that each hypothesis or sign repair for
`arXiv:2312.05470` (`main.tex` and `supplement.tex`) is mathematically necessary while satisfying
all remaining standing hypotheses of the paper.

## Main declarations

* **Off-diagonal infinity norm and `Fin 2` carrier**: `offDiagInfNorm`, `twoStateWeight`,
  `twoStateRateMatrix`, `isRateConstantMatrix_twoStateRateMatrix`,
  `graphLaplacian_twoStateRateMatrix_eq`.
* **Statement-discrepancy counterexamples**: `counterexample_loewner_inv_without_posDef`,
  `counterexample_laplacian_quadratic_signs`, `piOpNorm_commutator_smul`,
  `counterexample_commutator_unnormalized_eigenvector`, `counterexample_vu_bound_zero_eigenvalue`,
  `counterexample_gershgorin_inv_missing_neg`, `counterexample_original_rcmc_sigma_sign`,
  `counterexample_original_rcmc_diag_scaling_ratio`, `counterexample_original_rcmc_diag_omega_pi`,
  `counterexample_laplacian_logdet_not_submodular`,
  `counterexample_optimal_time_second_deriv_missing_sq`.

## Source correspondence & repairs

Witnesses the verified statement discrepancies across `arXiv:2312.05470`
(`arXiv:2312.05470`): (1) `supplement.tex:56` (,
`IsPiPosDef π A` in Loewner inversion); (2) `main.tex:1067, 1071`
(, edge-difference quadratic signs); (3) `main.tex:669, 1087`
(`offDiagInfNorm` and `piNorm π u = 1` in );
(4) `main.tex:679, 685, 855` (, , `|λ| = 0`);
(5) `main.tex:1223` (, minus signs in `ρ̂(K_{SS}⁻¹)`);
(6) `supplement.tex:182, 212, 217` (, `σ^(k)` sign, `s_i / s_j`);
(7) `supplement.tex:352` (, missing inverse on `V_{TT}`);
(8) `supplement.tex:596` (, `ln det L_{SS}` on singular `L`);
(9) `supplement.tex:574-575` (, `λ̇*(t*)²` in `f̈(t*)`).
-/

public section
noncomputable section
open scoped Matrix
namespace Papers.arxiv_2312_05470

/-! ### 1. Off-Diagonal Infinity Norm and Canonical `Fin 2` Reversible Rate Matrix -/

/-- Maximum absolute off-diagonal entry `‖A‖_{∞,off} = max_{i ≠ j} |A_{ij}|` (`0` if empty). -/
def offDiagInfNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  ((Finset.univ.offDiag.sup fun p : ι × ι ↦ ‖A p.1 p.2‖₊ : NNReal) : ℝ)
theorem offDiagInfNorm_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    offDiagInfNorm A = ((Finset.univ.offDiag.sup fun p : ι × ι ↦ ‖A p.1 p.2‖₊ : NNReal) : ℝ) := by
  rfl
/-- `offDiagInfNorm A` is always nonnegative. -/
theorem offDiagInfNorm_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    0 ≤ offDiagInfNorm A := NNReal.coe_nonneg _
/-- Every off-diagonal entry `A i j` (`i ≠ j`) has `|A i j| ≤ offDiagInfNorm A`. -/
theorem abs_le_offDiagInfNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {i j : ι} (hij : i ≠ j) : |A i j| ≤ offDiagInfNorm A := by
  rw [offDiagInfNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun p : ι × ι ↦ ‖A p.1 p.2‖₊) (b := (i, j))
    (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
/-- Least-upper-bound characterization of `offDiagInfNorm` for `0 ≤ C`. -/
theorem offDiagInfNorm_le_iff {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {C : ℝ} (hC : 0 ≤ C) :
    offDiagInfNorm A ≤ C ↔ ∀ i j : ι, i ≠ j → |A i j| ≤ C := by
  refine ⟨fun h i j hij ↦ (abs_le_offDiagInfNorm A hij).trans h, fun h ↦ ?_⟩
  rw [offDiagInfNorm_def, ← NNReal.coe_mk C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro p hp; rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  exact h p.1 p.2 (Finset.mem_offDiag.mp hp).2.2

/-- Uniform stationary distribution `![1 / 2, 1 / 2]` on `Fin 2`. -/
def twoStateWeight : Fin 2 → ℝ := ![1 / 2, 1 / 2]
theorem twoStateWeight_def : twoStateWeight = ![1 / 2, 1 / 2] := by rfl
@[simp, grind =] theorem twoStateWeight_apply (i : Fin 2) : twoStateWeight i = (1 / 2 : ℝ) := by
  fin_cases i <;> rfl

/-- Canonical symmetric 2-state rate constant matrix `![![-1, 1], ![1, -1]]` on `Fin 2`. -/
def twoStateRateMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![1, -1]]
theorem twoStateRateMatrix_def : twoStateRateMatrix = Matrix.of ![![-1, 1], ![1, -1]] := by rfl
@[simp, grind =] theorem twoStateRateMatrix_apply (i j : Fin 2) :
    twoStateRateMatrix i j = ![![-1, 1], ![1, -1]] i j := by rfl

/-- `twoStateRateMatrix` is a rate constant matrix with stationary weight `twoStateWeight`. -/
theorem isRateConstantMatrix_twoStateRateMatrix :
    IsRateConstantMatrix twoStateRateMatrix twoStateWeight := by
  rw [isRateConstantMatrix_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_,
    fun j ↦ by fin_cases j <;> simp [Fin.sum_univ_two], fun _ ↦ by simp, by simp,
    (isPiSelfAdjoint_def _ _).mpr fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp

/-- The weighted graph Laplacian `L = -K Π` of `twoStateRateMatrix` and `twoStateWeight` coincides
with `Matrix.laplacianSubmodObstructionMatrix`. -/
theorem graphLaplacian_twoStateRateMatrix_eq :
    graphLaplacian twoStateRateMatrix twoStateWeight = Matrix.laplacianSubmodObstructionMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-! ### 2. Loewner Inversion Without Positive Definiteness (`supplement.tex:56`) -/

/-- Nonsingular `π`-self-adjoint matrices `A = diag(-1, 1)` and `B = diag(1, 1)` under
`π = ![1 / 2, 1 / 2]` satisfy `A ⪯_π B` yet `¬ (B⁻¹ ⪯_π A⁻¹)`, showing that `IsPiPosDef π A` cannot
be omitted from Loewner inversion antitonicity. -/
theorem counterexample_loewner_inv_without_posDef :
    let π := twoStateWeight; let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ IsUnit A ∧ IsUnit B ∧
      IsPiSelfAdjoint π A ∧ IsPiSelfAdjoint π B ∧ piLoewnerLe π A B ∧ ¬ piLoewnerLe π B⁻¹ A⁻¹ := by
  dsimp only
  set π := twoStateWeight; set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  have hK := isRateConstantMatrix_twoStateRateMatrix
  have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num)
  have hB_one : B = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hAB : piLoewnerLe π A B := by
    rw [piLoewnerLe_iff_piWhitenMat_le hK.pi_pos, piWhitenMat_diagonal hK.pi_pos,
      piWhitenMat_diagonal hK.pi_pos, Matrix.le_iff,
      show B - A = Matrix.diagonal ![2, 0] from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]; norm_num]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA_inv : A⁻¹ = A :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [A])
  have hnot : ¬ piLoewnerLe π B⁻¹ A⁻¹ := fun hle ↦ by
    rw [hB_one, inv_one, hA_inv, piLoewnerLe_def] at hle
    have hq := hle.piInner_nonneg ![1, 0]
    have hAv : (A - 1) *ᵥ ![1, 0] = ![-2, 0] := by
      ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    rw [hAv] at hq
    simp only [piInner_def, Fin.sum_univ_two, π, twoStateWeight_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hq; norm_num at hq
  exact ⟨hK.pi_pos, hK.pi_sum_eq_one, hA_unit, hB_one ▸ isUnit_one,
    IsPiSelfAdjoint.diagonal π _, IsPiSelfAdjoint.diagonal π _, hAB, hnot⟩

/-! ### 3. Graph Laplacian Quadratic Form Sign Discrepancies (`main.tex:1067, 1071`) -/

/-- On `K = twoStateRateMatrix`, `π = twoStateWeight`, `L = graphLaplacian K π`, and `a = ![1, 0]`,
`aᵀ L a = 1 / 2` while `(1 / 2) ∑_{i ≠ j} L_{ij} (a_i - a_j)^2 = -1 / 2`, and `⟨a, K a⟩_π = -2`
while `-(1 / 2) ∑_{i ≠ j} L_{ij} (a_i / π_i - a_j / π_j)^2 = 2`. -/
theorem counterexample_laplacian_quadratic_signs :
    let K := twoStateRateMatrix; let π := twoStateWeight
    let L := graphLaplacian K π; let a : Fin 2 → ℝ := ![1, 0]
    IsRateConstantMatrix K π ∧ a ⬝ᵥ (L *ᵥ a) = 1 / 2 ∧
      (1 / 2 : ℝ) * (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, L i j * (a i - a j) ^ 2) = -1 / 2 ∧
      a ⬝ᵥ (L *ᵥ a) ≠
        (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, L i j * (a i - a j) ^ 2 ∧
      piInner π a (K *ᵥ a) = -2 ∧
      -(1 / 2 : ℝ) * (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
          L i j * (a i / π i - a j / π j) ^ 2) = 2 ∧
      piInner π a (K *ᵥ a) ≠ -(1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
          L i j * (a i / π i - a j / π j) ^ 2 := by
  dsimp only
  set K := twoStateRateMatrix; set π := twoStateWeight
  set L := graphLaplacian K π; set a : Fin 2 → ℝ := ![1, 0]
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hLa : a ⬝ᵥ (L *ᵥ a) = 1 / 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, L, K, π, graphLaplacian_apply,
      twoStateRateMatrix_apply, twoStateWeight_apply, a, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hL_lit :
      (1 / 2 : ℝ) * (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, L i j * (a i - a j) ^ 2) = -1 / 2 := by
    rw [Fin.sum_univ_two, he0, he1, Finset.sum_singleton, Finset.sum_singleton]
    simp only [L, K, π, graphLaplacian_apply, twoStateRateMatrix_apply, twoStateWeight_apply, a,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hKa : piInner π a (K *ᵥ a) = -2 := by
    simp only [piInner_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, K, π,
      twoStateRateMatrix_apply, twoStateWeight_apply, a, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hK_lit : -(1 / 2 : ℝ) * (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i,
      L i j * (a i / π i - a j / π j) ^ 2) = 2 := by
    rw [Fin.sum_univ_two, he0, he1, Finset.sum_singleton, Finset.sum_singleton]
    simp only [L, K, π, graphLaplacian_apply, twoStateRateMatrix_apply, twoStateWeight_apply, a,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  exact ⟨isRateConstantMatrix_twoStateRateMatrix, hLa, hL_lit, by linarith,
    hKa, hK_lit, by linarith⟩

/-! ### 4. Unnormalized Eigenvector in Commutator Operator-Norm Bound (`main.tex:1087`) -/

/-- Scaling `u` by `c : ℝ` scales `‖K diag(u / π) - diag(u / π) K‖_π` linearly by `|c|`. -/
theorem piOpNorm_commutator_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (K : Matrix ι ι ℝ) (u : ι → ℝ) (c : ℝ) :
    piOpNorm π π (K * Matrix.diagonal ((c • u) / π) - Matrix.diagonal ((c • u) / π) * K) =
      |c| * piOpNorm π π (K * Matrix.diagonal (u / π) - Matrix.diagonal (u / π) * K) := by
  have hdiv : (c • u) / π = c • (u / π) := by
    ext i; simp only [Pi.div_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  have hdiag : Matrix.diagonal (c • (u / π)) = c • Matrix.diagonal (u / π) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiv, hdiag, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, piOpNorm_smul hπ hπ]

/-- For `K = twoStateRateMatrix`, `π = twoStateWeight`, and unnormalized eigenpair
`(λ = -2, u = ![2, -2])` (`piNorm π u = 4`), `Δ = K diag(u / π) - diag(u / π) K` satisfies
`piOpNorm π π Δ = 8 > √8 = √(2 |-2| ‖Π⁻¹ K‖_{∞,off})`, showing that `piNorm π u = 1` is required. -/
theorem counterexample_commutator_unnormalized_eigenvector :
    let K := twoStateRateMatrix; let π := twoStateWeight; let u : Fin 2 → ℝ := ![2, -2]
    let Δ : Matrix (Fin 2) (Fin 2) ℝ := K * Matrix.diagonal (u / π) - Matrix.diagonal (u / π) * K
    IsRateConstantMatrix K π ∧ u ≠ 0 ∧ K *ᵥ u = (-2 : ℝ) • u ∧ piNorm π u = 4 ∧
      offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) = 2 ∧ piOpNorm π π Δ = 8 ∧
      Real.sqrt (2 * |(-2 : ℝ)| * offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K)) < piOpNorm π π Δ ∧
      ¬ (piOpNorm π π Δ ≤
          Real.sqrt (2 * |(-2 : ℝ)| * offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K))) := by
  dsimp only
  set K := twoStateRateMatrix; set π := twoStateWeight; set u : Fin 2 → ℝ := ![2, -2]
  set Δ : Matrix (Fin 2) (Fin 2) ℝ := K * Matrix.diagonal (u / π) - Matrix.diagonal (u / π) * K
  have hK := isRateConstantMatrix_twoStateRateMatrix
  have hu_ne : u ≠ 0 := fun h0 ↦ by have h := congrFun h0 0; norm_num [u] at h
  have heig : K *ᵥ u = (-2 : ℝ) • u := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, K, u] <;> norm_num
  have hu_norm : piNorm π u = 4 := by
    rw [piNorm_def]; simp only [piInner_def, Fin.sum_univ_two, π, twoStateWeight_apply, u,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (2 * 2 / (1 / 2) + -2 * -2 / (1 / 2) : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hPi_inv : (Matrix.diagonal π)⁻¹ = Matrix.diagonal ![2, 2] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [π])
  have hoff : offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) = 2 := by
    refine le_antisymm ((offDiagInfNorm_le_iff (by norm_num)).mpr fun i j hij ↦ ?_) ?_
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (rw [hPi_inv]; simp [K])
    · have hle := abs_le_offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K) (by decide : (0 : Fin 2) ≠ 1)
      have h01 : ((Matrix.diagonal π)⁻¹ * K) 0 1 = 2 := by rw [hPi_inv]; simp [K]
      rwa [h01, abs_of_nonneg (by norm_num)] at hle
  have hΔ_sq : piAdjoint π π Δ * Δ = (64 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Δ, K, π, u, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hΔ_norm : piOpNorm π π Δ = 8 := by
    rw [piOpNorm_eq_sqrt_perronRoot_piAdjoint_mul_self hK.pi_pos hK.pi_pos Δ, hΔ_sq,
      ← piOpNorm_eq_perronRoot_of_isPiSelfAdjoint hK.pi_pos ((IsPiSelfAdjoint.one π).smul 64),
      piOpNorm_smul hK.pi_pos hK.pi_pos, piOpNorm_one hK.pi_pos, abs_of_nonneg (by norm_num),
      mul_one, show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt :
      Real.sqrt (2 * |(-2 : ℝ)| * offDiagInfNorm ((Matrix.diagonal π)⁻¹ * K)) < piOpNorm π π Δ := by
    rw [hoff, hΔ_norm, show 2 * |(-2 : ℝ)| * 2 = 8 by norm_num,
      show (8 : ℝ) = Real.sqrt (8 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hK, hu_ne, heig, hu_norm, hoff, hΔ_norm, hlt, not_le.mpr hlt⟩

/-! ### 5. Stationary Eigenvalue `λ = 0` in `‖V u‖_π ≤ ρ(D) / |λ|` (`main.tex:679, 685, 855`) -/

/-- For `K = twoStateRateMatrix`, `π = twoStateWeight`, and `S = {0}`, `(0, π)` is a `π`-unit
eigenpair (`K *ᵥ π = 0 • π`, `piNorm π π = 1`) with nonsingular `K_{SS}` and `D.perronRoot = 0`,
giving `|λ| = 0` and `D.perronRoot / |0| = 0 < 1 = piNorm π (V *ᵥ π)` whenever `V *ᵥ π = π`. -/
theorem counterexample_vu_bound_zero_eigenvalue :
    let K := twoStateRateMatrix; let π := twoStateWeight
    let S : Finset (Fin 2) := {0}; let D := schurComplement K S
    IsRateConstantMatrix K π ∧
      IsUnit (K.submatrix (Subtype.val : S → Fin 2) (Subtype.val : S → Fin 2)) ∧
      K *ᵥ π = (0 : ℝ) • π ∧ piNorm π π = 1 ∧ (0 : ℝ) < piNorm π π ∧
      D.perronRoot = 0 ∧ D.perronRoot / |(0 : ℝ)| = 0 ∧ D.perronRoot / |(0 : ℝ)| < piNorm π π ∧
      (∀ V : Matrix (Fin 2) (Fin 2) ℝ, V *ᵥ π = π →
        ¬ (piNorm π (V *ᵥ π) ≤ D.perronRoot / |(0 : ℝ)|)) := by
  dsimp only
  set K := twoStateRateMatrix; set π := twoStateWeight
  set S : Finset (Fin 2) := {0}; set D := schurComplement K S
  have hK := isRateConstantMatrix_twoStateRateMatrix
  let i0 : S := ⟨0, Finset.mem_singleton_self 0⟩
  have huniqS (x : S) : x = i0 := Subtype.ext (Finset.mem_singleton.mp x.2)
  have hKss_eq : K.submatrix (Subtype.val : S → Fin 2) (Subtype.val : S → Fin 2) = -1 := by
    ext x y; rw [huniqS x, huniqS y]; simp [K, i0]
  have hu : IsUnit (K.submatrix (Subtype.val : S → Fin 2) (Subtype.val : S → Fin 2)) :=
    hKss_eq ▸ isUnit_one.neg
  let j1 : (Sᶜ : Finset (Fin 2)) := ⟨1, by decide⟩; let _ : Nonempty (Sᶜ : Finset (Fin 2)) := ⟨j1⟩
  have huniqT (x : (Sᶜ : Finset (Fin 2))) : x = j1 := by
    rcases x with ⟨x, hx⟩; fin_cases x
    · exact False.elim ((Finset.mem_compl.mp hx) (Finset.mem_singleton_self 0))
    · rfl
  have hD_zero : D = 0 := by
    ext x y; rw [huniqT x, huniqT y, Matrix.zero_apply]
    have hcol := (hK.schurComplement_isRateConstantMatrix S hu).colSum_eq_zero j1
    rwa [Finset.sum_eq_single j1 (fun b _ hb ↦ absurd (huniqT b) hb)
      (fun h ↦ False.elim (h (Finset.mem_univ j1)))] at hcol
  have hD_rho : D.perronRoot = 0 := by
    rw [hD_zero]; exact le_antisymm
      ((0 : Matrix _ _ ℝ).perronRoot_le_gershgorinSpectralBound.trans_eq
        Matrix.gershgorinSpectralBound_zero) (Matrix.perronRoot_nonneg _)
  have heig : K *ᵥ π = (0 : ℝ) • π := by rw [hK.mulVec_pi_eq_zero, zero_smul]
  have hnorm : piNorm π π = 1 := hK.piNorm_pi_eq_one
  refine ⟨hK, hu, heig, hnorm, by linarith, hD_rho, by simp, by simp [hnorm], fun V hV ↦ ?_⟩
  rw [hV, hnorm]; norm_num

/-! ### 6. Missing Minus Signs in `ρ̂(K_{SS}⁻¹)` Linear-System Formula (`main.tex:1223`) -/

/-- For `K = twoStateRateMatrix`, `π = twoStateWeight`, and `S = {0}`, `(-K_{SS})` is a nonsingular
M-matrix with `K_{SS}⁻¹.gershgorinSpectralBound = 1`, whereas the unnegated formula
`min (max_{i ∈ S} (K_{SS}⁻¹ 1)_i) (max_{j ∈ S} (1ᵀ K_{SS}⁻¹)_j)` evaluates to `-1 < 0`. -/
theorem counterexample_gershgorin_inv_missing_neg :
    let K := twoStateRateMatrix; let π := twoStateWeight; let S : Finset (Fin 2) := {0}
    let Kss := K.submatrix (Subtype.val : S → Fin 2) (Subtype.val : S → Fin 2)
    let hne : (Finset.univ : Finset S).Nonempty :=
      ⟨⟨0, Finset.mem_singleton_self 0⟩, Finset.mem_univ _⟩
    IsRateConstantMatrix K π ∧ IsUnit Kss ∧ (-Kss).IsNonsingularMMatrix ∧
      Kss⁻¹.gershgorinSpectralBound = 1 ∧
      min (Finset.univ.sup' hne (Kss⁻¹ *ᵥ (1 : S → ℝ)))
          (Finset.univ.sup' hne ((1 : S → ℝ) ᵥ* Kss⁻¹)) = -1 ∧
      Kss⁻¹.gershgorinSpectralBound ≠ min (Finset.univ.sup' hne (Kss⁻¹ *ᵥ (1 : S → ℝ)))
          (Finset.univ.sup' hne ((1 : S → ℝ) ᵥ* Kss⁻¹)) := by
  dsimp only
  set K := twoStateRateMatrix; set π := twoStateWeight; set S : Finset (Fin 2) := {0}
  set Kss := K.submatrix (Subtype.val : S → Fin 2) (Subtype.val : S → Fin 2)
  set hne : (Finset.univ : Finset S).Nonempty :=
    ⟨⟨0, Finset.mem_singleton_self 0⟩, Finset.mem_univ _⟩
  let i0 : S := ⟨0, Finset.mem_singleton_self 0⟩; let _ : Nonempty S := ⟨i0⟩
  have hK := isRateConstantMatrix_twoStateRateMatrix
  have huniqS (x : S) : x = i0 := Subtype.ext (Finset.mem_singleton.mp x.2)
  have hKss_eq : Kss = -(1 : Matrix S S ℝ) := by ext x y; rw [huniqS x, huniqS y]; simp [Kss, K, i0]
  have hu : IsUnit Kss := hKss_eq ▸ isUnit_one.neg
  have hM : (-Kss).IsNonsingularMMatrix :=
    hK.neg_submatrix_isNonsingularMMatrix_of_isUnit Subtype.val_injective hu
  have hinv : Kss⁻¹ = -(1 : Matrix S S ℝ) :=
    Matrix.inv_eq_right_inv (by rw [hKss_eq, neg_mul_neg, mul_one])
  have hsup1 : Finset.univ.sup' Finset.univ_nonempty (1 : S → ℝ) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) (Finset.le_sup' (f := 1) (Finset.mem_univ i0))
  have hsup_neg : Finset.univ.sup' hne (-(1 : S → ℝ)) = -1 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (f := -(1 : S → ℝ)) (Finset.mem_univ i0))
  have hgersh : Kss⁻¹.gershgorinSpectralBound = 1 := by
    rw [Matrix.gershgorinSpectralBound_inv_eq_min_sup'_of_neg_isNonsingularMMatrix hM
      (u := (1 : S → ℝ)) (v := (1 : S → ℝ)) (by rw [hKss_eq, Matrix.neg_mulVec, Matrix.one_mulVec])
      (by rw [hKss_eq, Matrix.vecMul_neg, Matrix.vecMul_one]), hsup1, min_self]
  have hlit : min (Finset.univ.sup' hne (Kss⁻¹ *ᵥ (1 : S → ℝ)))
      (Finset.univ.sup' hne ((1 : S → ℝ) ᵥ* Kss⁻¹)) = -1 := by
    rw [hinv, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.vecMul_neg, Matrix.vecMul_one,
      hsup_neg, min_self]
  exact ⟨hK, hu, hM, hgersh, hlit, by linarith⟩

/-! ### 7. Step-Scale Sign and Diagonal Scaling Ratio (`supplement.tex:182, 212, 217`) -/

/-- Part A (`supplement.tex:182`): for `K = twoStateRateMatrix`, `π = twoStateWeight`, and `j = 0`,
`σ = (∑_{i ∈ {0}ᶜ} K_{i, 0})⁻¹ = 1` whereas `(K 0 0)⁻¹ = -1`, confirming `σ = -(K j j)⁻¹`. -/
theorem counterexample_original_rcmc_sigma_sign :
    let K := twoStateRateMatrix; let π := twoStateWeight; let j : Fin 2 := 0
    let T : Finset (Fin 2) := ({j}ᶜ : Finset (Fin 2)); let σ : ℝ := (∑ i ∈ T, K i j)⁻¹
    IsRateConstantMatrix K π ∧ K j j ≠ 0 ∧
      σ = 1 ∧ (K j j)⁻¹ = -1 ∧ σ ≠ (K j j)⁻¹ ∧ σ = -(K j j)⁻¹ := by
  dsimp only
  set K := twoStateRateMatrix; set j : Fin 2 := 0
  set T : Finset (Fin 2) := ({j}ᶜ : Finset (Fin 2)); set σ : ℝ := (∑ i ∈ T, K i j)⁻¹
  have hT : T = {1} := by decide
  have hσ : σ = 1 := by simp only [σ, hT, Finset.sum_singleton, K, j]; norm_num
  have hK00 : K j j = -1 := by simp [K, j]
  exact ⟨isRateConstantMatrix_twoStateRateMatrix, by linarith, hσ, by rw [hK00]; norm_num,
    by rw [hσ, hK00]; norm_num, by rw [hσ, hK00]; norm_num⟩

/-- Part B (`supplement.tex:212, 217`): on `Fin 3`, for the rate constant matrix
`D = ![![-2, 1, 1], ![1, -2, 1], ![1, 1, -2]]` (`π_D = ![1 / 3, 1 / 3, 1 / 3]`), positive scaling
`s = ![1, 2, 3]`, and `K' = D * diagonal s` (`π_{K'} = ![6 / 11, 3 / 11, 2 / 11]`),
`1 - K' 0 1 / K' 0 0 = 2 ≠ 3 / 2 = 1 - D 0 1 / D 0 0` because the ratio omits `s 1 / s 0 = 2`. -/
theorem counterexample_original_rcmc_diag_scaling_ratio :
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-2, 1, 1], ![1, -2, 1], ![1, 1, -2]]
    let πD : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]; let s : Fin 3 → ℝ := ![1, 2, 3]
    let K' : Matrix (Fin 3) (Fin 3) ℝ := D * Matrix.diagonal s
    let πK' : Fin 3 → ℝ := ![6 / 11, 3 / 11, 2 / 11]
    IsRateConstantMatrix D πD ∧ (∀ l, 0 < s l) ∧ IsRateConstantMatrix K' πK' ∧
      D 0 0 ≠ 0 ∧ K' 0 0 ≠ 0 ∧ 1 - K' 0 1 / K' 0 0 = 2 ∧ 1 - D 0 1 / D 0 0 = 3 / 2 ∧
      1 - K' 0 1 / K' 0 0 ≠ 1 - D 0 1 / D 0 0 ∧
      s 1 / (1 - K' 0 1 / K' 0 0) ≠ s 1 / (1 - D 0 1 / D 0 0) := by
  dsimp only
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-2, 1, 1], ![1, -2, 1], ![1, 1, -2]]
  set πD : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]; set s : Fin 3 → ℝ := ![1, 2, 3]
  set K' : Matrix (Fin 3) (Fin 3) ℝ := D * Matrix.diagonal s
  set πK' : Fin 3 → ℝ := ![6 / 11, 3 / 11, 2 / 11]
  have hK'_app (a b : Fin 3) : K' a b = D a b * s b := by simp [K', Matrix.mul_diagonal]
  have hD : IsRateConstantMatrix D πD := by
    rw [isRateConstantMatrix_iff]
    refine ⟨Matrix.isMetzler_iff.mpr fun a b hab ↦ ?_,
      fun b ↦ by fin_cases b <;> simp [D, Fin.sum_univ_three] <;> norm_num,
      fun a ↦ by fin_cases a <;> norm_num [πD], by simp [πD, Fin.sum_univ_three]; norm_num,
      (isPiSelfAdjoint_def _ _).mpr fun a b ↦ by
        fin_cases a <;> fin_cases b <;> simp [D, πD] <;> norm_num⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp [D]
  have hs : ∀ l : Fin 3, 0 < s l := fun l ↦ by fin_cases l <;> norm_num [s]
  have hK' : IsRateConstantMatrix K' πK' := by
    rw [isRateConstantMatrix_iff]
    refine ⟨Matrix.isMetzler_iff.mpr fun a b hab ↦ ?_,
      fun b ↦ by fin_cases b <;> simp [hK'_app, D, s, Fin.sum_univ_three] <;> norm_num,
      fun a ↦ by fin_cases a <;> norm_num [πK'], by simp [πK', Fin.sum_univ_three]; norm_num,
      (isPiSelfAdjoint_def _ _).mpr fun a b ↦ by
        fin_cases a <;> fin_cases b <;> simp [hK'_app, D, s, πK'] <;> norm_num⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp [hK'_app, D, s]
  have hK'_ratio : 1 - K' 0 1 / K' 0 0 = 2 := by simp [hK'_app, D, s]; norm_num
  have hD_ratio : 1 - D 0 1 / D 0 0 = 3 / 2 := by simp [D]; norm_num
  exact ⟨hD, hs, hK', by norm_num [D], by simp [hK'_app, D, s], hK'_ratio, hD_ratio, by linarith,
    by rw [hK'_ratio, hD_ratio]; norm_num [s]⟩

/-! ### 8. Non-Submodularity of `ln det L_{SS}` on Singular Laplacian (`supplement.tex:596`) -/

private lemma principalMinor_singleton_obstruction (i : Fin 2) :
    Matrix.laplacianSubmodObstructionMatrix.principalMinor {i} = 1 / 2 := by
  let e : Fin 1 ≃ ↥({i} : Finset (Fin 2)) :=
    { toFun := fun _ ↦ ⟨i, Finset.mem_singleton_self i⟩, invFun := fun _ ↦ 0
      left_inv := fun k ↦ by fin_cases k; rfl
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx).symm }
  rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e, Matrix.det_unique]
  fin_cases i <;> simp [e]

/-- For `K = twoStateRateMatrix`, `π = twoStateWeight`, and `L = graphLaplacian K π`, `L` is
positive semidefinite with `L.principalMinor Finset.univ = 0`, and neither `L.logPrincipalMinor`
nor `S ↦ Real.log (L.principalMinor S)` is globally submodular on `Finset (Fin 2)`. -/
theorem counterexample_laplacian_logdet_not_submodular :
    let K := twoStateRateMatrix; let π := twoStateWeight; let L := graphLaplacian K π
    IsRateConstantMatrix K π ∧ L.PosSemidef ∧ L.principalMinor Finset.univ = 0 ∧
      ¬ TauCeti.IsSubmodular L.logPrincipalMinor ∧
      ¬ TauCeti.IsSubmodular (fun S : Finset (Fin 2) ↦ Real.log (L.principalMinor S)) ∧
      Real.log (L.principalMinor (insert 1 (∅ : Finset (Fin 2)))) -
          Real.log (L.principalMinor ∅) <
        Real.log (L.principalMinor (insert 1 ({0} : Finset (Fin 2)))) -
          Real.log (L.principalMinor {0}) := by
  dsimp only
  set K := twoStateRateMatrix; set π := twoStateWeight; set L := graphLaplacian K π
  have hK := isRateConstantMatrix_twoStateRateMatrix
  have hL : L = Matrix.laplacianSubmodObstructionMatrix := graphLaplacian_twoStateRateMatrix_eq
  let eUniv : Fin 2 ≃ ↥(Finset.univ : Finset (Fin 2)) :=
    ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hminor_univ : L.principalMinor Finset.univ = 0 := by
    rw [hL, Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self eUniv]
    exact Matrix.det_laplacianSubmodObstructionMatrix
  refine ⟨hK, hK.graphLaplacian_posSemidef, hminor_univ,
    hL ▸ Matrix.not_isSubmodular_logPrincipalMinor_laplacianSubmodObstruction,
    hL ▸ Matrix.not_isSubmodular_log_principalMinor_laplacianSubmodObstruction, ?_⟩
  rw [show (insert 1 (∅ : Finset (Fin 2))) = {1} from rfl,
    show (insert 1 ({0} : Finset (Fin 2))) = Finset.univ by decide, hminor_univ,
    Matrix.principalMinor_empty, hL, principalMinor_singleton_obstruction 0,
    principalMinor_singleton_obstruction 1, Real.log_one, Real.log_zero,
    Real.log_div one_ne_zero two_ne_zero, Real.log_one]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-! ### 9. Missing Square on `λ̇*(t*)` in `f̈(t*)` (`supplement.tex:574-575`) -/

/-- At `a = 1`, `b = 4`, `optimalLambdaDeriv 1 4 (optimalTime 1 4) = 4 / (1 + Real.log 2) ≠ 1`, so
`deriv (deriv (optimalErrorObj 1 4)) (optimalTime 1 4) = 2 / (1 + Real.log 2) ^ 2` differs strictly
from `-1 * optimalLambdaDeriv 1 4 (optimalTime 1 4) / (optimalLambda 1 4 (optimalTime 1 4)) ^ 3 =
1 / (2 * (1 + Real.log 2))`. -/
theorem counterexample_optimal_time_second_deriv_missing_sq :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 4 ∧ 0 < optimalTime 1 4 ∧
      optimalLambdaDeriv 1 4 (optimalTime 1 4) = 4 / (1 + Real.log 2) ∧
      optimalLambdaDeriv 1 4 (optimalTime 1 4) ≠ 1 ∧
      deriv (deriv (optimalErrorObj 1 4)) (optimalTime 1 4) = 2 / (1 + Real.log 2) ^ 2 ∧
      -(1 : ℝ) * optimalLambdaDeriv 1 4 (optimalTime 1 4) /
          (optimalLambda 1 4 (optimalTime 1 4)) ^ 3 = 1 / (2 * (1 + Real.log 2)) ∧
      deriv (deriv (optimalErrorObj 1 4)) (optimalTime 1 4) ≠
        -(1 : ℝ) * optimalLambdaDeriv 1 4 (optimalTime 1 4) /
          (optimalLambda 1 4 (optimalTime 1 4)) ^ 3 := by
  have hlog_lt_one : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hden_pos : 0 < 1 + Real.log 2 := add_pos one_pos (Real.log_pos (by norm_num))
  have hlam_deriv : optimalLambdaDeriv 1 4 (optimalTime 1 4) = 4 / (1 + Real.log 2) := by
    rw [optimalLambdaDeriv_optimalTime one_pos (by norm_num),
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have hlam_gt : 2 < optimalLambdaDeriv 1 4 (optimalTime 1 4) := by
    rw [hlam_deriv, lt_div_iff₀ hden_pos]; linarith
  have hlit : -(1 : ℝ) * optimalLambdaDeriv 1 4 (optimalTime 1 4) /
      (optimalLambda 1 4 (optimalTime 1 4)) ^ 3 = 1 / (2 * (1 + Real.log 2)) := by
    rw [hlam_deriv, optimalLambda_one_four_optimalTime]; field_simp [hden_pos.ne']; ring
  have hf_dd := deriv_deriv_optimalErrorObj_one_four_optimalTime
  refine ⟨one_pos, by norm_num, optimalTime_pos one_pos (by norm_num), hlam_deriv, by linarith,
    hf_dd, hlit, ?_⟩
  rw [hf_dd, hlit, ne_eq, div_eq_div_iff (pow_pos hden_pos 2).ne' (mul_pos two_pos hden_pos).ne']
  nlinarith

/-! ### 10. Missing Inverse in `diag(Ω π) = V_{TT}⁻¹ Π_T` (`supplement.tex:352`) -/

/-- On `K = twoStateRateMatrix`, `π = twoStateWeight`, and `S = {0}`, `diag(Ω π)` evaluates at the
sole transient state `1` to `1 = 2 * (1 / 2) = (V_{TT, A})⁻¹_{11} π₁`, whereas `V_{TT, A} Π_T`
evaluates to `(1 / 2) * (1 / 2) = 1 / 4`, confirming the missing inverse on `V_{TT}` in
`supplement.tex:352` (`eq:original-equivalence-diag`). -/
theorem counterexample_original_rcmc_diag_omega_pi :
    let K := twoStateRateMatrix; let π := twoStateWeight; let S : Finset (Fin 2) := {0}
    let j1 : (Sᶜ : Finset (Fin 2)) := ⟨1, by decide⟩
    let PiT := Matrix.diagonal fun i : (Sᶜ : Finset (Fin 2)) ↦ π i.1
    IsRateConstantMatrix K π ∧ IsUnit K⟦S, S⟧ ∧
      Matrix.diagonal (rcmcOmega K S *ᵥ π) j1 j1 = 1 ∧
      ((rcmcVTT .typeA K S)⁻¹ * PiT) j1 j1 = 1 ∧
      (rcmcVTT .typeA K S * PiT) j1 j1 = 1 / 4 ∧
      Matrix.diagonal (rcmcOmega K S *ᵥ π) ≠ rcmcVTT .typeA K S * PiT := by
  dsimp only
  set K := twoStateRateMatrix; set π := twoStateWeight; set S : Finset (Fin 2) := {0}
  let j1 : (Sᶜ : Finset (Fin 2)) := ⟨1, by decide⟩
  let i0 : S := ⟨0, Finset.mem_singleton_self 0⟩
  let PiT := Matrix.diagonal fun i : (Sᶜ : Finset (Fin 2)) ↦ π i.1
  have hK := isRateConstantMatrix_twoStateRateMatrix
  have huniqS (x : S) : x = i0 := Subtype.ext (Finset.mem_singleton.mp x.2)
  have hsumS (f : S → ℝ) : (∑ x : S, f x) = f i0 :=
    Finset.sum_eq_single i0 (fun x _ hx ↦ absurd (huniqS x) hx)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  have huniqT (x : (Sᶜ : Finset (Fin 2))) : x = j1 := by
    rcases x with ⟨x, hx⟩; fin_cases x
    · exact False.elim ((Finset.mem_compl.mp hx) (Finset.mem_singleton_self 0))
    · rfl
  have hunivT : (Finset.univ : Finset (Sᶜ : Finset (Fin 2))) = {j1} := by decide
  have hi0 : i0.1 = 0 := rfl
  have hj1 : j1.1 = 1 := rfl
  have hKss_eq : K⟦S, S⟧ = -1 := by ext x y; rw [huniqS x, huniqS y]; simp [K, hi0]
  have hu : IsUnit K⟦S, S⟧ := hKss_eq ▸ isUnit_one.neg
  have hinv : K⟦S, S⟧⁻¹ = -1 := Matrix.inv_eq_right_inv (by rw [hKss_eq, neg_mul_neg, mul_one])
  have hKss_inv : K⟦S, S⟧⁻¹ i0 i0 = -1 := by simp [hinv]
  have hM11 : rcmcM K S j1 j1 = 2 := by
    rw [rcmcM_def]; simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, hsumS,
      hKss_inv, Matrix.submatrix_apply, hi0, hj1]
    norm_num [K]
  have hVTT : rcmcVTT .typeA K S j1 j1 = 1 / 2 := by
    rw [rcmcVTT_typeA, Matrix.diagonal_apply_eq, hunivT, Finset.sum_singleton, hM11]; norm_num
  have hVTT_inv : (rcmcVTT .typeA K S)⁻¹ j1 j1 = 2 := by
    rw [rcmcVTT_typeA_inv hK hu, Matrix.diagonal_apply_eq, hunivT, Finset.sum_singleton, hM11]
  have hOm_pi : (rcmcOmega K S *ᵥ π) j1 = 1 := by
    rw [rcmcOmega_mulVec, hinv, Matrix.mul_neg, Matrix.mul_one]
    simp only [Pi.add_apply, Matrix.neg_mulVec, neg_neg, Matrix.mulVec, dotProduct,
      hsumS, Matrix.submatrix_apply, hi0, hj1]
    norm_num [K, π]
  have hdiag_val : Matrix.diagonal (rcmcOmega K S *ᵥ π) j1 j1 = 1 := by
    rw [Matrix.diagonal_apply_eq, hOm_pi]
  have hinv_prod : ((rcmcVTT .typeA K S)⁻¹ * PiT) j1 j1 = 1 := by
    rw [Matrix.mul_apply, hunivT, Finset.sum_singleton, hVTT_inv]
    simp only [PiT, Matrix.diagonal_apply_eq, hj1]; norm_num [π]
  have hprod : (rcmcVTT .typeA K S * PiT) j1 j1 = 1 / 4 := by
    rw [Matrix.mul_apply, hunivT, Finset.sum_singleton, hVTT]
    simp only [PiT, Matrix.diagonal_apply_eq, hj1]; norm_num [π]
  refine ⟨hK, hu, hdiag_val, hinv_prod, hprod, fun heq ↦ ?_⟩
  have h := congrFun (congrFun heq j1) j1
  rw [hdiag_val, hprod] at h; norm_num at h

end Papers.arxiv_2312_05470
