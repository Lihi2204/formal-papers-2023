module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Muir, Kenneth Duru, Matthew Hole,
   Stuart Hudson, "A provably stable numerical method for the anisotropic diffusion equation in
   confined magnetic fields", arXiv:2306.00423 (v4), https://arxiv.org/abs/2306.00423. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00423.Defs
public import Papers.arxiv_2306_00423.PerpendicularSBP
public import Papers.arxiv_2306_00423.BenchmarksAndCG
public import PaperLib.NumericalAnalysis.SummationByParts.FiniteDifferenceSBP
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Source Discrepancies, Counterexamples, and Standing Non-Vacuity

Joint standing-hypothesis non-vacuity and counterexamples for `arXiv:2306.00423v4`
(standard Lean axioms only):
- `exists_standingHypotheses_sbp21`: joint standing-hypothesis witness on a `3×2` `sbp21` grid.
- `literal_thm31_disproof`, `literal_thm31_missing_dy_disproof`: `main.tex:424-431`.
- `thm35_split_stability_disproof`, `thm35_split_stability_unbounded_blowup`,
  `thm35_perm_singleStep_normH_disproof`: `main.tex:662-671`.
- `alg1_cg_beta_conjugacy_disproof`: `alg:cg` (`main.tex:1688, 1693`).
-/

public section

namespace Papers.arxiv_2306_00423

open NumericalAnalysis.SummationByParts
open scoped Kronecker Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Shared 1D SBP21, Grid, Kronecker, and Operator-Norm Helpers -/

section Helpers

private noncomputable def sbp21UnitWeights (N : ℕ) : Fin N → ℝ :=
  fun i ↦ if i.1 = 0 ∨ i.1 = N - 1 then 1 / 2 else 1

private lemma sbp21_standing_1d {N : ℕ} {a b dx κ : ℝ} (hN : 2 ≤ N) (hab : a < b)
    (hdx_eq : uniformStep N a b = dx) (hκ : 0 ≤ κ) :
    let hx := sbp21UnitWeights N; let D := sbp21Diff N a b
    let D2 := compatibleSecondDerivOp (fun i ↦ dx * hx i) (fun _ ↦ κ) D 0
    IsClosedGrid a b (uniformGrid N a b) ∧ (∀ i, 0 < hx i) ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid N a b) (fun i ↦ dx * hx i) D ∧
      IsCompatibleSecondDerivSBP D D2 (fun i ↦ dx * hx i) (fun _ ↦ κ)
        (Dᵀ * Matrix.diagonal (fun i ↦ κ * (dx * hx i)) * D + 0) 0 := by
  intro hx D D2
  have hdx : 0 < dx := hdx_eq ▸ uniformStep_pos hN hab
  have hhx : ∀ i, 0 < hx i := fun i ↦ by dsimp only [hx, sbp21UnitWeights]; split_ifs <;> norm_num
  have hw : sbp21Weights N a b = fun i ↦ dx * hx i := by
    ext i; simp only [sbp21Weights_apply, hdx_eq, hx, sbp21UnitWeights]; norm_num
  exact ⟨isClosedGrid_uniformGrid hN hab, hhx, hw ▸ isFSBPOperator_sbp21 hN hab,
    isCompatibleSecondDerivSBP_compatibleSecondDerivOp (fun i ↦ mul_pos hdx (hhx i))
      (fun _ ↦ hκ) Matrix.PosSemidef.zero⟩

private noncomputable abbrev sbpDxx (N : ℕ) (a b dx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  compatibleSecondDerivOp (fun i ↦ dx * sbp21UnitWeights N i) (fun _ ↦ 1) (sbp21Diff N a b) 0

private noncomputable abbrev sbp3x2Pperp : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  perpMat 1 1 (sbp21UnitWeights 3) (sbp21UnitWeights 2) (by decide) (by decide)
    (sbp21Diff 3 0 2) (sbpDxx 3 0 2 1) (sbp21Diff 2 0 1) (sbpDxx 2 0 1 1)
    1 (-1) 1 (-1) (-(1 / 2)) (1 / 2)

private lemma sbp21_3x2_repaired_perp :
    let hx := sbp21UnitWeights 3; let hy := sbp21UnitWeights 2
    let Dx := sbp21Diff 3 0 2; let Dy := sbp21Diff 2 0 1
    let A_perp := -(H2d 1 1 hx hy * sbp3x2Pperp)
    uniformStep 3 0 2 = 1 ∧ uniformStep 2 0 1 = 1 ∧
      IsClosedGrid 0 2 (uniformGrid 3 0 2) ∧ IsClosedGrid 0 1 (uniformGrid 2 0 1) ∧
      (∀ i, 0 < hx i) ∧ (∀ j, 0 < hy j) ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid 3 0 2) (fun i ↦ 1 * hx i) Dx ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid 2 0 1) (fun j ↦ 1 * hy j) Dy ∧
      IsCompatibleSecondDerivSBP Dx (sbpDxx 3 0 2 1) (fun i ↦ 1 * hx i) (fun _ ↦ 1)
        (Dxᵀ * Matrix.diagonal (fun i ↦ 1 * (1 * hx i)) * Dx + 0) 0 ∧
      IsCompatibleSecondDerivSBP Dy (sbpDxx 2 0 1 1) (fun j ↦ 1 * hy j) (fun _ ↦ 1)
        (Dyᵀ * Matrix.diagonal (fun j ↦ 1 * (1 * hy j)) * Dy + 0) 0 ∧
      (-1 : ℝ) ≤ -((1 : ℝ) / (2 * 1)) * max (hy ⟨0, by decide⟩)⁻¹ (hy ⟨1, by decide⟩)⁻¹ ∧
      sbp3x2Pperp = -(H2d 1 1 hx hy)⁻¹ * A_perp ∧ A_perpᵀ = A_perp ∧ A_perp.PosSemidef ∧
      (∀ u : Fin 3 × Fin 2 → ℝ,
        u ⬝ᵥ ((H2d 1 1 hx hy * sbp3x2Pperp + (H2d 1 1 hx hy * sbp3x2Pperp)ᵀ) *ᵥ u) ≤ 0) := by
  have hdx : uniformStep 3 0 2 = 1 := by simp [uniformStep_def]
  have hdy : uniformStep 2 0 1 = 1 := by simp [uniformStep_def]
  have hx_st := sbp21_standing_1d (by decide : 2 ≤ 3) (by norm_num : (0 : ℝ) < 2) hdx zero_le_one
  have hy_st := sbp21_standing_1d (by decide : 2 ≤ 2) zero_lt_one hdy zero_le_one
  have hτy0 : (-1 : ℝ) ≤ -((1 : ℝ) / (2 * 1)) * max (sbp21UnitWeights 2 ⟨0, by decide⟩)⁻¹
      (sbp21UnitWeights 2 ⟨1, by decide⟩)⁻¹ := by norm_num [sbp21UnitWeights]
  obtain ⟨hfac, hsymm, hpsd⟩ := perpMat_eq_neg_inv_H2d_mul (dx := 1) (dy := 1) (κPerp := 1)
    (τx0 := -1) (τx1 := 1) (τx2 := 0) (τy0 := -1) (τy1 := -(1 / 2)) (τy2 := 1 / 2)
    (by decide : 2 ≤ 3) (by decide : 2 ≤ 2) one_pos one_pos zero_le_one hx_st.2.1 hy_st.2.1
    hx_st.2.2.2 hy_st.2.2.2 rfl (by norm_num) le_rfl rfl rfl hτy0
  have hdiss := perpMat_H_dissipative (dx := 1) (dy := 1) (κPerp := 1) (τx0 := -1) (τx1 := 1)
    (τx2 := 0) (τy0 := -1) (τy1 := -(1 / 2)) (τy2 := 1 / 2) (by decide : 2 ≤ 3)
    (by decide : 2 ≤ 2) one_pos one_pos zero_le_one hx_st.2.1 hy_st.2.1 hx_st.2.2.2
    hy_st.2.2.2 rfl (by norm_num) le_rfl rfl rfl hτy0
  exact ⟨hdx, hdy, hx_st.1, hy_st.1, hx_st.2.1, hy_st.2.1, hx_st.2.2.1, hy_st.2.2.1,
    hx_st.2.2.2, hy_st.2.2.2, hτy0, hfac, hsymm, hpsd, hdiss⟩

private lemma sbp21_2x3_standing :
    let hx := sbp21UnitWeights 2; let hy := sbp21UnitWeights 3
    let Dx := sbp21Diff 2 0 1; let Dy := sbp21Diff 3 0 (1 / 5 : ℝ)
    let Dxx := compatibleSecondDerivOp (fun i ↦ 1 * hx i) (fun _ ↦ 1) Dx 0
    let Dyy := compatibleSecondDerivOp (fun j ↦ (1 / 10 : ℝ) * hy j) (fun _ ↦ 1) Dy 0
    uniformStep 2 0 1 = 1 ∧ uniformStep 3 0 (1 / 5 : ℝ) = 1 / 10 ∧
      IsClosedGrid 0 1 (uniformGrid 2 0 1) ∧ IsClosedGrid 0 (1 / 5 : ℝ) (uniformGrid 3 0 (1 / 5)) ∧
      (∀ i, 0 < hx i) ∧ (∀ j, 0 < hy j) ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid 2 0 1) (fun i ↦ 1 * hx i) Dx ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid 3 0 (1 / 5)) (fun j ↦ (1 / 10 : ℝ) * hy j) Dy ∧
      IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ 1 * hx i) (fun _ ↦ 1)
        (Dxᵀ * Matrix.diagonal (fun i ↦ 1 * (1 * hx i)) * Dx + 0) 0 ∧
      IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ (1 / 10 : ℝ) * hy j) (fun _ ↦ 1)
        (Dyᵀ * Matrix.diagonal (fun j ↦ 1 * ((1 / 10 : ℝ) * hy j)) * Dy + 0) 0 := by
  have hdx : uniformStep 2 0 1 = 1 := by simp [uniformStep_def]
  have hdy : uniformStep 3 0 (1 / 5 : ℝ) = 1 / 10 := by simp [uniformStep_def]; norm_num
  have hx_st := sbp21_standing_1d (by decide : 2 ≤ 2) zero_lt_one hdx zero_le_one
  have hy_st :=
    sbp21_standing_1d (by decide : 2 ≤ 3) (by norm_num : (0 : ℝ) < 1 / 5) hdy zero_le_one
  exact ⟨hdx, hdy, hx_st.1, hy_st.1, hx_st.2.1, hy_st.2.1, hx_st.2.2.1, hy_st.2.2.1,
    hx_st.2.2.2, hy_st.2.2.2⟩

private lemma kronecker_mulVec_rankOne {nx ny : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ)
    (a : Fin nx → ℝ) (b : Fin ny → ℝ) :
    (A ⊗ₖ B) *ᵥ (fun p ↦ a p.1 * b p.2) = fun p ↦ (A *ᵥ a) p.1 * (B *ᵥ b) p.2 := by
  ext ⟨i, j⟩; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_rankOne {nx ny : ℕ} (a₁ a₂ : Fin nx → ℝ) (b₁ b₂ : Fin ny → ℝ) :
    (fun p : Fin nx × Fin ny ↦ a₁ p.1 * b₁ p.2) ⬝ᵥ (fun p ↦ a₂ p.1 * b₂ p.2) =
      (a₁ ⬝ᵥ a₂) * (b₁ ⬝ᵥ b₂) := by
  simp only [dotProduct, Fintype.sum_prod_type]; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def xEnergyMat1D {nx : ℕ} (dx : ℝ) (hx : Fin nx → ℝ) (hnx : 0 < nx)
    (Dx Dxx : Matrix (Fin nx) (Fin nx) ℝ) (κPerp τx0 τx1 : ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  -(scaledWeight1D dx hx * Dxx +
    τx0 • (Bx1D nx hnx * (κPerp • Matrix.diagonal (fun i ↦ (dx * hx i)⁻¹)) * Bx1D nx hnx) +
    τx1 • ((κPerp • (scaledWeight1D dx hx * Dx))ᵀ *
      Matrix.diagonal (fun i ↦ (dx * hx i)⁻¹) * Bx1D nx hnx))

private lemma x_part_eq_kronecker {nx ny : ℕ} {dx dy κPerp τx0 τx1 : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} (Dx Dxx : Matrix (Fin nx) (Fin nx) ℝ)
    (hnx : 0 < nx) (hdx : dx ≠ 0) (hhx : ∀ i, hx i ≠ 0) :
    -(H2d dx dy hx hy * (Dxx2d Dxx ny + satXMat dx hx hnx ny Dx κPerp τx0 τx1)) =
      xEnergyMat1D dx hx hnx Dx Dxx κPerp τx0 τx1 ⊗ₖ scaledWeight1D dy hy := by
  have hdiag : scaledWeight1D dx hx * Matrix.diagonal (fun i ↦ (dx * hx i)⁻¹) = 1 := by
    rw [scaledWeight1D_def, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (mul_ne_zero hdx (hhx i))
  rw [H2d_def, Dxx2d_def, satXMat_def, Hx2d_inv ny hdx hhx, Bx2d_eq_kronecker, Hx2d_def, Dx2d_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, Matrix.transpose_one,
    ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.smul_kronecker, ← Matrix.add_kronecker, Matrix.mul_add, ← Matrix.mul_assoc, hdiag,
    Matrix.one_mul, xEnergyMat1D, add_assoc]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.neg_apply, Matrix.kronecker_apply, scaledWeight1D_apply]; split_ifs <;> ring

private lemma perpMat_split_kronecker {nx ny : ℕ} {dx dy κPerp τx0 τx1 τy0 τy1 τy2 : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} (hnx : 0 < nx) (hny : 0 < ny)
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (hhx : ∀ i, hx i ≠ 0) (hhy : ∀ j, hy j ≠ 0)
    (Dx Dxx : Matrix (Fin nx) (Fin nx) ℝ) (Dy Dyy : Matrix (Fin ny) (Fin ny) ℝ) :
    -(H2d dx dy hx hy * perpMat dx dy hx hy hnx hny Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2) =
      xEnergyMat1D dx hx hnx Dx Dxx κPerp τx0 τx1 ⊗ₖ scaledWeight1D dy hy +
        scaledWeight1D dx hx ⊗ₖ yEnergyMat1D dy hy hny Dy Dyy κPerp τy0 τy1 τy2 := by
  rw [perpMat_def, add_right_comm _ (Dyy2d nx Dyy), add_assoc, Matrix.mul_add, neg_add,
    x_part_eq_kronecker Dx Dxx hnx hdx hhx, y_part_eq_kronecker Dy Dyy hny hdy hhy]

private lemma perpMat_rankOne_energy {nx ny : ℕ} {dx dy κPerp τx0 τx1 τy0 τy1 τy2 : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} (hnx : 0 < nx) (hny : 0 < ny)
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (hhx : ∀ i, hx i ≠ 0) (hhy : ∀ j, hy j ≠ 0)
    (Dx Dxx : Matrix (Fin nx) (Fin nx) ℝ) (Dy Dyy : Matrix (Fin ny) (Fin ny) ℝ)
    (a : Fin nx → ℝ) (b : Fin ny → ℝ) :
    (fun p ↦ a p.1 * b p.2) ⬝ᵥ ((-(H2d dx dy hx hy * perpMat dx dy hx hy hnx hny
        Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2)) *ᵥ (fun p ↦ a p.1 * b p.2)) =
      (a ⬝ᵥ (xEnergyMat1D dx hx hnx Dx Dxx κPerp τx0 τx1 *ᵥ a)) *
          (b ⬝ᵥ (scaledWeight1D dy hy *ᵥ b)) +
        (a ⬝ᵥ (scaledWeight1D dx hx *ᵥ a)) *
          (b ⬝ᵥ (yEnergyMat1D dy hy hny Dy Dyy κPerp τy0 τy1 τy2 *ᵥ b)) := by
  rw [perpMat_split_kronecker hnx hny hdx hdy hhx hhy, Matrix.add_mulVec, dotProduct_add,
    kronecker_mulVec_rankOne, kronecker_mulVec_rankOne, dotProduct_rankOne, dotProduct_rankOne]

private lemma l2_opNorm_smul_vecMulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (hle : c * ∑ p : ι, W p ^ 2 ≤ 1) :
    ‖c • Matrix.vecMulVec W W‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v)]
  refine Real.sqrt_le_sqrt ?_
  have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) (c • Matrix.vecMulVec W W) v =
      WithLp.toLp 2 ((c * (W ⬝ᵥ v.ofLp)) • W) := by
    apply WithLp.ofLp_injective 2; rw [Matrix.ofLp_toEuclideanCLM]; ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (c • Matrix.vecMulVec W W) v‖ ^ 2 =
      c ^ 2 * ((W ⬝ᵥ v.ofLp) ^ 2 * ∑ p : ι, W p ^ 2) := by
    rw [hclm, EuclideanSpace.norm_sq_eq]
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
    ring
  have hcs : (W ⬝ᵥ v.ofLp) ^ 2 ≤ (∑ p : ι, W p ^ 2) * ‖v‖ ^ 2 := by
    rw [dotProduct, EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) W v.ofLp
  have hWsum : 0 ≤ ∑ p : ι, W p ^ 2 := Finset.sum_nonneg (s := Finset.univ) fun _ _ ↦ sq_nonneg _
  have hc2 : c ^ 2 * (∑ p : ι, W p ^ 2) ^ 2 ≤ 1 := by
    have := mul_nonneg hc hWsum; nlinarith [sq_nonneg (c * ∑ p : ι, W p ^ 2)]
  have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcs hWsum) (sq_nonneg c)
  rw [hsq]; nlinarith [sq_nonneg ‖v‖]

private lemma l2_opNorm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  simpa using Matrix.permMatrix_l2_opNorm_le (𝕜 := ℝ) (1 : Equiv.Perm ι)

private lemma l2_opNorm_mul_permMatrix_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {PiMat : Matrix ι ι ℝ} (hPi : ‖PiMat‖ ≤ 1) (σ : Equiv.Perm ι) :
    ‖PiMat * σ.permMatrix ℝ‖ ≤ 1 :=
  (Matrix.l2_opNorm_mul PiMat (σ.permMatrix ℝ)).trans <| by
    simpa using mul_le_mul hPi (Matrix.permMatrix_l2_opNorm_le σ) (norm_nonneg _) zero_le_one

private lemma dotProduct_mulVec_le_self_of_opNorm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : ‖P‖ ≤ 1) (u : ι → ℝ) : u ⬝ᵥ (P *ᵥ u) ≤ u ⬝ᵥ u := by
  have h1 : u ⬝ᵥ (P *ᵥ u) ≤ ‖WithLp.toLp 2 u‖ * (‖P‖ * ‖WithLp.toLp 2 u‖) := by
    rw [← Matrix.inner_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM P]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  have huu : ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 u‖ = u ⬝ᵥ u := by
    rw [← sq, EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  nlinarith [norm_nonneg (WithLp.toLp 2 u)]

private lemma dotProduct_transpose_mulVec_self {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (u : ι → ℝ) : u ⬝ᵥ (Mᵀ *ᵥ u) = u ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma paraMat_H2d_dissipative {nx ny : ℕ} {dx dy τPara κPara : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ}
    {Pf Pb : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hhx : ∀ i, 0 < hx i) (hhy : ∀ j, 0 < hy j)
    (hτ : 0 ≤ τPara) (hκ : 0 ≤ κPara) (hPf : ‖Pf‖ ≤ 1) (hPb : ‖Pb‖ ≤ 1)
    (u : Fin nx × Fin ny → ℝ) :
    let H := H2d dx dy hx hy
    let Ppara := paraMat H τPara κPara Pf Pb
    u ⬝ᵥ ((H * Ppara + (H * Ppara)ᵀ) *ᵥ u) ≤ 0 := by
  intro H Ppara
  have hHinv : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (H2d_posDef hdx hdy hhx hhy).det_pos.ne'.isUnit
  have hHP : H * Ppara =
      -(τPara * κPara) • ((1 : Matrix _ _ ℝ) - (1 / 2 : ℝ) • (Pf + Pb)) := by
    rw [show Ppara = paraMat H τPara κPara Pf Pb from rfl, paraMat_def, Matrix.mul_smul,
      ← Matrix.mul_assoc, hHinv, Matrix.one_mul]
  rw [Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_mulVec_self, hHP,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_add,
    smul_eq_mul]
  have hd : 0 ≤ u ⬝ᵥ u - 1 / 2 * (u ⬝ᵥ (Pf *ᵥ u) + u ⬝ᵥ (Pb *ᵥ u)) := by
    linarith [dotProduct_mulVec_le_self_of_opNorm_le_one hPf u,
      dotProduct_mulVec_le_self_of_opNorm_le_one hPb u]
  linarith [mul_nonneg (mul_nonneg hτ hκ) hd]

private noncomputable def contraW : Fin 3 × Fin 2 → ℝ := fun p ↦ if p.1.1 = 1 then -4 else 3
private noncomputable def contraPi : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
  (1 / 68 : ℝ) • Matrix.vecMulVec contraW contraW
private lemma contraPi_norm_le : ‖contraPi‖ ≤ 1 := by
  refine l2_opNorm_smul_vecMulVec_le contraW (by norm_num) ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]; norm_num [contraW]

private lemma e1_sub_en_3 :
    E1y1D 3 (by decide) - Eny1D 3 (by decide) = Matrix.vecMulVec ![1, 0, 1] ![1, 0, -1] := by
  rw [E1y1D_sub_Eny1D]; congr 1 <;> ext j <;> fin_cases j <;> simp [eFirst_apply, eLast_apply]
private lemma e1_add_en_3 :
    E1y1D 3 (by decide) + Eny1D 3 (by decide) = Matrix.vecMulVec ![1, 0, -1] ![1, 0, -1] := by
  rw [E1y1D_add_Eny1D]; congr 1 <;> ext j <;> fin_cases j <;> simp [eFirst_apply, eLast_apply]
private lemma Bx1D_2_eq : Bx1D 2 (by decide) = Matrix.diagonal ![-1, 1] := by
  rw [Bx1D_eq_sbpBoundaryOp (by decide : 2 ≤ 2), sbpBoundaryOp_eq_diagonal (by decide : 2 ≤ 2)]
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma Bx1D_3_eq : Bx1D 3 (by decide) = Matrix.diagonal ![-1, 0, 1] := by
  rw [Bx1D_eq_sbpBoundaryOp (by decide : 2 ≤ 3), sbpBoundaryOp_eq_diagonal (by decide : 2 ≤ 3)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma sbp3x2H_inv :
    (H2d 1 1 (sbp21UnitWeights 3) (sbp21UnitWeights 2))⁻¹ =
      Matrix.diagonal (fun p : Fin 3 × Fin 2 ↦ if p.1.1 = 1 then (2 : ℝ) else 4) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [H2d_eq_diagonal, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> norm_num [sbp21UnitWeights]

private lemma normH_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ}
    (hH : H.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (u : ι → ℝ) :
    normH H (c • u) = c * normH H u := by
  rw [← Real.sqrt_sq (normH_nonneg H (c • u)),
    ← Real.sqrt_sq (mul_nonneg hc (normH_nonneg H u))]
  congr 1
  rw [mul_pow, normH_sq_eq_dotProduct hH, normH_sq_eq_dotProduct hH, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

private lemma normL2_smul {nx ny : ℕ} {dx dy : ℝ} (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    {c : ℝ} (hc : 0 ≤ c) (u : Fin nx × Fin ny → ℝ) :
    normL2 dx dy (c • u) = c * normL2 dx dy u := by
  rw [normL2_eq_sqrt_mul_euclideanNorm hdx hdy, normL2_eq_sqrt_mul_euclideanNorm hdx hdy,
    show WithLp.toLp 2 (c • u) = c • WithLp.toLp 2 u from rfl, norm_smul,
    Real.norm_of_nonneg hc, mul_left_comm]

private lemma isSplitStep_smul_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H Pperp Pf Pb : Matrix ι ι ℝ} {θ dt τPara κPara : ℝ} {u_l u_half u_next : ι → ℝ}
    (h : IsSplitStep H Pperp Pf Pb θ dt τPara κPara u_l u_half u_next 0 0) (c : ℝ) :
    IsSplitStep H Pperp Pf Pb θ dt τPara κPara (c • u_l) (c • u_half) (c • u_next) 0 0 := by
  rw [isSplitStep_iff] at h ⊢
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · simp only [Matrix.mulVec_smul, smul_zero, add_zero] at h1 ⊢
    rw [h1]
  · simp only [Matrix.mulVec_smul, ← smul_add, smul_comm (1 / 2 : ℝ), ← smul_sub,
      smul_comm (dt * τPara * κPara)]
    exact congr_arg (c • ·) h2

private lemma normH_unit_sq_3x2_constY (a b : ℝ) :
    normH (H2d 1 1 (sbp21UnitWeights 3) (sbp21UnitWeights 2))
      (fun p : Fin 3 × Fin 2 ↦ if p.1.1 = 1 then b else a) ^ 2 = a ^ 2 + b ^ 2 := by
  have hH := H2d_posDef (hx := sbp21UnitWeights 3) (hy := sbp21UnitWeights 2) one_pos one_pos
    (fun i ↦ by fin_cases i <;> norm_num [sbp21UnitWeights])
    (fun j ↦ by fin_cases j <;> norm_num [sbp21UnitWeights])
  rw [normH_sq_eq_dotProduct hH.posSemidef, H2d_eq_diagonal]
  simp [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fin.sum_univ_two, sbp21UnitWeights]
  norm_num; ring

private lemma normL2_unit_sq_3x2_constY (a b : ℝ) :
    normL2 1 1 (fun p : Fin 3 × Fin 2 ↦ if p.1.1 = 1 then b else a) ^ 2 =
      4 * a ^ 2 + 2 * b ^ 2 := by
  rw [normL2_sq_eq_dotProduct zero_le_one zero_le_one, Ih2d_def, one_mul, one_smul,
    Matrix.one_mulVec]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  norm_num; ring

private lemma sbp21_x3_constY_perpAction_general (u_x : Fin 3 → ℝ) :
    sbp3x2Pperp *ᵥ (fun p : Fin 3 × Fin 2 ↦ u_x p.1) = fun p ↦
      if p.1 = 0 then -(3 * u_x 0 + 2 * u_x 1 - u_x 2) / 2
      else if p.1 = 1 then -(u_x 0 + 2 * u_x 1 + u_x 2) / 2
      else -(-u_x 0 + 2 * u_x 1 + 3 * u_x 2) / 2 := by
  let hx := sbp21UnitWeights 3; let hy := sbp21UnitWeights 2
  let Dx := sbp21Diff 3 0 2; let Dy := sbp21Diff 2 0 1
  obtain ⟨_, _, _, _, hhx', hhy', _, _, _, _, _, _, _, _, _⟩ := sbp21_3x2_repaired_perp
  let r : Fin 3 → ℝ := fun i ↦
    if i = 0 then (3 * u_x 0 + 2 * u_x 1 - u_x 2) / 2
    else if i = 1 then (u_x 0 + 2 * u_x 1 + u_x 2) / 2
    else (-u_x 0 + 2 * u_x 1 + 3 * u_x 2) / 2
  have hx1D : xEnergyMat1D 1 hx (by decide) Dx (sbpDxx 3 0 2 1) 1 (-1) 1 *ᵥ u_x =
      fun i ↦ r i * hx i := by
    ext i; fin_cases i <;>
      simp [r, xEnergyMat1D, sbpDxx, Dx, compatibleSecondDerivOp_def, Bx1D_3_eq,
        scaledWeight1D_def, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, sbp21Diff_apply, sbp21Stiffness_apply, sbp21Weights_apply,
        uniformStep_def, hx, sbp21UnitWeights, sbpBoundaryOp_apply_of_two_le (by decide : 2 ≤ 3),
        Fin.sum_univ_three] <;> ring
  have hy1D : yEnergyMat1D 1 hy (by decide) Dy (sbpDxx 2 0 1 1) 1 (-1) (-(1 / 2)) (1 / 2) *ᵥ
      (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 := by
    ext j; fin_cases j <;>
      simp [yEnergyMat1D_def, sbpDxx, Dy, compatibleSecondDerivOp_def, E1y1D_add_Eny1D,
        E1y1D_sub_Eny1D, scaledWeight1D_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, sbp21Diff_apply,
        sbp21Stiffness_apply, sbp21Weights_apply, uniformStep_def, hy, sbp21UnitWeights,
        eFirst_apply, eLast_apply, sbpBoundaryOp_apply_of_two_le (by decide : 2 ≤ 2),
        Fin.sum_univ_two] <;> norm_num
  have hH_mul : -(H2d 1 1 hx hy *ᵥ (sbp3x2Pperp *ᵥ (fun p ↦ u_x p.1))) =
      fun p ↦ r p.1 * (hx p.1 * hy p.2) := by
    have hsplit := congr_arg (fun M ↦ M *ᵥ (fun p : Fin 3 × Fin 2 ↦ u_x p.1 * (1 : ℝ)))
      (perpMat_split_kronecker (dx := 1) (dy := 1) (hx := hx) (hy := hy) (κPerp := 1)
        (τx0 := -1) (τx1 := 1) (τy0 := -1) (τy1 := -(1 / 2)) (τy2 := 1 / 2)
        (by decide) (by decide) one_ne_zero one_ne_zero
        (fun i ↦ (hhx' i).ne') (fun j ↦ (hhy' j).ne') Dx (sbpDxx 3 0 2 1) Dy (sbpDxx 2 0 1 1))
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
      kronecker_mulVec_rankOne _ _ u_x (fun _ ↦ 1),
      kronecker_mulVec_rankOne _ _ u_x (fun _ ↦ 1), hx1D, hy1D,
      show (fun p : Fin 3 × Fin 2 ↦ u_x p.1 * (1 : ℝ)) = fun p ↦ u_x p.1 by ext; ring] at hsplit
    rw [show sbp3x2Pperp = perpMat 1 1 hx hy (by decide) (by decide) Dx (sbpDxx 3 0 2 1) Dy
      (sbpDxx 2 0 1 1) 1 (-1) 1 (-1) (-(1 / 2)) (1 / 2) from rfl, hsplit]
    ext ⟨i, j⟩; simp [scaledWeight1D_def, Matrix.mulVec_diagonal]; ring
  ext ⟨i, j⟩
  have hij := congr_fun hH_mul (i, j)
  rw [Pi.neg_apply, H2d_eq_diagonal, Matrix.mulVec_diagonal] at hij
  refine mul_left_cancel₀ (mul_ne_zero (hhx' i).ne' (hhy' j).ne') ?_
  have hneg : hx i * hy j * (-r i) = -(r i * (hx i * hy j)) := by ring
  have hswap : -(hx i * hy j * (sbp3x2Pperp *ᵥ (fun p ↦ u_x p.1)) (i, j)) =
      r i * (hx i * hy j) := by simpa [one_mul, mul_assoc] using hij
  rw [show (if i = 0 then -(3 * u_x 0 + 2 * u_x 1 - u_x 2) / 2
    else if i = 1 then -(u_x 0 + 2 * u_x 1 + u_x 2) / 2
    else -(-u_x 0 + 2 * u_x 1 + 3 * u_x 2) / 2) = -r i by
      fin_cases i <;> simp [r] <;> ring]
  linarith [hswap, hneg]

private lemma sbp21_x3_constY_perpAction (a b : ℝ) :
    sbp3x2Pperp *ᵥ (fun p : Fin 3 × Fin 2 ↦ if p.1.1 = 1 then b else a) = fun _ ↦ -(a + b) := by
  have h := sbp21_x3_constY_perpAction_general (fun i : Fin 3 ↦ if i.1 = 1 then b else a)
  rw [h]; ext ⟨i, j⟩; fin_cases i <;> norm_num <;> ring

private lemma literal_thm31_2x3_neg_energy (τx1 τy1 τy2 : ℝ) (hτy : τy1 + τy2 = 0) :
    let hx := sbp21UnitWeights 2; let hy := sbp21UnitWeights 3
    let Dx := sbp21Diff 2 0 1; let Dy := sbp21Diff 3 0 (1 / 5 : ℝ)
    let Dxx := compatibleSecondDerivOp (fun i ↦ 1 * hx i) (fun _ ↦ 1) Dx 0
    let Dyy := compatibleSecondDerivOp (fun j ↦ (1 / 10 : ℝ) * hy j) (fun _ ↦ 1) Dy 0
    let A := -(H2d 1 (1 / 10 : ℝ) hx hy * perpMat 1 (1 / 10 : ℝ) hx hy
      (by decide) (by decide) Dx Dxx Dy Dyy 1 (-1) τx1 (-1) τy1 τy2)
    ∃ u : Fin 2 × Fin 3 → ℝ, u ⬝ᵥ (A *ᵥ u) < 0 := by
  intro hx hy Dx Dy Dxx Dyy A
  let a : Fin 2 → ℝ := fun _ ↦ 1; let b : Fin 3 → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
  refine ⟨fun p ↦ a p.1 * b p.2, ?_⟩
  have hhx : ∀ i : Fin 2, hx i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [hx, sbp21UnitWeights]
  have hhy : ∀ j : Fin 3, hy j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [hy, sbp21UnitWeights]
  have hx_q : a ⬝ᵥ (xEnergyMat1D 1 hx (by decide) Dx Dxx 1 (-1) τx1 *ᵥ a) = 4 := by
    simp [xEnergyMat1D, Dxx, Dx, compatibleSecondDerivOp_def, Bx1D_2_eq, scaledWeight1D_def,
      dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      sbp21Diff_apply, sbp21Stiffness_apply, sbp21Weights_apply, uniformStep_def, hx,
      sbp21UnitWeights, a, sbpBoundaryOp_apply_of_two_le (by decide : 2 ≤ 2), Fin.sum_univ_two]
    ring
  have hy_w : b ⬝ᵥ (scaledWeight1D (1 / 10 : ℝ) hy *ᵥ b) = 1 / 20 := by
    simp [scaledWeight1D_def, dotProduct, Matrix.mulVec_diagonal, b, hy, sbp21UnitWeights]; norm_num
  have hx_w : a ⬝ᵥ (scaledWeight1D 1 hx *ᵥ a) = 1 := by
    simp [scaledWeight1D_def, dotProduct, Matrix.mulVec_diagonal, a, hx, sbp21UnitWeights,
      Fin.sum_univ_two]; norm_num
  have hy_q : b ⬝ᵥ (yEnergyMat1D (1 / 10 : ℝ) hy (by decide) Dy Dyy 1 (-1) τy1 τy2 *ᵥ b) =
      -(3 / 2 : ℝ) := by
    simp [yEnergyMat1D_def, Dyy, Dy, compatibleSecondDerivOp_def, e1_sub_en_3, e1_add_en_3,
      scaledWeight1D_def, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, sbp21Diff_apply, sbp21Stiffness_apply, sbp21Weights_apply,
      uniformStep_def, hy, sbp21UnitWeights, b, sbpBoundaryOp_apply_of_two_le (by decide : 2 ≤ 3),
      Fin.sum_univ_three]
    linear_combination 10 * hτy
  dsimp only [A]
  rw [perpMat_rankOne_energy (by decide) (by decide) one_ne_zero (by norm_num) hhx hhy,
    hx_q, hy_w, hx_w, hy_q]
  norm_num

end Helpers

/-! ### Joint Standing-Hypothesis Non-Vacuity -/

/-- Joint non-vacuity of all standing assumptions on a $3 \times 2$ `sbp21` grid with
non-identity parallel interpolation $\Pi_f, \Pi_b$, nontrivial permutations $\sigma_f, \sigma_b$,
and repaired penalty parameters ensuring $-\mathbf{H}\mathbf{P}_\perp \succeq 0$ and
$\mathbf{H}$-dissipativity of both $\mathbf{P}_\perp$ and $\mathbf{P}_\parallel$. -/
theorem exists_standingHypotheses_sbp21 :
    ∃ (nx ny : ℕ) (hnx : 2 ≤ nx) (hny : 2 ≤ ny)
      (xL xR yL yR dx dy κPerp κPara τPara τx0 τx1 τx2 τy0 τy1 τy2 : ℝ)
      (hx : Fin nx → ℝ) (hy : Fin ny → ℝ)
      (Dx Dxx Mx Rx : Matrix (Fin nx) (Fin nx) ℝ)
      (Dy Dyy My Ry : Matrix (Fin ny) (Fin ny) ℝ)
      (PiF PiB : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ)
      (σf σb : Equiv.Perm (Fin nx × Fin ny)),
      xL < xR ∧ yL < yR ∧ 0 < dx ∧ 0 < dy ∧
      dx = uniformStep nx xL xR ∧ dy = uniformStep ny yL yR ∧
      IsClosedGrid xL xR (uniformGrid nx xL xR) ∧
      IsClosedGrid yL yR (uniformGrid ny yL yR) ∧
      0 < κPerp ∧ 0 < κPara ∧ 0 < τPara ∧ (∀ i, 0 < hx i) ∧ (∀ j, 0 < hy j) ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid nx xL xR) (fun i ↦ dx * hx i) Dx ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid ny yL yR) (fun j ↦ dy * hy j) Dy ∧
      IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ κPerp) Mx Rx ∧
      IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ κPerp) My Ry ∧
      τx1 = 1 ∧ τx0 = -(1 + τx2) ∧ 0 ≤ τx2 ∧ τy1 = -(1 / 2 : ℝ) ∧ τy2 = 1 / 2 ∧
      τy0 ≤ -(κPerp / (2 * dy)) * max (hy ⟨0, by omega⟩)⁻¹ (hy ⟨ny - 1, by omega⟩)⁻¹ ∧
      ‖PiF‖ ≤ 1 ∧ ‖PiB‖ ≤ 1 ∧
      (let Pf := PiF * σf.permMatrix ℝ
       let Pb := PiB * σb.permMatrix ℝ
       let Pperp := perpMat dx dy hx hy (by omega) (by omega)
         Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2
       let Ppara := paraMat (H2d dx dy hx hy) τPara κPara Pf Pb
       let A_perp := -(H2d dx dy hx hy * Pperp)
       ‖Pf‖ ≤ 1 ∧ ‖Pb‖ ≤ 1 ∧ Pperp = -(H2d dx dy hx hy)⁻¹ * A_perp ∧
         A_perpᵀ = A_perp ∧ A_perp.PosSemidef ∧
         (∀ u : Fin nx × Fin ny → ℝ,
           u ⬝ᵥ ((H2d dx dy hx hy * Pperp + (H2d dx dy hx hy * Pperp)ᵀ) *ᵥ u) ≤ 0) ∧
         (∀ u : Fin nx × Fin ny → ℝ,
           u ⬝ᵥ ((H2d dx dy hx hy * Ppara + (H2d dx dy hx hy * Ppara)ᵀ) *ᵥ u) ≤ 0)) := by
  obtain ⟨hdx, hdy, hgx, hgy, hhx, hhy, hfx, hfy, hcx, hcy, hτy0, hfac, hsymm, hpsd, hdiss⟩ :=
    sbp21_3x2_repaired_perp
  let σf : Equiv.Perm (Fin 3 × Fin 2) := Equiv.swap (0, 0) (1, 0)
  let σb : Equiv.Perm (Fin 3 × Fin 2) := Equiv.swap (1, 0) (2, 1)
  have hPf : ‖contraPi * σf.permMatrix ℝ‖ ≤ 1 := l2_opNorm_mul_permMatrix_le contraPi_norm_le σf
  have hPb : ‖contraPi * σb.permMatrix ℝ‖ ≤ 1 := l2_opNorm_mul_permMatrix_le contraPi_norm_le σb
  have hpara : ∀ u : Fin 3 × Fin 2 → ℝ,
      u ⬝ᵥ ((H2d 1 1 (sbp21UnitWeights 3) (sbp21UnitWeights 2) *
          paraMat (H2d 1 1 (sbp21UnitWeights 3) (sbp21UnitWeights 2)) 1 1
            (contraPi * σf.permMatrix ℝ) (contraPi * σb.permMatrix ℝ) +
        (H2d 1 1 (sbp21UnitWeights 3) (sbp21UnitWeights 2) *
          paraMat (H2d 1 1 (sbp21UnitWeights 3) (sbp21UnitWeights 2)) 1 1
            (contraPi * σf.permMatrix ℝ) (contraPi * σb.permMatrix ℝ))ᵀ) *ᵥ u) ≤ 0 :=
    paraMat_H2d_dissipative one_pos one_pos hhx hhy zero_le_one zero_le_one hPf hPb
  exact ⟨3, 2, by decide, by decide, 0, 2, 0, 1, 1, 1, 1, 1, 1, -1, 1, 0, -1, -(1 / 2), 1 / 2,
    sbp21UnitWeights 3, sbp21UnitWeights 2, sbp21Diff 3 0 2,
    compatibleSecondDerivOp (fun i ↦ 1 * sbp21UnitWeights 3 i) (fun _ ↦ 1) (sbp21Diff 3 0 2) 0,
    _, 0, sbp21Diff 2 0 1,
    compatibleSecondDerivOp (fun j ↦ 1 * sbp21UnitWeights 2 j) (fun _ ↦ 1) (sbp21Diff 2 0 1) 0,
    _, 0, contraPi, contraPi, σf, σb, by norm_num, zero_lt_one, one_pos, one_pos, hdx.symm,
    hdy.symm, hgx, hgy, one_pos, one_pos, one_pos, hhx, hhy, hfx, hfy, hcx, hcy, rfl,
    by norm_num, le_rfl, rfl, rfl, hτy0, contraPi_norm_le, contraPi_norm_le, hPf, hPb, hfac, hsymm,
    hpsd, hdiss, hpara⟩

/-! ### Literal Theorem 3.1 Counterexamples (`main.tex:424-431`) -/

/-- Disproof of the literal statement of `thm:spsd_perpendicular_diffution_operator`
(`main.tex:424-431`) with $\tau_{x,1} = -1$, $\tau_{y,1} = -\tau_{y,2} = 1/2$, and
$\tau_{y,0} = -\kappa_\perp / (2 h_1)$ (omitting $\Delta y$ and $\max$): on a $2 \times 3$ `sbp21`
grid over $[0, 1] \times [0, 1/5]$, the matrix $\mathbf{A}_{\mathrm{lit}} =
-\mathbf{H}\mathbf{P}_\perp$ is neither symmetric nor positive semidefinite. -/
theorem literal_thm31_disproof :
    ∃ (nx ny : ℕ) (hnx : 2 ≤ nx) (hny : 2 ≤ ny)
      (xL xR yL yR dx dy κPerp τx0 τx1 τx2 τy0 τy1 τy2 : ℝ)
      (hx : Fin nx → ℝ) (hy : Fin ny → ℝ)
      (Dx Dxx Mx Rx : Matrix (Fin nx) (Fin nx) ℝ)
      (Dy Dyy My Ry : Matrix (Fin ny) (Fin ny) ℝ),
      xL < xR ∧ yL < yR ∧ 0 < dx ∧ 0 < dy ∧ 0 < κPerp ∧
      dx = uniformStep nx xL xR ∧ dy = uniformStep ny yL yR ∧
      IsClosedGrid xL xR (uniformGrid nx xL xR) ∧
      IsClosedGrid yL yR (uniformGrid ny yL yR) ∧
      (∀ i, 0 < hx i) ∧ (∀ j, 0 < hy j) ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid nx xL xR) (fun i ↦ dx * hx i) Dx ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid ny yL yR) (fun j ↦ dy * hy j) Dy ∧
      IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ κPerp) Mx Rx ∧
      IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ κPerp) My Ry ∧
      τx1 = -1 ∧ τx0 = -(1 + τx2) ∧ 0 ≤ τx2 ∧ τy1 = 1 / 2 ∧ τy2 = -(1 / 2 : ℝ) ∧
      τy0 = -(κPerp / (2 * hy ⟨0, by omega⟩)) ∧
      (let A_lit := -(H2d dx dy hx hy * perpMat dx dy hx hy (by omega) (by omega)
          Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2)
       A_litᵀ ≠ A_lit ∧ ∃ u : Fin nx × Fin ny → ℝ, u ⬝ᵥ (A_lit *ᵥ u) < 0) := by
  obtain ⟨hdx, hdy, hgx, hgy, hhx, hhy, hfx, hfy, hcx, hcy⟩ := sbp21_2x3_standing
  let hx := sbp21UnitWeights 2; let hy := sbp21UnitWeights 3
  let Dx := sbp21Diff 2 0 1; let Dy := sbp21Diff 3 0 (1 / 5 : ℝ)
  let Dxx := compatibleSecondDerivOp (fun i ↦ 1 * hx i) (fun _ ↦ 1) Dx 0
  let Dyy := compatibleSecondDerivOp (fun j ↦ (1 / 10 : ℝ) * hy j) (fun _ ↦ 1) Dy 0
  let A_lit := -(H2d 1 (1 / 10 : ℝ) hx hy * perpMat 1 (1 / 10 : ℝ) hx hy
    (by decide) (by decide) Dx Dxx Dy Dyy 1 (-1) (-1) (-1) (1 / 2) (-(1 / 2)))
  have hnsym : A_litᵀ ≠ A_lit := fun hsym ↦ by
    have hent := congr_fun (congr_fun hsym (0, 1)) (0, 0)
    rw [Matrix.transpose_apply] at hent
    have hsplit : A_lit =
        xEnergyMat1D 1 hx (by decide) Dx Dxx 1 (-1) (-1) ⊗ₖ scaledWeight1D (1 / 10) hy +
        scaledWeight1D 1 hx ⊗ₖ yEnergyMat1D (1 / 10) hy (by decide) Dy Dyy 1 (-1) (1 / 2)
          (-(1 / 2)) :=
      perpMat_split_kronecker (by decide) (by decide) one_ne_zero (by norm_num)
        (fun i ↦ (hhx i).ne') (fun j ↦ (hhy j).ne') Dx Dxx Dy Dyy
    have h1 : A_lit (0, 0) (0, 1) - A_lit (0, 1) (0, 0) = 10 := by
      rw [hsplit]
      simp [scaledWeight1D_apply, yEnergyMat1D_def, Dyy, Dy, compatibleSecondDerivOp_def,
        e1_sub_en_3, e1_add_en_3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        sbp21Diff_apply, sbp21Stiffness_apply, sbp21Weights_apply, uniformStep_def, hx, hy,
        sbp21UnitWeights, sbpBoundaryOp_apply_of_two_le (by decide : 2 ≤ 3), Fin.sum_univ_three]
      norm_num
    linarith
  exact ⟨2, 3, by decide, by decide, 0, 1, 0, 1 / 5, 1, 1 / 10, 1, -1, -1, 0, -1, 1 / 2,
    -(1 / 2), hx, hy, Dx, Dxx, _, 0, Dy, Dyy, _, 0, zero_lt_one, by norm_num, one_pos,
    by norm_num, one_pos, hdx.symm, hdy.symm, hgx, hgy, hhx, hhy, hfx, hfy, hcx, hcy, rfl,
    by norm_num, le_rfl, rfl, rfl, by norm_num [hy, sbp21UnitWeights], hnsym,
    literal_thm31_2x3_neg_energy (-1) (1 / 2) (-(1 / 2)) (by norm_num)⟩

/-- Even after repairing the symmetry signs ($\tau_{x,1} = 1$, $\tau_{y,1} = -1/2$,
$\tau_{y,2} = 1/2$), the literal $\tau_{y,0}$ formula from `main.tex:426` (omitting $\Delta y$ in
the denominator) on the $2 \times 3$ `sbp21` grid over $[0, 1] \times [0, 1/5]$ produces a
symmetric matrix $\mathbf{A}_{\mathrm{half}}$ that still fails positive semidefiniteness. -/
theorem literal_thm31_missing_dy_disproof :
    ∃ (nx ny : ℕ) (hnx : 2 ≤ nx) (hny : 2 ≤ ny)
      (xL xR yL yR dx dy κPerp τx0 τx1 τx2 τy0 τy1 τy2 : ℝ)
      (hx : Fin nx → ℝ) (hy : Fin ny → ℝ)
      (Dx Dxx Mx Rx : Matrix (Fin nx) (Fin nx) ℝ)
      (Dy Dyy My Ry : Matrix (Fin ny) (Fin ny) ℝ),
      xL < xR ∧ yL < yR ∧ 0 < dx ∧ 0 < dy ∧ 0 < κPerp ∧
      dx = uniformStep nx xL xR ∧ dy = uniformStep ny yL yR ∧
      IsClosedGrid xL xR (uniformGrid nx xL xR) ∧
      IsClosedGrid yL yR (uniformGrid ny yL yR) ∧
      (∀ i, 0 < hx i) ∧ (∀ j, 0 < hy j) ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid nx xL xR) (fun i ↦ dx * hx i) Dx ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid ny yL yR) (fun j ↦ dy * hy j) Dy ∧
      IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ κPerp) Mx Rx ∧
      IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ κPerp) My Ry ∧
      τx1 = 1 ∧ τx0 = -(1 + τx2) ∧ 0 ≤ τx2 ∧ τy1 = -(1 / 2 : ℝ) ∧ τy2 = 1 / 2 ∧
      τy0 = -(κPerp / (2 * hy ⟨0, by omega⟩)) ∧
      (let A_half := -(H2d dx dy hx hy * perpMat dx dy hx hy (by omega) (by omega)
          Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2)
       A_halfᵀ = A_half ∧ ∃ u : Fin nx × Fin ny → ℝ, u ⬝ᵥ (A_half *ᵥ u) < 0) := by
  obtain ⟨hdx, hdy, hgx, hgy, hhx, hhy, hfx, hfy, hcx, hcy⟩ := sbp21_2x3_standing
  let hx := sbp21UnitWeights 2; let hy := sbp21UnitWeights 3
  let Dx := sbp21Diff 2 0 1; let Dy := sbp21Diff 3 0 (1 / 5 : ℝ)
  let Dxx := compatibleSecondDerivOp (fun i ↦ 1 * hx i) (fun _ ↦ 1) Dx 0
  let Dyy := compatibleSecondDerivOp (fun j ↦ (1 / 10 : ℝ) * hy j) (fun _ ↦ 1) Dy 0
  let A_half := -(H2d 1 (1 / 10 : ℝ) hx hy * perpMat 1 (1 / 10 : ℝ) hx hy
    (by decide) (by decide) Dx Dxx Dy Dyy 1 (-1) 1 (-1) (-(1 / 2)) (1 / 2))
  have hsymm : A_halfᵀ = A_half := by
    have hx_sq := x_part_eq_square (dx := 1) (dy := 1 / 10) (hx := hx) (hy := hy) (τx0 := -1)
      (τx2 := 0) hcx (by decide : 2 ≤ 2) one_ne_zero (fun i ↦ (hhx i).ne') rfl (by norm_num)
    have hy_kr := y_part_eq_kronecker (nx := 2) (dx := 1) (dy := 1 / 10) (hx := hx) (κPerp := 1)
      (τy0 := -1) (τy1 := -(1 / 2)) (τy2 := 1 / 2) Dy Dyy (by decide) (by norm_num)
      (fun j ↦ (hhy j).ne')
    have hy_T := yEnergyMat1D_transpose (τy0 := -1) hcy (by decide : 2 ≤ 3) rfl rfl
    have hsplit : A_half =
        (-(H2d 1 (1 / 10 : ℝ) hx hy * (Dxx2d Dxx 3 + satXMat 1 hx (by decide) 3 Dx 1 (-1) 1))) +
        (-(H2d 1 (1 / 10 : ℝ) hx hy *
          (Dyy2d 2 Dyy + satYMat 2 (1 / 10) hy (by decide) Dy 1 (-1) (-(1 / 2)) (1 / 2)))) := by
      dsimp only [A_half]
      rw [perpMat_def, add_right_comm _ (Dyy2d 2 Dyy), add_assoc, Matrix.mul_add, neg_add]
    rw [hsplit, hx_sq, hy_kr, Matrix.transpose_add]; congr 1
    · simp only [zero_mul, zero_smul, add_zero, one_smul, Matrix.zero_kronecker,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [show (H2d 1 (1 / 10 : ℝ) hx hy)ᵀ = H2d 1 (1 / 10 : ℝ) hx hy by
        rw [H2d_eq_diagonal, Matrix.diagonal_transpose]]
    · rw [← Matrix.kroneckerMap_transpose, show (scaledWeight1D 1 hx)ᵀ = scaledWeight1D 1 hx by
        rw [scaledWeight1D_def, Matrix.diagonal_transpose], hy_T]
  exact ⟨2, 3, by decide, by decide, 0, 1, 0, 1 / 5, 1, 1 / 10, 1, -1, 1, 0, -1, -(1 / 2),
    1 / 2, hx, hy, Dx, Dxx, _, 0, Dy, Dyy, _, 0, zero_lt_one, by norm_num, one_pos,
    by norm_num, one_pos, hdx.symm, hdy.symm, hgx, hgy, hhx, hhy, hfx, hfy, hcx, hcy, rfl,
    by norm_num, le_rfl, rfl, rfl, by norm_num [hy, sbp21UnitWeights], hsymm,
    literal_thm31_2x3_neg_energy 1 (-(1 / 2)) (1 / 2) (by norm_num)⟩

/-! ### Theorem 3.5 Split-Scheme Counterexamples (`main.tex:662-671`) -/

private noncomputable def f_v4 : Fin 3 × Fin 2 → ℝ := fun p ↦ if p.1.1 = 1 then -95 else 77
private noncomputable def g_v4 : Fin 3 × Fin 2 → ℝ := fun p ↦ if p.1.1 = 1 then -86 else 86

private lemma step_v4_base :
    let H := H2d 1 1 (sbp21UnitWeights 3) (sbp21UnitWeights 2)
    let Pf := contraPi * (1 : Equiv.Perm (Fin 3 × Fin 2)).permMatrix ℝ
    IsSplitStep H sbp3x2Pperp Pf Pf (1 / 2) 1 1 1 f_v4 g_v4 ((86 / 85 : ℝ) • f_v4) 0 0 := by
  intro H Pf
  have hPperp_g : sbp3x2Pperp *ᵥ g_v4 = 0 :=
    (sbp21_x3_constY_perpAction 86 (-86)).trans (by ext; norm_num)
  have hPperp_f : sbp3x2Pperp *ᵥ f_v4 = fun _ ↦ 18 :=
    (sbp21_x3_constY_perpAction 77 (-95)).trans (by ext; norm_num)
  have hPi_g : Pf *ᵥ g_v4 = fun p ↦ if p.1.1 = 1 then -(1720 / 17 : ℝ) else 1290 / 17 := by
    rw [show Pf = contraPi by simp [Pf]]
    ext ⟨i, j⟩
    simp only [contraPi, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, contraW, g_v4]
    fin_cases i <;> norm_num
  rw [isSplitStep_iff]; refine ⟨?_, ?_⟩
  · rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, hPperp_g, hPperp_f]
    simp only [smul_zero, add_zero, sub_zero]
    ext ⟨i, j⟩; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> norm_num [g_v4, f_v4]
  · rw [hPi_g, show H⁻¹ = Matrix.diagonal (fun p : Fin 3 × Fin 2 ↦
        if p.1.1 = 1 then (2 : ℝ) else 4) from sbp3x2H_inv]
    ext ⟨i, j⟩
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    fin_cases i <;> norm_num [f_v4, g_v4]

/-- Single-step simultaneous $\|\cdot\|_H$ and $\|\cdot\|_{l_2}$ norm growth refuting
`theo:fully-discrete_stability_split_form` (`main.tex:662-671`) under ALL standing and local
hypotheses: on the $3 \times 2$ `sbp21` grid with Crank–Nicolson $\theta = 1/2$, $\Delta t = 1$,
$\tau_\parallel = \kappa_\parallel = 1$, and symmetric rank-1 contraction
$\mathbf{\Pi}_f = \mathbf{\Pi}_b$, $\mathbf{u}^1 = (86 / 85)\mathbf{f}$ grows strictly in both
$\|\cdot\|_H$ and $\|\cdot\|_{l_2}$. -/
theorem thm35_split_stability_disproof :
    ∃ (nx ny : ℕ) (hnx : 2 ≤ nx) (hny : 2 ≤ ny)
      (xL xR yL yR dx dy κPerp κPara τPara θ dt τx0 τx1 τx2 τy0 τy1 τy2 : ℝ)
      (hx : Fin nx → ℝ) (hy : Fin ny → ℝ)
      (Dx Dxx Mx Rx : Matrix (Fin nx) (Fin nx) ℝ)
      (Dy Dyy My Ry : Matrix (Fin ny) (Fin ny) ℝ)
      (PiF PiB : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ)
      (σf σb : Equiv.Perm (Fin nx × Fin ny))
      (f u_half u_1 : Fin nx × Fin ny → ℝ),
      xL < xR ∧ yL < yR ∧ 0 < dx ∧ 0 < dy ∧
      dx = uniformStep nx xL xR ∧ dy = uniformStep ny yL yR ∧
      IsClosedGrid xL xR (uniformGrid nx xL xR) ∧
      IsClosedGrid yL yR (uniformGrid ny yL yR) ∧
      0 < κPerp ∧ 0 < κPara ∧ 0 < τPara ∧ 1 / 2 ≤ θ ∧ θ ≤ 1 ∧ 0 < dt ∧
      (∀ i, 0 < hx i) ∧ (∀ j, 0 < hy j) ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid nx xL xR) (fun i ↦ dx * hx i) Dx ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid ny yL yR) (fun j ↦ dy * hy j) Dy ∧
      IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ κPerp) Mx Rx ∧
      IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ κPerp) My Ry ∧
      τx1 = 1 ∧ τx0 = -(1 + τx2) ∧ 0 ≤ τx2 ∧ τy1 = -(1 / 2 : ℝ) ∧ τy2 = 1 / 2 ∧
      τy0 ≤ -(κPerp / (2 * dy)) * max (hy ⟨0, by omega⟩)⁻¹ (hy ⟨ny - 1, by omega⟩)⁻¹ ∧
      ‖PiF‖ ≤ 1 ∧ ‖PiB‖ ≤ 1 ∧
      (let H := H2d dx dy hx hy
       let Pf := PiF * σf.permMatrix ℝ
       let Pb := PiB * σb.permMatrix ℝ
       let Pperp := perpMat dx dy hx hy (by omega) (by omega)
         Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2
       let Ppara := paraMat H τPara κPara Pf Pb
       ‖Pf‖ ≤ 1 ∧ ‖Pb‖ ≤ 1 ∧
       (-(H * Pperp)).PosSemidef ∧
       (∀ u : Fin nx × Fin ny → ℝ, u ⬝ᵥ ((H * Pperp + (H * Pperp)ᵀ) *ᵥ u) ≤ 0) ∧
       (∀ u : Fin nx × Fin ny → ℝ, u ⬝ᵥ ((H * Ppara + (H * Ppara)ᵀ) *ᵥ u) ≤ 0) ∧
       IsSplitStep H Pperp Pf Pb θ dt τPara κPara f u_half u_1 0 0 ∧
       normH H f < normH H u_1 ∧ normL2 dx dy f < normL2 dx dy u_1) := by
  obtain ⟨hdx, hdy, hgx, hgy, hhx, hhy, hfx, hfy, hcx, hcy, hτy0, _, _, hpsd, hdiss⟩ :=
    sbp21_3x2_repaired_perp
  let H := H2d 1 1 (sbp21UnitWeights 3) (sbp21UnitWeights 2)
  let σ1 : Equiv.Perm (Fin 3 × Fin 2) := 1
  have hPf : ‖contraPi * σ1.permMatrix ℝ‖ ≤ 1 := by simpa [σ1] using contraPi_norm_le
  have hpara := paraMat_H2d_dissipative one_pos one_pos hhx hhy zero_le_one zero_le_one hPf hPf
  have hH_pos := H2d_posDef one_pos one_pos hhx hhy
  have hf_H_sq : normH H f_v4 ^ 2 = 14954 := by
    rw [show f_v4 = fun p : Fin 3 × Fin 2 ↦ if p.1.1 = 1 then -95 else 77 from rfl,
      normH_unit_sq_3x2_constY]; norm_num
  have hf_H_pos : 0 < normH H f_v4 :=
    (normH_nonneg H f_v4).lt_of_ne' fun h ↦ by rw [h] at hf_H_sq; norm_num at hf_H_sq
  have hf_L2_sq : normL2 1 1 f_v4 ^ 2 = 41766 := by
    rw [show f_v4 = fun p : Fin 3 × Fin 2 ↦ if p.1.1 = 1 then -95 else 77 from rfl,
      normL2_unit_sq_3x2_constY]; norm_num
  have hf_L2_pos : 0 < normL2 1 1 f_v4 :=
    (normL2_nonneg 1 1 f_v4).lt_of_ne' fun h ↦ by rw [h] at hf_L2_sq; norm_num at hf_L2_sq
  have hgrowH : normH H f_v4 < normH H ((86 / 85 : ℝ) • f_v4) := by
    rw [normH_smul hH_pos.posSemidef (by norm_num)]
    exact (lt_mul_iff_one_lt_left hf_H_pos).mpr (by norm_num)
  have hgrowL2 : normL2 1 1 f_v4 < normL2 1 1 ((86 / 85 : ℝ) • f_v4) := by
    rw [normL2_smul zero_le_one zero_le_one (by norm_num)]
    exact (lt_mul_iff_one_lt_left hf_L2_pos).mpr (by norm_num)
  exact ⟨3, 2, by decide, by decide, 0, 2, 0, 1, 1, 1, 1, 1, 1, 1 / 2, 1, -1, 1, 0, -1,
    -(1 / 2), 1 / 2, sbp21UnitWeights 3, sbp21UnitWeights 2, sbp21Diff 3 0 2, sbpDxx 3 0 2 1,
    _, 0, sbp21Diff 2 0 1, sbpDxx 2 0 1 1, _, 0, contraPi, contraPi, σ1, σ1, f_v4, g_v4,
    (86 / 85 : ℝ) • f_v4, by norm_num, zero_lt_one, one_pos, one_pos, hdx.symm, hdy.symm,
    hgx, hgy, one_pos, one_pos, one_pos, le_rfl, by norm_num, one_pos, hhx, hhy, hfx, hfy,
    hcx, hcy, rfl, by norm_num, le_rfl, rfl, rfl, hτy0, contraPi_norm_le, contraPi_norm_le,
    hPf, hPf, hpsd, hdiss, hpara, step_v4_base, hgrowH, hgrowL2⟩

/-- Unbounded exponential blowup refuting any time-uniform bound in $\|\cdot\|_H$ or
$\|\cdot\|_{l_2}$ for `theo:fully-discrete_stability_split_form` (`main.tex:662-671`) under
ALL standing and local hypotheses: on the $3 \times 2$ `sbp21` grid with $\theta = 1/2$,
$\Delta t = 1$, $\tau_\parallel = \kappa_\parallel = 1$, and symmetric rank-1 contraction
$\mathbf{\Pi}_f = \mathbf{\Pi}_b$, the trajectory satisfies
$\|\mathbf{u}^l\| = (86 / 85)^l \|\mathbf{f}\|$ in both $\|\cdot\|_H$ and $\|\cdot\|_{l_2}$
and exceeds $C \|\mathbf{f}\|$ for every $C \in \mathbb{R}$. -/
theorem thm35_split_stability_unbounded_blowup :
    ∃ (nx ny : ℕ) (hnx : 2 ≤ nx) (hny : 2 ≤ ny)
      (xL xR yL yR dx dy κPerp κPara τPara θ dt τx0 τx1 τx2 τy0 τy1 τy2 : ℝ)
      (hx : Fin nx → ℝ) (hy : Fin ny → ℝ)
      (Dx Dxx Mx Rx : Matrix (Fin nx) (Fin nx) ℝ)
      (Dy Dyy My Ry : Matrix (Fin ny) (Fin ny) ℝ)
      (PiF PiB : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ)
      (σf σb : Equiv.Perm (Fin nx × Fin ny))
      (f : Fin nx × Fin ny → ℝ) (u u_half : ℕ → Fin nx × Fin ny → ℝ),
      xL < xR ∧ yL < yR ∧ 0 < dx ∧ 0 < dy ∧
      dx = uniformStep nx xL xR ∧ dy = uniformStep ny yL yR ∧
      IsClosedGrid xL xR (uniformGrid nx xL xR) ∧
      IsClosedGrid yL yR (uniformGrid ny yL yR) ∧
      0 < κPerp ∧ 0 < κPara ∧ 0 < τPara ∧ 1 / 2 ≤ θ ∧ θ ≤ 1 ∧ 0 < dt ∧
      (∀ i, 0 < hx i) ∧ (∀ j, 0 < hy j) ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid nx xL xR) (fun i ↦ dx * hx i) Dx ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid ny yL yR) (fun j ↦ dy * hy j) Dy ∧
      IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ κPerp) Mx Rx ∧
      IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ κPerp) My Ry ∧
      τx1 = 1 ∧ τx0 = -(1 + τx2) ∧ 0 ≤ τx2 ∧ τy1 = -(1 / 2 : ℝ) ∧ τy2 = 1 / 2 ∧
      τy0 ≤ -(κPerp / (2 * dy)) * max (hy ⟨0, by omega⟩)⁻¹ (hy ⟨ny - 1, by omega⟩)⁻¹ ∧
      ‖PiF‖ ≤ 1 ∧ ‖PiB‖ ≤ 1 ∧
      (let H := H2d dx dy hx hy
       let Pf := PiF * σf.permMatrix ℝ
       let Pb := PiB * σb.permMatrix ℝ
       let Pperp := perpMat dx dy hx hy (by omega) (by omega)
         Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2
       let Ppara := paraMat H τPara κPara Pf Pb
       ‖Pf‖ ≤ 1 ∧ ‖Pb‖ ≤ 1 ∧
       (-(H * Pperp)).PosSemidef ∧
       (∀ v : Fin nx × Fin ny → ℝ, v ⬝ᵥ ((H * Pperp + (H * Pperp)ᵀ) *ᵥ v) ≤ 0) ∧
       (∀ v : Fin nx × Fin ny → ℝ, v ⬝ᵥ ((H * Ppara + (H * Ppara)ᵀ) *ᵥ v) ≤ 0) ∧
       u 0 = f ∧
       (∀ l : ℕ, IsSplitStep H Pperp Pf Pb θ dt τPara κPara (u l) (u_half l) (u (l + 1)) 0 0) ∧
       (∀ l : ℕ, normH H (u l) = (86 / 85 : ℝ) ^ l * normH H f) ∧
       (∀ l : ℕ, normL2 dx dy (u l) = (86 / 85 : ℝ) ^ l * normL2 dx dy f) ∧
       (∀ C : ℝ, ∃ l : ℕ,
         C * normH H f < normH H (u l) ∧ C * normL2 dx dy f < normL2 dx dy (u l))) := by
  obtain ⟨hdx, hdy, hgx, hgy, hhx, hhy, hfx, hfy, hcx, hcy, hτy0, _, _, hpsd, hdiss⟩ :=
    sbp21_3x2_repaired_perp
  let H := H2d 1 1 (sbp21UnitWeights 3) (sbp21UnitWeights 2)
  let σ1 : Equiv.Perm (Fin 3 × Fin 2) := 1
  let u : ℕ → Fin 3 × Fin 2 → ℝ := fun l ↦ ((86 / 85 : ℝ) ^ l) • f_v4
  let u_half : ℕ → Fin 3 × Fin 2 → ℝ := fun l ↦ ((86 / 85 : ℝ) ^ l) • g_v4
  have hPf : ‖contraPi * σ1.permMatrix ℝ‖ ≤ 1 := by simpa [σ1] using contraPi_norm_le
  have hpara := paraMat_H2d_dissipative one_pos one_pos hhx hhy zero_le_one zero_le_one hPf hPf
  have hH_pos := H2d_posDef one_pos one_pos hhx hhy
  have hstep : ∀ l : ℕ, IsSplitStep H sbp3x2Pperp (contraPi * σ1.permMatrix ℝ)
      (contraPi * σ1.permMatrix ℝ) (1 / 2) 1 1 1 (u l) (u_half l) (u (l + 1)) 0 0 := fun l ↦ by
    dsimp only [u, u_half]
    rw [pow_succ, mul_smul]
    exact isSplitStep_smul_zero step_v4_base _
  have hnormH : ∀ l : ℕ, normH H (u l) = (86 / 85 : ℝ) ^ l * normH H f_v4 := fun l ↦
    normH_smul hH_pos.posSemidef (by positivity) f_v4
  have hnormL2 : ∀ l : ℕ, normL2 1 1 (u l) = (86 / 85 : ℝ) ^ l * normL2 1 1 f_v4 := fun l ↦
    normL2_smul zero_le_one zero_le_one (by positivity) f_v4
  have hf_H_sq : normH H f_v4 ^ 2 = 14954 := by
    rw [show f_v4 = fun p : Fin 3 × Fin 2 ↦ if p.1.1 = 1 then -95 else 77 from rfl,
      normH_unit_sq_3x2_constY]; norm_num
  have hf_H_pos : 0 < normH H f_v4 :=
    (normH_nonneg H f_v4).lt_of_ne' fun h ↦ by rw [h] at hf_H_sq; norm_num at hf_H_sq
  have hf_L2_sq : normL2 1 1 f_v4 ^ 2 = 41766 := by
    rw [show f_v4 = fun p : Fin 3 × Fin 2 ↦ if p.1.1 = 1 then -95 else 77 from rfl,
      normL2_unit_sq_3x2_constY]; norm_num
  have hf_L2_pos : 0 < normL2 1 1 f_v4 :=
    (normL2_nonneg 1 1 f_v4).lt_of_ne' fun h ↦ by rw [h] at hf_L2_sq; norm_num at hf_L2_sq
  have hblowup : ∀ C : ℝ, ∃ l : ℕ,
      C * normH H f_v4 < normH H (u l) ∧ C * normL2 1 1 f_v4 < normL2 1 1 (u l) := fun C ↦ by
    obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 86 / 85)
    exact ⟨l, (hnormH l).symm ▸ mul_lt_mul_of_pos_right hl hf_H_pos,
      (hnormL2 l).symm ▸ mul_lt_mul_of_pos_right hl hf_L2_pos⟩
  exact ⟨3, 2, by decide, by decide, 0, 2, 0, 1, 1, 1, 1, 1, 1, 1 / 2, 1, -1, 1, 0, -1,
    -(1 / 2), 1 / 2, sbp21UnitWeights 3, sbp21UnitWeights 2, sbp21Diff 3 0 2, sbpDxx 3 0 2 1,
    _, 0, sbp21Diff 2 0 1, sbpDxx 2 0 1 1, _, 0, contraPi, contraPi, σ1, σ1, f_v4, u, u_half,
    by norm_num, zero_lt_one, one_pos, one_pos, hdx.symm, hdy.symm, hgx, hgy, one_pos, one_pos,
    one_pos, le_rfl, by norm_num, one_pos, hhx, hhy, hfx, hfy, hcx, hcy, rfl, by norm_num, le_rfl,
    rfl, rfl, hτy0, contraPi_norm_le, contraPi_norm_le, hPf, hPf, hpsd,
    hdiss, hpara, by simp [u], hstep, hnormH, hnormL2, hblowup⟩

/-- Pure-permutation single-step $\|\cdot\|_H$-norm growth refuting
`theo:fully-discrete_stability_split_form` (`main.tex:662-671`) even with identity interpolation
$\mathbf{\Pi}_f = \mathbf{\Pi}_b = \mathbf{I}$ and backward Euler $\theta = 1$: on the
$3 \times 2$ `sbp21` grid with $\Delta t = 1/10$, $\tau_\parallel = 50$, $\kappa_\parallel = 1$,
and column swap $\sigma_f = \sigma_b$, $\|\mathbf{f}\|_H^2 = 127008 < 159422 =
\|\mathbf{u}^1\|_H^2$. -/
theorem thm35_perm_singleStep_normH_disproof :
    ∃ (nx ny : ℕ) (hnx : 2 ≤ nx) (hny : 2 ≤ ny)
      (xL xR yL yR dx dy κPerp κPara τPara θ dt τx0 τx1 τx2 τy0 τy1 τy2 : ℝ)
      (hx : Fin nx → ℝ) (hy : Fin ny → ℝ)
      (Dx Dxx Mx Rx : Matrix (Fin nx) (Fin nx) ℝ)
      (Dy Dyy My Ry : Matrix (Fin ny) (Fin ny) ℝ)
      (PiF PiB : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ)
      (σf σb : Equiv.Perm (Fin nx × Fin ny))
      (f u_half u_1 : Fin nx × Fin ny → ℝ),
      xL < xR ∧ yL < yR ∧ 0 < dx ∧ 0 < dy ∧
      dx = uniformStep nx xL xR ∧ dy = uniformStep ny yL yR ∧
      IsClosedGrid xL xR (uniformGrid nx xL xR) ∧
      IsClosedGrid yL yR (uniformGrid ny yL yR) ∧
      0 < κPerp ∧ 0 < κPara ∧ 0 < τPara ∧ 1 / 2 ≤ θ ∧ θ ≤ 1 ∧ 0 < dt ∧
      (∀ i, 0 < hx i) ∧ (∀ j, 0 < hy j) ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid nx xL xR) (fun i ↦ dx * hx i) Dx ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid ny yL yR) (fun j ↦ dy * hy j) Dy ∧
      IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ κPerp) Mx Rx ∧
      IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ κPerp) My Ry ∧
      τx1 = 1 ∧ τx0 = -(1 + τx2) ∧ 0 ≤ τx2 ∧ τy1 = -(1 / 2 : ℝ) ∧ τy2 = 1 / 2 ∧
      τy0 ≤ -(κPerp / (2 * dy)) * max (hy ⟨0, by omega⟩)⁻¹ (hy ⟨ny - 1, by omega⟩)⁻¹ ∧
      PiF = 1 ∧ PiB = 1 ∧ θ = 1 ∧ ‖PiF‖ ≤ 1 ∧ ‖PiB‖ ≤ 1 ∧
      (let H := H2d dx dy hx hy
       let Pf := PiF * σf.permMatrix ℝ
       let Pb := PiB * σb.permMatrix ℝ
       let Pperp := perpMat dx dy hx hy (by omega) (by omega)
         Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2
       let Ppara := paraMat H τPara κPara Pf Pb
       ‖Pf‖ ≤ 1 ∧ ‖Pb‖ ≤ 1 ∧
       (-(H * Pperp)).PosSemidef ∧
       (∀ u : Fin nx × Fin ny → ℝ, u ⬝ᵥ ((H * Pperp + (H * Pperp)ᵀ) *ᵥ u) ≤ 0) ∧
       (∀ u : Fin nx × Fin ny → ℝ, u ⬝ᵥ ((H * Ppara + (H * Ppara)ᵀ) *ᵥ u) ≤ 0) ∧
       IsSplitStep H Pperp Pf Pb θ dt τPara κPara f u_half u_1 0 0 ∧
       normH H f < normH H u_1) := by
  obtain ⟨hdx, hdy, hgx, hgy, hhx, hhy, hfx, hfy, hcx, hcy, hτy0, _, _, hpsd, hdiss⟩ :=
    sbp21_3x2_repaired_perp
  let H := H2d 1 1 (sbp21UnitWeights 3) (sbp21UnitWeights 2)
  let σ : Equiv.Perm (Fin 3 × Fin 2) :=
    Equiv.swap ((0 : Fin 3), (0 : Fin 2)) (1, 0) *
      Equiv.swap ((0 : Fin 3), (1 : Fin 2)) (1, 1)
  let f : Fin 3 × Fin 2 → ℝ := fun p ↦ if p.1.1 = 0 then 504 else 0
  let u_half : Fin 3 × Fin 2 → ℝ :=
    fun p ↦ if p.1.1 = 0 then 441 else if p.1.1 = 1 then -21 else 21
  let u_1 : Fin 3 × Fin 2 → ℝ :=
    fun p ↦ if p.1.1 = 0 then 1 else if p.1.1 = 1 then 399 else 21
  have hP : ‖(1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) * σ.permMatrix ℝ‖ ≤ 1 :=
    l2_opNorm_mul_permMatrix_le l2_opNorm_one_le σ
  have hpara := paraMat_H2d_dissipative (τPara := 50) (κPara := 1) one_pos one_pos hhx hhy
    (by norm_num) zero_le_one hP hP
  have hPperp : sbp3x2Pperp *ᵥ u_half =
      fun p ↦ if p.1 = 0 then -630 else if p.1 = 1 then -210 else 210 := by
    have h := sbp21_x3_constY_perpAction_general
      (fun i : Fin 3 ↦ if i.1 = 0 then 441 else if i.1 = 1 then -21 else 21)
    rw [show u_half = fun p : Fin 3 × Fin 2 ↦
        (fun i : Fin 3 ↦ if i.1 = 0 then 441 else if i.1 = 1 then -21 else 21) p.1 from rfl, h]
    ext ⟨i, j⟩; fin_cases i <;> norm_num
  have hPf_u : ((1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) * σ.permMatrix ℝ) *ᵥ u_half =
      fun p ↦ if p.1.1 = 0 then -21 else if p.1.1 = 1 then 441 else 21 := by
    rw [one_mul, Matrix.permMatrix_mulVec]
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    have hσ0 (j : Fin 2) : σ (0, j) = (1, j) := by
      fin_cases j <;> simp [σ, Equiv.swap_apply_def]
    have hσ1 (j : Fin 2) : σ (1, j) = (0, j) := by
      fin_cases j <;> simp [σ, Equiv.swap_apply_def]
    have hσ2 (j : Fin 2) : σ (2, j) = (2, j) := by
      dsimp only [σ, Equiv.Perm.mul_apply]
      have h2_in : Equiv.swap ((0 : Fin 3), (1 : Fin 2)) (1, 1) (2, j) = (2, j) :=
        Equiv.swap_apply_of_ne_of_ne (mt (congr_arg Prod.fst) h20) (mt (congr_arg Prod.fst) h21)
      rw [h2_in]
      exact Equiv.swap_apply_of_ne_of_ne (mt (congr_arg Prod.fst) h20)
        (mt (congr_arg Prod.fst) h21)
    ext ⟨i, j⟩
    dsimp only [Function.comp_apply]
    fin_cases i
    · exact (congr_arg u_half (hσ0 j)).trans (by norm_num [u_half])
    · exact (congr_arg u_half (hσ1 j)).trans (by norm_num [u_half])
    · exact (congr_arg u_half (hσ2 j)).trans (by norm_num [u_half])
  have hstep : IsSplitStep H sbp3x2Pperp (1 * σ.permMatrix ℝ) (1 * σ.permMatrix ℝ)
      1 (1 / 10) 50 1 f u_half u_1 0 0 := by
    rw [isSplitStep_iff]; refine ⟨?_, ?_⟩
    · rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, hPperp]
      simp only [smul_zero, add_zero]
      ext ⟨i, j⟩; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases i <;> norm_num [u_half, f]
    · rw [hPf_u, show H⁻¹ = Matrix.diagonal (fun p : Fin 3 × Fin 2 ↦
          if p.1.1 = 1 then (2 : ℝ) else 4) from sbp3x2H_inv]
      ext ⟨i, j⟩
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
      fin_cases i <;> norm_num [u_1, u_half]
  have hH_pos := H2d_posDef one_pos one_pos hhx hhy
  have hf_sq : normH H f ^ 2 = 127008 := by
    rw [normH_sq_eq_dotProduct hH_pos.posSemidef, H2d_eq_diagonal]
    simp [f, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two,
      sbp21UnitWeights]; norm_num
  have hu1_sq : normH H u_1 ^ 2 = 159422 := by
    rw [normH_sq_eq_dotProduct hH_pos.posSemidef, H2d_eq_diagonal]
    simp [u_1, dotProduct, Matrix.mulVec_diagonal, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two, sbp21UnitWeights]; norm_num
  have hgrowth : normH H f < normH H u_1 :=
    lt_of_pow_lt_pow_left₀ 2 (normH_nonneg _ _) (by rw [hf_sq, hu1_sq]; norm_num)
  exact ⟨3, 2, by decide, by decide, 0, 2, 0, 1, 1, 1, 1, 1, 50, 1, 1 / 10, -1, 1, 0, -1,
    -(1 / 2), 1 / 2, sbp21UnitWeights 3, sbp21UnitWeights 2, sbp21Diff 3 0 2, sbpDxx 3 0 2 1,
    _, 0, sbp21Diff 2 0 1, sbpDxx 2 0 1 1, _, 0, 1, 1, σ, σ, f, u_half, u_1, by norm_num,
    zero_lt_one, one_pos, one_pos, hdx.symm, hdy.symm, hgx, hgy, one_pos, one_pos,
    by norm_num, by norm_num, le_rfl, by norm_num, hhx, hhy, hfx, hfy, hcx, hcy, rfl,
    by norm_num, le_rfl, rfl, rfl, hτy0, rfl, rfl, rfl, l2_opNorm_one_le, l2_opNorm_one_le,
    hP, hP, hpsd, hdiss, hpara, hstep, hgrowth⟩

/-! ### Algorithm 1 Conjugate Gradient Counterexample (`alg:cg`, `main.tex:1688, 1693`) -/

/-- Disproof of the literal `alg:cg` recurrence and termination guard (`main.tex:1688, 1693`):
on $\mathrm{Fin}\;3$ with $\mathbf{H} = I$, $\mathbf{A} = \mathrm{diag}(1, 2, 4) =
I - \mathbf{P}_\perp$, $\mathbf{b} = (1, 1, 1)^T$, and $\mathbf{u}_0 = 0$, the literal
`≤` while-loop guard exits at step $0$, and both the pre-update ($\mathbf{r}_0$) and
post-update ($\mathbf{r}_1$) readings of $\beta_k = (\mathbf{r}_k^T \mathbf{H}\mathbf{A}
\mathbf{r}_k) / (\mathbf{d}_k^T \mathbf{H}\mathbf{A}\mathbf{d}_k)$ fail
$(\mathbf{H}\mathbf{A})$-conjugacy $\mathbf{d}_1^T \mathbf{H}\mathbf{A}\mathbf{d}_0 = 0$. -/
theorem alg1_cg_beta_conjugacy_disproof :
    ∃ (H A : Matrix (Fin 3) (Fin 3) ℝ) (b u_0 : Fin 3 → ℝ),
      H.PosDef ∧ (H * A).PosDef ∧
      (∃ (Pperp : Matrix (Fin 3) (Fin 3) ℝ) (dt : ℝ),
        0 < dt ∧ (-(H * Pperp)).PosSemidef ∧ A = cgSystemMat Pperp dt) ∧
      (let r_0 := A *ᵥ u_0 - b
       let d_0 := -r_0
       let denom := d_0 ⬝ᵥ (H *ᵥ (A *ᵥ d_0))
       let α_0 := -(r_0 ⬝ᵥ (H *ᵥ d_0)) / denom
       let u_1 := u_0 + α_0 • d_0
       let r_1 := A *ᵥ u_1 - b
       let β_pre := (r_0 ⬝ᵥ (H *ᵥ (A *ᵥ r_0))) / denom
       let β_post := (r_1 ⬝ᵥ (H *ᵥ (A *ᵥ r_1))) / denom
       r_0 ≠ 0 ∧ d_0 ≠ 0 ∧ r_1 ≠ 0 ∧ 0 < denom ∧
       (∀ rtol : ℝ, 0 ≤ rtol → ¬ normH H r_0 ≤ rtol * normH H u_0) ∧
       (-r_1 + β_pre • d_0) ⬝ᵥ (H *ᵥ (A *ᵥ d_0)) ≠ 0 ∧
       (-r_1 + β_post • d_0) ⬝ᵥ (H *ᵥ (A *ᵥ d_0)) ≠ 0) := by
  let H : Matrix (Fin 3) (Fin 3) ℝ := 1
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 4]
  let Pperp : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, -1, -3]
  let b : Fin 3 → ℝ := ![1, 1, 1]; let u_0 : Fin 3 → ℝ := 0
  have hH : H.PosDef := Matrix.PosDef.one
  have hHA : (H * A).PosDef := by
    rw [Matrix.one_mul]; exact Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hPperp : (-(H * Pperp)).PosSemidef := by
    dsimp only [H, Pperp]
    rw [Matrix.one_mul, show -(Matrix.diagonal (![0, -1, -3] : Fin 3 → ℝ)) =
      Matrix.diagonal ![0, 1, 3] by ext i j; fin_cases i <;> fin_cases j <;> simp]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA_cg : A = cgSystemMat Pperp 1 := by
    rw [cgSystemMat_def, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Pperp] <;> norm_num
  let r_0 := A *ᵥ u_0 - b; let d_0 := -r_0; let denom := d_0 ⬝ᵥ (H *ᵥ (A *ᵥ d_0))
  let α_0 := -(r_0 ⬝ᵥ (H *ᵥ d_0)) / denom; let u_1 := u_0 + α_0 • d_0; let r_1 := A *ᵥ u_1 - b
  let β_pre := (r_0 ⬝ᵥ (H *ᵥ (A *ᵥ r_0))) / denom; let β_post := (r_1 ⬝ᵥ (H *ᵥ (A *ᵥ r_1))) / denom
  have hr0_eq : r_0 = ![-1, -1, -1] := by ext i; fin_cases i <;> simp [r_0, A, u_0, b]
  have hd0_eq : d_0 = ![1, 1, 1] := by ext i; fin_cases i <;> simp [d_0, hr0_eq]
  have hHA_mul (v : Fin 3 → ℝ) : v ⬝ᵥ (H *ᵥ (A *ᵥ v)) = v 0 ^ 2 + 2 * v 1 ^ 2 + 4 * v 2 ^ 2 := by
    simp [H, A, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; ring
  have hdenom_eq : denom = 7 := by dsimp only [denom]; rw [hHA_mul, hd0_eq]; norm_num
  have hα0_eq : α_0 = 3 / 7 := by
    have hnum : r_0 ⬝ᵥ (H *ᵥ d_0) = -3 := by
      simp [H, hr0_eq, hd0_eq, dotProduct, Fin.sum_univ_three]; norm_num
    rw [show α_0 = -(r_0 ⬝ᵥ (H *ᵥ d_0)) / denom from rfl, hnum, hdenom_eq]; norm_num
  have hr1_eq : r_1 = ![-(4 / 7), -(1 / 7), 5 / 7] := by
    rw [show r_1 = A *ᵥ u_1 - b from rfl]; dsimp only [A]
    ext i; rw [Pi.sub_apply, Matrix.mulVec_diagonal]
    fin_cases i <;> simp [u_1, u_0, hα0_eq, hd0_eq, b] <;> norm_num
  have hconj_formula (β : ℝ) : (-r_1 + β • d_0) ⬝ᵥ (H *ᵥ (A *ᵥ d_0)) = 7 * β - 2 := by
    simp [H, hr1_eq, hd0_eq, A, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; ring
  have hguard : ∀ rtol : ℝ, 0 ≤ rtol → ¬ normH H r_0 ≤ rtol * normH H u_0 := fun rtol _ hle ↦ by
    have hu0 : normH H u_0 = 0 := (normH_nonneg H u_0).antisymm' <| by
      have hsq : normH H u_0 ^ 2 = 0 := by rw [normH_sq_eq_dotProduct hH.posSemidef]; simp [u_0]
      nlinarith [normH_nonneg H u_0]
    have hr0_sq : normH H r_0 ^ 2 = 3 := by
      rw [normH_sq_eq_dotProduct hH.posSemidef, show H = 1 from rfl, Matrix.one_mulVec, hr0_eq]
      simp [dotProduct, Fin.sum_univ_three]; norm_num
    rw [hu0, mul_zero] at hle
    have h0 : normH H r_0 = 0 := le_antisymm hle (normH_nonneg H r_0)
    rw [h0] at hr0_sq; norm_num at hr0_sq
  exact ⟨H, A, b, u_0, hH, hHA, ⟨Pperp, 1, one_pos, hPperp, hA_cg⟩,
    show r_0 ≠ 0 from fun h ↦ by have h0 := congr_fun h 0; rw [hr0_eq] at h0; norm_num at h0,
    show d_0 ≠ 0 from fun h ↦ by have h0 := congr_fun h 0; rw [hd0_eq] at h0; norm_num at h0,
    show r_1 ≠ 0 from fun h ↦ by have h0 := congr_fun h 0; rw [hr1_eq] at h0; norm_num at h0,
    show 0 < denom from by rw [hdenom_eq]; norm_num, hguard,
    show (-r_1 + β_pre • d_0) ⬝ᵥ (H *ᵥ (A *ᵥ d_0)) ≠ 0 from by
      rw [hconj_formula, show β_pre = (r_0 ⬝ᵥ (H *ᵥ (A *ᵥ r_0))) / denom from rfl,
        hHA_mul, hdenom_eq, hr0_eq]; norm_num,
    show (-r_1 + β_post • d_0) ⬝ᵥ (H *ᵥ (A *ᵥ d_0)) ≠ 0 from by
      rw [hconj_formula, show β_post = (r_1 ⬝ᵥ (H *ᵥ (A *ᵥ r_1))) / denom from rfl,
        hHA_mul, hdenom_eq, hr1_eq]; norm_num⟩

end Papers.arxiv_2306_00423
