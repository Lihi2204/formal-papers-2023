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
public import PaperLib.NumericalAnalysis.SummationByParts.FiniteDifferenceSBP

/-!
# Norm Equivalence and Symmetric Positive Semidefiniteness of $\mathbf{P}_\perp$

Discrete $H$-to-$l_2$ norm equivalence, operator-norm bounds, Appendix A identities, Schur analysis,
repaired SPSD factorization of $\mathbf{P}_\perp$, and a `3×2` `SBP21` witness
(`arXiv:2306.00423v4`, `main.tex` §3.1–3.2 & Appendix A).

## Main results

- `Papers.arxiv_2306_00423`: `normH_l2_equivalence`, `weightedOpNorm_H2d_le`,
  `matrix_weightedOpNorm_H2d_le`, `x_part_eq_square`, `schurMat3x3_posSemidef`,
  `yEnergyMat1D_posSemidef`, `perpEnergy_dotProduct_mulVec_eq`, `perpMat_eq_neg_inv_H2d_mul_sharp`,
  `perpMat_eq_neg_inv_H2d_mul`, `perpMat_H_dissipative_sharp`, `exists_repaired_perpMat_sbp21`.

## References

- `main.tex` (§3.1–3.2, Theorem 3.1 `main.tex:424-431`,
  Appendix A `main.tex:1553-1662`).
-/

public section
namespace Papers.arxiv_2306_00423
open NumericalAnalysis.SummationByParts
open scoped Kronecker Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Norm Equivalence and Operator-Norm Bounds -/
section NormEquivalence
section
variable {nx ny : ℕ} (hx : Fin nx → ℝ) (hy : Fin ny → ℝ) (hnx : 0 < nx) (hny : 0 < ny)
/-- Minimum 2D tensor quadrature weight $\min_{i, j} h_{x, i} h_{y, j}$. -/
noncomputable def minWeight2D : ℝ :=
  Finset.univ.inf' ⟨(⟨0, hnx⟩, ⟨0, hny⟩), Finset.mem_univ _⟩ (fun p ↦ hx p.1 * hy p.2)
/-- Maximum 2D tensor quadrature weight $\max_{i, j} h_{x, i} h_{y, j}$. -/
noncomputable def maxWeight2D : ℝ :=
  Finset.univ.sup' ⟨(⟨0, hnx⟩, ⟨0, hny⟩), Finset.mem_univ _⟩ (fun p ↦ hx p.1 * hy p.2)
theorem minWeight2D_def : minWeight2D hx hy hnx hny = Finset.univ.inf'
    ⟨(⟨0, hnx⟩, ⟨0, hny⟩), Finset.mem_univ _⟩ (fun p ↦ hx p.1 * hy p.2) := by rfl
theorem maxWeight2D_def : maxWeight2D hx hy hnx hny = Finset.univ.sup'
    ⟨(⟨0, hnx⟩, ⟨0, hny⟩), Finset.mem_univ _⟩ (fun p ↦ hx p.1 * hy p.2) := by rfl
theorem minWeight2D_le (i : Fin nx) (j : Fin ny) : minWeight2D hx hy hnx hny ≤ hx i * hy j :=
  Finset.inf'_le _ (Finset.mem_univ (i, j))
theorem le_maxWeight2D (i : Fin nx) (j : Fin ny) : hx i * hy j ≤ maxWeight2D hx hy hnx hny :=
  Finset.le_sup' (fun p : Fin nx × Fin ny ↦ hx p.1 * hy p.2) (Finset.mem_univ (i, j))
theorem minWeight2D_le_maxWeight2D : minWeight2D hx hy hnx hny ≤ maxWeight2D hx hy hnx hny :=
  (minWeight2D_le hx hy hnx hny ⟨0, hnx⟩ ⟨0, hny⟩).trans (le_maxWeight2D hx hy hnx hny _ _)
/-- Lower norm-equivalence constant $\alpha = (\sqrt{\max_{i, j} h_{x, i} h_{y, j}})^{-1}$. -/
noncomputable def alphaH2L2 : ℝ := (Real.sqrt (maxWeight2D hx hy hnx hny))⁻¹
/-- Upper norm-equivalence constant $\beta = (\sqrt{\min_{i, j} h_{x, i} h_{y, j}})^{-1}$. -/
noncomputable def betaH2L2 : ℝ := (Real.sqrt (minWeight2D hx hy hnx hny))⁻¹
theorem alphaH2L2_def : alphaH2L2 hx hy hnx hny =
    (Real.sqrt (maxWeight2D hx hy hnx hny))⁻¹ := by rfl
theorem betaH2L2_def : betaH2L2 hx hy hnx hny =
    (Real.sqrt (minWeight2D hx hy hnx hny))⁻¹ := by rfl
end
section
variable {nx ny : ℕ} {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} (hnx : 0 < nx) (hny : 0 < ny)
  (hhx : ∀ i, 0 < hx i) (hhy : ∀ j, 0 < hy j)
include hhx hhy
theorem minWeight2D_pos : 0 < minWeight2D hx hy hnx hny :=
  (Finset.lt_inf'_iff _).mpr fun p _ ↦ mul_pos (hhx p.1) (hhy p.2)
theorem maxWeight2D_pos : 0 < maxWeight2D hx hy hnx hny :=
  (minWeight2D_pos hnx hny hhx hhy).trans_le (minWeight2D_le_maxWeight2D hx hy hnx hny)
theorem alphaH2L2_pos : 0 < alphaH2L2 hx hy hnx hny :=
  inv_pos.mpr (Real.sqrt_pos.mpr (maxWeight2D_pos hnx hny hhx hhy))
theorem betaH2L2_pos : 0 < betaH2L2 hx hy hnx hny :=
  inv_pos.mpr (Real.sqrt_pos.mpr (minWeight2D_pos hnx hny hhx hhy))
theorem alphaH2L2_le_betaH2L2 : alphaH2L2 hx hy hnx hny ≤ betaH2L2 hx hy hnx hny :=
  inv_anti₀ (Real.sqrt_pos.mpr (minWeight2D_pos hnx hny hhx hhy))
    (Real.sqrt_le_sqrt (minWeight2D_le_maxWeight2D hx hy hnx hny))
end
/-- Discrete $l_2$ operator-norm bound $\|\mathbf{P}\mathbf{u}\|_{l_2} \le
\|\mathbf{P}\|_{l_2}\|\mathbf{u}\|_{l_2}$. -/
theorem normL2_mulVec_le {nx ny : ℕ} {dx dy : ℝ} (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (P : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ) (u : Fin nx × Fin ny → ℝ) :
    normL2 dx dy (P *ᵥ u) ≤ ‖P‖ * normL2 dx dy u := by
  rw [normL2_eq_sqrt_mul_euclideanNorm hdx hdy, normL2_eq_sqrt_mul_euclideanNorm hdx hdy,
    mul_left_comm, ← Matrix.l2_opNorm_toEuclideanCLM, show WithLp.toLp 2 (P *ᵥ u) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) P (WithLp.toLp 2 u) by
        rw [Matrix.toEuclideanCLM_apply]; exact (Matrix.toLpLin_apply 2 2 P _).symm]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (Real.sqrt_nonneg _)
/-- Exact equivalence between uniform $l_2$-contraction and Euclidean operator norm `‖P‖ ≤ 1`. -/
theorem normL2_le_one_iff_l2_opNorm_le_one {nx ny : ℕ} {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (P : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ) :
    (∀ u : Fin nx × Fin ny → ℝ, normL2 dx dy (P *ᵥ u) ≤ normL2 dx dy u) ↔ ‖P‖ ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hP u ↦ (normL2_mulVec_le hdx.le hdy.le P u).trans
    (by simpa using mul_le_mul_of_nonneg_right hP (normL2_nonneg dx dy u))⟩
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hv := h v.ofLp; simp only [normL2_eq_sqrt_mul_euclideanNorm hdx.le hdy.le] at hv
  simpa [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply] using
    le_of_mul_le_mul_left hv (Real.sqrt_pos.mpr (mul_pos hdx hdy))
/-- Discrete $\mathbf{H}$-energy operator-norm bound via `Matrix.weightedOpNorm`. -/
theorem normH_mulVec_le_weightedOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) (P : Matrix ι ι ℝ) (u : ι → ℝ) :
    normH H (P *ᵥ u) ≤ Matrix.weightedOpNorm H P * normH H u := by
  rw [normH_def, normH_def, show WithLp.toLp 2 (P *ᵥ u) = P.toEuclideanLin (WithLp.toLp 2 u) from
    (Matrix.toLpLin_apply 2 2 P _).symm]
  exact Matrix.energyNorm_toEuclideanLin_le_weightedOpNorm hH P (WithLp.toLp 2 u)
section
variable {nx ny : ℕ} {dx dy : ℝ} {hx : Fin nx → ℝ} {hy : Fin ny → ℝ}
  (hnx : 0 < nx) (hny : 0 < ny) (hdx : 0 < dx) (hdy : 0 < dy)
  (hhx : ∀ i, 0 < hx i) (hhy : ∀ j, 0 < hy j)
include hnx hny hdx hdy hhx hhy
/-- Discrete norm equivalence `eq:equivalence_l2_norm` (`main.tex:364`):
$\alpha \|\mathbf{u}\|_H \le \|\mathbf{u}\|_{l_2} \le \beta \|\mathbf{u}\|_H$. -/
theorem normH_l2_equivalence (u : Fin nx × Fin ny → ℝ) :
    alphaH2L2 hx hy hnx hny * normH (H2d dx dy hx hy) u ≤ normL2 dx dy u ∧
      normL2 dx dy u ≤ betaH2L2 hx hy hnx hny * normH (H2d dx dy hx hy) u := by
  have hH : normH (H2d dx dy hx hy) u ^ 2 = (dx * dy) * ∑ p, (hx p.1 * hy p.2) * u p ^ 2 := by
    rw [normH_sq_eq_dotProduct (H2d_posDef hdx hdy hhx hhy).posSemidef, H2d_eq_diagonal]
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hL : normL2 dx dy u ^ 2 = (dx * dy) * ∑ p, u p ^ 2 := by
    rw [normL2_sq_eq_dotProduct hdx.le hdy.le, Ih2d_def, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, dotProduct]
    exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hwmin := minWeight2D_pos hnx hny hhx hhy; have hwmax := maxWeight2D_pos hnx hny hhx hhy
  refine ⟨le_of_sq_le_sq ?_ (normL2_nonneg dx dy u),
    le_of_sq_le_sq ?_ (mul_nonneg (betaH2L2_pos hnx hny hhx hhy).le (normH_nonneg _ _))⟩
  · rw [mul_pow, alphaH2L2_def, inv_pow, Real.sq_sqrt hwmax.le, inv_mul_le_iff₀ hwmax, hH, hL,
      mul_left_comm]; simp only [Finset.mul_sum]; gcongr; exact le_maxWeight2D hx hy hnx hny _ _
  · rw [mul_pow, betaH2L2_def, inv_pow, Real.sq_sqrt hwmin.le, le_inv_mul_iff₀ hwmin, hH, hL,
      mul_left_comm]; simp only [Finset.mul_sum]; gcongr; exact minWeight2D_le hx hy hnx hny _ _
/-- Operator-norm bridge derived from `eq:equivalence_l2_norm` and `eq:operator_norm`
(`main.tex:355-364`):
$\|\mathbf{P}\mathbf{u}\|_H \le (\beta / \alpha) \|\mathbf{P}\|_{l_2} \|\mathbf{u}\|_H$. -/
theorem weightedOpNorm_H2d_le (P : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ)
    (u : Fin nx × Fin ny → ℝ) : normH (H2d dx dy hx hy) (P *ᵥ u) ≤
      (betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) * ‖P‖ * normH (H2d dx dy hx hy) u := by
  have hcomb := (normH_l2_equivalence hnx hny hdx hdy hhx hhy (P *ᵥ u)).1.trans
    ((normL2_mulVec_le hdx.le hdy.le P u).trans (mul_le_mul_of_nonneg_left
      (normH_l2_equivalence hnx hny hdx hdy hhx hhy u).2 (norm_nonneg P)))
  exact ((le_div_iff₀' (alphaH2L2_pos hnx hny hhx hhy)).mpr hcomb).trans_eq (by ring)
/-- Matrix-level weighted operator-norm bound
$\|\mathbf{P}\|_{\mathbf{H}} \le (\beta / \alpha) \|\mathbf{P}\|_{l_2}$. -/
theorem matrix_weightedOpNorm_H2d_le (P : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ) :
    Matrix.weightedOpNorm (H2d dx dy hx hy) P ≤
      (betaH2L2 hx hy hnx hny / alphaH2L2 hx hy hnx hny) * ‖P‖ := by
  have : Nonempty (Fin nx × Fin ny) := ⟨(⟨0, hnx⟩, ⟨0, hny⟩)⟩
  obtain ⟨v, _, hv1, hv_eq⟩ := Matrix.exists_unit_energyNorm_attains (H2d_posDef hdx hdy hhx hhy) P
  have := weightedOpNorm_H2d_le hnx hny hdx hdy hhx hhy P v.ofLp
  rw [normH_def, normH_def, ← Matrix.toLpLin_apply 2 2 P v, hv_eq, hv1, mul_one] at this; exact this
end
end NormEquivalence

/-! ### Kronecker Inverses and Commutativity of 1D-Lifted Operators -/
section KroneckerAndCommutativity
private noncomputable abbrev invWeight1D {n : ℕ} (dx : ℝ) (hx : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ (dx * hx i)⁻¹)
private theorem scaledWeight1D_mul_inv_diag {n : ℕ} {dx : ℝ} {hx : Fin n → ℝ}
    (hdx : dx ≠ 0) (hhx : ∀ i, hx i ≠ 0) : scaledWeight1D dx hx * invWeight1D dx hx = 1 := by
  rw [scaledWeight1D_def, Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2
  ext i; exact mul_inv_cancel₀ (mul_ne_zero hdx (hhx i))
private theorem inv_diag_mul_scaledWeight1D {n : ℕ} {dx : ℝ} {hx : Fin n → ℝ}
    (hdx : dx ≠ 0) (hhx : ∀ i, hx i ≠ 0) : invWeight1D dx hx * scaledWeight1D dx hx = 1 := by
  rw [scaledWeight1D_def, Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2
  ext i; exact inv_mul_cancel₀ (mul_ne_zero hdx (hhx i))
private theorem kronecker_one_mul_one_kronecker {nx ny : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin ny) (Fin ny) ℝ) :
    (A ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ)) * ((1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ B) =
      ((1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one]
/-- Explicit inverse `(Hx2d dx hx ny)⁻¹`. -/
theorem Hx2d_inv {nx : ℕ} {dx : ℝ} {hx : Fin nx → ℝ} (ny : ℕ) (hdx : dx ≠ 0)
    (hhx : ∀ i, hx i ≠ 0) : (Hx2d dx hx ny)⁻¹ =
      Matrix.diagonal (fun i ↦ (dx * hx i)⁻¹) ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) :=
  Matrix.inv_eq_right_inv (by rw [Hx2d_def, ← Matrix.mul_kronecker_mul,
    scaledWeight1D_mul_inv_diag hdx hhx, Matrix.mul_one, Matrix.one_kronecker_one])
/-- Explicit inverse `(Hy2d nx dy hy)⁻¹`. -/
theorem Hy2d_inv (nx : ℕ) {ny : ℕ} {dy : ℝ} {hy : Fin ny → ℝ} (hdy : dy ≠ 0)
    (hhy : ∀ j, hy j ≠ 0) : (Hy2d nx dy hy)⁻¹ =
      (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Matrix.diagonal (fun j ↦ (dy * hy j)⁻¹) :=
  Matrix.inv_eq_right_inv (by rw [Hy2d_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    scaledWeight1D_mul_inv_diag hdy hhy, Matrix.one_kronecker_one])
/-- Explicit inverse `(H2d dx dy hx hy)⁻¹ = (Hx2d dx hx ny)⁻¹ * (Hy2d nx dy hy)⁻¹`. -/
theorem H2d_inv {nx ny : ℕ} {dx dy : ℝ} {hx : Fin nx → ℝ} {hy : Fin ny → ℝ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (hhx : ∀ i, hx i ≠ 0) (hhy : ∀ j, hy j ≠ 0) :
    (H2d dx dy hx hy)⁻¹ = (Hx2d dx hx ny)⁻¹ * (Hy2d nx dy hy)⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [H2d_def, Hx2d_inv ny hdx hhx, Hy2d_inv nx hdy hhy,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
    scaledWeight1D_mul_inv_diag hdx hhx, scaledWeight1D_mul_inv_diag hdy hhy,
    Matrix.one_kronecker_one])
section
variable {nx ny : ℕ} (dy : ℝ) (hy : Fin ny → ℝ)
theorem Hy2d_mul_Dx2d (Dx : Matrix (Fin nx) (Fin nx) ℝ) :
    Hy2d nx dy hy * Dx2d Dx ny = Dx2d Dx ny * Hy2d nx dy hy := by
  rw [Hy2d_def, Dx2d_def]; exact (kronecker_one_mul_one_kronecker Dx _).symm
theorem Hy2d_mul_Dxx2d (Dxx : Matrix (Fin nx) (Fin nx) ℝ) :
    Hy2d nx dy hy * Dxx2d Dxx ny = Dxx2d Dxx ny * Hy2d nx dy hy := by
  rw [Hy2d_def, Dxx2d_def]; exact (kronecker_one_mul_one_kronecker Dxx _).symm
theorem Hy2d_mul_kronecker_one (Rx : Matrix (Fin nx) (Fin nx) ℝ) :
    Hy2d nx dy hy * (Rx ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ)) =
      (Rx ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ)) * Hy2d nx dy hy := by
  rw [Hy2d_def]; exact (kronecker_one_mul_one_kronecker Rx _).symm
end
theorem Hy2d_mul_Bx2d (nx : ℕ) (hnx : 0 < nx) {ny : ℕ} (dy : ℝ) (hy : Fin ny → ℝ) :
    Hy2d nx dy hy * Bx2d nx hnx ny = Bx2d nx hnx ny * Hy2d nx dy hy := by
  rw [Hy2d_def, Bx2d_eq_kronecker]; exact (kronecker_one_mul_one_kronecker (Bx1D nx hnx) _).symm
theorem Hy2d_mul_Hx2d_inv {nx ny : ℕ} {dx dy : ℝ} {hx : Fin nx → ℝ} (hy : Fin ny → ℝ)
    (hdx : dx ≠ 0) (hhx : ∀ i, hx i ≠ 0) :
    Hy2d nx dy hy * (Hx2d dx hx ny)⁻¹ = (Hx2d dx hx ny)⁻¹ * Hy2d nx dy hy := by
  rw [Hy2d_def, Hx2d_inv ny hdx hhx]; exact (kronecker_one_mul_one_kronecker _ _).symm
theorem Hy2d_mul_Dx2d_sub_inv_Hx2d_mul_Bx2d {nx ny : ℕ} {dx dy : ℝ} {hx : Fin nx → ℝ}
    (hy : Fin ny → ℝ) (hnx : 0 < nx) (Dx : Matrix (Fin nx) (Fin nx) ℝ) (hdx : dx ≠ 0)
    (hhx : ∀ i, hx i ≠ 0) : Hy2d nx dy hy * (Dx2d Dx ny - (Hx2d dx hx ny)⁻¹ * Bx2d nx hnx ny) =
      (Dx2d Dx ny - (Hx2d dx hx ny)⁻¹ * Bx2d nx hnx ny) * Hy2d nx dy hy := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Hy2d_mul_Dx2d, ← Matrix.mul_assoc,
    Hy2d_mul_Hx2d_inv hy hdx hhx, Matrix.mul_assoc, Hy2d_mul_Bx2d, ← Matrix.mul_assoc]
section
variable {nx ny : ℕ} (dx : ℝ) (hx : Fin nx → ℝ)
theorem Hx2d_mul_Dy2d (Dy : Matrix (Fin ny) (Fin ny) ℝ) :
    Hx2d dx hx ny * Dy2d nx Dy = Dy2d nx Dy * Hx2d dx hx ny := by
  rw [Hx2d_def, Dy2d_def]; exact kronecker_one_mul_one_kronecker _ Dy
theorem Hx2d_mul_Dyy2d (Dyy : Matrix (Fin ny) (Fin ny) ℝ) :
    Hx2d dx hx ny * Dyy2d nx Dyy = Dyy2d nx Dyy * Hx2d dx hx ny := by
  rw [Hx2d_def, Dyy2d_def]; exact kronecker_one_mul_one_kronecker _ Dyy
theorem Hx2d_mul_one_kronecker (Ry : Matrix (Fin ny) (Fin ny) ℝ) :
    Hx2d dx hx ny * ((1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Ry) =
      ((1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Ry) * Hx2d dx hx ny := by
  rw [Hx2d_def]; exact kronecker_one_mul_one_kronecker _ Ry
end
theorem Hx2d_mul_By2d (nx ny : ℕ) (hny : 0 < ny) (dx : ℝ) (hx : Fin nx → ℝ) :
    Hx2d dx hx ny * By2d nx ny hny = By2d nx ny hny * Hx2d dx hx ny := by
  rw [Hx2d_def, By2d_eq_kronecker]; exact kronecker_one_mul_one_kronecker _ (Bx1D ny hny)
theorem Hx2d_mul_E1y2d (nx ny : ℕ) (hny : 0 < ny) (dx : ℝ) (hx : Fin nx → ℝ) :
    Hx2d dx hx ny * E1y2d nx ny hny = E1y2d nx ny hny * Hx2d dx hx ny := by
  rw [Hx2d_def, E1y2d_def]; exact kronecker_one_mul_one_kronecker _ _
theorem Hx2d_mul_Eny2d (nx ny : ℕ) (hny : 0 < ny) (dx : ℝ) (hx : Fin nx → ℝ) :
    Hx2d dx hx ny * Eny2d nx ny hny = Eny2d nx ny hny * Hx2d dx hx ny := by
  rw [Hx2d_def, Eny2d_def]; exact kronecker_one_mul_one_kronecker _ _
theorem Hx2d_mul_Hy2d_inv {nx ny : ℕ} {dx dy : ℝ} (hx : Fin nx → ℝ) {hy : Fin ny → ℝ}
    (hdy : dy ≠ 0) (hhy : ∀ j, hy j ≠ 0) :
    Hx2d dx hx ny * (Hy2d nx dy hy)⁻¹ = (Hy2d nx dy hy)⁻¹ * Hx2d dx hx ny := by
  rw [Hx2d_def, Hy2d_inv nx hdy hhy]; exact kronecker_one_mul_one_kronecker _ _
end KroneckerAndCommutativity

/-! ### Appendix A $x$/$y$ Identities and $3\times 3$ Schur Matrix -/
section PerpendicularAlgebra
private theorem neg_kronecker_1D {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext i j; simp
private theorem kronecker_neg_1D {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext i j; simp
private theorem sub_kronecker_1D {m n : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) : (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  rw [sub_eq_add_neg, Matrix.add_kronecker, neg_kronecker_1D]; rfl
private theorem kronecker_sub_1D {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) : A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  rw [sub_eq_add_neg, Matrix.kronecker_add, kronecker_neg_1D]; rfl
private theorem scaledWeight1D_transpose {n : ℕ} (dx : ℝ) (hx : Fin n → ℝ) :
    (scaledWeight1D dx hx)ᵀ = scaledWeight1D dx hx := by
  rw [scaledWeight1D_def, Matrix.diagonal_transpose]
private theorem compat_1D_eq {n : ℕ} {dx κPerp : ℝ} {hx : Fin n → ℝ}
    {D D2 M R : Matrix (Fin n) (Fin n) ℝ}
    (hcompat : IsCompatibleSecondDerivSBP D D2 (fun i ↦ dx * hx i) (fun _ ↦ κPerp) M R)
    (hn : 2 ≤ n) : scaledWeight1D dx hx * D2 =
      -(κPerp • (Dᵀ * scaledWeight1D dx hx * D) + R) + κPerp • (Bx1D n (by omega) * D) := by
  obtain ⟨⟨_, _, hsbp⟩, _, hM⟩ := by
    simpa [isCompatibleSecondDerivSBP_iff, isSecondDerivSBP_iff] using hcompat
  have hK : Matrix.diagonal (fun _ : Fin n ↦ κPerp) = κPerp • 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hKH : Matrix.diagonal (fun i : Fin n ↦ κPerp * (dx * hx i)) =
      κPerp • scaledWeight1D dx hx := by ext i j; simp [Matrix.diagonal_apply, scaledWeight1D_apply]
  rw [← scaledWeight1D_def, hM, hKH, Matrix.mul_smul, Matrix.smul_mul] at hsbp
  rw [hsbp, ← Bx1D_eq_sbpBoundaryOp hn, hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
/-- Exact $x$-direction symmetric sum-of-squares decomposition (`main.tex:1578-1589`, repaired
with $\tau_{x,1} = 1$ and $\tau_{x,0} = -(1 + \tau_{x,2})$). -/
theorem x_part_eq_square {nx ny : ℕ} {dx dy κPerp τx0 τx1 τx2 : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} {Dx Dxx Mx Rx : Matrix (Fin nx) (Fin nx) ℝ}
    (hcompat : IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ κPerp) Mx Rx)
    (hnx : 2 ≤ nx) (hdx : dx ≠ 0) (hhx : ∀ i, hx i ≠ 0) (hτx1 : τx1 = 1) (hτx0 : τx0 = -(1 + τx2)) :
    -(H2d dx dy hx hy * (Dxx2d Dxx ny + satXMat dx hx (by omega) ny Dx κPerp τx0 τx1)) =
      κPerp • ((Dx2d Dx ny - (Hx2d dx hx ny)⁻¹ * Bx2d nx (by omega) ny)ᵀ * H2d dx dy hx hy *
        (Dx2d Dx ny - (Hx2d dx hx ny)⁻¹ * Bx2d nx (by omega) ny)) +
      (τx2 * κPerp) • (Bx2d nx (by omega) ny * (Hx2d dx hx ny)⁻¹ * Hy2d nx dy hy *
        Bx2d nx (by omega) ny) + Rx ⊗ₖ scaledWeight1D dy hy := by
  have h1 := scaledWeight1D_mul_inv_diag hdx hhx; have h2 := inv_diag_mul_scaledWeight1D hdx hhx
  have hHx := Hx2d_inv ny hdx hhx; have hBx := Bx2d_eq_kronecker nx (by omega) ny
  have hsatX : satXMat dx hx (by omega) ny Dx κPerp τx0 τx1 = (τx0 • (κPerp •
      (invWeight1D dx hx * Bx1D nx (by omega) * invWeight1D dx hx * Bx1D nx (by omega))) +
      τx1 • (κPerp • (invWeight1D dx hx * Dxᵀ * Bx1D nx (by omega)))) ⊗ₖ 1 := by
    rw [satXMat_def, hHx, hBx, Hx2d_def, Dx2d_def]; simp only [Matrix.mul_smul, Matrix.smul_mul,
      Matrix.transpose_smul, Matrix.transpose_one, ← Matrix.kroneckerMap_transpose,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.smul_kronecker, ← Matrix.add_kronecker,
      Matrix.transpose_mul, scaledWeight1D_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (scaledWeight1D dx hx) (invWeight1D dx hx), h1, Matrix.one_mul]
  rw [H2d_def, Dxx2d_def, hsatX, ← Matrix.add_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]; simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, h1,
    Matrix.one_mul]; rw [compat_1D_eq hcompat hnx, hτx1, hτx0, one_smul, ← neg_kronecker_1D]
  rw [Dx2d_def, hHx, hBx, Hy2d_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    ← sub_kronecker_1D, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    ← Matrix.smul_kronecker, ← Matrix.add_kronecker]; congr 1
  ext i j; simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Bx1D_transpose nx (by omega), Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, h2,
    Matrix.one_mul, ← Matrix.mul_assoc (scaledWeight1D dx hx) (invWeight1D dx hx), h1,
    Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
section
variable (dy hy1 hyN κPerp τy0 : ℝ)
/-- Boundary $3\times 3$ Schur-complement matrix $\mathcal{A}$ from `main.tex:1638`. -/
noncomputable def schurMat3x3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -τy0 | 0, 1 => (1 / 2 : ℝ) * κPerp | 0, 2 => (1 / 2 : ℝ) * κPerp
    | 1, 0 => (1 / 2 : ℝ) * κPerp | 1, 1 => κPerp * dy * hy1 | 1, 2 => 0
    | 2, 0 => (1 / 2 : ℝ) * κPerp | 2, 1 => 0 | 2, 2 => κPerp * dy * hyN
theorem schurMat3x3_def : schurMat3x3 dy hy1 hyN κPerp τy0 = Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -τy0 | 0, 1 => (1 / 2 : ℝ) * κPerp | 0, 2 => (1 / 2 : ℝ) * κPerp
    | 1, 0 => (1 / 2 : ℝ) * κPerp | 1, 1 => κPerp * dy * hy1 | 1, 2 => 0
    | 2, 0 => (1 / 2 : ℝ) * κPerp | 2, 1 => 0 | 2, 2 => κPerp * dy * hyN := by rfl
theorem schurMat3x3_transpose :
    (schurMat3x3 dy hy1 hyN κPerp τy0)ᵀ = schurMat3x3 dy hy1 hyN κPerp τy0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
end
/-- Explicit completed-square identity for the quadratic form of `schurMat3x3`. -/
theorem schurMat3x3_dotProduct_mulVec {dy hy1 hyN : ℝ} (κPerp τy0 : ℝ)
    (hdy : dy ≠ 0) (h1 : hy1 ≠ 0) (hN : hyN ≠ 0) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (schurMat3x3 dy hy1 hyN κPerp τy0 *ᵥ v) =
      κPerp * dy * hy1 * (v 1 + v 0 / (2 * dy * hy1)) ^ 2 +
        κPerp * dy * hyN * (v 2 + v 0 / (2 * dy * hyN)) ^ 2 +
        (-τy0 - (κPerp / (4 * dy)) * (hy1⁻¹ + hyN⁻¹)) * (v 0) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, schurMat3x3_def, Matrix.of_apply,
    Fin.isValue]; field_simp [hdy, h1, hN]; ring
private theorem tauY0_sharp_of_max {dy hy1 hyN κPerp τy0 : ℝ} (hdy : 0 < dy) (hκ : 0 ≤ κPerp)
    (hτ : τy0 ≤ -(κPerp / (2 * dy)) * max hy1⁻¹ hyN⁻¹) :
    τy0 ≤ -(κPerp / (4 * dy)) * (hy1⁻¹ + hyN⁻¹) := by
  have := mul_le_mul_of_nonneg_left (show hy1⁻¹ + hyN⁻¹ ≤ 2 * max hy1⁻¹ hyN⁻¹ by
    linarith [le_max_left hy1⁻¹ hyN⁻¹, le_max_right hy1⁻¹ hyN⁻¹])
    (by positivity : 0 ≤ κPerp / (4 * dy))
  linarith [show (κPerp / (4 * dy)) * (2 * max hy1⁻¹ hyN⁻¹) =
    (κPerp / (2 * dy)) * max hy1⁻¹ hyN⁻¹ by ring]
/-- Sharp positive semidefiniteness of `schurMat3x3`. -/
theorem schurMat3x3_posSemidef {dy hy1 hyN κPerp τy0 : ℝ} (hdy : 0 < dy) (h1 : 0 < hy1)
    (hN : 0 < hyN) (hκ : 0 ≤ κPerp) (hτ : τy0 ≤ -(κPerp / (4 * dy)) * (hy1⁻¹ + hyN⁻¹)) :
    (schurMat3x3 dy hy1 hyN κPerp τy0).PosSemidef := by
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).2 ⟨schurMat3x3_transpose _ _ _ _ _, fun v ↦ ?_⟩
  dsimp only [star]; rw [schurMat3x3_dotProduct_mulVec κPerp τy0 hdy.ne' h1.ne' hN.ne' v]
  linarith [mul_nonneg (by linarith : 0 ≤ -τy0 - (κPerp / (4 * dy)) * (hy1⁻¹ + hyN⁻¹))
    (sq_nonneg (v 0)), show 0 ≤ κPerp * dy * hy1 * (v 1 + v 0 / (2 * dy * hy1)) ^ 2 by
    positivity, show 0 ≤ κPerp * dy * hyN * (v 2 + v 0 / (2 * dy * hyN)) ^ 2 by positivity]
/-- Positive semidefiniteness of `schurMat3x3` under the `max` penalty bound (`main.tex:1655`). -/
theorem schurMat3x3_posSemidef_of_max {dy hy1 hyN κPerp τy0 : ℝ} (hdy : 0 < dy) (h1 : 0 < hy1)
    (hN : 0 < hyN) (hκ : 0 ≤ κPerp) (hτ : τy0 ≤ -(κPerp / (2 * dy)) * max hy1⁻¹ hyN⁻¹) :
    (schurMat3x3 dy hy1 hyN κPerp τy0).PosSemidef :=
  schurMat3x3_posSemidef hdy h1 hN hκ (tauY0_sharp_of_max hdy hκ hτ)
section
variable {ny : ℕ} (dy : ℝ) (hy : Fin ny → ℝ) (hny : 0 < ny)
  (Dy Dyy : Matrix (Fin ny) (Fin ny) ℝ) (κPerp τy0 τy1 τy2 : ℝ)
/-- 1D $y$-direction energy matrix $A_y = -(H_y D_{yy} + H_y\,\mathrm{SAT}_{y,1\mathrm{D}})$. -/
noncomputable def yEnergyMat1D : Matrix (Fin ny) (Fin ny) ℝ :=
  -(scaledWeight1D dy hy * Dyy + τy0 • (E1y1D ny hny + Eny1D ny hny) +
    τy1 • (κPerp • (Dyᵀ * (E1y1D ny hny - Eny1D ny hny))) +
    τy2 • (κPerp • ((E1y1D ny hny - Eny1D ny hny) * Dy)))
theorem yEnergyMat1D_def : yEnergyMat1D dy hy hny Dy Dyy κPerp τy0 τy1 τy2 =
    -(scaledWeight1D dy hy * Dyy + τy0 • (E1y1D ny hny + Eny1D ny hny) +
      τy1 • (κPerp • (Dyᵀ * (E1y1D ny hny - Eny1D ny hny))) +
      τy2 • (κPerp • ((E1y1D ny hny - Eny1D ny hny) * Dy))) := by rfl
end
private theorem sum_fin_split_endpoints {ny : ℕ} (hny : 2 ≤ ny) (f : Fin ny → ℝ) :
    (∑ j : Fin ny, f j) = (∑ j : Fin ny, if j.1 = 0 ∨ j.1 = ny - 1 then 0 else f j) +
      f ⟨0, by omega⟩ + f ⟨ny - 1, by omega⟩ := by
  let j0 : Fin ny := ⟨0, by omega⟩; let jN : Fin ny := ⟨ny - 1, by omega⟩
  have hne : j0 ≠ jN := Fin.ne_of_val_ne (by simp [j0, jN]; omega)
  rw [Finset.sum_congr rfl fun j _ ↦ show f j = (if j.1 = 0 ∨ j.1 = ny - 1 then 0 else f j) +
      (if j = j0 then f j0 else 0) + (if j = jN then f jN else 0) by
    rcases eq_or_ne j j0 with rfl | hj0; · simp [j0, hne]
    rcases eq_or_ne j jN with rfl | hjN; · simp [jN, hne.symm, show ny - 1 ≠ 0 by omega]
    simp [hj0, hjN, show j.1 ≠ 0 from fun h ↦ hj0 (Fin.ext h),
      show j.1 ≠ ny - 1 from fun h ↦ hjN (Fin.ext h)],
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [j0, jN]
private theorem vecMulVec_mulVec_1D {n : ℕ} (a b w : Fin n → ℝ) :
    Matrix.vecMulVec a b *ᵥ w = (b ⬝ᵥ w) • a := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
section
variable {ny : ℕ} {dy κPerp τy0 τy1 τy2 : ℝ} {hy : Fin ny → ℝ}
  {Dy Dyy My Ry : Matrix (Fin ny) (Fin ny) ℝ}
  (hcompat : IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ κPerp) My Ry)
  (hny : 2 ≤ ny) (hτy1 : τy1 = -(1 / 2 : ℝ)) (hτy2 : τy2 = 1 / 2)
include hcompat hny hτy1 hτy2
private theorem yEnergyMat1D_eq :
    yEnergyMat1D dy hy (by omega) Dy Dyy κPerp τy0 τy1 τy2 =
      κPerp • (Dyᵀ * scaledWeight1D dy hy * Dy) + Ry -
        τy0 • Matrix.vecMulVec (eFirst ny (by omega) - eLast ny (by omega))
          (eFirst ny (by omega) - eLast ny (by omega)) +
        ((1 / 2 : ℝ) * κPerp) •
          (Matrix.vecMulVec (eFirst ny (by omega) - eLast ny (by omega))
              (eFirst ny (by omega) + eLast ny (by omega)) * Dy +
            (Matrix.vecMulVec (eFirst ny (by omega) - eLast ny (by omega))
              (eFirst ny (by omega) + eLast ny (by omega)) * Dy)ᵀ) := by
  let e0 := eFirst ny (by omega); let eN := eLast ny (by omega)
  let L := Matrix.vecMulVec (e0 - eN) (e0 + eN)
  have hLT : Lᵀ = E1y1D ny (by omega) - Eny1D ny (by omega) := by
    rw [E1y1D_sub_Eny1D]; ext i j; simp [L, e0, eN, Matrix.vecMulVec_apply, mul_comm]
  have hLD : -(Bx1D ny (by omega) * Dy) - (1 / 2 : ℝ) • (Lᵀ * Dy) = (1 / 2 : ℝ) • (L * Dy) := by
    rw [show -(Bx1D ny (by omega) * Dy) - (1 / 2 : ℝ) • (Lᵀ * Dy) =
      -(Bx1D ny (by omega) + (1 / 2 : ℝ) • Lᵀ) * Dy by
      rw [Matrix.neg_mul, Matrix.add_mul, Matrix.smul_mul]; abel, ← Matrix.smul_mul]
    congr 1; ext i j; simp only [L, Bx1D_def, Bnx1D_def, B1x1D_def, Matrix.neg_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, e0, eN]; ring
  rw [yEnergyMat1D_def, compat_1D_eq hcompat hny, E1y1D_add_Eny1D, hτy1, hτy2, ← hLT,
    Matrix.transpose_mul L Dy]; ext i j; have hbij := congr_fun (congr_fun hLD i) j
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at hbij ⊢; linear_combination κPerp * hbij
/-- Symmetry of `yEnergyMat1D` under $\tau_{y,1} = -1/2$ and $\tau_{y,2} = 1/2$. -/
theorem yEnergyMat1D_transpose :
    (yEnergyMat1D dy hy (by omega) Dy Dyy κPerp τy0 τy1 τy2)ᵀ =
      yEnergyMat1D dy hy (by omega) Dy Dyy κPerp τy0 τy1 τy2 := by
  obtain ⟨_, hRy, _⟩ := (isCompatibleSecondDerivSBP_iff Dy Dyy _ _ My Ry).mp hcompat
  rw [yEnergyMat1D_eq hcompat hny hτy1 hτy2]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, scaledWeight1D_transpose, Matrix.mul_assoc,
    show ∀ v : Fin ny → ℝ, (Matrix.vecMulVec v v)ᵀ = Matrix.vecMulVec v v from fun v ↦ by
      ext i j; simp [Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]]
  rw [show Ryᵀ = Ry from hRy.isHermitian.eq, add_comm (Dyᵀ * _)]
/-- Exact 1D $y$-direction quadratic form identity expressing `w ⬝ᵥ (yEnergyMat1D *ᵥ w)` via
interior gradient energy, the $3\times 3$ Schur boundary form, and `Ry`. -/
theorem yEnergyMat1D_dotProduct_mulVec (w : Fin ny → ℝ) :
    w ⬝ᵥ (yEnergyMat1D dy hy (by omega) Dy Dyy κPerp τy0 τy1 τy2 *ᵥ w) =
      κPerp * (∑ j : Fin ny,
          if j.1 = 0 ∨ j.1 = ny - 1 then 0 else dy * hy j * (Dy *ᵥ w) j ^ 2) +
        ![w ⟨0, by omega⟩ - w ⟨ny - 1, by omega⟩, (Dy *ᵥ w) ⟨0, by omega⟩,
            (Dy *ᵥ w) ⟨ny - 1, by omega⟩] ⬝ᵥ
          (schurMat3x3 dy (hy ⟨0, by omega⟩) (hy ⟨ny - 1, by omega⟩) κPerp τy0 *ᵥ
            ![w ⟨0, by omega⟩ - w ⟨ny - 1, by omega⟩, (Dy *ᵥ w) ⟨0, by omega⟩,
              (Dy *ᵥ w) ⟨ny - 1, by omega⟩]) +
        w ⬝ᵥ (Ry *ᵥ w) := by
  let e0 := eFirst ny (by omega); let eN := eLast ny (by omega); let d := Dy *ᵥ w
  rw [yEnergyMat1D_eq hcompat hny hτy1 hτy2]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hgrad : w ⬝ᵥ ((Dyᵀ * scaledWeight1D dy hy * Dy) *ᵥ w) = ∑ j, dy * hy j * d j ^ 2 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, scaledWeight1D_def, ← Matrix.mulVec_mulVec]
    simp only [d, dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hjump : w ⬝ᵥ (Matrix.vecMulVec (e0 - eN) (e0 - eN) *ᵥ w) =
      (w ⟨0, by omega⟩ - w ⟨ny - 1, by omega⟩) ^ 2 := by
    rw [vecMulVec_mulVec_1D, dotProduct_smul, smul_eq_mul, dotProduct_comm (e0 - eN) w,
      dotProduct_sub, dotProduct_eFirst, dotProduct_eLast, sq]
  have hL : w ⬝ᵥ ((Matrix.vecMulVec (e0 - eN) (e0 + eN) * Dy) *ᵥ w) =
      (w ⟨0, by omega⟩ - w ⟨ny - 1, by omega⟩) * (d ⟨0, by omega⟩ + d ⟨ny - 1, by omega⟩) := by
    rw [← Matrix.mulVec_mulVec, vecMulVec_mulVec_1D, dotProduct_smul, smul_eq_mul, dotProduct_sub,
      dotProduct_eFirst, dotProduct_eLast, dotProduct_comm, dotProduct_add, dotProduct_eFirst,
      dotProduct_eLast]; ring
  have hLT : ∀ M : Matrix (Fin ny) (Fin ny) ℝ, w ⬝ᵥ (Mᵀ *ᵥ w) = w ⬝ᵥ (M *ᵥ w) := fun M ↦ by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hgrad, hjump, hLT _, hL, sum_fin_split_endpoints hny (fun j ↦ dy * hy j * d j ^ 2)]
  simp only [d, dotProduct, Matrix.mulVec, Fin.sum_univ_three, schurMat3x3_def, Matrix.of_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, show ∀ a b c : ℝ, ![a, b, c] 2 = c
      from fun _ _ _ ↦ rfl]; ring
end
section
variable {ny : ℕ} {dy κPerp τy0 τy1 τy2 : ℝ} {hy : Fin ny → ℝ}
  {Dy Dyy My Ry : Matrix (Fin ny) (Fin ny) ℝ}
  (hcompat : IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ κPerp) My Ry)
  (hny : 2 ≤ ny) (hdy : 0 < dy) (hκ : 0 ≤ κPerp) (hhy : ∀ j, 0 < hy j)
  (hτy1 : τy1 = -(1 / 2 : ℝ)) (hτy2 : τy2 = 1 / 2)
include hcompat hny hdy hκ hhy hτy1 hτy2
/-- Sharp positive semidefiniteness of `yEnergyMat1D`. -/
theorem yEnergyMat1D_posSemidef
    (hτy0 : τy0 ≤ -(κPerp / (4 * dy)) * ((hy ⟨0, by omega⟩)⁻¹ + (hy ⟨ny - 1, by omega⟩)⁻¹)) :
    (yEnergyMat1D dy hy (by omega) Dy Dyy κPerp τy0 τy1 τy2).PosSemidef := by
  obtain ⟨_, hRy, _⟩ := (isCompatibleSecondDerivSBP_iff Dy Dyy _ _ My Ry).mp hcompat
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).2
    ⟨yEnergyMat1D_transpose hcompat hny hτy1 hτy2, fun w ↦ ?_⟩
  dsimp only [star]; rw [yEnergyMat1D_dotProduct_mulVec hcompat hny hτy1 hτy2 w]
  have hS := schurMat3x3_posSemidef hdy (hhy ⟨0, by omega⟩) (hhy ⟨ny - 1, by omega⟩) hκ hτy0
  have t1 : 0 ≤ κPerp * ∑ j : Fin ny,
      if j.1 = 0 ∨ j.1 = ny - 1 then 0 else dy * hy j * (Dy *ᵥ w) j ^ 2 :=
    mul_nonneg hκ (Finset.sum_nonneg fun j _ ↦ by have := hhy j; split_ifs <;> positivity)
  have t2 := hS.dotProduct_mulVec_nonneg ![w ⟨0, by omega⟩ - w ⟨ny - 1, by omega⟩,
    (Dy *ᵥ w) ⟨0, by omega⟩, (Dy *ᵥ w) ⟨ny - 1, by omega⟩]
  have t3 := hRy.dotProduct_mulVec_nonneg w; dsimp only [star] at t2 t3; linarith
/-- Positive semidefiniteness of `yEnergyMat1D` under the `max` penalty bound. -/
theorem yEnergyMat1D_posSemidef_of_max
    (hτy0 : τy0 ≤ -(κPerp / (2 * dy)) * max (hy ⟨0, by omega⟩)⁻¹ (hy ⟨ny - 1, by omega⟩)⁻¹) :
    (yEnergyMat1D dy hy (by omega) Dy Dyy κPerp τy0 τy1 τy2).PosSemidef :=
  yEnergyMat1D_posSemidef hcompat hny hdy hκ hhy hτy1 hτy2 (tauY0_sharp_of_max hdy hκ hτy0)
end
/-- Kronecker lifting `-(H2d * (Dyy2d + satYMat)) = scaledWeight1D dx hx ⊗ₖ yEnergyMat1D`. -/
theorem y_part_eq_kronecker {nx ny : ℕ} {dx dy κPerp τy0 τy1 τy2 : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} (Dy Dyy : Matrix (Fin ny) (Fin ny) ℝ)
    (hny : 0 < ny) (hdy : dy ≠ 0) (hhy : ∀ j, hy j ≠ 0) :
    -(H2d dx dy hx hy * (Dyy2d nx Dyy + satYMat nx dy hy hny Dy κPerp τy0 τy1 τy2)) =
      scaledWeight1D dx hx ⊗ₖ yEnergyMat1D dy hy hny Dy Dyy κPerp τy0 τy1 τy2 := by
  rw [H2d_def, Dyy2d_def, satYMat_def, Hy2d_inv nx hdy hhy, E1y2d_def, Eny2d_def, Dy2d_def,
    ← Matrix.kronecker_add, ← kronecker_sub_1D, ← Matrix.kroneckerMap_transpose,
    Matrix.transpose_one]
  simp only [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    ← Matrix.kronecker_smul, ← Matrix.kronecker_add, Matrix.mul_add, ← Matrix.mul_assoc,
    scaledWeight1D_mul_inv_diag hdy hhy]
  rw [yEnergyMat1D_def, ← kronecker_neg_1D]; simp only [add_assoc]
/-- Interior $y$-projection $\mathbf{I}_0 = I - \mathbf{B}_y^T \mathbf{B}_y$ (`main.tex:1601`). -/
def interiorYProj2d (nx ny : ℕ) (hny : 0 < ny) : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  (1 : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ) - (By2d nx ny hny)ᵀ * By2d nx ny hny
theorem interiorYProj2d_def (nx ny : ℕ) (hny : 0 < ny) : interiorYProj2d nx ny hny =
    (1 : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ) -
      (By2d nx ny hny)ᵀ * By2d nx ny hny := by rfl
/-- Explicit diagonal Kronecker form of `interiorYProj2d` for $n_y \ge 2$. -/
theorem interiorYProj2d_eq_kronecker (nx : ℕ) {ny : ℕ} (hny : 2 ≤ ny) :
    interiorYProj2d nx ny (by omega) = (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ
      Matrix.diagonal (fun j : Fin ny ↦ if j.1 = 0 ∨ j.1 = ny - 1 then 0 else 1) := by
  rw [interiorYProj2d_def, By2d_eq_kronecker_sbpBoundaryOp hny, ← Matrix.one_kronecker_one,
    ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, ← kronecker_sub_1D, sbpBoundaryOp_eq_diagonal hny, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal]; congr 1; ext i j
  rw [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; by_cases h0 : i.1 = 0 <;> by_cases hN : i.1 = ny - 1 <;>
      simp [h0, hN, show ny - 1 ≠ 0 by omega]
  · simp [hij]
private theorem kronecker_diagonal_mulVec_apply {nx ny : ℕ} (d : Fin nx → ℝ)
    (B : Matrix (Fin ny) (Fin ny) ℝ) (u : Fin nx × Fin ny → ℝ) (i : Fin nx) (j : Fin ny) :
    ((Matrix.diagonal d ⊗ₖ B) *ᵥ u) (i, j) = d i * (B *ᵥ (fun k ↦ u (i, k))) j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i (fun _ _ hi' ↦ by simp [Ne.symm hi'])
    (fun hm ↦ absurd (Finset.mem_univ i) hm)]
  simp only [↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem dotProduct_kronecker_scaledWeight1D {nx ny : ℕ} (dx : ℝ) (hx : Fin nx → ℝ)
    (B : Matrix (Fin ny) (Fin ny) ℝ) (u : Fin nx × Fin ny → ℝ) :
    u ⬝ᵥ ((scaledWeight1D dx hx ⊗ₖ B) *ᵥ u) =
      ∑ i : Fin nx, (dx * hx i) * ((fun j ↦ u (i, j)) ⬝ᵥ (B *ᵥ (fun j ↦ u (i, j)))) := by
  simp only [dotProduct, Fintype.sum_prod_type, scaledWeight1D_def,
    kronecker_diagonal_mulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Exact 2D $\mathbf{I}_0$ quadratic form decomposition of the $y$-direction operator
matching `main.tex:1625-1635`. -/
theorem y_part_dotProduct_mulVec_interiorYProj {nx ny : ℕ} {dx dy κPerp τy0 τy1 τy2 : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} {Dy Dyy My Ry : Matrix (Fin ny) (Fin ny) ℝ}
    (hcompat : IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ κPerp) My Ry)
    (hny : 2 ≤ ny) (hdy : dy ≠ 0) (hhy : ∀ j, hy j ≠ 0)
    (hτy1 : τy1 = -(1 / 2 : ℝ)) (hτy2 : τy2 = 1 / 2) (u : Fin nx × Fin ny → ℝ) :
    u ⬝ᵥ ((-(H2d dx dy hx hy *
        (Dyy2d nx Dyy + satYMat nx dy hy (by omega) Dy κPerp τy0 τy1 τy2))) *ᵥ u) =
      κPerp * (u ⬝ᵥ (((Dy2d nx Dy)ᵀ * H2d dx dy hx hy * interiorYProj2d nx ny (by omega) *
          Dy2d nx Dy) *ᵥ u)) +
        ∑ i : Fin nx, (dx * hx i) *
          (![u (i, ⟨0, by omega⟩) - u (i, ⟨ny - 1, by omega⟩),
             (Dy2d nx Dy *ᵥ u) (i, ⟨0, by omega⟩), (Dy2d nx Dy *ᵥ u) (i, ⟨ny - 1, by omega⟩)] ⬝ᵥ
            (schurMat3x3 dy (hy ⟨0, by omega⟩) (hy ⟨ny - 1, by omega⟩) κPerp τy0 *ᵥ
              ![u (i, ⟨0, by omega⟩) - u (i, ⟨ny - 1, by omega⟩),
                (Dy2d nx Dy *ᵥ u) (i, ⟨0, by omega⟩), (Dy2d nx Dy *ᵥ u) (i, ⟨ny - 1, by omega⟩)])) +
        u ⬝ᵥ ((Hx2d dx hx ny * ((1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Ry)) *ᵥ u) := by
  have hDy : ∀ i j, (Dy2d nx Dy *ᵥ u) (i, j) = (Dy *ᵥ (fun k ↦ u (i, k))) j := fun i j ↦ by
    rw [Dy2d_def, ← Matrix.diagonal_one, kronecker_diagonal_mulVec_apply, one_mul]
  rw [y_part_eq_kronecker Dy Dyy (by omega) hdy hhy]; simp_rw [hDy]
  rw [Dy2d_def, H2d_def, Hx2d_def, interiorYProj2d_eq_kronecker nx hny,
    ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    dotProduct_kronecker_scaledWeight1D, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdot : (fun k ↦ u (i, k)) ⬝ᵥ ((Dyᵀ * scaledWeight1D dy hy * Matrix.diagonal
      (fun j : Fin ny ↦ if j.1 = 0 ∨ j.1 = ny - 1 then (0 : ℝ) else 1) * Dy) *ᵥ
      (fun k ↦ u (i, k))) = ∑ j : Fin ny, if j.1 = 0 ∨ j.1 = ny - 1 then 0 else
        dy * hy j * (Dy *ᵥ (fun k ↦ u (i, k))) j ^ 2 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, scaledWeight1D_def,
      Matrix.diagonal_mul_diagonal]; simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hdot, yEnergyMat1D_dotProduct_mulVec hcompat hny hτy1 hτy2 (fun j ↦ u (i, j))]; ring
private theorem perpMat_neg_H_split {nx ny : ℕ} (dx dy : ℝ) (hx : Fin nx → ℝ) (hy : Fin ny → ℝ)
    (hnx : 0 < nx) (hny : 0 < ny) (Dx Dxx : Matrix (Fin nx) (Fin nx) ℝ)
    (Dy Dyy : Matrix (Fin ny) (Fin ny) ℝ) (κPerp τx0 τx1 τy0 τy1 τy2 : ℝ) :
    -(H2d dx dy hx hy * perpMat dx dy hx hy hnx hny Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2) =
      -(H2d dx dy hx hy * (Dxx2d Dxx ny + satXMat dx hx hnx ny Dx κPerp τx0 τx1)) +
        -(H2d dx dy hx hy * (Dyy2d nx Dyy + satYMat nx dy hy hny Dy κPerp τy0 τy1 τy2)) := by
  rw [perpMat_def, add_right_comm _ (Dyy2d nx Dyy), add_assoc, Matrix.mul_add, neg_add]
/-- Complete 2D energy-form identity for $\mathbf{u}^T \mathbf{A}_\perp \mathbf{u}$ matching
`eq:AP:SPD last` (`main.tex:1625-1635`). -/
theorem perpEnergy_dotProduct_mulVec_eq {nx ny : ℕ} {dx dy κPerp τx0 τx1 τx2 τy0 τy1 τy2 : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ}
    {Dx Dxx Mx Rx : Matrix (Fin nx) (Fin nx) ℝ} {Dy Dyy My Ry : Matrix (Fin ny) (Fin ny) ℝ}
    (hcompatX : IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ κPerp) Mx Rx)
    (hcompatY : IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ κPerp) My Ry)
    (hnx : 2 ≤ nx) (hny : 2 ≤ ny) (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (hhx : ∀ i, hx i ≠ 0) (hhy : ∀ j, hy j ≠ 0)
    (hτx1 : τx1 = 1) (hτx0 : τx0 = -(1 + τx2)) (hτy1 : τy1 = -(1 / 2 : ℝ)) (hτy2 : τy2 = 1 / 2)
    (u : Fin nx × Fin ny → ℝ) :
    u ⬝ᵥ ((-(H2d dx dy hx hy *
        perpMat dx dy hx hy (by omega) (by omega)
          Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2)) *ᵥ u) =
      κPerp * (u ⬝ᵥ (((Dx2d Dx ny - (Hx2d dx hx ny)⁻¹ * Bx2d nx (by omega) ny)ᵀ *
          H2d dx dy hx hy *
          (Dx2d Dx ny - (Hx2d dx hx ny)⁻¹ * Bx2d nx (by omega) ny)) *ᵥ u)) +
        (τx2 * κPerp) * (u ⬝ᵥ ((Bx2d nx (by omega) ny * (Hx2d dx hx ny)⁻¹ * Hy2d nx dy hy *
          Bx2d nx (by omega) ny) *ᵥ u)) +
        κPerp * (u ⬝ᵥ (((Dy2d nx Dy)ᵀ * H2d dx dy hx hy * interiorYProj2d nx ny (by omega) *
          Dy2d nx Dy) *ᵥ u)) +
        ∑ i : Fin nx, (dx * hx i) *
          (![u (i, ⟨0, by omega⟩) - u (i, ⟨ny - 1, by omega⟩),
             (Dy2d nx Dy *ᵥ u) (i, ⟨0, by omega⟩), (Dy2d nx Dy *ᵥ u) (i, ⟨ny - 1, by omega⟩)] ⬝ᵥ
            (schurMat3x3 dy (hy ⟨0, by omega⟩) (hy ⟨ny - 1, by omega⟩) κPerp τy0 *ᵥ
              ![u (i, ⟨0, by omega⟩) - u (i, ⟨ny - 1, by omega⟩),
                (Dy2d nx Dy *ᵥ u) (i, ⟨0, by omega⟩), (Dy2d nx Dy *ᵥ u) (i, ⟨ny - 1, by omega⟩)])) +
        u ⬝ᵥ ((Rx ⊗ₖ scaledWeight1D dy hy +
          Hx2d dx hx ny * ((1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ Ry)) *ᵥ u) := by
  rw [perpMat_neg_H_split, Matrix.add_mulVec, dotProduct_add,
    x_part_eq_square hcompatX hnx hdx hhx hτx1 hτx0,
    y_part_dotProduct_mulVec_interiorYProj hcompatY hny hdy hhy hτy1 hτy2 u]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring
end PerpendicularAlgebra

/-! ### Repaired SPSD Factorization of $\mathbf{P}_\perp$, Dissipativity, and Non-Vacuity -/
section RepairedTheorem31
private theorem x_part_posSemidef {nx ny : ℕ} {dx dy κPerp τx0 τx1 τx2 : ℝ}
    {hx : Fin nx → ℝ} {hy : Fin ny → ℝ} {Dx Dxx Mx Rx : Matrix (Fin nx) (Fin nx) ℝ}
    (hcompat : IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ κPerp) Mx Rx)
    (hnx : 2 ≤ nx) (hdx : 0 < dx) (hdy : 0 < dy) (hκ : 0 ≤ κPerp) (hhx : ∀ i, 0 < hx i)
    (hhy : ∀ j, 0 < hy j) (hτx1 : τx1 = 1) (hτx0 : τx0 = -(1 + τx2)) (hτx2 : 0 ≤ τx2) :
    (-(H2d dx dy hx hy *
      (Dxx2d Dxx ny + satXMat dx hx (by omega) ny Dx κPerp τx0 τx1))).PosSemidef := by
  obtain ⟨_, hRx, _⟩ := (isCompatibleSecondDerivSBP_iff Dx Dxx _ _ Mx Rx).mp hcompat
  rw [x_part_eq_square hcompat hnx hdx.ne' (fun i ↦ (hhx i).ne') hτx1 hτx0]
  have hmid : ((Hx2d dx hx ny)⁻¹ * Hy2d nx dy hy).PosSemidef := by
    rw [Hx2d_inv ny hdx.ne' (fun i ↦ (hhx i).ne'), Hy2d_def, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul]
    exact (Matrix.PosSemidef.diagonal fun i ↦ inv_nonneg.mpr (mul_pos hdx (hhx i)).le).kronecker
      (scaledWeight1D_posDef hdy hhy).posSemidef
  have hB : Bx2d nx (by omega) ny * (Hx2d dx hx ny)⁻¹ * Hy2d nx dy hy * Bx2d nx (by omega) ny =
      (Bx2d nx (by omega) ny)ᴴ * ((Hx2d dx hx ny)⁻¹ * Hy2d nx dy hy) * Bx2d nx (by omega) ny := by
    rw [show (Bx2d nx (by omega) ny)ᴴ = Bx2d nx (by omega) ny by
      change (Bx2d nx (by omega) ny)ᵀ = _; rw [Bx2d_eq_kronecker, ← Matrix.kroneckerMap_transpose,
        Bx1D_transpose, Matrix.transpose_one]]; simp only [Matrix.mul_assoc]
  exact ((((H2d_posDef hdx hdy hhx hhy).posSemidef.conjTranspose_mul_mul_same _).smul hκ).add
    (hB ▸ (hmid.conjTranspose_mul_mul_same _).smul (mul_nonneg hτx2 hκ))).add
    (hRx.kronecker (scaledWeight1D_posDef hdy hhy).posSemidef)
private theorem dissipative_of_neg_posSemidef {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hsymm : (-M)ᵀ = -M) (hpsd : (-M).PosSemidef) (u : ι → ℝ) : u ⬝ᵥ ((M + Mᵀ) *ᵥ u) ≤ 0 := by
  have hMT : Mᵀ = M := by simpa using congr_arg Neg.neg hsymm
  rw [show M + Mᵀ = (-2 : ℝ) • (-M) by rw [hMT]; ext i j; simp; ring,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hnonneg : 0 ≤ u ⬝ᵥ ((-M) *ᵥ u) := hpsd.dotProduct_mulVec_nonneg u; linarith
section
variable {nx ny : ℕ} {dx dy κPerp τx0 τx1 τx2 τy0 τy1 τy2 : ℝ}
  {hx : Fin nx → ℝ} {hy : Fin ny → ℝ}
  {Dx Dxx Mx Rx : Matrix (Fin nx) (Fin nx) ℝ} {Dy Dyy My Ry : Matrix (Fin ny) (Fin ny) ℝ}
  (hnx : 2 ≤ nx) (hny : 2 ≤ ny) (hdx : 0 < dx) (hdy : 0 < dy) (hκ : 0 ≤ κPerp)
  (hhx : ∀ i, 0 < hx i) (hhy : ∀ j, 0 < hy j)
  (hcompatX : IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ κPerp) Mx Rx)
  (hcompatY : IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ κPerp) My Ry)
  (hτx1 : τx1 = 1) (hτx0 : τx0 = -(1 + τx2)) (hτx2 : 0 ≤ τx2)
  (hτy1 : τy1 = -(1 / 2 : ℝ)) (hτy2 : τy2 = 1 / 2)
include hnx hny hdx hdy hκ hhx hhy hcompatX hcompatY hτx1 hτx0 hτx2 hτy1 hτy2
/-- Repaired Theorem 3.1 (`thm:spsd_perpendicular_diffution_operator`, `main.tex:424-431`) under
the sharp $1/4$ periodic penalty condition. -/
theorem perpMat_eq_neg_inv_H2d_mul_sharp
    (hτy0 : τy0 ≤ -(κPerp / (4 * dy)) * ((hy ⟨0, by omega⟩)⁻¹ + (hy ⟨ny - 1, by omega⟩)⁻¹)) :
    let A_perp := -(H2d dx dy hx hy *
      perpMat dx dy hx hy (by omega) (by omega) Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2)
    perpMat dx dy hx hy (by omega) (by omega) Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2 =
      -(H2d dx dy hx hy)⁻¹ * A_perp ∧ A_perpᵀ = A_perp ∧ A_perp.PosSemidef := by
  dsimp only
  let P := perpMat dx dy hx hy (by omega) (by omega) Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2
  have hHinv : (H2d dx dy hx hy)⁻¹ * H2d dx dy hx hy = 1 :=
    Matrix.nonsing_inv_mul _ (H2d_posDef hdx hdy hhx hhy).det_pos.ne'.isUnit
  have hA : (-(H2d dx dy hx hy * P)).PosSemidef := by
    rw [show -(H2d dx dy hx hy * P) = _ from perpMat_neg_H_split dx dy hx hy _ _ Dx Dxx Dy Dyy
      κPerp τx0 τx1 τy0 τy1 τy2, y_part_eq_kronecker Dy Dyy (by omega) hdy.ne'
      (fun j ↦ (hhy j).ne')]
    exact (x_part_posSemidef hcompatX hnx hdx hdy hκ hhx hhy hτx1 hτx0 hτx2).add
      ((scaledWeight1D_posDef hdx hhx).posSemidef.kronecker
        (yEnergyMat1D_posSemidef hcompatY hny hdy hκ hhy hτy1 hτy2 hτy0))
  refine ⟨?_, hA.isHermitian.eq, hA⟩
  rw [show -(H2d dx dy hx hy)⁻¹ * -(H2d dx dy hx hy * P) = P by
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, hHinv, Matrix.one_mul]]
/-- Repaired Theorem 3.1 (`thm:spsd_perpendicular_diffution_operator`, `main.tex:424-431`) under
the `max` periodic penalty condition of `main.tex:1655`. -/
theorem perpMat_eq_neg_inv_H2d_mul
    (hτy0 : τy0 ≤ -(κPerp / (2 * dy)) * max (hy ⟨0, by omega⟩)⁻¹ (hy ⟨ny - 1, by omega⟩)⁻¹) :
    let A_perp := -(H2d dx dy hx hy *
      perpMat dx dy hx hy (by omega) (by omega) Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2)
    perpMat dx dy hx hy (by omega) (by omega) Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2 =
      -(H2d dx dy hx hy)⁻¹ * A_perp ∧ A_perpᵀ = A_perp ∧ A_perp.PosSemidef :=
  perpMat_eq_neg_inv_H2d_mul_sharp hnx hny hdx hdy hκ hhx hhy hcompatX hcompatY
    hτx1 hτx0 hτx2 hτy1 hτy2 (tauY0_sharp_of_max hdy hκ hτy0)
/-- Sharp $\mathbf{H}$-energy dissipativity of $\mathbf{P}_\perp$. -/
theorem perpMat_H_dissipative_sharp
    (hτy0 : τy0 ≤ -(κPerp / (4 * dy)) * ((hy ⟨0, by omega⟩)⁻¹ + (hy ⟨ny - 1, by omega⟩)⁻¹))
    (u : Fin nx × Fin ny → ℝ) :
    u ⬝ᵥ ((H2d dx dy hx hy *
        perpMat dx dy hx hy (by omega) (by omega) Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2 +
      (H2d dx dy hx hy *
        perpMat dx dy hx hy (by omega) (by omega)
          Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2)ᵀ) *ᵥ u) ≤ 0 :=
  let r := perpMat_eq_neg_inv_H2d_mul_sharp hnx hny hdx hdy hκ hhx hhy
    hcompatX hcompatY hτx1 hτx0 hτx2 hτy1 hτy2 hτy0
  dissipative_of_neg_posSemidef r.2.1 r.2.2 u
/-- $\mathbf{H}$-energy dissipativity of $\mathbf{P}_\perp$ under the repaired `max` condition. -/
theorem perpMat_H_dissipative
    (hτy0 : τy0 ≤ -(κPerp / (2 * dy)) * max (hy ⟨0, by omega⟩)⁻¹ (hy ⟨ny - 1, by omega⟩)⁻¹)
    (u : Fin nx × Fin ny → ℝ) :
    u ⬝ᵥ ((H2d dx dy hx hy *
        perpMat dx dy hx hy (by omega) (by omega) Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2 +
      (H2d dx dy hx hy *
        perpMat dx dy hx hy (by omega) (by omega)
          Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2)ᵀ) *ᵥ u) ≤ 0 :=
  perpMat_H_dissipative_sharp hnx hny hdx hdy hκ hhx hhy hcompatX hcompatY
    hτx1 hτx0 hτx2 hτy1 hτy2 (tauY0_sharp_of_max hdy hκ hτy0) u
end
/-- Joint non-vacuity witness on a $3 \times 2$ grid with `sbp21Diff`, `compatibleSecondDerivOp`,
$\kappa_\perp = 1$, $\Delta x = 1/2$, $\Delta y = 1$, strict gap $\alpha < \beta$, and positive
energy mode. -/
theorem exists_repaired_perpMat_sbp21 :
    ∃ (dx dy κPerp τx0 τx1 τx2 τy0 τy1 τy2 : ℝ)
      (hx : Fin 3 → ℝ) (hy : Fin 2 → ℝ)
      (Dx Dxx Mx Rx : Matrix (Fin 3) (Fin 3) ℝ) (Dy Dyy My Ry : Matrix (Fin 2) (Fin 2) ℝ),
      0 < dx ∧ 0 < dy ∧ 0 < κPerp ∧ (∀ i, 0 < hx i) ∧ (∀ j, 0 < hy j) ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid 3 0 1) (fun i ↦ dx * hx i) Dx ∧
      IsFSBPOperator (Submodule.span ℝ {fun _ : ℝ ↦ (1 : ℝ), fun t : ℝ ↦ t})
        (uniformGrid 2 0 1) (fun j ↦ dy * hy j) Dy ∧
      IsCompatibleSecondDerivSBP Dx Dxx (fun i ↦ dx * hx i) (fun _ ↦ κPerp) Mx Rx ∧
      IsCompatibleSecondDerivSBP Dy Dyy (fun j ↦ dy * hy j) (fun _ ↦ κPerp) My Ry ∧
      τx1 = 1 ∧ τx0 = -(1 + τx2) ∧ 0 ≤ τx2 ∧ τy1 = -(1 / 2 : ℝ) ∧ τy2 = 1 / 2 ∧
      τy0 ≤ -(κPerp / (2 * dy)) * max (hy ⟨0, by decide⟩)⁻¹ (hy ⟨1, by decide⟩)⁻¹ ∧
      alphaH2L2 hx hy (by decide) (by decide) < betaH2L2 hx hy (by decide) (by decide) ∧
      (let P := perpMat dx dy hx hy (by decide) (by decide)
          Dx Dxx Dy Dyy κPerp τx0 τx1 τy0 τy1 τy2
        let A_perp := -(H2d dx dy hx hy * P)
        P = -(H2d dx dy hx hy)⁻¹ * A_perp ∧ A_perpᵀ = A_perp ∧ A_perp.PosSemidef ∧
        (∀ u, u ⬝ᵥ ((H2d dx dy hx hy * P + (H2d dx dy hx hy * P)ᵀ) *ᵥ u) ≤ 0) ∧
        (∃ u : Fin 3 × Fin 2 → ℝ, 0 < u ⬝ᵥ (A_perp *ᵥ u))) := by
  let dx : ℝ := 1 / 2; let dy : ℝ := 1; let κPerp : ℝ := 1; let τx0 : ℝ := -1; let τx1 : ℝ := 1
  let τx2 : ℝ := 0; let τy0 : ℝ := -1; let τy1 : ℝ := -(1 / 2 : ℝ); let τy2 : ℝ := 1 / 2
  let hx : Fin 3 → ℝ := fun i ↦ if i.1 = 0 ∨ i.1 = 2 then 1 / 2 else 1
  let hy : Fin 2 → ℝ := fun _ ↦ 1 / 2; let Dx := sbp21Diff 3 0 1; let Dy := sbp21Diff 2 0 1
  let Dxx := compatibleSecondDerivOp (fun i ↦ dx * hx i) (fun _ ↦ κPerp) Dx 0
  let Dyy := compatibleSecondDerivOp (fun j ↦ dy * hy j) (fun _ ↦ κPerp) Dy 0
  have hhx : ∀ i, 0 < hx i := fun i ↦ by fin_cases i <;> norm_num [hx]
  have hhy : ∀ j, 0 < hy j := fun _ ↦ by norm_num [hy]
  have hfx := isFSBPOperator_sbp21 (N := 3) (a := 0) (b := 1) (by decide) zero_lt_one
  have hfy := isFSBPOperator_sbp21 (N := 2) (a := 0) (b := 1) (by decide) zero_lt_one
  rw [show sbp21Weights 3 0 1 = fun i ↦ dx * hx i from by
    ext i; fin_cases i <;> norm_num [dx, hx, sbp21Weights_apply, uniformStep_def]] at hfx
  rw [show sbp21Weights 2 0 1 = fun j ↦ dy * hy j from by
    ext j; fin_cases j <;> norm_num [dy, hy, sbp21Weights_apply, uniformStep_def]] at hfy
  have hcx := isCompatibleSecondDerivSBP_compatibleSecondDerivOp (hx := fun i ↦ dx * hx i)
    (κ := fun _ ↦ κPerp) (Dx := Dx) (R := 0) (fun i ↦ mul_pos (by norm_num [dx]) (hhx i))
    (fun _ ↦ by norm_num [κPerp]) Matrix.PosSemidef.zero
  have hcy := isCompatibleSecondDerivSBP_compatibleSecondDerivOp (hx := fun j ↦ dy * hy j)
    (κ := fun _ ↦ κPerp) (Dx := Dy) (R := 0) (fun j ↦ mul_pos (by norm_num [dy]) (hhy j))
    (fun _ ↦ by norm_num [κPerp]) Matrix.PosSemidef.zero
  have hτy0 : τy0 ≤ -(κPerp / (2 * dy)) * max (hy ⟨0, by decide⟩)⁻¹ (hy ⟨1, by decide⟩)⁻¹ := by
    norm_num [τy0, κPerp, dy, hy]
  have hαβ : alphaH2L2 hx hy (by decide) (by decide) < betaH2L2 hx hy (by decide) (by decide) := by
    have hp := minWeight2D_pos (by decide) (by decide) hhx hhy; rw [alphaH2L2_def, betaH2L2_def]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr hp) (Real.sqrt_lt_sqrt hp.le (lt_of_le_of_lt
      ((minWeight2D_le hx hy (by decide) (by decide) 0 0).trans_eq (by norm_num [hx, hy]))
      (lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 1 / 2)
        ((le_maxWeight2D hx hy (by decide) (by decide) 1 0).trans_eq' (by norm_num [hx, hy])))))
  obtain ⟨hfac, hsymm, hpsd⟩ := perpMat_eq_neg_inv_H2d_mul (τx0 := τx0) (τx2 := τx2)
    (by decide : 2 ≤ 3) (by decide : 2 ≤ 2) (by norm_num [dx]) (by norm_num [dy])
    (by norm_num [κPerp]) hhx hhy hcx hcy rfl (by norm_num [τx0, τx2]) le_rfl rfl rfl hτy0
  let u₀ : Fin 3 × Fin 2 → ℝ := fun p ↦ if p.1 = 1 then 1 else 0
  refine ⟨dx, dy, κPerp, τx0, τx1, τx2, τy0, τy1, τy2, hx, hy, Dx, Dxx, _, 0, Dy, Dyy, _, 0,
    by norm_num [dx], by norm_num [dy], by norm_num [κPerp], hhx, hhy, hfx, hfy, hcx, hcy, rfl,
    by norm_num [τx0, τx2], by norm_num [τx2], rfl, rfl, hτy0, hαβ, hfac, hsymm, hpsd,
    dissipative_of_neg_posSemidef hsymm hpsd, ⟨u₀, ?_⟩⟩
  rw [perpEnergy_dotProduct_mulVec_eq (τx0 := τx0) (τx2 := τx2) hcx hcy (by decide : 2 ≤ 3)
    (by decide : 2 ≤ 2) (by norm_num [dx]) (by norm_num [dy]) (fun i ↦ (hhx i).ne')
    (fun j ↦ (hhy j).ne') rfl (by norm_num [τx0, τx2]) rfl rfl u₀]
  let v := (Dx2d Dx 2 - (Hx2d dx hx 2)⁻¹ * Bx2d 3 (by decide) 2) *ᵥ u₀
  have hv_pos : 0 < v ⬝ᵥ (H2d dx dy hx hy *ᵥ v) := by
    have hv00 : v (0, 0) = 2 := by
      simp only [v, Matrix.sub_mulVec, Pi.sub_apply, Dx2d_def, Hx2d_inv (dx := dx) 2
        (by norm_num [dx]) (fun i ↦ (hhx i).ne'), Bx2d_eq_kronecker, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, Matrix.mul_apply, Bx1D_def,
        Bnx1D_def, B1x1D_def, Matrix.sub_apply, Matrix.vecMulVec_apply, eFirst_apply, eLast_apply,
        Fin.sum_univ_three, Fin.sum_univ_two, u₀, Dx, sbp21Diff_apply, sbp21Stiffness_apply,
        sbp21Weights_apply, uniformStep_def]; norm_num [dx, hx]
    simpa using (H2d_posDef (by norm_num [dx]) (by norm_num [dy]) hhx hhy).dotProduct_mulVec_pos
      (fun h ↦ by have h0 := congr_fun h (0, 0); rw [hv00] at h0; norm_num at h0)
  rw [show u₀ ⬝ᵥ (((Dx2d Dx 2 - (Hx2d dx hx 2)⁻¹ * Bx2d 3 (by decide) 2)ᵀ * H2d dx dy hx hy *
      (Dx2d Dx 2 - (Hx2d dx hx 2)⁻¹ * Bx2d 3 (by decide) 2)) *ᵥ u₀) = v ⬝ᵥ (H2d dx dy hx hy *ᵥ v)
    by rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]]
  simp only [τx2, κPerp, zero_mul, one_mul, Matrix.kronecker_zero, Matrix.zero_kronecker,
    Matrix.mul_zero, add_zero, Matrix.zero_mulVec, dotProduct_zero]
  refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hv_pos ?_)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_pos (by norm_num [dx]) (hhx i)).le
      ((schurMat3x3_posSemidef_of_max (by norm_num [dy]) (hhy ⟨0, by decide⟩)
        (hhy ⟨1, by decide⟩) (by norm_num [κPerp]) hτy0).dotProduct_mulVec_nonneg _))
  rw [interiorYProj2d_eq_kronecker 3 (by decide : 2 ≤ 2), show (fun j : Fin 2 ↦
    if j.1 = 0 ∨ j.1 = 2 - 1 then (0 : ℝ) else 1) = 0 by ext j; fin_cases j <;> simp]; simp
end RepairedTheorem31
end Papers.arxiv_2306_00423
