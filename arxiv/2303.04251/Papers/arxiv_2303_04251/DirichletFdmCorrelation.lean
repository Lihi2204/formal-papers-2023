module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangmin Jiao, "Optimal Solutions of
   Well-Posed Linear Systems via Low-Precision Right-Preconditioned GMRES with Forward and
   Backward Stabilization", arXiv:2303.04251, https://arxiv.org/abs/2303.04251. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Dirichlet2DSpectral
public import Papers.arxiv_2303_04251.Defs

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# 2D Dirichlet Laplacian Scaling and Strongly Correlated Perturbations

Formalization of Section 2.1 (`exa:fdm` and `claim:The-rounding-errors`) of Xiangmin Jiao,
*Optimal Solutions of Well-Posed Linear Systems via Low-Precision Right-Preconditioned GMRES with
Forward and Backward Stabilization* (`arXiv:2303.04251v1`), built on
`PaperLib.NumericalAnalysis.FiniteDifference.Dirichlet2DSpectral`,
`PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning`, `Papers.«arxiv-2303.04251».Defs`, and
`TauCeti` matrix operator-norm analysis under standard Lean axioms:

1. **Spectral vs. `l2CondNumber` identification**: for every real symmetric positive definite
   matrix `A` on a nonempty finite index type, `A.l2CondNumber = hA.spectralCond`.
2. **2D Dirichlet Laplacian scaling and asymptotics** (`exa:fdm`): exact $h^2$ rescaling of
   `dirichletLaplacian2DMatrix` (and its negated $-\Delta u = -f$ convention), exact
   identification of `(dirichletLaplacian2DMatrix m m h h).l2CondNumber` with
   `dirichletLaplacian2DCond m m h h`, and asymptotic growth
   $\kappa(A) \sim \frac{4}{\pi^2}(m + 1)^2$.
3. **Strongly correlated grid-spacing roundoff and diagonal witness** (`exa:fdm`,
   `claim:The-rounding-errors`): under $\tilde{h} = h(1 + \delta)$, the relative forward error
   $|(1 + \delta)^2 - 1|$ is independent of mesh size $m$ and $\kappa(A)$; reindexed
   $m^2 \times m^2$ matrices of arbitrarily large condition number satisfy `IsStronglyCorrelated`
   with $O(\varepsilon_w)$ forward error; and the explicit diagonal family
   $A_k = \mathrm{diag}(1, k+1)$ with $\varepsilon_w(k) = 1 / \sqrt{k + 2}$ satisfies
   $\kappa(A_k) \to \infty$, $\kappa(A_k)\varepsilon_w(k) \to \infty$, `IsStronglyCorrelated`, and
   $O(\varepsilon_w)$ relative forward error.

## Main declarations

- `Papers.«arxiv-2303.04251».l2CondNumber_eq_spectralCond`
- `Papers.«arxiv-2303.04251».dirichletLaplacian2DMatrix_scaling`
- `Papers.«arxiv-2303.04251».dirichletLaplacian2DMatrix_l2CondNumber`
- `Papers.«arxiv-2303.04251».tendsto_dirichletLaplacian2DMatrix_l2CondNumber_div`
- `Papers.«arxiv-2303.04251».exa_fdm_strongly_correlated`
- `Papers.«arxiv-2303.04251».exa_fdm_reindexed_strongly_correlated`
- `Papers.«arxiv-2303.04251».claim_rounding_errors_diag_family`

## Source correspondence

- `fbsmr.tex` (`arXiv:2303.04251v1`):
  - `\label{exa:fdm}` (lines 437–455): `dirichletLaplacian2DMatrix_scaling`,
    `dirichletLaplacian2DMatrix_l2CondNumber`,
    `tendsto_dirichletLaplacian2DMatrix_l2CondNumber_div`, `exa_fdm_strongly_correlated`,
    `exa_fdm_reindexed_strongly_correlated`.
  - `\label{claim:The-rounding-errors}` (lines 458–466): `claim_rounding_errors_diag_family`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_04251

open Filter Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator Topology

private lemma matrix_smul_inv_of_isUnit {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    {A : Matrix n n 𝕜} (hA : IsUnit A) {c : 𝕜} (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv A hAd]

private lemma toEuclideanLin_mul_inv_self {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 n) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  apply WithLp.ofLp_injective 2
  change A *ᵥ (A⁻¹ *ᵥ v.ofLp) = v.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec]

private lemma norm_toEuclideanLin_le_l2OpNorm {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  have h := M.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv m 𝕜).symm (M *ᵥ v.ofLp) = M.toEuclideanLin v := rfl
  rwa [heq] at h

private lemma dirichletLaplacian2DMatrix_eq_smul_one (m₁ m₂ : ℕ) (h : ℝ) :
    NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h h =
      (1 / h ^ 2) • NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ 1 1 := by
  ext p q
  simp only [NumericalAnalysis.dirichletLaplacian2DMatrix_apply,
    Matrix.dirichletLaplacian1D_apply, Matrix.smul_apply, smul_eq_mul, one_pow, div_one, one_mul]
  split_ifs <;> ring

/-- For every real symmetric positive definite matrix `A` on a nonempty finite index type,
`A.l2CondNumber` coincides with `hA.spectralCond = λ_max(A) / λ_min(A)`. -/
theorem l2CondNumber_eq_spectralCond {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : A.l2CondNumber = hA.spectralCond := by
  let hH := hA.isHermitian
  let lam : ι → ℝ := hH.eigenvalues
  have hlam_pos : ∀ i : ι, 0 < lam i := fun i ↦ hA.eigenvalues_pos i
  have hlam_mem : ∀ i : ι, lam i ∈ Set.Icc hH.isSymm.minEigenvalue hH.isSymm.maxEigenvalue := by
    intro i
    have hv_ne : (⇑(hH.eigenvectorBasis i) : ι → ℝ) ≠ 0 := by
      intro h0
      have hn : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have hz : (hH.eigenvectorBasis i : EuclideanSpace ℝ ι) = 0 :=
        WithLp.ofLp_injective 2 h0
      rw [hz, norm_zero] at hn
      norm_num at hn
    exact hH.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne (hH.mulVec_eigenvectorBasis i)
  have hmax_pos : 0 < hH.isSymm.maxEigenvalue := hA.maxEigenvalue_pos
  have hmin_pos : 0 < hH.isSymm.minEigenvalue := hA.isSymm_minEigenvalue_pos
  have hnorm_A : ‖A‖ = hH.isSymm.maxEigenvalue := by
    refine le_antisymm ?_ ?_
    · rw [hH.l2_opNorm_eq_norm_eigenvalues]
      refine (pi_norm_le_iff_of_nonneg hmax_pos.le).mpr fun i ↦ ?_
      rw [Real.norm_of_nonneg (hlam_pos i).le]
      exact (hlam_mem i).2
    · obtain ⟨v, hv1, heig⟩ := hH.isSymm.exists_unit_eigenvector_maxEigenvalue
      let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
      have hx_sq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa [x, dotProduct, sq] using hv1
      have hx_norm : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
      have hAx : A.toEuclideanLin x = hH.isSymm.maxEigenvalue • x := by
        apply WithLp.ofLp_injective 2
        change A *ᵥ v = hH.isSymm.maxEigenvalue • v
        exact heig
      have hle := norm_toEuclideanLin_le_l2OpNorm A x
      rw [hAx, norm_smul, Real.norm_of_nonneg hmax_pos.le, hx_norm, mul_one, mul_one] at hle
      exact hle
  let U : unitaryGroup ι ℝ := hH.eigenvectorUnitary
  have hspec : A = (U : Matrix ι ι ℝ) * diagonal lam * (star U : Matrix ι ι ℝ) := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hAinv_eq : A⁻¹ = (U : Matrix ι ι ℝ) * diagonal (fun i ↦ (lam i)⁻¹) *
      (star U : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    have hD : diagonal lam * diagonal (fun i ↦ (lam i)⁻¹) = (1 : Matrix ι ι ℝ) := by
      rw [diagonal_mul_diagonal]
      have h1 : (fun i : ι ↦ lam i * (lam i)⁻¹) = 1 :=
        funext fun i ↦ mul_inv_cancel₀ (hlam_pos i).ne'
      rw [h1]; rfl
    calc A * ((U : Matrix ι ι ℝ) * diagonal (fun i ↦ (lam i)⁻¹) * (star U : Matrix ι ι ℝ))
        = (U : Matrix ι ι ℝ) * diagonal lam * ((star U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)) *
            diagonal (fun i ↦ (lam i)⁻¹) * (star U : Matrix ι ι ℝ) := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℝ) * (diagonal lam * diagonal (fun i ↦ (lam i)⁻¹)) *
            (star U : Matrix ι ι ℝ) := by
          rw [Unitary.star_mul_self_of_mem U.2, Matrix.mul_one, ← Matrix.mul_assoc]
      _ = 1 := by rw [hD, Matrix.mul_one, Unitary.mul_star_self_of_mem U.2]
  have hnorm_Ainv : ‖A⁻¹‖ = (hH.isSymm.minEigenvalue)⁻¹ := by
    refine le_antisymm ?_ ?_
    · rw [hAinv_eq, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
        CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hmin_pos.le)).mpr fun i ↦ ?_
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hlam_pos i).le)]
      exact inv_anti₀ hmin_pos (hlam_mem i).1
    · obtain ⟨v, hv1, heig⟩ := hH.isSymm.exists_unit_eigenvector_minEigenvalue
      let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
      have hx_sq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa [x, dotProduct, sq] using hv1
      have hx_norm : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
      have hAx : A.toEuclideanLin x = hH.isSymm.minEigenvalue • x := by
        apply WithLp.ofLp_injective 2
        change A *ᵥ v = hH.isSymm.minEigenvalue • v
        exact heig
      have hAinv_x : A⁻¹.toEuclideanLin x = (hH.isSymm.minEigenvalue)⁻¹ • x := by
        have h1 : A⁻¹.toEuclideanLin (A.toEuclideanLin x) = x := by
          apply WithLp.ofLp_injective 2
          change A⁻¹ *ᵥ (A *ᵥ x.ofLp) = x.ofLp
          rw [Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
            Matrix.one_mulVec]
        have h2 : A⁻¹.toEuclideanLin (hH.isSymm.minEigenvalue • x) = x := by
          simpa only [hAx] using h1
        rw [map_smul] at h2
        calc A⁻¹.toEuclideanLin x
            = (hH.isSymm.minEigenvalue)⁻¹ • (hH.isSymm.minEigenvalue • A⁻¹.toEuclideanLin x) := by
              rw [smul_smul, inv_mul_cancel₀ hmin_pos.ne', one_smul]
          _ = (hH.isSymm.minEigenvalue)⁻¹ • x := by rw [h2]
      have hle := norm_toEuclideanLin_le_l2OpNorm A⁻¹ x
      rw [hAinv_x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmin_pos.le),
        hx_norm, mul_one, mul_one] at hle
      exact hle
  rw [A.l2CondNumber_def, hnorm_A, hnorm_Ainv, PosDef.spectralCond_def, div_eq_mul_inv]

/-- Exact $h^2$-rescaling of `dirichletLaplacian2DMatrix` (and its negation `-A`, matching the
$-\Delta u = -f$ sign convention): scaling by `h ^ 2` eliminates grid spacing `h`. -/
theorem dirichletLaplacian2DMatrix_scaling (m₁ m₂ : ℕ) {h : ℝ} (hh : h ≠ 0) :
    h ^ 2 • NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h h =
        NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ 1 1 ∧
      h ^ 2 • (-NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h h) =
        -NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ 1 1 := by
  have hpos : h ^ 2 • NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h h =
      NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ 1 1 := by
    rw [dirichletLaplacian2DMatrix_eq_smul_one, smul_smul, mul_one_div,
      div_self (pow_ne_zero 2 hh), one_smul]
  exact ⟨hpos, by rw [smul_neg, hpos]⟩

/-- For any `1 ≤ m` and `h ≠ 0`, `l2CondNumber` of `dirichletLaplacian2DMatrix m m h h` equals
`dirichletLaplacian2DCond m m h h`, and scales asymptotically as `(4 / π²) * (m + 1)²`. -/
theorem dirichletLaplacian2DMatrix_l2CondNumber (m : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : h ≠ 0) :
    (NumericalAnalysis.dirichletLaplacian2DMatrix m m h h).l2CondNumber =
      NumericalAnalysis.dirichletLaplacian2DCond m m h h := by
  have : NeZero m := ⟨by omega⟩
  have hpd := NumericalAnalysis.posDef_dirichletLaplacian2DMatrix_of_ne_zero m m
    (Or.inl hh : h ≠ 0 ∨ h ≠ 0)
  rw [l2CondNumber_eq_spectralCond hpd,
    NumericalAnalysis.spectralCond_dirichletLaplacian2DMatrix m m hm hm
      (Or.inl hh : h ≠ 0 ∨ h ≠ 0)]

/-- Asymptotic $O(m^2)$ growth of `(dirichletLaplacian2DMatrix m m h h).l2CondNumber`. -/
theorem tendsto_dirichletLaplacian2DMatrix_l2CondNumber_div {h : ℝ} (hh : h ≠ 0) :
    Tendsto
      (fun m : ℕ ↦ (NumericalAnalysis.dirichletLaplacian2DMatrix m m h h).l2CondNumber /
        ((4 / Real.pi ^ 2) * ((m : ℝ) + 1) ^ 2))
      atTop (𝓝 1) := by
  refine (NumericalAnalysis.tendsto_dirichletLaplacian2DCond_square_div hh).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [dirichletLaplacian2DMatrix_l2CondNumber m hm hh]

/-- Under a uniform grid-spacing roundoff `hTilde = h * (1 + δ)` (`1 + δ ≠ 0`, `h ≠ 0`),
`δA = dirichletLaplacian2DMatrix m m hTilde hTilde - A` equals `(h ^ 2 / hTilde ^ 2 - 1) • A`,
has correlated residual `‖δA (A⁻¹ b)‖ / ‖b‖ = |h² / hTilde² - 1|`, and yields relative forward
error `|(1 + δ)² - 1| = |h² / hTilde² - 1| / |h² / hTilde²|` independent of `m` and
`κ(A) = dirichletLaplacian2DCond m m h h`. -/
theorem exa_fdm_strongly_correlated (m : ℕ) (hm : 1 ≤ m) {h δ : ℝ} (hh : h ≠ 0)
    (hδ : 1 + δ ≠ 0) {b : EuclideanSpace ℝ (Fin m × Fin m)} (hb : b ≠ 0) :
    let hTilde := h * (1 + δ)
    let A := NumericalAnalysis.dirichletLaplacian2DMatrix m m h h
    let δA := NumericalAnalysis.dirichletLaplacian2DMatrix m m hTilde hTilde - A
    let c := h ^ 2 / hTilde ^ 2
    IsUnit A ∧ A.l2CondNumber = NumericalAnalysis.dirichletLaplacian2DCond m m h h ∧
      δA = (c - 1) • A ∧
      ‖δA.toEuclideanLin (A⁻¹.toEuclideanLin b)‖ / ‖b‖ = |c - 1| ∧
      ‖(A + δA)⁻¹.toEuclideanLin b - A⁻¹.toEuclideanLin b‖ / ‖A⁻¹.toEuclideanLin b‖ =
        |c - 1| / |c| ∧
      ‖(A + δA)⁻¹.toEuclideanLin b - A⁻¹.toEuclideanLin b‖ / ‖A⁻¹.toEuclideanLin b‖ =
        |(1 + δ) ^ 2 - 1| := by
  intro hTilde A δA c
  have hhT : hTilde ≠ 0 := mul_ne_zero hh hδ
  have hc_ne : c ≠ 0 := div_ne_zero (pow_ne_zero 2 hh) (pow_ne_zero 2 hhT)
  have hpd := NumericalAnalysis.posDef_dirichletLaplacian2DMatrix m m hh hh
  have hunit : IsUnit A := hpd.isUnit
  have hcond := dirichletLaplacian2DMatrix_l2CondNumber m hm hh
  have hA_tilde : NumericalAnalysis.dirichletLaplacian2DMatrix m m hTilde hTilde = c • A := by
    dsimp [A]
    rw [dirichletLaplacian2DMatrix_eq_smul_one, dirichletLaplacian2DMatrix_eq_smul_one m m h,
      smul_smul]
    congr 1
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    have hhT2 : hTilde ^ 2 ≠ 0 := pow_ne_zero 2 hhT
    dsimp [c]
    field_simp
  have hδA : δA = (c - 1) • A := by
    dsimp [δA]
    rw [hA_tilde, sub_smul, one_smul]
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hAb : A⁻¹.toEuclideanLin b ≠ 0 := by
    intro h0
    apply hb
    rw [← toEuclideanLin_mul_inv_self hunit b, h0, map_zero]
  have hAb_pos : 0 < ‖A⁻¹.toEuclideanLin b‖ := norm_pos_iff.mpr hAb
  have hcorr : ‖δA.toEuclideanLin (A⁻¹.toEuclideanLin b)‖ / ‖b‖ = |c - 1| := by
    have hact : δA.toEuclideanLin (A⁻¹.toEuclideanLin b) = (c - 1) • b := by
      rw [hδA, map_smul, LinearMap.smul_apply, toEuclideanLin_mul_inv_self hunit b]
    rw [hact, norm_smul, Real.norm_eq_abs, mul_div_cancel_right₀ _ hb_pos.ne']
  have hadd : A + δA = c • A := by
    dsimp [δA]
    rw [add_sub_cancel, hA_tilde]
  have hfwd_vec : (A + δA)⁻¹.toEuclideanLin b - A⁻¹.toEuclideanLin b =
      (c⁻¹ - 1) • A⁻¹.toEuclideanLin b := by
    rw [hadd, matrix_smul_inv_of_isUnit hunit hc_ne, map_smul, LinearMap.smul_apply,
      sub_smul, one_smul]
  have hfwd1 : ‖(A + δA)⁻¹.toEuclideanLin b - A⁻¹.toEuclideanLin b‖ / ‖A⁻¹.toEuclideanLin b‖ =
      |c - 1| / |c| := by
    rw [hfwd_vec, norm_smul, Real.norm_eq_abs, mul_div_cancel_right₀ _ hAb_pos.ne']
    have heq : c⁻¹ - 1 = -(c - 1) / c := by field_simp; ring
    rw [heq, abs_div, abs_neg]
  have hfwd2 : |c - 1| / |c| = |(1 + δ) ^ 2 - 1| := by
    have hc_eq : c = ((1 + δ) ^ 2)⁻¹ := by
      dsimp [c, hTilde]
      field_simp
    have h1 : (1 + δ) ^ 2 ≠ 0 := pow_ne_zero 2 hδ
    rw [hc_eq, ← abs_div, ← abs_neg ((1 + δ) ^ 2 - 1)]
    congr 1
    field_simp
    ring
  exact ⟨hunit, hcond, hδA, hcorr, hfwd1, hfwd1.trans hfwd2⟩

/-- Reindexed 2D Dirichlet Laplacian witness for `IsStronglyCorrelated`: for any condition
threshold `C : ℝ`, `h ≠ 0`, and `εw : ℕ → ℝ` tending to `0`, there exists `m ≥ 1` such that the
reindexed `m² × m²` Dirichlet Laplacian `A` has `A.l2CondNumber > C`, the rounding perturbations
`δA k` from `hTilde k = h * (1 + εw k)` satisfy `IsStronglyCorrelated atTop (fun _ ↦ A) ... εw`,
and the relative forward error is `=O[atTop] εw` independently of `C` and `m`. -/
theorem exa_fdm_reindexed_strongly_correlated {h : ℝ} (hh : h ≠ 0) (C : ℝ) {εw : ℕ → ℝ}
    (hεw : Tendsto εw atTop (𝓝 0)) :
    ∃ m : ℕ, 1 ≤ m ∧
      let e := finProdFinEquiv (m := m) (n := m)
      let A : Matrix (Fin (m * m)) (Fin (m * m)) ℝ :=
        (NumericalAnalysis.dirichletLaplacian2DMatrix m m h h).submatrix e.symm e.symm
      C < A.l2CondNumber ∧
      ∀ b : EuclideanSpace ℝ (Fin (m * m)), b ≠ 0 →
        let δA : ℕ → Matrix (Fin (m * m)) (Fin (m * m)) ℝ := fun k ↦
          (NumericalAnalysis.dirichletLaplacian2DMatrix m m (h * (1 + εw k))
            (h * (1 + εw k)) -
            NumericalAnalysis.dirichletLaplacian2DMatrix m m h h).submatrix e.symm e.symm
        IsStronglyCorrelated atTop (fun _ ↦ A) (fun _ ↦ b) δA εw ∧
          (fun k ↦ ‖(A + δA k)⁻¹.toEuclideanLin b - A⁻¹.toEuclideanLin b‖ /
            ‖A⁻¹.toEuclideanLin b‖) =O[atTop] εw := by
  have hcond_atTop : Tendsto
      (fun m : ℕ ↦ (NumericalAnalysis.dirichletLaplacian2DMatrix m m h h).l2CondNumber)
      atTop atTop := by
    have hquad : Tendsto (fun m : ℕ ↦ (4 / Real.pi ^ 2) * ((m : ℝ) + 1) ^ 2) atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) ?_
      exact (tendsto_pow_atTop (by norm_num)).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine (Tendsto.pos_mul_atTop one_pos (tendsto_dirichletLaplacian2DMatrix_l2CondNumber_div hh)
      hquad).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m _
    have hpos : (4 / Real.pi ^ 2) * ((m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    exact div_mul_cancel₀ _ hpos
  obtain ⟨m, hmC, hm1⟩ :=
    ((tendsto_atTop.mp hcond_atTop (C + 1)).and (eventually_ge_atTop 1)).exists
  refine ⟨m, hm1, ?_⟩
  intro e A
  have : Nonempty (Fin m × Fin m) := ⟨(⟨0, hm1⟩, ⟨0, hm1⟩)⟩
  have hnorm_submatrix : ∀ M : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ,
      ‖M.submatrix e.symm e.symm‖ = ‖M‖ := by
    intro M
    let P : Matrix (Fin (m * m)) (Fin (m * m)) ℝ := M.submatrix e.symm e.symm
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
      let x' : EuclideanSpace ℝ (Fin m × Fin m) := WithLp.toLp 2 (x.ofLp ∘ e)
      have hx' : ‖x'‖ = ‖x‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_equiv e (fun _ ↦ by simp) fun p _ ↦ ?_
        simp [x']
      have hPx : ‖P.toEuclideanLin x‖ = ‖M.toEuclideanLin x'‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_equiv e.symm (fun _ ↦ by simp) fun i _ ↦ ?_
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, P, Matrix.submatrix_apply, x']
        congr 2
        refine Finset.sum_equiv e.symm (fun _ ↦ by simp) fun j _ ↦ ?_
        simp
      change ‖P.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖
      rw [hPx, ← hx']
      exact norm_toEuclideanLin_le_l2OpNorm M x'
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x' ↦ ?_
      let x : EuclideanSpace ℝ (Fin (m * m)) := WithLp.toLp 2 (x'.ofLp ∘ e.symm)
      have hx : ‖x‖ = ‖x'‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_equiv e.symm (fun _ ↦ by simp) fun i _ ↦ ?_
        simp [x]
      have hMx' : ‖M.toEuclideanLin x'‖ = ‖P.toEuclideanLin x‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_equiv e (fun _ ↦ by simp) fun p _ ↦ ?_
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, P, Matrix.submatrix_apply, x]
        congr 2
        refine Finset.sum_equiv e (fun _ ↦ by simp) fun q _ ↦ ?_
        simp
      change ‖M.toEuclideanLin x'‖ ≤ ‖P‖ * ‖x'‖
      rw [hMx', ← hx]
      exact norm_toEuclideanLin_le_l2OpNorm P x
  have hcond_eq : A.l2CondNumber =
      (NumericalAnalysis.dirichletLaplacian2DMatrix m m h h).l2CondNumber := by
    rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, hnorm_submatrix]
    have hinv : A⁻¹ = (NumericalAnalysis.dirichletLaplacian2DMatrix m m h h)⁻¹.submatrix
        e.symm e.symm := by
      have hpd := NumericalAnalysis.posDef_dirichletLaplacian2DMatrix m m hh hh
      have hAd : IsUnit (NumericalAnalysis.dirichletLaplacian2DMatrix m m h h).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
      refine Matrix.inv_eq_right_inv ?_
      have hmul :
          (NumericalAnalysis.dirichletLaplacian2DMatrix m m h h).submatrix e.symm e.symm *
            (NumericalAnalysis.dirichletLaplacian2DMatrix m m h h)⁻¹.submatrix e.symm e.symm =
          ((NumericalAnalysis.dirichletLaplacian2DMatrix m m h h) *
            (NumericalAnalysis.dirichletLaplacian2DMatrix m m h h)⁻¹).submatrix e.symm e.symm :=
        by
          ext i j
          simp only [Matrix.mul_apply, Matrix.submatrix_apply]
          exact Equiv.sum_comp e.symm (fun k ↦
            NumericalAnalysis.dirichletLaplacian2DMatrix m m h h (e.symm i) k *
              (NumericalAnalysis.dirichletLaplacian2DMatrix m m h h)⁻¹ k (e.symm j))
      change A *
        (NumericalAnalysis.dirichletLaplacian2DMatrix m m h h)⁻¹.submatrix e.symm e.symm = 1
      dsimp [A]
      rw [hmul, Matrix.mul_nonsing_inv _ hAd, Matrix.submatrix_one_equiv]
    rw [hinv, hnorm_submatrix]
  have hCA : C < A.l2CondNumber := by linarith
  refine ⟨hCA, fun b hb ↦ ?_⟩
  intro δA
  have hpd_raw := NumericalAnalysis.posDef_dirichletLaplacian2DMatrix m m hh hh
  have hunitA : IsUnit A := by
    have hdet : A.det = (NumericalAnalysis.dirichletLaplacian2DMatrix m m h h).det :=
      Matrix.det_submatrix_equiv_self e.symm _
    exact (Matrix.isUnit_iff_isUnit_det A).mpr
      (hdet ▸ (Matrix.isUnit_iff_isUnit_det _).mp hpd_raw.isUnit)
  have hδA_smul : ∀ k : ℕ, δA k = ((h ^ 2 / (h * (1 + εw k)) ^ 2) - 1) • A := by
    intro k
    ext i j
    dsimp [δA, A]
    rw [dirichletLaplacian2DMatrix_eq_smul_one, dirichletLaplacian2DMatrix_eq_smul_one m m h]
    simp only [Matrix.smul_apply, smul_eq_mul]
    by_cases h1 : εw k = -1
    · have hh0 : h * (1 + εw k) = 0 := by simp [h1]
      rw [hh0]
      simp only [zero_pow (by decide : 2 ≠ 0), div_zero, zero_mul, zero_sub]
      ring
    · have h1' : 1 + εw k ≠ 0 := fun h0 ↦ h1 (by linarith)
      have hhT : h * (1 + εw k) ≠ 0 := mul_ne_zero hh h1'
      have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
      have hhT2 : (h * (1 + εw k)) ^ 2 ≠ 0 := pow_ne_zero 2 hhT
      field_simp
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hAb : A⁻¹.toEuclideanLin b ≠ 0 := by
    intro h0
    apply hb
    rw [← toEuclideanLin_mul_inv_self hunitA b, h0, map_zero]
  have hAb_pos : 0 < ‖A⁻¹.toEuclideanLin b‖ := norm_pos_iff.mpr hAb
  have hsmall : ∀ᶠ k in atTop, |εw k| ≤ 1 / 2 :=
    (hεw.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun k hk ↦ by
        simpa [Real.dist_eq] using hk.le
  have hcorr : IsStronglyCorrelated atTop (fun _ ↦ A) (fun _ ↦ b) δA εw := by
    rw [isStronglyCorrelated_iff]
    refine Asymptotics.IsBigO.of_bound 10 (hsmall.mono fun k hk ↦ ?_)
    have h1 : 1 / 2 ≤ 1 + εw k := by linarith [(abs_le.mp hk).1]
    have h2 : 1 + εw k ≤ 3 / 2 := by linarith [(abs_le.mp hk).2]
    have h1_ne : 1 + εw k ≠ 0 := by linarith
    have hc_eq : h ^ 2 / (h * (1 + εw k)) ^ 2 - 1 = -(εw k * (2 + εw k)) / (1 + εw k) ^ 2 := by
      field_simp; ring
    have hnorm : ‖(δA k).toEuclideanLin (A⁻¹.toEuclideanLin b)‖ / ‖b‖ =
        |h ^ 2 / (h * (1 + εw k)) ^ 2 - 1| := by
      rw [hδA_smul k, map_smul, LinearMap.smul_apply, toEuclideanLin_mul_inv_self hunitA b,
        norm_smul, Real.norm_eq_abs, mul_div_cancel_right₀ _ hb_pos.ne']
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), hnorm, hc_eq,
      abs_div, abs_neg, abs_mul, Real.norm_eq_abs]
    have hnum : |2 + εw k| ≤ 5 / 2 := abs_le.mpr ⟨by linarith [(abs_le.mp hk).1],
      by linarith [(abs_le.mp hk).2]⟩
    have hden : (1 / 4 : ℝ) ≤ |(1 + εw k) ^ 2| := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    calc |εw k| * |2 + εw k| / |(1 + εw k) ^ 2|
        ≤ |εw k| * (5 / 2) / (1 / 4) := by gcongr
      _ = 10 * |εw k| := by ring
  have hfwd : (fun k ↦ ‖(A + δA k)⁻¹.toEuclideanLin b - A⁻¹.toEuclideanLin b‖ /
      ‖A⁻¹.toEuclideanLin b‖) =O[atTop] εw := by
    refine Asymptotics.IsBigO.of_bound 3 (hsmall.mono fun k hk ↦ ?_)
    have h1 : 1 / 2 ≤ 1 + εw k := by linarith [(abs_le.mp hk).1]
    have h1_ne : 1 + εw k ≠ 0 := by linarith
    have hc_ne : h ^ 2 / (h * (1 + εw k)) ^ 2 ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 hh) (pow_ne_zero 2 (mul_ne_zero hh h1_ne))
    have hadd : A + δA k = (h ^ 2 / (h * (1 + εw k)) ^ 2) • A := by
      calc A + δA k = (1 : ℝ) • A + ((h ^ 2 / (h * (1 + εw k)) ^ 2) - 1) • A := by
            rw [one_smul, hδA_smul k]
        _ = (h ^ 2 / (h * (1 + εw k)) ^ 2) • A := by rw [← add_smul]; congr 1; ring
    have hinv_eq : (A + δA k)⁻¹ = (1 + εw k) ^ 2 • A⁻¹ := by
      rw [hadd, matrix_smul_inv_of_isUnit hunitA hc_ne]
      congr 1; field_simp
    have hvec : (A + δA k)⁻¹.toEuclideanLin b - A⁻¹.toEuclideanLin b =
        (εw k * (2 + εw k)) • A⁻¹.toEuclideanLin b := by
      calc (A + δA k)⁻¹.toEuclideanLin b - A⁻¹.toEuclideanLin b
          = (1 + εw k) ^ 2 • A⁻¹.toEuclideanLin b - (1 : ℝ) • A⁻¹.toEuclideanLin b := by
            rw [hinv_eq, map_smul, LinearMap.smul_apply, one_smul]
        _ = (εw k * (2 + εw k)) • A⁻¹.toEuclideanLin b := by rw [← sub_smul]; congr 1; ring
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), hvec, norm_smul,
      Real.norm_eq_abs, mul_div_cancel_right₀ _ hAb_pos.ne', abs_mul, Real.norm_eq_abs]
    have h2 : |2 + εw k| ≤ 3 := abs_le.mpr ⟨by linarith [(abs_le.mp hk).1],
      by linarith [(abs_le.mp hk).2]⟩
    nlinarith [abs_nonneg (εw k)]
  exact ⟨hcorr, hfwd⟩

/-- An explicit ill-conditioned family of diagonal matrices `A_k = diag(1, k + 1)` with
`κ(A_k) = k + 1 → ∞` and strongly correlated rounding perturbations `δA_k = ε_w(k) • A_k`
(`ε_w(k) = 1 / √(k + 2)`), where `δA_k ≠ 0`, `IsStronglyCorrelated`, the relative forward error
is `O(ε_w)`, and even `κ(A_k) * ε_w(k) → ∞`, showing that `κ(A)` is not always the intrinsic
condition number. -/
theorem claim_rounding_errors_diag_family :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ diagonal ![1, (k : ℝ) + 1]
    let εw : ℕ → ℝ := fun k ↦ (Real.sqrt ((k : ℝ) + 2))⁻¹
    let δA : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ εw k • A k
    let b : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
    (∀ k, IsUnit (A k) ∧ (A k).l2CondNumber = (k : ℝ) + 1 ∧ δA k ≠ 0) ∧
      Tendsto (fun k ↦ (A k).l2CondNumber) atTop atTop ∧
      Tendsto (fun k ↦ (A k).l2CondNumber * εw k) atTop atTop ∧
      IsStronglyCorrelated atTop A b δA εw ∧
      (fun k ↦ ‖(A k + δA k)⁻¹.toEuclideanLin (b k) - (A k)⁻¹.toEuclideanLin (b k)‖ /
        ‖(A k)⁻¹.toEuclideanLin (b k)‖) =O[atTop] εw := by
  intro A εw δA b
  have hunit : ∀ k, IsUnit (A k) := fun k ↦ by
    refine (Matrix.isUnit_iff_isUnit_det (A k)).mpr ?_
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    simp [A, Matrix.det_diagonal, Fin.prod_univ_two, hk]
  have hcond : ∀ k, (A k).l2CondNumber = (k : ℝ) + 1 := fun k ↦ by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hAinv : (A k)⁻¹ = diagonal ![1, ((k : ℝ) + 1)⁻¹] := Matrix.inv_eq_right_inv <| by
      rw [show A k = diagonal ![1, (k : ℝ) + 1] from rfl, Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin 2 ↦ (![(1 : ℝ), (k : ℝ) + 1] i) *
          ![(1 : ℝ), ((k : ℝ) + 1)⁻¹] i) = 1 := by
        funext i; fin_cases i <;> simp [mul_inv_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0)]
      rw [h1]; rfl
    have hnA : ‖A k‖ = (k : ℝ) + 1 := by
      rw [show A k = diagonal ![1, (k : ℝ) + 1] from rfl, Matrix.l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_) ?_
      · fin_cases i <;>
          simp [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), hk1]
      · have hle : ‖(![1, (k : ℝ) + 1] : Fin 2 → ℝ) 1‖ ≤ ‖![1, (k : ℝ) + 1]‖ :=
          norm_le_pi_norm ![(1 : ℝ), (k : ℝ) + 1] 1
        change ‖(k : ℝ) + 1‖ ≤ ‖![1, (k : ℝ) + 1]‖ at hle
        rwa [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)] at hle
    have hnAinv : ‖(A k)⁻¹‖ = 1 := by
      rw [hAinv, Matrix.l2_opNorm_diagonal]
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
        (by simpa using norm_le_pi_norm ![(1 : ℝ), ((k : ℝ) + 1)⁻¹] 0)
      fin_cases i
      · simp
      · change ‖((k : ℝ) + 1)⁻¹‖ ≤ 1
        rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ hk1
    rw [Matrix.l2CondNumber_def, hnA, hnAinv, mul_one]
  have hδA_ne : ∀ k, δA k ≠ 0 := fun k h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    have hsqrt : εw k ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
    simp [δA, A, hsqrt] at h00
  have hb_ne : ∀ k, b k ≠ 0 := fun k h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [b] at this
  have hAb_ne : ∀ k, (A k)⁻¹.toEuclideanLin (b k) ≠ 0 := fun k h0 ↦ by
    apply hb_ne k
    rw [← toEuclideanLin_mul_inv_self (hunit k) (b k), h0, map_zero]
  have hκ_atTop : Tendsto (fun k ↦ (A k).l2CondNumber) atTop atTop := by
    simp_rw [hcond]
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hprod_atTop : Tendsto (fun k ↦ (A k).l2CondNumber * εw k) atTop atTop := by
    have hsqrt_le : ∀ k : ℕ, (1 / 2 : ℝ) * Real.sqrt ((k : ℝ) + 2) ≤
        ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 2))⁻¹ := fun k ↦ by
      have hk_pos : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
      rw [le_mul_inv_iff₀ hk_pos, mul_assoc, Real.mul_self_sqrt (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hhalf_atTop : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * Real.sqrt ((k : ℝ) + 2))
        atTop atTop := by
      refine Tendsto.const_mul_atTop (by norm_num) ?_
      exact Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono (fun k ↦ ?_) hhalf_atTop
    rw [hcond]; exact hsqrt_le k
  have hcorr : IsStronglyCorrelated atTop A b δA εw := by
    rw [isStronglyCorrelated_iff]
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun k ↦ ?_)
    have hε_pos : 0 < εw k := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hact : (δA k).toEuclideanLin ((A k)⁻¹.toEuclideanLin (b k)) = εw k • b k := by
      dsimp [δA]
      rw [map_smul, LinearMap.smul_apply, toEuclideanLin_mul_inv_self (hunit k) (b k)]
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), hact, norm_smul,
      Real.norm_eq_abs, abs_of_pos hε_pos,
      mul_div_cancel_right₀ _ (norm_pos_iff.mpr (hb_ne k)).ne', one_mul]
  have hfwd : (fun k ↦ ‖(A k + δA k)⁻¹.toEuclideanLin (b k) - (A k)⁻¹.toEuclideanLin (b k)‖ /
      ‖(A k)⁻¹.toEuclideanLin (b k)‖) =O[atTop] εw := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun k ↦ ?_)
    have hε_pos : 0 < εw k := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have h1ε : 1 + εw k ≠ 0 := by linarith
    have hadd : A k + δA k = (1 + εw k) • A k := by
      dsimp [δA]; rw [add_smul, one_smul]
    have hinv : (A k + δA k)⁻¹ = (1 + εw k)⁻¹ • (A k)⁻¹ := by
      rw [hadd, matrix_smul_inv_of_isUnit (hunit k) h1ε]
    have hvec : (A k + δA k)⁻¹.toEuclideanLin (b k) - (A k)⁻¹.toEuclideanLin (b k) =
        ((1 + εw k)⁻¹ - 1) • (A k)⁻¹.toEuclideanLin (b k) := by
      rw [hinv, map_smul, LinearMap.smul_apply, sub_smul, one_smul]
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), hvec, norm_smul,
      mul_div_cancel_right₀ _ (norm_pos_iff.mpr (hAb_ne k)).ne',
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε_pos, one_mul]
    have heq : (1 + εw k)⁻¹ - 1 = -(εw k / (1 + εw k)) := by field_simp; ring
    rw [heq, abs_neg, abs_div, abs_of_pos hε_pos, abs_of_pos (by linarith)]
    exact div_le_self hε_pos.le (by linarith)
  exact ⟨fun k ↦ ⟨hunit k, hcond k, hδA_ne k⟩, hκ_atTop, hprod_atTop, hcorr, hfwd⟩

end Papers.arxiv_2303_04251
