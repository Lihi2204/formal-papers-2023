module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Morrison, Benjamin P. Russo,
   Yingzhao Lian, Rushikesh Kamalapurkar, "Fault Detection via Occupation Kernel Principal
   Component Analysis", arXiv:2303.11138 (v1), https://arxiv.org/abs/2303.11138, DOI:
   https://doi.org/10.1109/LCSYS.2023.3287568. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11138.OKPCA

/-!
# Counterexamples and Sharp Repairs for Occupation Kernel PCA

This module formalizes compiling Lean 4 counterexamples on genuine reproducing kernel Hilbert spaces
and Euclidean spaces, together with sharp repaired statements, for three mathematical statements
in the compiled source `main.tex` (`arXiv:2303.11138v1`) of
Morrison, Russo, Lian, and Kamalapurkar, *Fault Detection via Occupation Kernel Principal Component
Analysis*.

## Main declarations

* `Papers.arxiv_2303_11138.errataConstPath`,
  `Papers.arxiv_2303_11138.errataConstOnePath`,
  `Papers.arxiv_2303_11138.errataConstZeroPath`,
  `Papers.arxiv_2303_11138.errataConstNegOnePath`: constant continuous trajectories on $[0, 1]$ in
  $\mathbb{R}$.
* `Papers.arxiv_2303_11138.erratum1_centeredOccGram_uncentered_covOp_counterexample`:
  counterexample in `RKHS.AffineLinearRKHS` showing that for an uncentered trajectory family
  $\Gamma = \{\gamma_1, \gamma_2\}$, an eigenvector $\alpha$ of the centered occupation-kernel
  Gram matrix $\tilde{K}_\Gamma$ with positive eigenvalue $\lambda_K = 1/2$ does not reconstruct
  an eigenfunction of the uncentered trajectory covariance operator `trajectoryCovOp`, together
  with the sharp repair for `centeredTrajectoryCovOp` with eigenvalue $\lambda_K / M = 1/4$.
* `Papers.arxiv_2303_11138.erratum2_okpca_normalization_counterexample_and_repair`,
  `Papers.arxiv_2303_11138.erratum2_kpca_normalization_counterexample`: counterexamples in
  `RKHS.AffineLinearRKHS` ($M = 4$) and `EuclideanSpace ℝ (Fin 1)` showing that normalizing
  eigenvectors of $K \alpha = \lambda M \alpha$ (or $\tilde{K}_\Gamma \alpha = \lambda M \alpha$)
  by $\lambda \|\alpha\|^2 = 1$ using the covariance eigenvalue $\lambda$ rather than the Gram
  eigenvalue $\lambda_K = \lambda M$ produces vectors of squared norm $M = 4 \ne 1$ and negative
  Hoffman reconstruction error $R(\gamma_1) = -3 < 0$, together with the sharp repair under
  $\lambda_K \|\alpha\|^2 = 1$.
* `Papers.arxiv_2303_11138.erratum3_zero_eigenvalue_eigenvector_not_in_span`: counterexample on
  centered observations in `EuclideanSpace ℝ (Fin 2)` showing that zero-eigenvalue eigenvectors
  of `pointwiseCovOp` and `kpcaCovOp` need not lie in the span of the data, together with the
  sharp nonzero-eigenvalue span characterization.

## Source correspondence

From `main.tex` (`arXiv:2303.11138v1`) and companion code
`code/OKPCA/lib/OKPCAReconstructionError.m`:

* Section 3, Proposition 2 (`main.tex:148-158`) vs Definition 5 (`main.tex:137-141`):
  `erratum1_centeredOccGram_uncentered_covOp_counterexample`, repaired by
  `centeredTrajectoryCovOp_eigenfunction_of_centeredOccGram`.
* Section 2.2 (`main.tex:106-108`), Proposition 2 (`main.tex:149-157`), and
  `OKPCAReconstructionError.m:65-68`:
  `erratum2_okpca_normalization_counterexample_and_repair`,
  `erratum2_kpca_normalization_counterexample`, repaired by
  `centeredTrajectoryCovOp_eigenfunction_of_centeredOccGram`,
  `orthonormal_and_eigenfunctions_okpcaPrincipalVectors`, and `okpcaReconstructionError_nonneg`.
* Section 2.1 (`main.tex:76`) and Section 2.2 (`main.tex:94`):
  `erratum3_zero_eigenvalue_eigenvector_not_in_span`, repaired by
  `mem_span_of_pointwiseCovOp_apply_eq` and `mem_span_of_kpcaCovOp_apply_eq`.

## Formalization notes

* Every counterexample and sharp repair in this module is proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_11138

open PaperLib
open scoped Real InnerProductSpace ComplexOrder Matrix

/-! ### Constant Trajectories and Affine-Linear RKHS Helpers -/

section ConstantPaths

/-- Constant continuous trajectory `t ↦ c` on `[0, 1]` in `ℝ`. -/
def errataConstPath (c : ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun _ := c
  continuous_toFun := continuous_const

/-- Pointwise evaluation of `errataConstPath`. -/
@[simp, grind =]
theorem errataConstPath_apply (c : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    errataConstPath c t = c := rfl

/-- Constant continuous trajectory `t ↦ 1` on `[0, 1]` in `ℝ`. -/
def errataConstOnePath : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  errataConstPath 1

/-- Constant continuous trajectory `t ↦ 0` on `[0, 1]` in `ℝ`. -/
def errataConstZeroPath : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  errataConstPath 0

/-- Constant continuous trajectory `t ↦ -1` on `[0, 1]` in `ℝ`. -/
def errataConstNegOnePath : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  errataConstPath (-1)

private abbrev affineLinearCont : ∀ g : RKHS.AffineLinearRKHS, Continuous g :=
  RKHS.continuous_of_continuous_kernel RKHS.continuous_kernel_affineLinearRKHS

private lemma trajOccupationKernel_errataConstPath_apply (c x : ℝ) :
    trajOccupationKernel RKHS.AffineLinearRKHS affineLinearCont zero_le_one
      (errataConstPath c) x = x * c + 1 := by
  rw [trajOccupationKernel_apply_eqOn (γ₀ := fun _ : ℝ ↦ c) affineLinearCont zero_le_one
    (errataConstPath c) (fun _ _ ↦ rfl)]
  have hcongr :
      ∫ _ in (0 : ℝ)..1, RKHS.kernel RKHS.AffineLinearRKHS x c 1 =
        ∫ _ in (0 : ℝ)..1, (x * c + 1) :=
    intervalIntegral.integral_congr fun _ _ ↦ RKHS.kernel_affineLinearRKHS_apply x c
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]

private lemma inner_trajOccupationKernel_errataConstPath (c₁ c₂ : ℝ) :
    ⟪trajOccupationKernel RKHS.AffineLinearRKHS affineLinearCont zero_le_one
        (errataConstPath c₁),
      trajOccupationKernel RKHS.AffineLinearRKHS affineLinearCont zero_le_one
        (errataConstPath c₂)⟫_ℝ = c₁ * c₂ + 1 := by
  rw [inner_trajOccupationKernel_eq_double_integral affineLinearCont zero_le_one]
  have hcongr :
      (∫ τ in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        RKHS.kernel RKHS.AffineLinearRKHS
          (errataConstPath c₁ (Set.projIcc 0 1 zero_le_one τ))
          (errataConstPath c₂ (Set.projIcc 0 1 zero_le_one t)) 1) =
        ∫ _ in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..1, (c₁ * c₂ + 1) := by
    refine intervalIntegral.integral_congr fun _ _ ↦ ?_
    refine intervalIntegral.integral_congr fun _ _ ↦ ?_
    exact RKHS.kernel_affineLinearRKHS_apply c₁ c₂
  rw [hcongr]
  simp [intervalIntegral.integral_const]

private lemma occGramMatrix_errataConstPath {M : ℕ} (c : Fin M → ℝ) (i j : Fin M) :
    occGramMatrix RKHS.AffineLinearRKHS affineLinearCont zero_le_one
      (fun k ↦ errataConstPath (c k)) i j = c i * c j + 1 := by
  rw [occGramMatrix_apply, inner_trajOccupationKernel_errataConstPath]

private lemma gram_trajOccupationKernel_errataConstPath {M : ℕ} (c : Fin M → ℝ) (i j : Fin M) :
    Matrix.gram ℝ (fun k ↦ trajOccupationKernel RKHS.AffineLinearRKHS affineLinearCont
      zero_le_one (errataConstPath (c k))) i j = c i * c j + 1 := by
  rw [Matrix.gram_apply, inner_trajOccupationKernel_errataConstPath]

end ConstantPaths

/-! ### Erratum 1: Centered Gram Matrix vs Uncentered Trajectory Covariance Operator -/

section Erratum1

private lemma centeredOccGramMatrix_errataTwo (i j : Fin 2) :
    centeredOccGramMatrix RKHS.AffineLinearRKHS affineLinearCont zero_le_one
      ![errataConstOnePath, errataConstZeroPath] i j =
      if i = j then 1 / 4 else -(1 / 4) := by
  have hpath :
      (![errataConstOnePath, errataConstZeroPath] : Fin 2 → C(Set.Icc (0 : ℝ) 1, ℝ)) =
        fun k ↦ errataConstPath (![1, 0] k) := by
    ext k; fin_cases k <;> rfl
  rw [hpath, centeredOccGramMatrix_def, Matrix.centerGram_apply, Fintype.card_fin]
  simp only [Fin.sum_univ_two, occGramMatrix_errataConstPath, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  fin_cases i <;> fin_cases j <;> norm_num

/-- **Erratum 1 counterexample and sharp repair**: in `RKHS.AffineLinearRKHS`
(`K(x, y) = x * y + 1`) on `[0, 1]`, for the uncentered two-trajectory family
`Γ = ![errataConstOnePath, errataConstZeroPath]` and `α = ![1, -1]`:
1. `α` is an eigenvector of the centered occupation-kernel Gram matrix `centeredOccGramMatrix`
   with positive eigenvalue `1 / 2` and `(1 / 2) * ‖WithLp.toLp 2 α‖ ^ 2 = 1`;
2. `v = ∑ i, α i • Γ_{γ_i}` is **not** an eigenfunction of the uncentered trajectory covariance
   operator `trajectoryCovOp (occFeatureMap H hc zero_le_one) Γ` for any real eigenvalue `μ`,
   since `(trajectoryCovOp ... v) 0 = 1 / 2` while `(μ • v) 0 = 0`;
3. By `centeredTrajectoryCovOp_eigenfunction_of_centeredOccGram`, `v` has unit norm and is an
   eigenfunction of the **centered** trajectory covariance operator `centeredTrajectoryCovOp` with
   eigenvalue `(1 / 2) / 2 = 1 / 4`. -/
theorem erratum1_centeredOccGram_uncentered_covOp_counterexample :
    let H := RKHS.AffineLinearRKHS
    let hc : ∀ g : H, Continuous g :=
      RKHS.continuous_of_continuous_kernel RKHS.continuous_kernel_affineLinearRKHS
    let Γ : Fin 2 → C(Set.Icc (0 : ℝ) 1, ℝ) := ![errataConstOnePath, errataConstZeroPath]
    let α : Fin 2 → ℝ := ![1, -1]
    let v : H := ∑ i : Fin 2, α i • trajOccupationKernel H hc zero_le_one (Γ i)
    (centeredOccGramMatrix H hc zero_le_one Γ *ᵥ α = (1 / 2 : ℝ) • α ∧
        (0 : ℝ) < 1 / 2 ∧
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 α‖ ^ 2 = 1) ∧
      ((trajectoryCovOp (occFeatureMap H hc zero_le_one) Γ v) 0 = 1 / 2 ∧
        (∀ μ : ℝ, (μ • v) 0 = 0) ∧
        ¬ ∃ μ : ℝ, trajectoryCovOp (occFeatureMap H hc zero_le_one) Γ v = μ • v) ∧
      (‖v‖ = 1 ∧
        centeredTrajectoryCovOp (occFeatureMap H hc zero_le_one) Γ v =
          ((1 / 2 : ℝ) / 2) • v) := by
  intro H hc Γ α v
  have heig : centeredOccGramMatrix H hc zero_le_one Γ *ᵥ α = (1 / 2 : ℝ) • α := by
    ext i
    dsimp only [H, hc, Γ]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      centeredOccGramMatrix_errataTwo]
    fin_cases i <;> dsimp only [α] <;> norm_num
  have hnorm_α : (1 / 2 : ℝ) * ‖WithLp.toLp 2 α‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    dsimp only [α]
    norm_num
  have hdot_α : (1 / 2 : ℝ) * (α ⬝ᵥ α) = 1 := by
    simp only [dotProduct, Fin.sum_univ_two]
    dsimp only [α]
    norm_num
  let k₁ : H := trajOccupationKernel H hc zero_le_one errataConstOnePath
  let k₀ : H := trajOccupationKernel H hc zero_le_one errataConstZeroPath
  have hv_eq : v = k₁ - k₀ := by
    simp only [v, Fin.sum_univ_two, α, Γ, k₁, k₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    module
  have hk11 : ⟪k₁, k₁⟫_ℝ = 2 :=
    (inner_trajOccupationKernel_errataConstPath 1 1).trans (by norm_num)
  have hk10 : ⟪k₁, k₀⟫_ℝ = 1 :=
    (inner_trajOccupationKernel_errataConstPath 1 0).trans (by norm_num)
  have hk01 : ⟪k₀, k₁⟫_ℝ = 1 :=
    (inner_trajOccupationKernel_errataConstPath 0 1).trans (by norm_num)
  have hk00 : ⟪k₀, k₀⟫_ℝ = 1 :=
    (inner_trajOccupationKernel_errataConstPath 0 0).trans (by norm_num)
  have hcov_eq : trajectoryCovOp (occFeatureMap H hc zero_le_one) Γ v = (1 / 2 : ℝ) • k₁ := by
    rw [trajectoryCovOp_apply, Fin.sum_univ_two]
    simp only [occFeatureMap_def, Γ, Matrix.cons_val_zero, Matrix.cons_val_one]
    change ((2 : ℝ)⁻¹) • (⟪k₁, v⟫_ℝ • k₁ + ⟪k₀, v⟫_ℝ • k₀) = (1 / 2 : ℝ) • k₁
    rw [hv_eq, inner_sub_right, inner_sub_right, hk11, hk10, hk01, hk00]
    module
  have hk1_zero : k₁ 0 = 1 :=
    (trajOccupationKernel_errataConstPath_apply 1 0).trans (by norm_num)
  have hk0_zero : k₀ 0 = 1 :=
    (trajOccupationKernel_errataConstPath_apply 0 0).trans (by norm_num)
  have hv_zero : v 0 = 0 := by
    rw [hv_eq, RKHS.coe_sub, Pi.sub_apply, hk1_zero, hk0_zero, sub_self]
  have hcov_zero : (trajectoryCovOp (occFeatureMap H hc zero_le_one) Γ v) 0 = 1 / 2 := by
    rw [hcov_eq, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hk1_zero, mul_one]
  have hsmul_zero : ∀ μ : ℝ, (μ • v) 0 = 0 := fun μ ↦ by
    rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hv_zero, mul_zero]
  have hno_eig : ¬ ∃ μ : ℝ, trajectoryCovOp (occFeatureMap H hc zero_le_one) Γ v = μ • v := by
    rintro ⟨μ, hμ⟩
    have h0 := DFunLike.congr_fun hμ 0
    rw [hcov_zero, hsmul_zero μ] at h0
    norm_num at h0
  have hrepair := centeredTrajectoryCovOp_eigenfunction_of_centeredOccGram H hc zero_le_one Γ
    (fun _ : Fin 1 ↦ α) (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (fun _ ↦ heig) (fun _ ↦ hdot_α)
  exact ⟨⟨heig, by norm_num, hnorm_α⟩, ⟨hcov_zero, hsmul_zero, hno_eig⟩,
    ⟨hrepair.1 0, hrepair.2.1 0⟩⟩

end Erratum1

/-! ### Erratum 2: Covariance-Eigenvalue vs Gram-Eigenvalue Eigenvector Normalization -/

section Erratum2

private lemma gram_errataFour (i j : Fin 4) :
    Matrix.gram ℝ (fun k ↦ trajOccupationKernel RKHS.AffineLinearRKHS affineLinearCont
      zero_le_one (![errataConstOnePath, errataConstOnePath, errataConstNegOnePath,
        errataConstNegOnePath] k)) i j =
      if (i.1 < 2 ↔ j.1 < 2) then 2 else 0 := by
  have hpath :
      (![errataConstOnePath, errataConstOnePath, errataConstNegOnePath,
          errataConstNegOnePath] : Fin 4 → C(Set.Icc (0 : ℝ) 1, ℝ)) =
        fun k ↦ errataConstPath (![1, 1, -1, -1] k) := by
    ext k; fin_cases k <;> rfl
  simp only [hpath, gram_trajOccupationKernel_errataConstPath]
  fin_cases i <;> fin_cases j <;> dsimp only <;> norm_num

private lemma centeredOccGramMatrix_errataFour (i j : Fin 4) :
    centeredOccGramMatrix RKHS.AffineLinearRKHS affineLinearCont zero_le_one
      ![errataConstOnePath, errataConstOnePath, errataConstNegOnePath, errataConstNegOnePath]
      i j =
      if (i.1 < 2 ↔ j.1 < 2) then 1 else -1 := by
  have hpath :
      (![errataConstOnePath, errataConstOnePath, errataConstNegOnePath,
          errataConstNegOnePath] : Fin 4 → C(Set.Icc (0 : ℝ) 1, ℝ)) =
        fun k ↦ errataConstPath (![1, 1, -1, -1] k) := by
    ext k; fin_cases k <;> rfl
  rw [hpath, centeredOccGramMatrix_def, Matrix.centerGram_apply, Fintype.card_fin]
  simp only [Fin.sum_univ_four, occGramMatrix_errataConstPath]
  fin_cases i <;> fin_cases j <;> dsimp only <;> norm_num

/-- **Erratum 2 OKPCA counterexample and sharp repair**: in `RKHS.AffineLinearRKHS` on `[0, 1]`
with `M = 4` trajectories `Γ₄ = ![errataConstOnePath, errataConstOnePath, errataConstNegOnePath,
errataConstNegOnePath]`:
1. `α_paper = ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]` satisfies
   `centeredOccGramMatrix H hc zero_le_one Γ₄ *ᵥ α_paper = ((1 : ℝ) * 4) • α_paper` (covariance
   eigenvalue `λ_C = 1`) and `(1 : ℝ) * (∑ i, α_paper i ^ 2) = 1`;
2. Yet `v_paper = ∑ i, α_paper i • Γ_{Γ₄ i}` has `‖v_paper‖ ^ 2 = 4 ≠ 1`, and the Hoffman
   reconstruction error at `errataConstOnePath` is `okpcaReconstructionError ... = -3 < 0`;
3. Normalizing instead by the centered-Gram eigenvalue `λ_K = 4` via
   `α_sharp = ![1 / 4, 1 / 4, -(1 / 4), -(1 / 4)]` yields `(4 : ℝ) * (∑ i, α_sharp i ^ 2) = 1`,
   `‖v_sharp‖ ^ 2 = 1`, `centeredTrajectoryCovOp ... v_sharp = ((4 : ℝ) / 4) • v_sharp`, and
   `okpcaReconstructionError ... (fun _ : Fin 1 ↦ v_sharp) errataConstOnePath = 0 ≥ 0` (consistent
   with `orthonormal_and_eigenfunctions_okpcaPrincipalVectors` and
   `okpcaReconstructionError_nonneg`). -/
theorem erratum2_okpca_normalization_counterexample_and_repair :
    let H := RKHS.AffineLinearRKHS
    let hc : ∀ g : H, Continuous g :=
      RKHS.continuous_of_continuous_kernel RKHS.continuous_kernel_affineLinearRKHS
    let Γ₄ : Fin 4 → C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ![errataConstOnePath, errataConstOnePath, errataConstNegOnePath, errataConstNegOnePath]
    let α_paper : Fin 4 → ℝ := ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]
    let v_paper : H := ∑ i : Fin 4, α_paper i • trajOccupationKernel H hc zero_le_one (Γ₄ i)
    let α_sharp : Fin 4 → ℝ := ![1 / 4, 1 / 4, -(1 / 4), -(1 / 4)]
    let v_sharp : H := ∑ i : Fin 4, α_sharp i • trajOccupationKernel H hc zero_le_one (Γ₄ i)
    (centeredOccGramMatrix H hc zero_le_one Γ₄ *ᵥ α_paper = ((1 : ℝ) * (4 : ℝ)) • α_paper ∧
        (1 : ℝ) * (∑ i : Fin 4, α_paper i ^ 2) = 1) ∧
      (‖v_paper‖ ^ 2 = 4 ∧ ‖v_paper‖ ^ 2 ≠ 1 ∧
        okpcaReconstructionError (occFeatureMap H hc zero_le_one) Γ₄
          (fun _ : Fin 1 ↦ v_paper) errataConstOnePath = -3 ∧
        okpcaReconstructionError (occFeatureMap H hc zero_le_one) Γ₄
          (fun _ : Fin 1 ↦ v_paper) errataConstOnePath < 0) ∧
      (centeredOccGramMatrix H hc zero_le_one Γ₄ *ᵥ α_sharp = (4 : ℝ) • α_sharp ∧
        (4 : ℝ) * (∑ i : Fin 4, α_sharp i ^ 2) = 1 ∧
        ‖v_sharp‖ ^ 2 = 1 ∧
        centeredTrajectoryCovOp (occFeatureMap H hc zero_le_one) Γ₄ v_sharp =
          ((4 : ℝ) / 4) • v_sharp ∧
        okpcaReconstructionError (occFeatureMap H hc zero_le_one) Γ₄
          (fun _ : Fin 1 ↦ v_sharp) errataConstOnePath = 0 ∧
        0 ≤ okpcaReconstructionError (occFeatureMap H hc zero_le_one) Γ₄
          (fun _ : Fin 1 ↦ v_sharp) errataConstOnePath ∧
        Orthonormal ℝ (okpcaPrincipalVectors H hc zero_le_one Γ₄)) := by
  intro H hc Γ₄ α_paper v_paper α_sharp v_sharp
  have heig_paper :
      centeredOccGramMatrix H hc zero_le_one Γ₄ *ᵥ α_paper = ((1 : ℝ) * (4 : ℝ)) • α_paper := by
    ext i
    dsimp only [H, hc, Γ₄]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
      centeredOccGramMatrix_errataFour]
    fin_cases i <;> dsimp only [α_paper] <;> norm_num
  have hnorm_sq_paper : (1 : ℝ) * (∑ i : Fin 4, α_paper i ^ 2) = 1 := by
    rw [Fin.sum_univ_four]
    dsimp only [α_paper]
    norm_num
  have hv_paper_norm : ‖v_paper‖ ^ 2 = 4 := by
    dsimp only [v_paper, H, hc, Γ₄]
    rw [InnerProductSpace.norm_sum_smul_sq_eq_dotProduct_gram]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, gram_errataFour]
    dsimp only [α_paper]
    norm_num
  have heig_sharp : centeredOccGramMatrix H hc zero_le_one Γ₄ *ᵥ α_sharp = (4 : ℝ) • α_sharp := by
    ext i
    dsimp only [H, hc, Γ₄]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
      centeredOccGramMatrix_errataFour]
    fin_cases i <;> dsimp only [α_sharp] <;> norm_num
  have hnorm_sq_sharp : (4 : ℝ) * (∑ i : Fin 4, α_sharp i ^ 2) = 1 := by
    rw [Fin.sum_univ_four]
    dsimp only [α_sharp]
    norm_num
  have hdot_sharp : (4 : ℝ) * (α_sharp ⬝ᵥ α_sharp) = 1 := by
    simp only [dotProduct, Fin.sum_univ_four]
    dsimp only [α_sharp]
    norm_num
  have hrepair := centeredTrajectoryCovOp_eigenfunction_of_centeredOccGram H hc zero_le_one Γ₄
    (fun _ : Fin 1 ↦ α_sharp) (fun _ : Fin 1 ↦ (4 : ℝ)) (fun _ ↦ heig_sharp) (fun _ ↦ hdot_sharp)
  have hv_sharp_norm : ‖v_sharp‖ ^ 2 = 1 := by
    rw [hrepair.1 0, one_pow]
  have hv_sharp_orth : Orthonormal ℝ (fun _ : Fin 1 ↦ v_sharp) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp [hv_sharp_norm]
  let k₁ : H := trajOccupationKernel H hc zero_le_one errataConstOnePath
  let km : H := trajOccupationKernel H hc zero_le_one errataConstNegOnePath
  have hk11 : ⟪k₁, k₁⟫_ℝ = 2 :=
    (inner_trajOccupationKernel_errataConstPath 1 1).trans (by norm_num)
  have hk1m : ⟪k₁, km⟫_ℝ = 0 :=
    (inner_trajOccupationKernel_errataConstPath 1 (-1)).trans (by norm_num)
  have hkm1 : ⟪km, k₁⟫_ℝ = 0 :=
    (inner_trajOccupationKernel_errataConstPath (-1) 1).trans (by norm_num)
  have hkmm : ⟪km, km⟫_ℝ = 2 :=
    (inner_trajOccupationKernel_errataConstPath (-1) (-1)).trans (by norm_num)
  have hk_diff_inner : ⟪k₁ - km, k₁ - km⟫_ℝ = 4 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hk11, hk1m, hkm1, hkmm]
    norm_num
  have hΓ : Γ₄ 0 = errataConstOnePath ∧ Γ₄ 1 = errataConstOnePath ∧
      Γ₄ 2 = errataConstNegOnePath ∧ Γ₄ 3 = errataConstNegOnePath :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hαp : α_paper 0 = 1 / 2 ∧ α_paper 1 = 1 / 2 ∧
      α_paper 2 = -(1 / 2) ∧ α_paper 3 = -(1 / 2) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hαs : α_sharp 0 = 1 / 4 ∧ α_sharp 1 = 1 / 4 ∧
      α_sharp 2 = -(1 / 4) ∧ α_sharp 3 = -(1 / 4) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hcent_feat :
      centeredTrajFeature (occFeatureMap H hc zero_le_one) Γ₄ errataConstOnePath =
        (1 / 2 : ℝ) • (k₁ - km) := by
    simp only [centeredTrajFeature_def, trajFeatureCenter_def, occFeatureMap_def,
      Fin.sum_univ_four, hΓ.1, hΓ.2.1, hΓ.2.2.1, hΓ.2.2.2, k₁, km]
    module
  have hv_paper_eq : v_paper = k₁ - km := by
    simp only [v_paper, Fin.sum_univ_four, hΓ.1, hΓ.2.1, hΓ.2.2.1, hΓ.2.2.2,
      hαp.1, hαp.2.1, hαp.2.2.1, hαp.2.2.2, k₁, km]
    module
  have hv_sharp_eq : v_sharp = (1 / 2 : ℝ) • (k₁ - km) := by
    simp only [v_sharp, Fin.sum_univ_four, hΓ.1, hΓ.2.1, hΓ.2.2.1, hΓ.2.2.2,
      hαs.1, hαs.2.1, hαs.2.2.1, hαs.2.2.2, k₁, km]
    module
  have hrec_paper :
      okpcaReconstructionError (occFeatureMap H hc zero_le_one) Γ₄
        (fun _ : Fin 1 ↦ v_paper) errataConstOnePath = -3 := by
    rw [okpcaReconstructionError_def, Fin.sum_univ_one, hcent_feat, hv_paper_eq,
      ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, hk_diff_inner]
    norm_num
  have hrec_sharp :
      okpcaReconstructionError (occFeatureMap H hc zero_le_one) Γ₄
        (fun _ : Fin 1 ↦ v_sharp) errataConstOnePath = 0 := by
    rw [okpcaReconstructionError_def, Fin.sum_univ_one, hcent_feat, hv_sharp_eq,
      ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, hk_diff_inner]
    norm_num
  have hrec_sharp_nonneg :
      0 ≤ okpcaReconstructionError (occFeatureMap H hc zero_le_one) Γ₄
        (fun _ : Fin 1 ↦ v_sharp) errataConstOnePath :=
    okpcaReconstructionError_nonneg (occFeatureMap H hc zero_le_one) Γ₄ hv_sharp_orth
      errataConstOnePath
  have horth_canon : Orthonormal ℝ (okpcaPrincipalVectors H hc zero_le_one Γ₄) :=
    (orthonormal_and_eigenfunctions_okpcaPrincipalVectors H hc zero_le_one Γ₄).1
  exact ⟨⟨heig_paper, hnorm_sq_paper⟩,
    ⟨hv_paper_norm, by norm_num [hv_paper_norm], hrec_paper, by norm_num [hrec_paper]⟩,
    ⟨heig_sharp, hnorm_sq_sharp, hv_sharp_norm, hrepair.2.1 0, hrec_sharp,
      hrec_sharp_nonneg, horth_canon⟩⟩

/-- **Erratum 2 pointwise KPCA counterexample and sharp repair**: on `EuclideanSpace ℝ (Fin 1)`
with `Φ = id` and centered points `x = ![1, 1, -1, -1]` (`∑ i, x i = 0`), the eigenvector
`α_paper = ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]` satisfies
`Matrix.gram ℝ x *ᵥ α_paper = ((1 : ℝ) * 4) • α_paper` and `(1 : ℝ) * (∑ i, α_paper i ^ 2) = 1`,
yet `‖∑ i, α_paper i • x i‖ ^ 2 = 4 ≠ 1`; rescaling by the Gram eigenvalue `4` to
`α_sharp = ![1 / 4, 1 / 4, -(1 / 4), -(1 / 4)]` gives `(4 : ℝ) * (∑ i, α_sharp i ^ 2) = 1`,
`‖∑ i, α_sharp i • x i‖ ^ 2 = 1`, and `kpcaCovOp id x (∑ i, α_sharp i • x i) =
(1 : ℝ) • ∑ i, α_sharp i • x i`. -/
theorem erratum2_kpca_normalization_counterexample :
    let x : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1], WithLp.toLp 2 ![-1]]
    let α_paper : Fin 4 → ℝ := ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]
    let α_sharp : Fin 4 → ℝ := ![1 / 4, 1 / 4, -(1 / 4), -(1 / 4)]
    ∑ i : Fin 4, x i = 0 ∧
      Matrix.gram ℝ x *ᵥ α_paper = ((1 : ℝ) * (4 : ℝ)) • α_paper ∧
      (1 : ℝ) * (∑ i : Fin 4, α_paper i ^ 2) = 1 ∧
      ‖∑ i : Fin 4, α_paper i • x i‖ ^ 2 = 4 ∧
      ‖∑ i : Fin 4, α_paper i • x i‖ ^ 2 ≠ 1 ∧
      Matrix.gram ℝ x *ᵥ α_sharp = (4 : ℝ) • α_sharp ∧
      (4 : ℝ) * (∑ i : Fin 4, α_sharp i ^ 2) = 1 ∧
      ‖∑ i : Fin 4, α_sharp i • x i‖ ^ 2 = 1 ∧
      kpcaCovOp id x (∑ i : Fin 4, α_sharp i • x i) =
        (1 : ℝ) • ∑ i : Fin 4, α_sharp i • x i := by
  intro x α_paper α_sharp
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hcenter : ∑ i : Fin 4, x i = 0 := by
    rw [Fin.sum_univ_four]
    ext j
    fin_cases j
    simp only [PiLp.add_apply, PiLp.zero_apply]
    dsimp only [x]
    norm_num
  have hgram : ∀ i j : Fin 4, Matrix.gram ℝ x i j = if (i.1 < 2 ↔ j.1 < 2) then 1 else -1 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.gram_apply, PiLp.inner_apply, Fin.sum_univ_one,
        RCLike.inner_apply, starRingEnd_apply, star_trivial]; dsimp only [x]; norm_num)
  have heig_paper : Matrix.gram ℝ x *ᵥ α_paper = ((1 : ℝ) * (4 : ℝ)) • α_paper := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, hgram]
    fin_cases i <;> dsimp only [α_paper] <;> norm_num
  have hnorm_sq_paper : (1 : ℝ) * (∑ i : Fin 4, α_paper i ^ 2) = 1 := by
    rw [Fin.sum_univ_four]
    dsimp only [α_paper]
    norm_num
  have hee : ⟪e, e⟫_ℝ = 1 := by
    rw [PiLp.inner_apply]
    simp [e]
  have hv_paper_eq : ∑ i : Fin 4, α_paper i • x i = (2 : ℝ) • e := by
    rw [Fin.sum_univ_four]
    ext j
    fin_cases j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp only [α_paper, x, e]
    norm_num
  have hv_paper_norm : ‖∑ i : Fin 4, α_paper i • x i‖ ^ 2 = 4 := by
    rw [hv_paper_eq, ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, hee]
    norm_num
  have heig_sharp : Matrix.gram ℝ x *ᵥ α_sharp = (4 : ℝ) • α_sharp := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, hgram]
    fin_cases i <;> dsimp only [α_sharp] <;> norm_num
  have hnorm_sq_sharp : (4 : ℝ) * (∑ i : Fin 4, α_sharp i ^ 2) = 1 := by
    rw [Fin.sum_univ_four]
    dsimp only [α_sharp]
    norm_num
  have hv_sharp_eq : ∑ i : Fin 4, α_sharp i • x i = e := by
    rw [Fin.sum_univ_four]
    ext j
    fin_cases j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp only [α_sharp, x, e]
    norm_num
  have hv_sharp_norm : ‖∑ i : Fin 4, α_sharp i • x i‖ ^ 2 = 1 := by
    rw [hv_sharp_eq, ← real_inner_self_eq_norm_sq, hee]
  have hcov_sharp :
      kpcaCovOp id x (∑ i : Fin 4, α_sharp i • x i) =
        (1 : ℝ) • ∑ i : Fin 4, α_sharp i • x i := by
    apply kpca_eigenvector_of_gram_eigenvector id x
    simpa [one_mul] using heig_sharp
  exact ⟨hcenter, heig_paper, hnorm_sq_paper, hv_paper_norm, by norm_num [hv_paper_norm],
    heig_sharp, hnorm_sq_sharp, hv_sharp_norm, hcov_sharp⟩

end Erratum2

/-! ### Erratum 3: Zero-Eigenvalue Eigenvectors Need Not Lie in the Data Span -/

section Erratum3

/-- **Erratum 3 counterexample and sharp repair**: for the centered observations
`x = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]` in `EuclideanSpace ℝ (Fin 2)`
(`x 0 + x 1 = 0`), the nonzero vector `v = WithLp.toLp 2 ![0, 1]` is an eigenvector of both
`pointwiseCovOp x` and `kpcaCovOp id x` with eigenvalue `0` that lies outside
`Submodule.span ℝ (Set.range x)` (and `Submodule.span ℝ (Set.range fun j ↦ id (x j))`). By
`mem_span_of_pointwiseCovOp_apply_eq` and `mem_span_of_kpcaCovOp_apply_eq`, span membership holds
whenever the eigenvalue `lam` is nonzero. -/
theorem erratum3_zero_eigenvalue_eigenvector_not_in_span :
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    x 0 + x 1 = 0 ∧
      v ≠ 0 ∧
      pointwiseCovOp x v = (0 : ℝ) • v ∧
      v ∉ Submodule.span ℝ (Set.range x) ∧
      kpcaCovOp id x v = (0 : ℝ) • v ∧
      v ∉ Submodule.span ℝ (Set.range fun j ↦ id (x j)) ∧
      (∀ {w : EuclideanSpace ℝ (Fin 2)} {lam : ℝ},
        pointwiseCovOp x w = lam • w → lam ≠ 0 → w ∈ Submodule.span ℝ (Set.range x)) ∧
      (∀ {w : EuclideanSpace ℝ (Fin 2)} {lam : ℝ},
        kpcaCovOp id x w = lam • w → lam ≠ 0 →
          w ∈ Submodule.span ℝ (Set.range fun j ↦ id (x j))) := by
  intro x v
  have hcenter : x 0 + x 1 = 0 := by
    ext i
    fin_cases i <;> simp [x]
  have hv_ne : v ≠ 0 := by
    intro hv
    have h1 := congrFun (congrArg WithLp.ofLp hv) 1
    simp [v] at h1
  have hx0v : ⟪x 0, v⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [x, v]
  have hx1v : ⟪x 1, v⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [x, v]
  have hcov : pointwiseCovOp x v = (0 : ℝ) • v := by
    rw [pointwiseCovOp_apply, Fin.sum_univ_two, hx0v, hx1v]
    simp
  have hnot_mem : v ∉ Submodule.span ℝ (Set.range x) := by
    intro hmem
    have hy : v.ofLp 1 = 0 := by
      refine Submodule.span_induction (p := fun w _ ↦ w.ofLp 1 = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨i, rfl⟩
        fin_cases i <;> simp [x]
      · simp
      · intro u w _ _ hu hw
        simp [hu, hw]
      · intro a u _ hu
        simp [hu]
    simp [v] at hy
  have hkpca_cov : kpcaCovOp id x v = (0 : ℝ) • v := by
    rw [kpcaCovOp_apply, Fin.sum_univ_two]
    simp [hx0v, hx1v]
  have hkpca_not_mem : v ∉ Submodule.span ℝ (Set.range fun j ↦ id (x j)) := by
    simpa only [id_eq] using hnot_mem
  exact ⟨hcenter, hv_ne, hcov, hnot_mem, hkpca_cov, hkpca_not_mem,
    fun hw hlam ↦ mem_span_of_pointwiseCovOp_apply_eq x hw hlam,
    fun hw hlam ↦ mem_span_of_kpcaCovOp_apply_eq id x hw hlam⟩

end Erratum3

end Papers.arxiv_2303_11138
