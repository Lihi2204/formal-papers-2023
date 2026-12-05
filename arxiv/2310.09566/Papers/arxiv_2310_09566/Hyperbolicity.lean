module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bhoriya, Biswarup Biswas, Harish
   Kumar, Praveen Chandrashekhar, "Entropy Stable Discontinuous Galerkin Schemes for Two-Fluid
   Relativistic Plasma Flow Equations", arXiv:2310.09566, https://arxiv.org/abs/2310.09566v1, DOI:
   https://doi.org/10.1007/s10915-023-02387-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09566.Defs

import Papers.arxiv_2310_09566.Hyperbolicity.Algebra

/-!
# Hyperbolicity, Eigenvectors, and Conservative-to-Primitive Quartic (`arXiv:2310.09566`)

Formalizes Subsection 2.1 (`subsec:hyp`, 322–432), Appendix A (`ap:cons2prim`, 1834–1873), and
Appendix B (`ap:right_eig`, 1875–2012) of Bhoriya, Biswas, Kumar, and Chandrashekhar, *Entropy
stable discontinuous Galerkin schemes for two-fluid relativistic plasma flow equations*
(`main.tex`).

## Main declarations
- **Block matrices & Jacobians**: `blockDiag18`, `fluidPrimToConsMatrix`, `fluidPrimFluxCLMX`,
  `fluidPrimFluxCLMY`, `fluidPrimFluxJacobianX`, `fluidPrimFluxJacobianY`, `fluidFluxJacobianX`,
  `fluidFluxJacobianY`, `maxwellFluxJacobianX`, `maxwellFluxJacobianY`, `plasmaFluxJacobianX`,
  `plasmaFluxJacobianY`, plus chain-rule similarity identities (`fluidFluxJacobianX_mul_*`,
  `fluidPrimToConsMatrix_inv_mul_*`) on `admissibleFluidPrimSet`.
- **Eigenvalues**: `fluidQx`, `fluidQy`, `fluidQx_pos`, `fluidQy_pos`,
  `one_sub_fluidSoundSpeedSq_mul_fluidVelSq_pos`, `fluidEigvalsX`, `fluidEigvalsY`,
  `maxwellEigvals`, `plasmaEigvalsX`, `plasmaEigvalsY`, strict ordering and subluminality
  (`abs_fluidEigvalsX_lt_one`, `abs_fluidEigvalsY_lt_one`).
- **Right eigenvectors & hyperbolicity (Lemma 1)**: `fluidPrimRightEigenvectorsX`,
  `fluidPrimRightEigenvectorsXLiteral`, `fluidPrimRightEigenvectorsY`,
  `maxwellRightEigenvectorsX`, `maxwellRightEigenvectorsY`, `fluidRightEigenvectorsX`,
  `fluidRightEigenvectorsY`, `plasmaRightEigenvectorsX`, `plasmaRightEigenvectorsY`,
  `plasmaFluxJacobianX_eigenvector`, `plasmaFluxJacobianY_eigenvector`,
  `isUnit_det_plasmaRightEigenvectorsX`, `isUnit_det_plasmaRightEigenvectorsY`.
- **Appendix A quartic**: `cons2PrimQuartic`, `cons2PrimQuartic_eval_eq_zero`,
  `cons2Prim_recovery`.
- **Non-vacuity**: checks at `sampleFluidPrim` and `samplePlasmaCons`.

## Source correspondence
`main.tex`: `\eqref{conservedform_A}` (386–400), `\Lambda^x`
(405–422), Lemma 1 (430–432), `\eqref{polynomial}` (1838–1872), `\eqref{x_eigvec}` and
Appendix B (1889–2011).

## Formalization Notes
1. In `main.tex` line 1980, `Q_\alpha^y` writes `u_{x_\alpha}, u_{y_\alpha}, u_{z_\alpha}` for
   the velocity components `v_{x_\alpha}, v_{y_\alpha}, v_{z_\alpha}`. `fluidQy` uses
   `W 1, W 2, W 3`.
2. In `main.tex` line 1931, row 3 column 5 of `\mathbf{R}_{\alpha,\mathbf{W}}^x` writes
   `u_{x_\alpha}^2 - 1` for `v_{x_\alpha}^2 - 1`.
3. In `main.tex` lines 1931–1933, column 3 of `\mathbf{R}_{\alpha,\mathbf{W}}^x` is printed as
   `(0, 0, 1, 1, 0)^\top` and column 4 as `(0, 0, 0, 0, 0)^\top`, rendering the literal matrix
   singular (`fluidPrimRightEigenvectorsXLiteral`). `fluidPrimRightEigenvectorsX` repairs these
   to `(0, 0, 1, 0, 0)^\top` and `(0, 0, 0, 1, 0)^\top`, matching the `y`-direction matrix
   (1985–1996).
-/

@[expose] public section

namespace Papers.arxiv_2310_09566

open scoped Matrix Topology

/-! ### Block-diagonal 18×18 matrices and flux Jacobians -/
section FluxJacobians

/-- Block-diagonal `18 × 18` matrix built from `5 × 5` ion, `5 × 5` electron, and `8 × 8` Maxwell
blocks. -/
def blockDiag18 (Ai Ae : Matrix (Fin 5) (Fin 5) ℝ) (Am : Matrix (Fin 8) (Fin 8) ℝ) :
    Matrix (Fin 18) (Fin 18) ℝ :=
  Matrix.of fun i ↦ if hi1 : i.1 < 5 then fin18OfBlocks (Ai ⟨i.1, hi1⟩) 0 0
    else if hi2 : i.1 < 10 then fin18OfBlocks 0 (Ae ⟨i.1 - 5, by omega⟩) 0
    else fin18OfBlocks 0 0 (Am ⟨i.1 - 10, by omega⟩)
lemma blockDiag18_def : blockDiag18 = fun Ai Ae Am ↦ Matrix.of fun i ↦
    if hi1 : i.1 < 5 then fin18OfBlocks (Ai ⟨i.1, hi1⟩) 0 0
    else if hi2 : i.1 < 10 then fin18OfBlocks 0 (Ae ⟨i.1 - 5, by omega⟩) 0
    else fin18OfBlocks 0 0 (Am ⟨i.1 - 10, by omega⟩) := rfl
@[simp, grind =] lemma blockDiag18_apply (Ai Ae : Matrix (Fin 5) (Fin 5) ℝ)
    (Am : Matrix (Fin 8) (Fin 8) ℝ) (i j : Fin 18) :
    blockDiag18 Ai Ae Am i j = (if hi1 : i.1 < 5 then fin18OfBlocks (Ai ⟨i.1, hi1⟩) 0 0
      else if hi2 : i.1 < 10 then fin18OfBlocks 0 (Ae ⟨i.1 - 5, by omega⟩) 0
      else fin18OfBlocks 0 0 (Am ⟨i.1 - 10, by omega⟩)) j := rfl

private lemma blockDiag18_col (Ai Ae : Matrix (Fin 5) (Fin 5) ℝ) (Am : Matrix (Fin 8) (Fin 8) ℝ)
    (n : Fin 18) :
    (fun i ↦ blockDiag18 Ai Ae Am i n) =
      if h1 : n.1 < 5 then fin18OfBlocks (fun k ↦ Ai k ⟨n.1, h1⟩) 0 0
      else if h2 : n.1 < 10 then fin18OfBlocks 0 (fun k ↦ Ae k ⟨n.1 - 5, by omega⟩) 0
      else fin18OfBlocks 0 0 (fun k ↦ Am k ⟨n.1 - 10, by omega⟩) := by
  ext i; simp only [blockDiag18_apply]
  split_ifs <;> simp only [fin18OfBlocks_apply] <;> split_ifs <;> rfl

/-- Action of `blockDiag18 Ai Ae Am` on an assembled 18-component vector `fin18OfBlocks`. -/
theorem blockDiag18_mulVec_fin18OfBlocks (Ai Ae : Matrix (Fin 5) (Fin 5) ℝ)
    (Am : Matrix (Fin 8) (Fin 8) ℝ) (ui ue : Fin 5 → ℝ) (um : Fin 8 → ℝ) :
    blockDiag18 Ai Ae Am *ᵥ fin18OfBlocks ui ue um =
      fin18OfBlocks (Ai *ᵥ ui) (Ae *ᵥ ue) (Am *ᵥ um) := by
  ext i
  change blockDiag18 Ai Ae Am i ⬝ᵥ fin18OfBlocks ui ue um =
    fin18OfBlocks (Ai *ᵥ ui) (Ae *ᵥ ue) (Am *ᵥ um) i
  by_cases h1 : i.1 < 5
  · have hr : blockDiag18 Ai Ae Am i = fin18OfBlocks (Ai ⟨i.1, h1⟩) 0 0 := by
      ext j; simp [blockDiag18_apply, h1]
    rw [hr, fin18OfBlocks_dotProduct, zero_dotProduct, zero_dotProduct, add_zero, add_zero]
    simp [fin18OfBlocks_apply, h1, Matrix.mulVec]
  · by_cases h2 : i.1 < 10
    · have hr : blockDiag18 Ai Ae Am i = fin18OfBlocks 0 (Ae ⟨i.1 - 5, by omega⟩) 0 := by
        ext j; simp [blockDiag18_apply, h1, h2]
      rw [hr, fin18OfBlocks_dotProduct, zero_dotProduct, zero_dotProduct, zero_add, add_zero]
      simp [fin18OfBlocks_apply, h1, h2, Matrix.mulVec]
    · have hr : blockDiag18 Ai Ae Am i = fin18OfBlocks 0 0 (Am ⟨i.1 - 10, by omega⟩) := by
        ext j; simp [blockDiag18_apply, h1, h2]
      rw [hr, fin18OfBlocks_dotProduct, zero_dotProduct, zero_dotProduct, zero_add, zero_add]
      simp [fin18OfBlocks_apply, h1, h2, Matrix.mulVec]

/-- Determinant of `blockDiag18 Ai Ae Am` equals the product `Ai.det * Ae.det * Am.det`. -/
theorem det_blockDiag18 (Ai Ae : Matrix (Fin 5) (Fin 5) ℝ) (Am : Matrix (Fin 8) (Fin 8) ℝ) :
    (blockDiag18 Ai Ae Am).det = Ai.det * Ae.det * Am.det := by
  let e : (Fin 5 ⊕ Fin 5) ⊕ Fin 8 ≃ Fin 18 :=
    (Equiv.sumCongr (finSumFinEquiv : Fin 5 ⊕ Fin 5 ≃ Fin 10) (Equiv.refl _)).trans finSumFinEquiv
  have h1 (a : Fin 5) : (e (Sum.inl (Sum.inl a))).1 = a.1 := rfl
  have h2 (a : Fin 5) : (e (Sum.inl (Sum.inr a))).1 = 5 + a.1 := rfl
  have h3 (a : Fin 8) : (e (Sum.inr a)).1 = 10 + a.1 := rfl
  have hr1 (a : Fin 5) :
      blockDiag18 Ai Ae Am (e (Sum.inl (Sum.inl a))) = fin18OfBlocks (Ai a) 0 0 := by
    ext k; simp [blockDiag18_apply, h1]
  have hr2 (a : Fin 5) :
      blockDiag18 Ai Ae Am (e (Sum.inl (Sum.inr a))) = fin18OfBlocks 0 (Ae a) 0 := by
    ext k; simp only [blockDiag18_apply, h2, show ¬ 5 + a.1 < 5 by omega, ↓reduceDIte,
      show 5 + a.1 < 10 by omega]
    exact congrArg (fun x ↦ fin18OfBlocks 0 (Ae x) 0 k) (Fin.ext (by dsimp; omega))
  have hr3 (a : Fin 8) :
      blockDiag18 Ai Ae Am (e (Sum.inr a)) = fin18OfBlocks 0 0 (Am a) := by
    ext k; simp only [blockDiag18_apply, h3, show ¬ 10 + a.1 < 5 by omega, ↓reduceDIte,
      show ¬ 10 + a.1 < 10 by omega]
    exact congrArg (fun x ↦ fin18OfBlocks 0 0 (Am x) k) (Fin.ext (by dsimp; omega))
  have hsub : (blockDiag18 Ai Ae Am).submatrix e e =
      Matrix.fromBlocks (Matrix.fromBlocks Ai 0 0 Ae) 0 0 Am := by
    ext i j; rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp only [Matrix.submatrix_apply, hr1, hr2, hr3, fin18OfBlocks_apply, h1, h2, h3,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply] <;>
      split_ifs <;> first | rfl | omega |
        exact congrArg (Ae i) (Fin.ext (by dsimp; omega)) |
        exact congrArg (Am i) (Fin.ext (by dsimp; omega))
  rw [← Matrix.det_submatrix_equiv_self e (blockDiag18 Ai Ae Am), hsub,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]

/-- Determinant of a block-diagonal `18 × 18` matrix is a unit when each block has unit
determinant. -/
theorem isUnit_det_blockDiag18 {Ai Ae : Matrix (Fin 5) (Fin 5) ℝ} {Am : Matrix (Fin 8) (Fin 8) ℝ}
    (hi : IsUnit Ai.det) (he : IsUnit Ae.det) (hm : IsUnit Am.det) :
    IsUnit (blockDiag18 Ai Ae Am).det := by rw [det_blockDiag18]; exact (hi.mul he).mul hm

/-- Matrix representation `\partial \mathbf{U}_\alpha / \partial \mathbf{W}_\alpha` of
`fluidPrimToConsCLM γ W`. -/
noncomputable def fluidPrimToConsMatrix (γ : ℝ) (W : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  LinearMap.toMatrix' (fluidPrimToConsCLM γ W : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))
lemma fluidPrimToConsMatrix_def : fluidPrimToConsMatrix = fun γ W ↦
    LinearMap.toMatrix' (fluidPrimToConsCLM γ W : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) := rfl
@[simp, grind =] lemma fluidPrimToConsMatrix_mulVec (γ : ℝ) (W dW : Fin 5 → ℝ) :
    fluidPrimToConsMatrix γ W *ᵥ dW = fluidPrimToConsCLM γ W dW := LinearMap.toMatrix'_mulVec _ dW

/-- For `\gamma \in (1, 2]` and admissible `W`, `fluidPrimToConsMatrix γ W` is a matrix unit. -/
theorem isUnit_fluidPrimToConsMatrix {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {W : Fin 5 → ℝ}
    (hW : AdmissibleFluidPrim W) : IsUnit (fluidPrimToConsMatrix γ W) := by
  let e := fluidPrimToConsCLE γ hγ W hW
  let invM : Matrix (Fin 5) (Fin 5) ℝ := LinearMap.toMatrix'
    ((e.symm : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))
  refine ⟨⟨fluidPrimToConsMatrix γ W, invM, ?_, ?_⟩, rfl⟩
  · rw [fluidPrimToConsMatrix_def, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    apply LinearMap.toMatrix'.symm.injective; apply LinearMap.ext; intro dW
    simp only [LinearMap.toMatrix'_symm, Matrix.toLin'_toMatrix', LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, LinearMap.id_apply]
    change fluidPrimToConsCLM γ W (e.symm dW) = dW
    rw [← fluidPrimToConsCLE_toContinuousLinearMap γ hγ W hW]; exact e.apply_symm_apply dW
  · rw [fluidPrimToConsMatrix_def, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    apply LinearMap.toMatrix'.symm.injective; apply LinearMap.ext; intro dW
    simp only [LinearMap.toMatrix'_symm, Matrix.toLin'_toMatrix', LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, LinearMap.id_apply]
    change e.symm (fluidPrimToConsCLM γ W dW) = dW
    rw [← fluidPrimToConsCLE_toContinuousLinearMap γ hγ W hW]; exact e.symm_apply_apply dW

/-- For `\gamma \in (1, 2]` and admissible `W`, `(fluidPrimToConsMatrix γ W).det` is a unit. -/
theorem isUnit_det_fluidPrimToConsMatrix {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {W : Fin 5 → ℝ}
    (hW : AdmissibleFluidPrim W) : IsUnit (fluidPrimToConsMatrix γ W).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_fluidPrimToConsMatrix hγ hW)

/-- Continuous linear map `\partial \mathbf{f}_\alpha^x / \partial \mathbf{W}_\alpha`
linearizing `fluidFluxPrimX γ` at `W`. -/
noncomputable def fluidPrimFluxCLMX (γ : ℝ) (W : Fin 5 → ℝ) : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  let U := fluidConsOfPrim γ W
  LinearMap.toContinuousLinearMap
    { toFun := fun dW ↦
        let dU := fluidPrimToConsCLM γ W dW
        ![dU 0 * W 1 + U 0 * dW 1, dU 1 * W 1 + U 1 * dW 1 + dW 4,
          dU 2 * W 1 + U 2 * dW 1, dU 3 * W 1 + U 3 * dW 1, dU 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
lemma fluidPrimFluxCLMX_def : fluidPrimFluxCLMX = fun γ W ↦ let U := fluidConsOfPrim γ W
    LinearMap.toContinuousLinearMap
      { toFun := fun dW ↦
          let dU := fluidPrimToConsCLM γ W dW
          ![dU 0 * W 1 + U 0 * dW 1, dU 1 * W 1 + U 1 * dW 1 + dW 4,
            dU 2 * W 1 + U 2 * dW 1, dU 3 * W 1 + U 3 * dW 1, dU 1]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring } := rfl

/-- Continuous linear map `\partial \mathbf{f}_\alpha^y / \partial \mathbf{W}_\alpha`
linearizing `fluidFluxPrimY γ` at `W`. -/
noncomputable def fluidPrimFluxCLMY (γ : ℝ) (W : Fin 5 → ℝ) : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  let U := fluidConsOfPrim γ W
  LinearMap.toContinuousLinearMap
    { toFun := fun dW ↦
        let dU := fluidPrimToConsCLM γ W dW
        ![dU 0 * W 2 + U 0 * dW 2, dU 1 * W 2 + U 1 * dW 2,
          dU 2 * W 2 + U 2 * dW 2 + dW 4, dU 3 * W 2 + U 3 * dW 2, dU 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
lemma fluidPrimFluxCLMY_def : fluidPrimFluxCLMY = fun γ W ↦ let U := fluidConsOfPrim γ W
    LinearMap.toContinuousLinearMap
      { toFun := fun dW ↦
          let dU := fluidPrimToConsCLM γ W dW
          ![dU 0 * W 2 + U 0 * dW 2, dU 1 * W 2 + U 1 * dW 2,
            dU 2 * W 2 + U 2 * dW 2 + dW 4, dU 3 * W 2 + U 3 * dW 2, dU 2]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring } := rfl

section
variable (γ : ℝ) (W dW : Fin 5 → ℝ)
@[simp, grind =] lemma fluidPrimFluxCLMX_zero : fluidPrimFluxCLMX γ W dW 0 =
    fluidPrimToConsCLM γ W dW 0 * W 1 + fluidConsOfPrim γ W 0 * dW 1 := rfl
@[simp, grind =] lemma fluidPrimFluxCLMX_one : fluidPrimFluxCLMX γ W dW 1 =
    fluidPrimToConsCLM γ W dW 1 * W 1 + fluidConsOfPrim γ W 1 * dW 1 + dW 4 := rfl
@[simp, grind =] lemma fluidPrimFluxCLMX_two : fluidPrimFluxCLMX γ W dW 2 =
    fluidPrimToConsCLM γ W dW 2 * W 1 + fluidConsOfPrim γ W 2 * dW 1 := rfl
@[simp, grind =] lemma fluidPrimFluxCLMX_three : fluidPrimFluxCLMX γ W dW 3 =
    fluidPrimToConsCLM γ W dW 3 * W 1 + fluidConsOfPrim γ W 3 * dW 1 := rfl
@[simp, grind =] lemma fluidPrimFluxCLMX_four : fluidPrimFluxCLMX γ W dW 4 =
    fluidPrimToConsCLM γ W dW 1 := rfl
@[simp, grind =] lemma fluidPrimFluxCLMY_zero : fluidPrimFluxCLMY γ W dW 0 =
    fluidPrimToConsCLM γ W dW 0 * W 2 + fluidConsOfPrim γ W 0 * dW 2 := rfl
@[simp, grind =] lemma fluidPrimFluxCLMY_one : fluidPrimFluxCLMY γ W dW 1 =
    fluidPrimToConsCLM γ W dW 1 * W 2 + fluidConsOfPrim γ W 1 * dW 2 := rfl
@[simp, grind =] lemma fluidPrimFluxCLMY_two : fluidPrimFluxCLMY γ W dW 2 =
    fluidPrimToConsCLM γ W dW 2 * W 2 + fluidConsOfPrim γ W 2 * dW 2 + dW 4 := rfl
@[simp, grind =] lemma fluidPrimFluxCLMY_three : fluidPrimFluxCLMY γ W dW 3 =
    fluidPrimToConsCLM γ W dW 3 * W 2 + fluidConsOfPrim γ W 3 * dW 2 := rfl
@[simp, grind =] lemma fluidPrimFluxCLMY_four : fluidPrimFluxCLMY γ W dW 4 =
    fluidPrimToConsCLM γ W dW 2 := rfl
end

/-- Primitive fluid `x`-flux Jacobian `\partial \mathbf{f}_\alpha^x / \partial
\mathbf{W}_\alpha`. -/
noncomputable def fluidPrimFluxJacobianX (γ : ℝ) (W : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  LinearMap.toMatrix' (fluidPrimFluxCLMX γ W : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))
lemma fluidPrimFluxJacobianX_def : fluidPrimFluxJacobianX = fun γ W ↦
    LinearMap.toMatrix' (fluidPrimFluxCLMX γ W : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) := rfl
@[simp, grind =] lemma fluidPrimFluxJacobianX_mulVec (γ : ℝ) (W dW : Fin 5 → ℝ) :
    fluidPrimFluxJacobianX γ W *ᵥ dW = fluidPrimFluxCLMX γ W dW := LinearMap.toMatrix'_mulVec _ dW

/-- Primitive fluid `y`-flux Jacobian `\partial \mathbf{f}_\alpha^y / \partial
\mathbf{W}_\alpha`. -/
noncomputable def fluidPrimFluxJacobianY (γ : ℝ) (W : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  LinearMap.toMatrix' (fluidPrimFluxCLMY γ W : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))
lemma fluidPrimFluxJacobianY_def : fluidPrimFluxJacobianY = fun γ W ↦
    LinearMap.toMatrix' (fluidPrimFluxCLMY γ W : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) := rfl
@[simp, grind =] lemma fluidPrimFluxJacobianY_mulVec (γ : ℝ) (W dW : Fin 5 → ℝ) :
    fluidPrimFluxJacobianY γ W *ᵥ dW = fluidPrimFluxCLMY γ W dW := LinearMap.toMatrix'_mulVec _ dW

/-- Strict Fréchet derivative of `fluidFluxPrimX γ` at any admissible primitive state `W`. -/
theorem hasStrictFDerivAt_fluidFluxPrimX (γ : ℝ) {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    HasStrictFDerivAt (fluidFluxPrimX γ) (fluidPrimFluxCLMX γ W) W := by
  let pj (i : Fin 5) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i
  have hUc (k : Fin 5) := (pj k).hasStrictFDerivAt.comp W (hasStrictFDerivAt_fluidConsOfPrim γ hW)
  have hw (k : Fin 5) : HasStrictFDerivAt (fun x : Fin 5 → ℝ ↦ x k) (pj k) W :=
    (pj k).hasStrictFDerivAt
  have heq : fluidFluxPrimX γ = fun x ↦ ![fluidConsOfPrim γ x 0 * x 1,
      fluidConsOfPrim γ x 1 * x 1 + x 4, fluidConsOfPrim γ x 2 * x 1,
      fluidConsOfPrim γ x 3 * x 1, fluidConsOfPrim γ x 1] := by
    funext x; ext k; fin_cases k <;> simp
  rw [heq]; refine hasStrictFDerivAt_pi'.mpr fun i ↦ ?_; fin_cases i
  · exact ((hUc 0).mul (hw 1)).congr_fderiv
      (by ext dW; change _ = fluidPrimFluxCLMX γ W dW 0; simp [pj]; ring)
  · exact (((hUc 1).mul (hw 1)).add (hw 4)).congr_fderiv
      (by ext dW; change _ = fluidPrimFluxCLMX γ W dW 1; simp [pj]; ring)
  · exact ((hUc 2).mul (hw 1)).congr_fderiv
      (by ext dW; change _ = fluidPrimFluxCLMX γ W dW 2; simp [pj]; ring)
  · exact ((hUc 3).mul (hw 1)).congr_fderiv
      (by ext dW; change _ = fluidPrimFluxCLMX γ W dW 3; simp [pj]; ring)
  · exact (hUc 1).congr_fderiv (by ext dW; change _ = fluidPrimFluxCLMX γ W dW 4; simp [pj])

/-- Strict Fréchet derivative of `fluidFluxPrimY γ` at any admissible primitive state `W`. -/
theorem hasStrictFDerivAt_fluidFluxPrimY (γ : ℝ) {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    HasStrictFDerivAt (fluidFluxPrimY γ) (fluidPrimFluxCLMY γ W) W := by
  let pj (i : Fin 5) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i
  have hUc (k : Fin 5) := (pj k).hasStrictFDerivAt.comp W (hasStrictFDerivAt_fluidConsOfPrim γ hW)
  have hw (k : Fin 5) : HasStrictFDerivAt (fun x : Fin 5 → ℝ ↦ x k) (pj k) W :=
    (pj k).hasStrictFDerivAt
  have heq : fluidFluxPrimY γ = fun x ↦ ![fluidConsOfPrim γ x 0 * x 2,
      fluidConsOfPrim γ x 1 * x 2, fluidConsOfPrim γ x 2 * x 2 + x 4,
      fluidConsOfPrim γ x 3 * x 2, fluidConsOfPrim γ x 2] := by
    funext x; ext k; fin_cases k <;> simp
  rw [heq]; refine hasStrictFDerivAt_pi'.mpr fun i ↦ ?_; fin_cases i
  · exact ((hUc 0).mul (hw 2)).congr_fderiv
      (by ext dW; change _ = fluidPrimFluxCLMY γ W dW 0; simp [pj]; ring)
  · exact ((hUc 1).mul (hw 2)).congr_fderiv
      (by ext dW; change _ = fluidPrimFluxCLMY γ W dW 1; simp [pj]; ring)
  · exact (((hUc 2).mul (hw 2)).add (hw 4)).congr_fderiv
      (by ext dW; change _ = fluidPrimFluxCLMY γ W dW 2; simp [pj]; ring)
  · exact ((hUc 3).mul (hw 2)).congr_fderiv
      (by ext dW; change _ = fluidPrimFluxCLMY γ W dW 3; simp [pj]; ring)
  · exact (hUc 2).congr_fderiv (by ext dW; change _ = fluidPrimFluxCLMY γ W dW 4; simp [pj])

/-- Conservative fluid `x`-flux Jacobian `\partial \mathbf{f}_\alpha^x / \partial \mathbf{U}_\alpha`
defined via `fderiv ℝ (fluidFluxX γ) U`. -/
noncomputable def fluidFluxJacobianX (γ : ℝ) (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fluidFluxX γ) U : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))
lemma fluidFluxJacobianX_def : fluidFluxJacobianX = fun γ U ↦
    LinearMap.toMatrix' (fderiv ℝ (fluidFluxX γ) U : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) := rfl

/-- Conservative fluid `y`-flux Jacobian `\partial \mathbf{f}_\alpha^y / \partial \mathbf{U}_\alpha`
defined via `fderiv ℝ (fluidFluxY γ) U`. -/
noncomputable def fluidFluxJacobianY (γ : ℝ) (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fluidFluxY γ) U : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))
lemma fluidFluxJacobianY_def : fluidFluxJacobianY = fun γ U ↦
    LinearMap.toMatrix' (fderiv ℝ (fluidFluxY γ) U : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) := rfl

/-- Strict Fréchet derivative of `fluidFluxX γ` at `U ∈ admissibleFluidConsSet γ` for
`\gamma \in (1, 2]`. -/
theorem hasStrictFDerivAt_fluidFluxX {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) :
    HasStrictFDerivAt (fluidFluxX γ) ((fluidPrimFluxCLMX γ (fluidPrimOfCons γ U)).comp
        ((fluidPrimToConsCLE γ hγ (fluidPrimOfCons γ U)
          (admissibleFluidPrim_fluidPrimOfCons hU)).symm : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ))) U := by
  have heq : fluidFluxX γ = fluidFluxPrimX γ ∘ fluidPrimOfCons γ := by
    funext x; ext k; simp [fluidFluxX_apply]
  rw [heq]; exact (hasStrictFDerivAt_fluidFluxPrimX γ
    (admissibleFluidPrim_fluidPrimOfCons hU)).comp U (hasStrictFDerivAt_fluidPrimOfCons hγ hU)

/-- Strict Fréchet derivative of `fluidFluxY γ` at `U ∈ admissibleFluidConsSet γ` for
`\gamma \in (1, 2]`. -/
theorem hasStrictFDerivAt_fluidFluxY {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) :
    HasStrictFDerivAt (fluidFluxY γ) ((fluidPrimFluxCLMY γ (fluidPrimOfCons γ U)).comp
        ((fluidPrimToConsCLE γ hγ (fluidPrimOfCons γ U)
          (admissibleFluidPrim_fluidPrimOfCons hU)).symm : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ))) U := by
  have heq : fluidFluxY γ = fluidFluxPrimY γ ∘ fluidPrimOfCons γ := by
    funext x; ext k; simp [fluidFluxY_apply]
  rw [heq]; exact (hasStrictFDerivAt_fluidFluxPrimY γ
    (admissibleFluidPrim_fluidPrimOfCons hU)).comp U (hasStrictFDerivAt_fluidPrimOfCons hγ hU)

/-- Chain-rule factorization `(∂f_\alpha^x / ∂U_\alpha) (∂U_\alpha / ∂W_\alpha) =
∂f_\alpha^x / ∂W_\alpha` at `U = fluidConsOfPrim γ W` for `\gamma \in (1, 2]`. -/
theorem fluidFluxJacobianX_mul_fluidPrimToConsMatrix {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    fluidFluxJacobianX γ (fluidConsOfPrim γ W) * fluidPrimToConsMatrix γ W =
      fluidPrimFluxJacobianX γ W := by
  exact Internal.fluidFluxJacobian_mul_helper hW (hasStrictFDerivAt_fluidFluxX hγ
    ((mem_admissibleFluidConsSet γ _).mpr ⟨W, hW, rfl⟩)).differentiableAt
    (hasStrictFDerivAt_fluidFluxPrimX γ hW).hasFDerivAt
    (fun _ hx ↦ fluidFluxX_fluidConsOfPrim hγ hx)
/-- Chain-rule factorization `(∂f_\alpha^y / ∂U_\alpha) (∂U_\alpha / ∂W_\alpha) =
∂f_\alpha^y / ∂W_\alpha` at `U = fluidConsOfPrim γ W` for `\gamma \in (1, 2]`. -/
theorem fluidFluxJacobianY_mul_fluidPrimToConsMatrix {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    fluidFluxJacobianY γ (fluidConsOfPrim γ W) * fluidPrimToConsMatrix γ W =
      fluidPrimFluxJacobianY γ W := by
  exact Internal.fluidFluxJacobian_mul_helper hW (hasStrictFDerivAt_fluidFluxY hγ
    ((mem_admissibleFluidConsSet γ _).mpr ⟨W, hW, rfl⟩)).differentiableAt
    (hasStrictFDerivAt_fluidFluxPrimY γ hW).hasFDerivAt
    (fun _ hx ↦ fluidFluxY_fluidConsOfPrim hγ hx)
/-- Similarity identity `(∂U/∂W)⁻¹ (∂f^x/∂U) (∂U/∂W) = (∂U/∂W)⁻¹ (∂f^x/∂W)` on
`admissibleFluidPrimSet` for `\gamma \in (1, 2]`. -/
theorem fluidPrimToConsMatrix_inv_mul_fluidFluxJacobianX_mul {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    (fluidPrimToConsMatrix γ W)⁻¹ * fluidFluxJacobianX γ (fluidConsOfPrim γ W) *
        fluidPrimToConsMatrix γ W = (fluidPrimToConsMatrix γ W)⁻¹ * fluidPrimFluxJacobianX γ W := by
  rw [Matrix.mul_assoc, fluidFluxJacobianX_mul_fluidPrimToConsMatrix hγ hW]
/-- Similarity identity `(∂U/∂W)⁻¹ (∂f^y/∂U) (∂U/∂W) = (∂U/∂W)⁻¹ (∂f^y/∂W)` on
`admissibleFluidPrimSet` for `\gamma \in (1, 2]`. -/
theorem fluidPrimToConsMatrix_inv_mul_fluidFluxJacobianY_mul {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    {W : Fin 5 → ℝ} (hW : AdmissibleFluidPrim W) :
    (fluidPrimToConsMatrix γ W)⁻¹ * fluidFluxJacobianY γ (fluidConsOfPrim γ W) *
        fluidPrimToConsMatrix γ W = (fluidPrimToConsMatrix γ W)⁻¹ * fluidPrimFluxJacobianY γ W := by
  rw [Matrix.mul_assoc, fluidFluxJacobianY_mul_fluidPrimToConsMatrix hγ hW]
/-- Conservative `x`-flux Jacobian expressed via `(∂f^x/∂W) (∂U/∂W)⁻¹` on admissible states. -/
theorem fluidFluxJacobianX_fluidConsOfPrim {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {W : Fin 5 → ℝ}
    (hW : AdmissibleFluidPrim W) : fluidFluxJacobianX γ (fluidConsOfPrim γ W) =
      fluidPrimFluxJacobianX γ W * (fluidPrimToConsMatrix γ W)⁻¹ := by
  rw [← fluidFluxJacobianX_mul_fluidPrimToConsMatrix hγ hW, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_fluidPrimToConsMatrix hγ hW), Matrix.mul_one]
/-- Conservative `y`-flux Jacobian expressed via `(∂f^y/∂W) (∂U/∂W)⁻¹` on admissible states. -/
theorem fluidFluxJacobianY_fluidConsOfPrim {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {W : Fin 5 → ℝ}
    (hW : AdmissibleFluidPrim W) : fluidFluxJacobianY γ (fluidConsOfPrim γ W) =
      fluidPrimFluxJacobianY γ W * (fluidPrimToConsMatrix γ W)⁻¹ := by
  rw [← fluidFluxJacobianY_mul_fluidPrimToConsMatrix hγ hW, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_fluidPrimToConsMatrix hγ hW), Matrix.mul_one]
/-- Constant `8 × 8` Maxwell `x`-flux Jacobian `\partial \mathbf{f}_m^x / \partial \mathbf{U}_m`. -/
def maxwellFluxJacobianX (χ κ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of
  ![![0, 0, 0, 0, 0, 0, 0, κ], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, χ, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, χ, 0, 0, 0, 0], ![κ, 0, 0, 0, 0, 0, 0, 0]]
lemma maxwellFluxJacobianX_def : maxwellFluxJacobianX = fun χ κ ↦ Matrix.of
    ![![0, 0, 0, 0, 0, 0, 0, κ], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, χ, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, χ, 0, 0, 0, 0], ![κ, 0, 0, 0, 0, 0, 0, 0]] := rfl
/-- Constant `8 × 8` Maxwell `y`-flux Jacobian `\partial \mathbf{f}_m^y / \partial \mathbf{U}_m`. -/
def maxwellFluxJacobianY (χ κ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of
  ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, κ], ![0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, χ, 0], ![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, χ, 0, 0, 0], ![0, κ, 0, 0, 0, 0, 0, 0]]
lemma maxwellFluxJacobianY_def : maxwellFluxJacobianY = fun χ κ ↦ Matrix.of
    ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, κ], ![0, 0, 0, -1, 0, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, χ, 0], ![1, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, χ, 0, 0, 0], ![0, κ, 0, 0, 0, 0, 0, 0]] := rfl
@[simp, grind =] lemma maxwellFluxJacobianX_mulVec (χ κ : ℝ) (U : Fin 8 → ℝ) :
    maxwellFluxJacobianX χ κ *ᵥ U = maxwellFluxX χ κ U := by
  ext i; fin_cases i <;>
    simp [maxwellFluxJacobianX_def, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
@[simp, grind =] lemma maxwellFluxJacobianY_mulVec (χ κ : ℝ) (U : Fin 8 → ℝ) :
    maxwellFluxJacobianY χ κ *ᵥ U = maxwellFluxY χ κ U := by
  ext i; fin_cases i <;>
    simp [maxwellFluxJacobianY_def, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

/-- Strict Fréchet derivative of `maxwellFluxX χ κ` at any state `U`. -/
theorem hasStrictFDerivAt_maxwellFluxX (χ κ : ℝ) (U : Fin 8 → ℝ) : HasStrictFDerivAt
    (maxwellFluxX χ κ) ((Matrix.toLin' (maxwellFluxJacobianX χ κ)).toContinuousLinearMap) U := by
  have heq : maxwellFluxX χ κ = (Matrix.toLin' (maxwellFluxJacobianX χ κ)).toContinuousLinearMap :=
    funext fun x ↦ (maxwellFluxJacobianX_mulVec χ κ x).symm
  rw [heq]; exact (Matrix.toLin' (maxwellFluxJacobianX χ κ)).toContinuousLinearMap.hasStrictFDerivAt

/-- Strict Fréchet derivative of `maxwellFluxY χ κ` at any state `U`. -/
theorem hasStrictFDerivAt_maxwellFluxY (χ κ : ℝ) (U : Fin 8 → ℝ) : HasStrictFDerivAt
    (maxwellFluxY χ κ) ((Matrix.toLin' (maxwellFluxJacobianY χ κ)).toContinuousLinearMap) U := by
  have heq : maxwellFluxY χ κ = (Matrix.toLin' (maxwellFluxJacobianY χ κ)).toContinuousLinearMap :=
    funext fun x ↦ (maxwellFluxJacobianY_mulVec χ κ x).symm
  rw [heq]; exact (Matrix.toLin' (maxwellFluxJacobianY χ κ)).toContinuousLinearMap.hasStrictFDerivAt

/-- Block-diagonal `18 × 18` plasma `x`-flux Jacobian `\mathbf{A}^x = \partial \mathbf{f}^x /
\partial \mathbf{U}`. -/
noncomputable def plasmaFluxJacobianX (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) :
    Matrix (Fin 18) (Fin 18) ℝ := blockDiag18 (fluidFluxJacobianX γi (fluidIonBlock U))
  (fluidFluxJacobianX γe (fluidElectronBlock U)) (maxwellFluxJacobianX χ κ)
lemma plasmaFluxJacobianX_def : plasmaFluxJacobianX = fun γi γe χ κ U ↦
    blockDiag18 (fluidFluxJacobianX γi (fluidIonBlock U))
      (fluidFluxJacobianX γe (fluidElectronBlock U)) (maxwellFluxJacobianX χ κ) := rfl
@[simp, grind =] lemma plasmaFluxJacobianX_apply (γi γe χ κ : ℝ) (U : Fin 18 → ℝ)
    (i j : Fin 18) :
    plasmaFluxJacobianX γi γe χ κ U i j = blockDiag18 (fluidFluxJacobianX γi (fluidIonBlock U))
      (fluidFluxJacobianX γe (fluidElectronBlock U)) (maxwellFluxJacobianX χ κ) i j := rfl

/-- Block-diagonal `18 × 18` plasma `y`-flux Jacobian `\mathbf{A}^y = \partial \mathbf{f}^y /
\partial \mathbf{U}`. -/
noncomputable def plasmaFluxJacobianY (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) :
    Matrix (Fin 18) (Fin 18) ℝ := blockDiag18 (fluidFluxJacobianY γi (fluidIonBlock U))
  (fluidFluxJacobianY γe (fluidElectronBlock U)) (maxwellFluxJacobianY χ κ)
lemma plasmaFluxJacobianY_def : plasmaFluxJacobianY = fun γi γe χ κ U ↦
    blockDiag18 (fluidFluxJacobianY γi (fluidIonBlock U))
      (fluidFluxJacobianY γe (fluidElectronBlock U)) (maxwellFluxJacobianY χ κ) := rfl
@[simp, grind =] lemma plasmaFluxJacobianY_apply (γi γe χ κ : ℝ) (U : Fin 18 → ℝ)
    (i j : Fin 18) :
    plasmaFluxJacobianY γi γe χ κ U i j = blockDiag18 (fluidFluxJacobianY γi (fluidIonBlock U))
      (fluidFluxJacobianY γe (fluidElectronBlock U)) (maxwellFluxJacobianY χ κ) i j := rfl

private lemma toMatrix'_fderiv_fin18OfBlocks
    {fi fe : (Fin 5 → ℝ) → Fin 5 → ℝ} {fm : (Fin 8 → ℝ) → Fin 8 → ℝ} {U : Fin 18 → ℝ}
    (hi : DifferentiableAt ℝ fi (fluidIonBlock U))
    (he : DifferentiableAt ℝ fe (fluidElectronBlock U))
    (hm : DifferentiableAt ℝ fm (maxwellBlock U)) :
    LinearMap.toMatrix' (fderiv ℝ (fun x ↦ fin18OfBlocks (fi (fluidIonBlock x))
      (fe (fluidElectronBlock x)) (fm (maxwellBlock x))) U : (Fin 18 → ℝ) →ₗ[ℝ] (Fin 18 → ℝ)) =
      blockDiag18 (LinearMap.toMatrix' (fderiv ℝ fi (fluidIonBlock U) :
          (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)))
        (LinearMap.toMatrix' (fderiv ℝ fe (fluidElectronBlock U) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)))
        (LinearMap.toMatrix' (fderiv ℝ fm (maxwellBlock U) : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ))) := by
  let pIon : (Fin 18 → ℝ) →L[ℝ] (Fin 5 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fluidIonBlock, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let pEle : (Fin 18 → ℝ) →L[ℝ] (Fin 5 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fluidElectronBlock, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let pMax : (Fin 18 → ℝ) →L[ℝ] (Fin 8 → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := maxwellBlock, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let pj5 (k : Fin 5) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) k
  let pj8 (k : Fin 8) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) k
  let D : ∀ i : Fin 18, (Fin 18 → ℝ) →L[ℝ] ℝ := fun i ↦
    if h1 : i.1 < 5 then (pj5 ⟨i.1, h1⟩).comp ((fderiv ℝ fi (fluidIonBlock U)).comp pIon)
    else if h2 : i.1 < 10 then
      (pj5 ⟨i.1 - 5, by omega⟩).comp ((fderiv ℝ fe (fluidElectronBlock U)).comp pEle)
    else (pj8 ⟨i.1 - 10, by omega⟩).comp ((fderiv ℝ fm (maxwellBlock U)).comp pMax)
  have hp : HasFDerivAt (fun x ↦ fin18OfBlocks (fi (fluidIonBlock x))
      (fe (fluidElectronBlock x)) (fm (maxwellBlock x))) (ContinuousLinearMap.pi D) U := by
    rw [hasFDerivAt_pi]; intro i; by_cases h1 : i.1 < 5
    · exact (((pj5 ⟨i.1, h1⟩).hasFDerivAt.comp U
        (hi.hasFDerivAt.comp U pIon.hasFDerivAt)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simp [fin18OfBlocks_apply, h1, pj5])).congr_fderiv
        (by ext dU; simp [D, h1, pIon, pj5])
    · by_cases h2 : i.1 < 10
      · exact (((pj5 ⟨i.1 - 5, by omega⟩).hasFDerivAt.comp U
          (he.hasFDerivAt.comp U pEle.hasFDerivAt)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by
            simp [fin18OfBlocks_apply, h1, h2, pj5])).congr_fderiv
          (by ext dU; simp [D, h1, h2, pEle, pj5])
      · exact (((pj8 ⟨i.1 - 10, by omega⟩).hasFDerivAt.comp U
          (hm.hasFDerivAt.comp U pMax.hasFDerivAt)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by
            simp [fin18OfBlocks_apply, h1, h2, pj8])).congr_fderiv
          (by ext dU; simp [D, h1, h2, pMax, pj8])
  rw [hp.fderiv]; apply LinearMap.toMatrix'.symm.injective; apply LinearMap.ext; intro dU
  rw [LinearMap.toMatrix'_symm, Matrix.toLin'_toMatrix', Matrix.toLin'_apply]
  have hblocks : blockDiag18 (LinearMap.toMatrix' (fderiv ℝ fi (fluidIonBlock U) :
        (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)))
      (LinearMap.toMatrix' (fderiv ℝ fe (fluidElectronBlock U) : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)))
      (LinearMap.toMatrix' (fderiv ℝ fm (maxwellBlock U) : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ))) *ᵥ
      dU = fin18OfBlocks (fderiv ℝ fi (fluidIonBlock U) (fluidIonBlock dU))
        (fderiv ℝ fe (fluidElectronBlock U) (fluidElectronBlock dU))
        (fderiv ℝ fm (maxwellBlock U) (maxwellBlock dU)) := by
    conv_lhs => rw [← fin18OfBlocks_blocks dU]
    rw [blockDiag18_mulVec_fin18OfBlocks, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]; rfl
  rw [hblocks]; ext i; simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, D,
    fin18OfBlocks_apply, pj5, pj8]; split_ifs <;> rfl

private lemma plasmaFluxJacobian_eq_fderiv_aux {pf : ℝ → ℝ → ℝ → ℝ → (Fin 18 → ℝ) → Fin 18 → ℝ}
    {ff : ℝ → (Fin 5 → ℝ) → Fin 5 → ℝ} {mf : ℝ → ℝ → (Fin 8 → ℝ) → Fin 8 → ℝ}
    {Am : Matrix (Fin 8) (Fin 8) ℝ} {γi γe χ κ : ℝ} {U : Fin 18 → ℝ}
    (heq : pf γi γe χ κ = fun x ↦ fin18OfBlocks (ff γi (fluidIonBlock x))
      (ff γe (fluidElectronBlock x)) (mf χ κ (maxwellBlock x)))
    (hi : DifferentiableAt ℝ (ff γi) (fluidIonBlock U))
    (he : DifferentiableAt ℝ (ff γe) (fluidElectronBlock U))
    (hm : HasFDerivAt (mf χ κ) ((Matrix.toLin' Am).toContinuousLinearMap) (maxwellBlock U)) :
    LinearMap.toMatrix' (fderiv ℝ (pf γi γe χ κ) U : (Fin 18 → ℝ) →ₗ[ℝ] (Fin 18 → ℝ)) =
      blockDiag18 (LinearMap.toMatrix' (fderiv ℝ (ff γi) (fluidIonBlock U) :
          (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)))
        (LinearMap.toMatrix' (fderiv ℝ (ff γe) (fluidElectronBlock U) :
          (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))) Am := by
  rw [heq, toMatrix'_fderiv_fin18OfBlocks hi he hm.differentiableAt, hm.fderiv]
  change blockDiag18 _ _ (LinearMap.toMatrix' (Matrix.toLin' Am)) = _
  rw [LinearMap.toMatrix'_toLin']

/-- Matrix of `fderiv ℝ (plasmaFluxX γi γe χ κ) U` equals `plasmaFluxJacobianX γi γe χ κ U`
on `admissiblePlasmaConsSet γi γe`. -/
theorem plasmaFluxJacobianX_eq_fderiv {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) {U : Fin 18 → ℝ}
    (hU : U ∈ admissiblePlasmaConsSet γi γe) :
    LinearMap.toMatrix' (fderiv ℝ (plasmaFluxX γi γe χ κ) U :
      (Fin 18 → ℝ) →ₗ[ℝ] (Fin 18 → ℝ)) = plasmaFluxJacobianX γi γe χ κ U :=
  plasmaFluxJacobian_eq_fderiv_aux (by funext x; ext k; simp [plasmaFluxX_apply])
    (hasStrictFDerivAt_fluidFluxX hγi hU.1).differentiableAt
    (hasStrictFDerivAt_fluidFluxX hγe hU.2).differentiableAt
    (hasStrictFDerivAt_maxwellFluxX χ κ (maxwellBlock U)).hasFDerivAt

/-- Matrix of `fderiv ℝ (plasmaFluxY γi γe χ κ) U` equals `plasmaFluxJacobianY γi γe χ κ U`
on `admissiblePlasmaConsSet γi γe`. -/
theorem plasmaFluxJacobianY_eq_fderiv {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) {U : Fin 18 → ℝ}
    (hU : U ∈ admissiblePlasmaConsSet γi γe) :
    LinearMap.toMatrix' (fderiv ℝ (plasmaFluxY γi γe χ κ) U :
      (Fin 18 → ℝ) →ₗ[ℝ] (Fin 18 → ℝ)) = plasmaFluxJacobianY γi γe χ κ U :=
  plasmaFluxJacobian_eq_fderiv_aux (by funext x; ext k; simp [plasmaFluxY_apply])
    (hasStrictFDerivAt_fluidFluxY hγi hU.1).differentiableAt
    (hasStrictFDerivAt_fluidFluxY hγe hU.2).differentiableAt
    (hasStrictFDerivAt_maxwellFluxY χ κ (maxwellBlock U)).hasFDerivAt

end FluxJacobians

/-! ### Eigenvalues `\Lambda^x` and `\Lambda^y` -/
section Eigenvalues

/-- Directional acoustic discriminant `Q_\alpha^x = 1 - v_x^2 - c^2(v_y^2 + v_z^2)`. -/
noncomputable def fluidQx (γ : ℝ) (W : Fin 5 → ℝ) : ℝ :=
  1 - W 1 ^ 2 - fluidSoundSpeedSq γ W * (W 2 ^ 2 + W 3 ^ 2)
lemma fluidQx_def : fluidQx = fun γ W ↦
    1 - W 1 ^ 2 - fluidSoundSpeedSq γ W * (W 2 ^ 2 + W 3 ^ 2) := rfl
@[simp, grind =] lemma fluidQx_apply (γ : ℝ) (W : Fin 5 → ℝ) :
    fluidQx γ W = 1 - W 1 ^ 2 - fluidSoundSpeedSq γ W * (W 2 ^ 2 + W 3 ^ 2) := rfl

/-- Directional acoustic discriminant `Q_\alpha^y = 1 - v_y^2 - c^2(v_x^2 + v_z^2)`. -/
noncomputable def fluidQy (γ : ℝ) (W : Fin 5 → ℝ) : ℝ :=
  1 - W 2 ^ 2 - fluidSoundSpeedSq γ W * (W 1 ^ 2 + W 3 ^ 2)
lemma fluidQy_def : fluidQy = fun γ W ↦
    1 - W 2 ^ 2 - fluidSoundSpeedSq γ W * (W 1 ^ 2 + W 3 ^ 2) := rfl
@[simp, grind =] lemma fluidQy_apply (γ : ℝ) (W : Fin 5 → ℝ) :
    fluidQy γ W = 1 - W 2 ^ 2 - fluidSoundSpeedSq γ W * (W 1 ^ 2 + W 3 ^ 2) := rfl

/-- Strict positivity of `fluidQx γ W` for `\gamma \in (1, 2]` and admissible `W`. -/
theorem fluidQx_pos {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) : 0 < fluidQx γ W := by
  have h1 := hW.one_sub_velSq_pos; have hc := fluidSoundSpeedSq_lt_one hγ hW
  rw [fluidQx_apply, show 1 - W 1 ^ 2 - fluidSoundSpeedSq γ W * (W 2 ^ 2 + W 3 ^ 2) =
    (1 - fluidVelSq W) + (1 - fluidSoundSpeedSq γ W) * (W 2 ^ 2 + W 3 ^ 2) by
      rw [fluidVelSq_apply]; ring]
  nlinarith [sq_nonneg (W 2), sq_nonneg (W 3)]

/-- Strict positivity of `fluidQy γ W` for `\gamma \in (1, 2]` and admissible `W`. -/
theorem fluidQy_pos {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) : 0 < fluidQy γ W := by
  have h1 := hW.one_sub_velSq_pos; have hc := fluidSoundSpeedSq_lt_one hγ hW
  rw [fluidQy_apply, show 1 - W 2 ^ 2 - fluidSoundSpeedSq γ W * (W 1 ^ 2 + W 3 ^ 2) =
    (1 - fluidVelSq W) + (1 - fluidSoundSpeedSq γ W) * (W 1 ^ 2 + W 3 ^ 2) by
      rw [fluidVelSq_apply]; ring]
  nlinarith [sq_nonneg (W 1), sq_nonneg (W 3)]

/-- Strict positivity of `1 - c^2 |\mathbf{v}|^2` for `\gamma \in (1, 2]` and admissible `W`. -/
theorem one_sub_fluidSoundSpeedSq_mul_fluidVelSq_pos {γ : ℝ} {W : Fin 5 → ℝ}
    (hγ : γ ∈ Set.Ioc 1 2) (hW : AdmissibleFluidPrim W) :
    0 < 1 - fluidSoundSpeedSq γ W * fluidVelSq W := by
  rw [show 1 - fluidSoundSpeedSq γ W * fluidVelSq W =
    (1 - fluidVelSq W) + (1 - fluidSoundSpeedSq γ W) * fluidVelSq W by ring]
  nlinarith [hW.one_sub_velSq_pos, fluidSoundSpeedSq_lt_one hγ hW, fluidVelSq_nonneg W]

/-- Ordered 5-tuple of `x`-directional fluid eigenvalues `(\lambda_1, v_x, v_x, v_x, \lambda_5)`. -/
noncomputable def fluidEigvalsX (γ : ℝ) (W : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let csq := fluidSoundSpeedSq γ W; let c := Real.sqrt csq; let Γ := lorentzFactor W
  let sqx := Real.sqrt (fluidQx γ W); let denom := 1 - csq * fluidVelSq W
  ![((1 - csq) * W 1 - (c / Γ) * sqx) / denom, W 1, W 1, W 1,
    ((1 - csq) * W 1 + (c / Γ) * sqx) / denom]
lemma fluidEigvalsX_def : fluidEigvalsX = fun γ W ↦
    let csq := fluidSoundSpeedSq γ W; let c := Real.sqrt csq; let Γ := lorentzFactor W
    let sqx := Real.sqrt (fluidQx γ W); let denom := 1 - csq * fluidVelSq W
    ![((1 - csq) * W 1 - (c / Γ) * sqx) / denom, W 1, W 1, W 1,
      ((1 - csq) * W 1 + (c / Γ) * sqx) / denom] := rfl

/-- Ordered 5-tuple of `y`-directional fluid eigenvalues `(\lambda_1, v_y, v_y, v_y, \lambda_5)`. -/
noncomputable def fluidEigvalsY (γ : ℝ) (W : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let csq := fluidSoundSpeedSq γ W; let c := Real.sqrt csq; let Γ := lorentzFactor W
  let sqy := Real.sqrt (fluidQy γ W); let denom := 1 - csq * fluidVelSq W
  ![((1 - csq) * W 2 - (c / Γ) * sqy) / denom, W 2, W 2, W 2,
    ((1 - csq) * W 2 + (c / Γ) * sqy) / denom]
lemma fluidEigvalsY_def : fluidEigvalsY = fun γ W ↦
    let csq := fluidSoundSpeedSq γ W; let c := Real.sqrt csq; let Γ := lorentzFactor W
    let sqy := Real.sqrt (fluidQy γ W); let denom := 1 - csq * fluidVelSq W
    ![((1 - csq) * W 2 - (c / Γ) * sqy) / denom, W 2, W 2, W 2,
      ((1 - csq) * W 2 + (c / Γ) * sqy) / denom] := rfl

section
variable (γ : ℝ) (W : Fin 5 → ℝ)
@[simp, grind =] lemma fluidEigvalsX_zero : fluidEigvalsX γ W 0 =
    ((1 - fluidSoundSpeedSq γ W) * W 1 - (Real.sqrt (fluidSoundSpeedSq γ W) / lorentzFactor W) *
      Real.sqrt (fluidQx γ W)) / (1 - fluidSoundSpeedSq γ W * fluidVelSq W) := rfl
@[simp, grind =] lemma fluidEigvalsX_one : fluidEigvalsX γ W 1 = W 1 := rfl
@[simp, grind =] lemma fluidEigvalsX_two : fluidEigvalsX γ W 2 = W 1 := rfl
@[simp, grind =] lemma fluidEigvalsX_three : fluidEigvalsX γ W 3 = W 1 := rfl
@[simp, grind =] lemma fluidEigvalsX_four : fluidEigvalsX γ W 4 =
    ((1 - fluidSoundSpeedSq γ W) * W 1 + (Real.sqrt (fluidSoundSpeedSq γ W) / lorentzFactor W) *
      Real.sqrt (fluidQx γ W)) / (1 - fluidSoundSpeedSq γ W * fluidVelSq W) := rfl
@[simp, grind =] lemma fluidEigvalsY_zero : fluidEigvalsY γ W 0 =
    ((1 - fluidSoundSpeedSq γ W) * W 2 - (Real.sqrt (fluidSoundSpeedSq γ W) / lorentzFactor W) *
      Real.sqrt (fluidQy γ W)) / (1 - fluidSoundSpeedSq γ W * fluidVelSq W) := rfl
@[simp, grind =] lemma fluidEigvalsY_one : fluidEigvalsY γ W 1 = W 2 := rfl
@[simp, grind =] lemma fluidEigvalsY_two : fluidEigvalsY γ W 2 = W 2 := rfl
@[simp, grind =] lemma fluidEigvalsY_three : fluidEigvalsY γ W 3 = W 2 := rfl
@[simp, grind =] lemma fluidEigvalsY_four : fluidEigvalsY γ W 4 =
    ((1 - fluidSoundSpeedSq γ W) * W 2 + (Real.sqrt (fluidSoundSpeedSq γ W) / lorentzFactor W) *
      Real.sqrt (fluidQy γ W)) / (1 - fluidSoundSpeedSq γ W * fluidVelSq W) := rfl
end

private lemma fluidEigvalsX_chain {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) :
    -1 < fluidEigvalsX γ W 0 ∧ fluidEigvalsX γ W 0 < fluidEigvalsX γ W 1 ∧
      fluidEigvalsX γ W 1 < fluidEigvalsX γ W 4 ∧ fluidEigvalsX γ W 4 < 1 := by
  have hvsq : W 1 ^ 2 + (W 2 ^ 2 + W 3 ^ 2) = fluidVelSq W := by rw [fluidVelSq_apply]; ring
  have hΓ2 : (1 - (W 1 ^ 2 + (W 2 ^ 2 + W 3 ^ 2))) * lorentzFactor W ^ 2 = 1 := by
    rw [hvsq]; exact one_sub_velSq_mul_lorentzFactor_sq hW
  have h := Internal.fluid_eigval_bounds hW.vx_sq_lt_one (by positivity)
    (by simpa only [hvsq] using hW.velSq_lt_one) (fluidSoundSpeedSq_pos hγ.1 hW)
    (fluidSoundSpeedSq_lt_one hγ hW) (lorentzFactor_pos hW) hΓ2
  simpa only [fluidEigvalsX_zero, fluidEigvalsX_one, fluidEigvalsX_four, fluidQx_apply, hvsq]
    using h

private lemma fluidEigvalsY_chain {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) :
    -1 < fluidEigvalsY γ W 0 ∧ fluidEigvalsY γ W 0 < fluidEigvalsY γ W 1 ∧
      fluidEigvalsY γ W 1 < fluidEigvalsY γ W 4 ∧ fluidEigvalsY γ W 4 < 1 := by
  have hvsq : W 2 ^ 2 + (W 1 ^ 2 + W 3 ^ 2) = fluidVelSq W := by rw [fluidVelSq_apply]; ring
  have hΓ2 : (1 - (W 2 ^ 2 + (W 1 ^ 2 + W 3 ^ 2))) * lorentzFactor W ^ 2 = 1 := by
    rw [hvsq]; exact one_sub_velSq_mul_lorentzFactor_sq hW
  have h := Internal.fluid_eigval_bounds hW.vy_sq_lt_one (by positivity)
    (by simpa only [hvsq] using hW.velSq_lt_one) (fluidSoundSpeedSq_pos hγ.1 hW)
    (fluidSoundSpeedSq_lt_one hγ hW) (lorentzFactor_pos hW) hΓ2
  simpa only [fluidEigvalsY_zero, fluidEigvalsY_one, fluidEigvalsY_four, fluidQy_apply, hvsq]
    using h

/-- Strict ordering `\lambda_1^x < v_x` for `\gamma \in (1, 2]` and admissible `W`. -/
theorem fluidEigvalsX_zero_lt_one {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) : fluidEigvalsX γ W 0 < fluidEigvalsX γ W 1 :=
  (fluidEigvalsX_chain hγ hW).2.1
/-- Strict ordering `v_x < \lambda_5^x` for `\gamma \in (1, 2]` and admissible `W`. -/
theorem fluidEigvalsX_one_lt_four {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) : fluidEigvalsX γ W 1 < fluidEigvalsX γ W 4 :=
  (fluidEigvalsX_chain hγ hW).2.2.1
/-- Strict ordering `\lambda_1^y < v_y` for `\gamma \in (1, 2]` and admissible `W`. -/
theorem fluidEigvalsY_zero_lt_one {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) : fluidEigvalsY γ W 0 < fluidEigvalsY γ W 1 :=
  (fluidEigvalsY_chain hγ hW).2.1
/-- Strict ordering `v_y < \lambda_5^y` for `\gamma \in (1, 2]` and admissible `W`. -/
theorem fluidEigvalsY_one_lt_four {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) : fluidEigvalsY γ W 1 < fluidEigvalsY γ W 4 :=
  (fluidEigvalsY_chain hγ hW).2.2.1

private lemma abs_fluidEigvals_aux {ev : Fin 5 → ℝ} {vd : ℝ}
    (hchain : -1 < ev 0 ∧ ev 0 < ev 1 ∧ ev 1 < ev 4 ∧ ev 4 < 1)
    (h1 : ev 1 = vd) (h2 : ev 2 = vd) (h3 : ev 3 = vd) (hvd : |vd| < 1) (k : Fin 5) :
    |ev k| < 1 := by
  obtain ⟨h0, _, _, h4⟩ := hchain
  revert k; refine Internal.fin5_forall (abs_lt.mpr ⟨h0, by linarith⟩)
    (by simpa [h1] using hvd) (by simpa [h2] using hvd) (by simpa [h3] using hvd)
    (abs_lt.mpr ⟨by linarith, h4⟩)

/-- Strict subluminality `|\lambda_k^x| < 1` for all five `x`-eigenvalues on admissible states
with `\gamma \in (1, 2]`. -/
theorem abs_fluidEigvalsX_lt_one {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) (k : Fin 5) : |fluidEigvalsX γ W k| < 1 :=
  abs_fluidEigvals_aux (fluidEigvalsX_chain hγ hW) rfl rfl rfl hW.abs_vx_lt_one k

/-- Strict subluminality `|\lambda_k^y| < 1` for all five `y`-eigenvalues on admissible states
with `\gamma \in (1, 2]`. -/
theorem abs_fluidEigvalsY_lt_one {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) (k : Fin 5) : |fluidEigvalsY γ W k| < 1 :=
  abs_fluidEigvals_aux (fluidEigvalsY_chain hγ hW) rfl rfl rfl hW.abs_vy_lt_one k

/-- Ordered 8-tuple of perfectly hyperbolic Maxwell eigenvalues
`(-\chi, -\kappa, -1, -1, 1, 1, \kappa, \chi)`. -/
def maxwellEigvals (χ κ : ℝ) : Fin 8 → ℝ := ![-χ, -κ, -1, -1, 1, 1, κ, χ]
lemma maxwellEigvals_def : maxwellEigvals = fun χ κ ↦ ![-χ, -κ, -1, -1, 1, 1, κ, χ] := rfl
section
variable (χ κ : ℝ)
@[simp, grind =] lemma maxwellEigvals_zero : maxwellEigvals χ κ 0 = -χ := rfl
@[simp, grind =] lemma maxwellEigvals_one : maxwellEigvals χ κ 1 = -κ := rfl
@[simp, grind =] lemma maxwellEigvals_two : maxwellEigvals χ κ 2 = -1 := rfl
@[simp, grind =] lemma maxwellEigvals_three : maxwellEigvals χ κ 3 = -1 := rfl
@[simp, grind =] lemma maxwellEigvals_four : maxwellEigvals χ κ 4 = 1 := rfl
@[simp, grind =] lemma maxwellEigvals_five : maxwellEigvals χ κ 5 = 1 := rfl
@[simp, grind =] lemma maxwellEigvals_six : maxwellEigvals χ κ 6 = κ := rfl
@[simp, grind =] lemma maxwellEigvals_seven : maxwellEigvals χ κ 7 = χ := rfl
end

/-- Complete 18-component `x`-directional eigenvalue vector `\Lambda^x` at conservative state
`U`. -/
noncomputable def plasmaEigvalsX (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) : Fin 18 → ℝ :=
  fin18OfBlocks (fluidEigvalsX γi (fluidPrimOfCons γi (fluidIonBlock U)))
    (fluidEigvalsX γe (fluidPrimOfCons γe (fluidElectronBlock U))) (maxwellEigvals χ κ)
lemma plasmaEigvalsX_def : plasmaEigvalsX = fun γi γe χ κ U ↦
    fin18OfBlocks (fluidEigvalsX γi (fluidPrimOfCons γi (fluidIonBlock U)))
      (fluidEigvalsX γe (fluidPrimOfCons γe (fluidElectronBlock U))) (maxwellEigvals χ κ) := rfl
@[simp, grind =] lemma plasmaEigvalsX_apply (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) (n : Fin 18) :
    plasmaEigvalsX γi γe χ κ U n =
      fin18OfBlocks (fluidEigvalsX γi (fluidPrimOfCons γi (fluidIonBlock U)))
        (fluidEigvalsX γe (fluidPrimOfCons γe (fluidElectronBlock U)))
        (maxwellEigvals χ κ) n := rfl

/-- Complete 18-component `y`-directional eigenvalue vector `\Lambda^y` at conservative state
`U`. -/
noncomputable def plasmaEigvalsY (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) : Fin 18 → ℝ :=
  fin18OfBlocks (fluidEigvalsY γi (fluidPrimOfCons γi (fluidIonBlock U)))
    (fluidEigvalsY γe (fluidPrimOfCons γe (fluidElectronBlock U))) (maxwellEigvals χ κ)
lemma plasmaEigvalsY_def : plasmaEigvalsY = fun γi γe χ κ U ↦
    fin18OfBlocks (fluidEigvalsY γi (fluidPrimOfCons γi (fluidIonBlock U)))
      (fluidEigvalsY γe (fluidPrimOfCons γe (fluidElectronBlock U))) (maxwellEigvals χ κ) := rfl
@[simp, grind =] lemma plasmaEigvalsY_apply (γi γe χ κ : ℝ) (U : Fin 18 → ℝ) (n : Fin 18) :
    plasmaEigvalsY γi γe χ κ U n =
      fin18OfBlocks (fluidEigvalsY γi (fluidPrimOfCons γi (fluidIonBlock U)))
        (fluidEigvalsY γe (fluidPrimOfCons γe (fluidElectronBlock U)))
        (maxwellEigvals χ κ) n := rfl

end Eigenvalues

/-! ### Right eigenvectors and hyperbolicity (Lemma 1 + Appendix B) -/
section RightEigenvectors

/-- Repaired primitive `x`-directional fluid right eigenvector matrix
`\mathbf{R}_{\alpha,\mathbf{W}}^x` (columns 3 and 4 repaired to `(0,0,1,0,0)^\top` and
`(0,0,0,1,0)^\top`, and `u_x^2 - 1` repaired to `v_x^2 - 1` in row 3 col 5). -/
noncomputable def fluidPrimRightEigenvectorsX (γ : ℝ) (W : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let csq := fluidSoundSpeedSq γ W; let c := Real.sqrt csq; let h := fluidEnthalpy γ W
  let Γ := lorentzFactor W; let sQ := Real.sqrt (fluidQx γ W)
  let den := c * h * Γ ^ 2 * W 0 * (W 1 ^ 2 - 1)
  Matrix.of ![![1 / (csq * h), 1, 0, 0, 1 / (csq * h)],
    ![-sQ / (c * h * Γ * W 0), 0, 0, 0, sQ / (c * h * Γ * W 0)],
    ![(c - Γ * sQ * W 1) * W 2 / den, 0, 1, 0, (c + Γ * sQ * W 1) * W 2 / den],
    ![(c - Γ * sQ * W 1) * W 3 / den, 0, 0, 1, (c + Γ * sQ * W 1) * W 3 / den], ![1, 0, 0, 0, 1]]
lemma fluidPrimRightEigenvectorsX_def : fluidPrimRightEigenvectorsX = fun γ W ↦
    let csq := fluidSoundSpeedSq γ W; let c := Real.sqrt csq; let h := fluidEnthalpy γ W
    let Γ := lorentzFactor W; let sQ := Real.sqrt (fluidQx γ W)
    let den := c * h * Γ ^ 2 * W 0 * (W 1 ^ 2 - 1)
    Matrix.of ![![1 / (csq * h), 1, 0, 0, 1 / (csq * h)],
      ![-sQ / (c * h * Γ * W 0), 0, 0, 0, sQ / (c * h * Γ * W 0)],
      ![(c - Γ * sQ * W 1) * W 2 / den, 0, 1, 0, (c + Γ * sQ * W 1) * W 2 / den],
      ![(c - Γ * sQ * W 1) * W 3 / den, 0, 0, 1, (c + Γ * sQ * W 1) * W 3 / den],
      ![1, 0, 0, 0, 1]] := rfl
@[simp, grind =] lemma fluidPrimRightEigenvectorsX_apply (γ : ℝ) (W : Fin 5 → ℝ) (i j : Fin 5) :
    fluidPrimRightEigenvectorsX γ W i j =
      (let csq := fluidSoundSpeedSq γ W; let c := Real.sqrt csq; let h := fluidEnthalpy γ W
      let Γ := lorentzFactor W; let sQ := Real.sqrt (fluidQx γ W)
      let den := c * h * Γ ^ 2 * W 0 * (W 1 ^ 2 - 1)
      ![![1 / (csq * h), 1, 0, 0, 1 / (csq * h)],
        ![-sQ / (c * h * Γ * W 0), 0, 0, 0, sQ / (c * h * Γ * W 0)],
        ![(c - Γ * sQ * W 1) * W 2 / den, 0, 1, 0, (c + Γ * sQ * W 1) * W 2 / den],
        ![(c - Γ * sQ * W 1) * W 3 / den, 0, 0, 1, (c + Γ * sQ * W 1) * W 3 / den],
        ![1, 0, 0, 0, 1]] i j) := rfl

/-- Literal `main.tex` (lines 1925–1936) primitive `x`-directional fluid right eigenvector
matrix containing the misprinted columns `(0,0,1,1,0)^\top` and `(0,0,0,0,0)^\top` in columns
3 and 4 (for use in `Errata.lean`). -/
noncomputable def fluidPrimRightEigenvectorsXLiteral (γ : ℝ) (W : Fin 5 → ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let csq := fluidSoundSpeedSq γ W; let c := Real.sqrt csq; let h := fluidEnthalpy γ W
  let Γ := lorentzFactor W; let sQ := Real.sqrt (fluidQx γ W)
  let den := c * h * Γ ^ 2 * W 0 * (W 1 ^ 2 - 1)
  Matrix.of ![![1 / (csq * h), 1, 0, 0, 1 / (csq * h)],
    ![-sQ / (c * h * Γ * W 0), 0, 0, 0, sQ / (c * h * Γ * W 0)],
    ![(c - Γ * sQ * W 1) * W 2 / den, 0, 1, 0, (c + Γ * sQ * W 1) * W 2 / den],
    ![(c - Γ * sQ * W 1) * W 3 / den, 0, 1, 0, (c + Γ * sQ * W 1) * W 3 / den], ![1, 0, 0, 0, 1]]
lemma fluidPrimRightEigenvectorsXLiteral_def : fluidPrimRightEigenvectorsXLiteral = fun γ W ↦
    let csq := fluidSoundSpeedSq γ W; let c := Real.sqrt csq; let h := fluidEnthalpy γ W
    let Γ := lorentzFactor W; let sQ := Real.sqrt (fluidQx γ W)
    let den := c * h * Γ ^ 2 * W 0 * (W 1 ^ 2 - 1)
    Matrix.of ![![1 / (csq * h), 1, 0, 0, 1 / (csq * h)],
      ![-sQ / (c * h * Γ * W 0), 0, 0, 0, sQ / (c * h * Γ * W 0)],
      ![(c - Γ * sQ * W 1) * W 2 / den, 0, 1, 0, (c + Γ * sQ * W 1) * W 2 / den],
      ![(c - Γ * sQ * W 1) * W 3 / den, 0, 1, 0, (c + Γ * sQ * W 1) * W 3 / den],
      ![1, 0, 0, 0, 1]] := rfl
@[simp, grind =] lemma fluidPrimRightEigenvectorsXLiteral_apply (γ : ℝ) (W : Fin 5 → ℝ)
    (i j : Fin 5) :
    fluidPrimRightEigenvectorsXLiteral γ W i j =
      (let csq := fluidSoundSpeedSq γ W; let c := Real.sqrt csq; let h := fluidEnthalpy γ W
      let Γ := lorentzFactor W; let sQ := Real.sqrt (fluidQx γ W)
      let den := c * h * Γ ^ 2 * W 0 * (W 1 ^ 2 - 1)
      ![![1 / (csq * h), 1, 0, 0, 1 / (csq * h)],
        ![-sQ / (c * h * Γ * W 0), 0, 0, 0, sQ / (c * h * Γ * W 0)],
        ![(c - Γ * sQ * W 1) * W 2 / den, 0, 1, 0, (c + Γ * sQ * W 1) * W 2 / den],
        ![(c - Γ * sQ * W 1) * W 3 / den, 0, 1, 0, (c + Γ * sQ * W 1) * W 3 / den],
        ![1, 0, 0, 0, 1]] i j) := rfl

/-- Primitive `y`-directional fluid right eigenvector matrix `\mathbf{R}_{\alpha,\mathbf{W}}^y`
(`main.tex` lines 1985–1996). -/
noncomputable def fluidPrimRightEigenvectorsY (γ : ℝ) (W : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let csq := fluidSoundSpeedSq γ W; let c := Real.sqrt csq; let h := fluidEnthalpy γ W
  let Γ := lorentzFactor W; let sQ := Real.sqrt (fluidQy γ W)
  let den := c * h * Γ ^ 2 * W 0 * (W 2 ^ 2 - 1)
  Matrix.of ![![1 / (csq * h), 1, 0, 0, 1 / (csq * h)],
    ![(c - Γ * sQ * W 2) * W 1 / den, 0, 1, 0, (c + Γ * sQ * W 2) * W 1 / den],
    ![-sQ / (c * h * Γ * W 0), 0, 0, 0, sQ / (c * h * Γ * W 0)],
    ![(c - Γ * sQ * W 2) * W 3 / den, 0, 0, 1, (c + Γ * sQ * W 2) * W 3 / den], ![1, 0, 0, 0, 1]]
lemma fluidPrimRightEigenvectorsY_def : fluidPrimRightEigenvectorsY = fun γ W ↦
    let csq := fluidSoundSpeedSq γ W; let c := Real.sqrt csq; let h := fluidEnthalpy γ W
    let Γ := lorentzFactor W; let sQ := Real.sqrt (fluidQy γ W)
    let den := c * h * Γ ^ 2 * W 0 * (W 2 ^ 2 - 1)
    Matrix.of ![![1 / (csq * h), 1, 0, 0, 1 / (csq * h)],
      ![(c - Γ * sQ * W 2) * W 1 / den, 0, 1, 0, (c + Γ * sQ * W 2) * W 1 / den],
      ![-sQ / (c * h * Γ * W 0), 0, 0, 0, sQ / (c * h * Γ * W 0)],
      ![(c - Γ * sQ * W 2) * W 3 / den, 0, 0, 1, (c + Γ * sQ * W 2) * W 3 / den],
      ![1, 0, 0, 0, 1]] := rfl
@[simp, grind =] lemma fluidPrimRightEigenvectorsY_apply (γ : ℝ) (W : Fin 5 → ℝ) (i j : Fin 5) :
    fluidPrimRightEigenvectorsY γ W i j =
      (let csq := fluidSoundSpeedSq γ W; let c := Real.sqrt csq; let h := fluidEnthalpy γ W
      let Γ := lorentzFactor W; let sQ := Real.sqrt (fluidQy γ W)
      let den := c * h * Γ ^ 2 * W 0 * (W 2 ^ 2 - 1)
      ![![1 / (csq * h), 1, 0, 0, 1 / (csq * h)],
        ![(c - Γ * sQ * W 2) * W 1 / den, 0, 1, 0, (c + Γ * sQ * W 2) * W 1 / den],
        ![-sQ / (c * h * Γ * W 0), 0, 0, 0, sQ / (c * h * Γ * W 0)],
        ![(c - Γ * sQ * W 2) * W 3 / den, 0, 0, 1, (c + Γ * sQ * W 2) * W 3 / den],
        ![1, 0, 0, 0, 1]] i j) := rfl

/-- Maxwell `x`-directional right eigenvector matrix `\mathbf{R}_m^x` (lines 1942–1953). -/
def maxwellRightEigenvectorsX : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of
  ![![0, -1, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, -1, 0, 0], ![0, 0, -1, 0, 1, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 1, 0]]
lemma maxwellRightEigenvectorsX_def : maxwellRightEigenvectorsX = Matrix.of
    ![![0, -1, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, -1, 0, 0], ![0, 0, -1, 0, 1, 0, 0, 0],
      ![-1, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 1, 0]] := rfl
@[simp, grind =] lemma maxwellRightEigenvectorsX_apply (i j : Fin 8) :
    maxwellRightEigenvectorsX i j =
      ![![0, -1, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, -1, 0, 0], ![0, 0, -1, 0, 1, 0, 0, 0],
        ![-1, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 1, 0, 0],
        ![1, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 1, 0]] i j := rfl

/-- Maxwell `y`-directional right eigenvector matrix `\mathbf{R}_m^y` (lines 2000–2010). -/
def maxwellRightEigenvectorsY : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of
  ![![0, 0, 0, -1, 0, 1, 0, 0], ![0, -1, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, -1, 0, 0, 0],
    ![0, 0, 1, 0, 1, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 1, 0, 0],
    ![1, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 1, 0]]
lemma maxwellRightEigenvectorsY_def : maxwellRightEigenvectorsY = Matrix.of
    ![![0, 0, 0, -1, 0, 1, 0, 0], ![0, -1, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, -1, 0, 0, 0],
      ![0, 0, 1, 0, 1, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 1, 0, 0],
      ![1, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 1, 0]] := rfl
@[simp, grind =] lemma maxwellRightEigenvectorsY_apply (i j : Fin 8) :
    maxwellRightEigenvectorsY i j =
      ![![0, 0, 0, -1, 0, 1, 0, 0], ![0, -1, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, -1, 0, 0, 0],
        ![0, 0, 1, 0, 1, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 1, 0, 0],
        ![1, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 1, 0]] i j := rfl

/-- Conservative fluid `x`-directional right eigenvector matrix `\mathbf{R}_\alpha^x`. -/
noncomputable def fluidRightEigenvectorsX (γ : ℝ) (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fluidPrimToConsMatrix γ (fluidPrimOfCons γ U) *
    fluidPrimRightEigenvectorsX γ (fluidPrimOfCons γ U)
lemma fluidRightEigenvectorsX_def : fluidRightEigenvectorsX = fun γ U ↦
    fluidPrimToConsMatrix γ (fluidPrimOfCons γ U) *
      fluidPrimRightEigenvectorsX γ (fluidPrimOfCons γ U) := rfl

/-- Conservative fluid `y`-directional right eigenvector matrix `\mathbf{R}_\alpha^y`. -/
noncomputable def fluidRightEigenvectorsY (γ : ℝ) (U : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fluidPrimToConsMatrix γ (fluidPrimOfCons γ U) *
    fluidPrimRightEigenvectorsY γ (fluidPrimOfCons γ U)
lemma fluidRightEigenvectorsY_def : fluidRightEigenvectorsY = fun γ U ↦
    fluidPrimToConsMatrix γ (fluidPrimOfCons γ U) *
      fluidPrimRightEigenvectorsY γ (fluidPrimOfCons γ U) := rfl

/-- Complete `18 × 18` plasma `x`-directional right eigenvector matrix `\mathbf{R}^x`. -/
noncomputable def plasmaRightEigenvectorsX (γi γe : ℝ) (U : Fin 18 → ℝ) :
    Matrix (Fin 18) (Fin 18) ℝ := blockDiag18 (fluidRightEigenvectorsX γi (fluidIonBlock U))
  (fluidRightEigenvectorsX γe (fluidElectronBlock U)) maxwellRightEigenvectorsX
lemma plasmaRightEigenvectorsX_def : plasmaRightEigenvectorsX = fun γi γe U ↦
    blockDiag18 (fluidRightEigenvectorsX γi (fluidIonBlock U))
      (fluidRightEigenvectorsX γe (fluidElectronBlock U)) maxwellRightEigenvectorsX := rfl
@[simp, grind =] lemma plasmaRightEigenvectorsX_apply (γi γe : ℝ) (U : Fin 18 → ℝ)
    (i j : Fin 18) :
    plasmaRightEigenvectorsX γi γe U i j =
      blockDiag18 (fluidRightEigenvectorsX γi (fluidIonBlock U))
        (fluidRightEigenvectorsX γe (fluidElectronBlock U)) maxwellRightEigenvectorsX i j := rfl

/-- Complete `18 × 18` plasma `y`-directional right eigenvector matrix `\mathbf{R}^y`. -/
noncomputable def plasmaRightEigenvectorsY (γi γe : ℝ) (U : Fin 18 → ℝ) :
    Matrix (Fin 18) (Fin 18) ℝ := blockDiag18 (fluidRightEigenvectorsY γi (fluidIonBlock U))
  (fluidRightEigenvectorsY γe (fluidElectronBlock U)) maxwellRightEigenvectorsY
lemma plasmaRightEigenvectorsY_def : plasmaRightEigenvectorsY = fun γi γe U ↦
    blockDiag18 (fluidRightEigenvectorsY γi (fluidIonBlock U))
      (fluidRightEigenvectorsY γe (fluidElectronBlock U)) maxwellRightEigenvectorsY := rfl
@[simp, grind =] lemma plasmaRightEigenvectorsY_apply (γi γe : ℝ) (U : Fin 18 → ℝ)
    (i j : Fin 18) :
    plasmaRightEigenvectorsY γi γe U i j =
      blockDiag18 (fluidRightEigenvectorsY γi (fluidIonBlock U))
        (fluidRightEigenvectorsY γe (fluidElectronBlock U)) maxwellRightEigenvectorsY i j := rfl

/-- Exact determinant of `fluidPrimRightEigenvectorsX γ W`. -/
theorem det_fluidPrimRightEigenvectorsX (γ : ℝ) (W : Fin 5 → ℝ) :
    (fluidPrimRightEigenvectorsX γ W).det = 2 * Real.sqrt (fluidQx γ W) /
      (Real.sqrt (fluidSoundSpeedSq γ W) * fluidEnthalpy γ W * lorentzFactor W * W 0) := by
  rw [fluidPrimRightEigenvectorsX_def]; dsimp only
  simp only [neg_div]; rw [Internal.det_five_cols_X]; ring

/-- Exact determinant of `fluidPrimRightEigenvectorsY γ W`. -/
theorem det_fluidPrimRightEigenvectorsY (γ : ℝ) (W : Fin 5 → ℝ) :
    (fluidPrimRightEigenvectorsY γ W).det = -(2 * Real.sqrt (fluidQy γ W) /
      (Real.sqrt (fluidSoundSpeedSq γ W) * fluidEnthalpy γ W * lorentzFactor W * W 0)) := by
  rw [fluidPrimRightEigenvectorsY_def]; dsimp only
  simp only [neg_div]; rw [Internal.det_five_cols_Y]; ring

/-- Non-singularity of `fluidPrimRightEigenvectorsX γ W` for `\gamma \in (1, 2]` and admissible
`W`. -/
theorem det_fluidPrimRightEigenvectorsX_ne_zero {γ : ℝ} {W : Fin 5 → ℝ}
    (hγ : γ ∈ Set.Ioc 1 2) (hW : AdmissibleFluidPrim W) :
    (fluidPrimRightEigenvectorsX γ W).det ≠ 0 := by
  rw [det_fluidPrimRightEigenvectorsX]
  exact div_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (fluidQx_pos hγ hW)).ne')
    (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Real.sqrt_pos.mpr (fluidSoundSpeedSq_pos hγ.1 hW)).ne'
      (fluidEnthalpy_pos hγ.1 hW).ne') (lorentzFactor_pos hW).ne') hW.rho_pos.ne')

/-- Non-singularity of `fluidPrimRightEigenvectorsY γ W` for `\gamma \in (1, 2]` and admissible
`W`. -/
theorem det_fluidPrimRightEigenvectorsY_ne_zero {γ : ℝ} {W : Fin 5 → ℝ}
    (hγ : γ ∈ Set.Ioc 1 2) (hW : AdmissibleFluidPrim W) :
    (fluidPrimRightEigenvectorsY γ W).det ≠ 0 := by
  rw [det_fluidPrimRightEigenvectorsY]
  exact neg_ne_zero.mpr (div_ne_zero
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (fluidQy_pos hγ hW)).ne')
    (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Real.sqrt_pos.mpr (fluidSoundSpeedSq_pos hγ.1 hW)).ne'
      (fluidEnthalpy_pos hγ.1 hW).ne') (lorentzFactor_pos hW).ne') hW.rho_pos.ne'))

/-- Scaled-orthogonality identity `R_m^x * ((1/2) • (R_m^x)ᵀ) = 1`. -/
theorem maxwellRightEigenvectorsX_mul_half_transpose :
    maxwellRightEigenvectorsX * ((1 / 2 : ℝ) • maxwellRightEigenvectorsXᵀ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

/-- Scaled-orthogonality identity `R_m^y * ((1/2) • (R_m^y)ᵀ) = 1`. -/
theorem maxwellRightEigenvectorsY_mul_half_transpose :
    maxwellRightEigenvectorsY * ((1 / 2 : ℝ) • maxwellRightEigenvectorsYᵀ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num

/-- Invertibility (`IsUnit det`) of `maxwellRightEigenvectorsX`. -/
theorem isUnit_det_maxwellRightEigenvectorsX : IsUnit maxwellRightEigenvectorsX.det := by
  have h := congrArg Matrix.det maxwellRightEigenvectorsX_mul_half_transpose
  rw [Matrix.det_mul, Matrix.det_one] at h; exact isUnit_iff_exists_inv.mpr ⟨_, h⟩

/-- Invertibility (`IsUnit det`) of `maxwellRightEigenvectorsY`. -/
theorem isUnit_det_maxwellRightEigenvectorsY : IsUnit maxwellRightEigenvectorsY.det := by
  have h := congrArg Matrix.det maxwellRightEigenvectorsY_mul_half_transpose
  rw [Matrix.det_mul, Matrix.det_one] at h; exact isUnit_iff_exists_inv.mpr ⟨_, h⟩

/-- Non-singularity `det ≠ 0` of `maxwellRightEigenvectorsX`. -/
theorem det_maxwellRightEigenvectorsX_ne_zero : maxwellRightEigenvectorsX.det ≠ 0 :=
  isUnit_det_maxwellRightEigenvectorsX.ne_zero
/-- Non-singularity `det ≠ 0` of `maxwellRightEigenvectorsY`. -/
theorem det_maxwellRightEigenvectorsY_ne_zero : maxwellRightEigenvectorsY.det ≠ 0 :=
  isUnit_det_maxwellRightEigenvectorsY.ne_zero

private lemma fluidQx_swapXY (γ : ℝ) (W : Fin 5 → ℝ) :
    fluidQx γ (Internal.swapXY W) = fluidQy γ W := by
  simp only [fluidQx_apply, fluidQy_apply, Internal.fluidSoundSpeedSq_swapXY, Internal.swapXY_one,
    Internal.swapXY_two, Internal.swapXY_three]

private lemma fluidEigvalsX_swapXY (γ : ℝ) (W : Fin 5 → ℝ) :
    fluidEigvalsX γ (Internal.swapXY W) = fluidEigvalsY γ W := by
  apply Internal.fin5_ext <;> simp only [fluidEigvalsX_zero, fluidEigvalsX_one, fluidEigvalsX_two,
    fluidEigvalsX_three, fluidEigvalsX_four, fluidEigvalsY_zero, fluidEigvalsY_one,
    fluidEigvalsY_two, fluidEigvalsY_three, fluidEigvalsY_four, Internal.fluidSoundSpeedSq_swapXY,
    Internal.lorentzFactor_swapXY, fluidQx_swapXY, Internal.fluidVelSq_swapXY, Internal.swapXY_one]

private lemma fluidPrimFluxCLMX_swapXY (γ : ℝ) (W dW : Fin 5 → ℝ) :
    fluidPrimFluxCLMX γ (Internal.swapXY W) (Internal.swapXY dW) =
      Internal.swapXY (fluidPrimFluxCLMY γ W dW) := by
  apply Internal.fin5_ext <;> simp only [fluidPrimFluxCLMX_zero, fluidPrimFluxCLMX_one,
    fluidPrimFluxCLMX_two, fluidPrimFluxCLMX_three, fluidPrimFluxCLMX_four, fluidPrimFluxCLMY_zero,
    fluidPrimFluxCLMY_one, fluidPrimFluxCLMY_two, fluidPrimFluxCLMY_three, fluidPrimFluxCLMY_four,
    Internal.fluidConsOfPrim_swapXY γ W, Internal.fluidPrimToConsCLM_swapXY γ W dW,
    Internal.swapXY_zero, Internal.swapXY_one, Internal.swapXY_two, Internal.swapXY_three,
    Internal.swapXY_four]

private lemma fluidPrimFluxCLMX_contact {γ : ℝ} (W r : Fin 5 → ℝ) (hr1 : r 1 = 0) (hr4 : r 4 = 0) :
    fluidPrimFluxCLMX γ W r = W 1 • fluidPrimToConsCLM γ W r := by
  apply Internal.fin5_ext <;>
    simp [hr1, hr4, fluidPrimToConsCLM_one, fluidPrimToConsCLM_four] <;> ring

private lemma fluidPrimFluxCLMX_acoustic {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {W : Fin 5 → ℝ}
    (hW : AdmissibleFluidPrim W) (s : ℝ) (hs : s ^ 2 = 1) :
    let csq := fluidSoundSpeedSq γ W; let c := Real.sqrt csq
    let h := fluidEnthalpy γ W; let Γ := lorentzFactor W; let sQ := Real.sqrt (fluidQx γ W)
    let den := c * h * Γ ^ 2 * W 0 * (W 1 ^ 2 - 1)
    let r : Fin 5 → ℝ := ![1 / (csq * h), s * sQ / (c * h * Γ * W 0),
      (c + s * Γ * sQ * W 1) * W 2 / den, (c + s * Γ * sQ * W 1) * W 3 / den, 1]
    fluidPrimFluxCLMX γ W r = (((1 - csq) * W 1 + s * (c / Γ) * sQ) /
      (1 - csq * fluidVelSq W)) • fluidPrimToConsCLM γ W r := by
  intro csq c h Γ sQ den r
  set σ := s * sQ; set lam := ((1 - csq) * W 1 + s * (c / Γ) * sQ) / (1 - csq * fluidVelSq W)
  have hcsq : 0 < csq := fluidSoundSpeedSq_pos hγ.1 hW
  have hc : 0 < c := Real.sqrt_pos.mpr hcsq; have hc2 : c ^ 2 = csq := Real.sq_sqrt hcsq.le
  have hh : 0 < h := fluidEnthalpy_pos hγ.1 hW; have hΓ : 0 < Γ := lorentzFactor_pos hW
  have hρ : 0 < W 0 := hW.rho_pos; have hvx : 1 - W 1 ^ 2 ≠ 0 := (sub_pos.mpr hW.vx_sq_lt_one).ne'
  have h1mcv2 : 1 - c ^ 2 * (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2) ≠ 0 := by
    rw [hc2, ← fluidVelSq_apply]; exact (one_sub_fluidSoundSpeedSq_mul_fluidVelSq_pos hγ hW).ne'
  have hg : Γ⁻¹ * Γ = 1 := inv_mul_cancel₀ hΓ.ne'
  have hg2 : Γ⁻¹ ^ 2 = 1 - (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2) := by
    rw [← fluidVelSq_apply, inv_pow, lorentzFactor_sq hW, inv_inv]
  have hσ2 : σ ^ 2 = 1 - W 1 ^ 2 - c ^ 2 * (W 2 ^ 2 + W 3 ^ 2) := by
    calc σ ^ 2 = s ^ 2 * sQ ^ 2 := by dsimp only [σ]; ring
      _ = 1 * fluidQx γ W := by rw [hs, Real.sq_sqrt (fluidQx_pos hγ hW).le]
      _ = 1 - W 1 ^ 2 - c ^ 2 * (W 2 ^ 2 + W 3 ^ 2) := by rw [one_mul, fluidQx_apply, hc2]
  have hρh : W 0 + fluidAdiabaticRatio γ * W 4 = W 0 * h := (rho_mul_fluidEnthalpy hρ.ne').symm
  have hr0k : 1 / (c ^ 2 * h) + fluidAdiabaticRatio γ = (1 + c ^ 2) / c ^ 2 := by
    rw [hc2]; dsimp only [csq]; rw [fluidSoundSpeedSq_eq hγ.1 hW, fluidAdiabaticRatio_apply]
    have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ.1).ne'
    have hγ0 : γ ≠ 0 := (zero_lt_one.trans hγ.1).ne'; have hp0 : W 4 ≠ 0 := hW.p_pos.ne'
    have hrh : W 0 * h = W 0 + γ / (γ - 1) * W 4 := by rw [← fluidAdiabaticRatio_apply, hρh]
    have h1 : W 0 * (γ - 1) + γ * W 4 = W 0 * h * (γ - 1) := by
      field_simp at hrh; linarith
    have hden : W 0 * (γ - 1) + γ * W 4 ≠ 0 :=
      (add_pos (mul_pos hρ (sub_pos.mpr hγ.1)) (mul_pos (zero_lt_one.trans hγ.1) hW.p_pos)).ne'
    have hfl : fluidEnthalpy γ W = h := rfl
    rw [hfl]
    calc 1 / (γ * W 4 / (W 0 * h) * h) + γ / (γ - 1)
        = (W 0 * (γ - 1) + γ ^ 2 * W 4) / (γ * W 4 * (γ - 1)) := by field
      _ = (W 0 * h * (γ - 1) + γ * W 4 * (γ - 1)) / (γ * W 4 * (γ - 1)) := by rw [← h1]; ring
      _ = (1 + γ * W 4 / (W 0 * h)) / (γ * W 4 / (W 0 * h)) := by field
  obtain ⟨_, hdU0, hdq⟩ := Internal.eig_core_vdv_dU0_dq hc.ne' hh.ne' hΓ.ne' hρ.ne' hvx hg hg2 hσ2
    hr0k
  have hlam : lam = ((1 - c ^ 2) * W 1 + c * Γ⁻¹ * σ) /
      (1 - c ^ 2 * (W 1 ^ 2 + W 2 ^ 2 + W 3 ^ 2)) := by
    dsimp only [lam, σ]; rw [hc2, ← fluidVelSq_apply]; ring
  have hrel := Internal.eig_core_relations hc.ne' hh.ne' hΓ.ne' hρ.ne' hvx h1mcv2 hg hg2 hσ2 hlam
    hdU0 hdq
  have hr0 : r 0 = 1 / (c ^ 2 * h) := by dsimp only [r]; simp [hc2]
  have hr1 : r 1 = σ / (c * h * Γ * W 0) := by
    dsimp only [r, σ]; change s * sQ / (c * h * Γ * W 0) = _; ring
  have hr2 : r 2 = (c + Γ * σ * W 1) * W 2 / (c * h * Γ ^ 2 * W 0 * (W 1 ^ 2 - 1)) := by
    dsimp only [r, σ, den]
    change (c + s * Γ * sQ * W 1) * W 2 / (c * h * Γ ^ 2 * W 0 * (W 1 ^ 2 - 1)) = _; ring
  have hr3 : r 3 = (c + Γ * σ * W 1) * W 3 / (c * h * Γ ^ 2 * W 0 * (W 1 ^ 2 - 1)) := by
    dsimp only [r, σ, den]
    change (c + s * Γ * sQ * W 1) * W 3 / (c * h * Γ ^ 2 * W 0 * (W 1 ^ 2 - 1)) = _; ring
  have hr4 : r 4 = 1 := rfl
  dsimp only [Γ, h] at hrel
  apply Internal.fin5_ext
  · simp only [fluidPrimFluxCLMX_zero, Pi.smul_apply, smul_eq_mul, fluidPrimToConsCLM_zero,
      fluidConsOfPrim_zero, hr0, hr1, hr2, hr3]; exact hrel.1
  · simp only [fluidPrimFluxCLMX_one, Pi.smul_apply, smul_eq_mul, fluidPrimToConsCLM_one,
      fluidConsOfPrim_one, hρh, hr0, hr1, hr2, hr3, hr4, mul_one]; exact hrel.2.1
  · simp only [fluidPrimFluxCLMX_two, Pi.smul_apply, smul_eq_mul, fluidPrimToConsCLM_two,
      fluidConsOfPrim_two, hρh, hr0, hr1, hr2, hr3, hr4, mul_one]; exact hrel.2.2.1
  · simp only [fluidPrimFluxCLMX_three, Pi.smul_apply, smul_eq_mul, fluidPrimToConsCLM_three,
      fluidConsOfPrim_three, hρh, hr0, hr1, hr2, hr3, hr4, mul_one]; exact hrel.2.2.2.1
  · simp only [fluidPrimFluxCLMX_four, Pi.smul_apply, smul_eq_mul, fluidPrimToConsCLM_one,
      fluidPrimToConsCLM_four, hρh, hr0, hr1, hr2, hr3, hr4, mul_one]; exact hrel.2.2.2.2

/-- Each column `k` of `fluidPrimRightEigenvectorsX γ W` satisfies
`(∂f_\alpha^x / ∂W_\alpha) col = \lambda_k^x (∂U_\alpha / ∂W_\alpha) col`. -/
theorem fluidPrimFluxJacobianX_mulVec_col {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {W : Fin 5 → ℝ}
    (hW : AdmissibleFluidPrim W) (k : Fin 5) :
    fluidPrimFluxJacobianX γ W *ᵥ (fun i ↦ fluidPrimRightEigenvectorsX γ W i k) =
      fluidEigvalsX γ W k •
        (fluidPrimToConsMatrix γ W *ᵥ (fun i ↦ fluidPrimRightEigenvectorsX γ W i k)) := by
  rw [fluidPrimFluxJacobianX_mulVec, fluidPrimToConsMatrix_mulVec]
  have hac (s : ℝ) (hs : s ^ 2 = 1) (cidx : Fin 5)
      (hcol : (fun i ↦ fluidPrimRightEigenvectorsX γ W i cidx) =
        ![1 / (fluidSoundSpeedSq γ W * fluidEnthalpy γ W), s * Real.sqrt (fluidQx γ W) /
            (Real.sqrt (fluidSoundSpeedSq γ W) * fluidEnthalpy γ W * lorentzFactor W * W 0),
          (Real.sqrt (fluidSoundSpeedSq γ W) + s * lorentzFactor W * Real.sqrt (fluidQx γ W) *
              W 1) * W 2 / (Real.sqrt (fluidSoundSpeedSq γ W) * fluidEnthalpy γ W *
              lorentzFactor W ^ 2 * W 0 * (W 1 ^ 2 - 1)),
          (Real.sqrt (fluidSoundSpeedSq γ W) + s * lorentzFactor W * Real.sqrt (fluidQx γ W) *
              W 1) * W 3 / (Real.sqrt (fluidSoundSpeedSq γ W) * fluidEnthalpy γ W *
              lorentzFactor W ^ 2 * W 0 * (W 1 ^ 2 - 1)), 1])
      (hlam : fluidEigvalsX γ W cidx = ((1 - fluidSoundSpeedSq γ W) * W 1 +
          s * (Real.sqrt (fluidSoundSpeedSq γ W) / lorentzFactor W) * Real.sqrt (fluidQx γ W)) /
          (1 - fluidSoundSpeedSq γ W * fluidVelSq W)) :
      fluidPrimFluxCLMX γ W (fun i ↦ fluidPrimRightEigenvectorsX γ W i cidx) =
        fluidEigvalsX γ W cidx •
          fluidPrimToConsCLM γ W (fun i ↦ fluidPrimRightEigenvectorsX γ W i cidx) := by
    rw [hcol, hlam]; exact fluidPrimFluxCLMX_acoustic hγ hW s hs
  fin_cases k
  · exact hac (-1) (by norm_num) 0 (by apply Internal.fin5_ext <;> simp <;> ring)
      (by simp [fluidEigvalsX_zero]; ring)
  · exact fluidPrimFluxCLMX_contact W _ (by simp) (by simp)
  · exact fluidPrimFluxCLMX_contact W _ (by simp) (by simp)
  · exact fluidPrimFluxCLMX_contact W _ (by simp) (by simp)
  · exact hac 1 (by norm_num) 4 (by apply Internal.fin5_ext <;> simp) (by simp [fluidEigvalsX_four])

private lemma fluidPrimFluxCLMY_swapXY_col {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {W : Fin 5 → ℝ}
    (hW : AdmissibleFluidPrim W) (k : Fin 5)
    (hcol : (fun i ↦ fluidPrimRightEigenvectorsY γ W i k) =
      Internal.swapXY (fun i ↦ fluidPrimRightEigenvectorsX γ (Internal.swapXY W) i k)) :
    fluidPrimFluxCLMY γ W (fun i ↦ fluidPrimRightEigenvectorsY γ W i k) =
      fluidEigvalsY γ W k •
        fluidPrimToConsCLM γ W (fun i ↦ fluidPrimRightEigenvectorsY γ W i k) := by
  have hx := fluidPrimFluxJacobianX_mulVec_col hγ (Internal.admissibleFluidPrim_swapXY.mpr hW) k
  rw [fluidPrimFluxJacobianX_mulVec, fluidPrimToConsMatrix_mulVec, fluidEigvalsX_swapXY] at hx
  have hx' := congrArg Internal.swapXY hx
  have hsmul : Internal.swapXY (fluidEigvalsY γ W k • fluidPrimToConsCLM γ (Internal.swapXY W)
        (fun i ↦ fluidPrimRightEigenvectorsX γ (Internal.swapXY W) i k)) =
      fluidEigvalsY γ W k • Internal.swapXY (fluidPrimToConsCLM γ (Internal.swapXY W)
        (fun i ↦ fluidPrimRightEigenvectorsX γ (Internal.swapXY W) i k)) := by
    apply Internal.fin5_ext <;> simp only [Pi.smul_apply, smul_eq_mul, Internal.swapXY_zero,
      Internal.swapXY_one, Internal.swapXY_two, Internal.swapXY_three, Internal.swapXY_four]
  rw [hsmul] at hx'
  have hlhs : fluidPrimFluxCLMY γ W (fun i ↦ fluidPrimRightEigenvectorsY γ W i k) =
      Internal.swapXY (fluidPrimFluxCLMX γ (Internal.swapXY W)
        (fun i ↦ fluidPrimRightEigenvectorsX γ (Internal.swapXY W) i k)) := by
    have h := fluidPrimFluxCLMX_swapXY γ W
      (Internal.swapXY (fun i ↦ fluidPrimRightEigenvectorsX γ (Internal.swapXY W) i k))
    rw [Internal.swapXY_swapXY] at h; rw [hcol, h, Internal.swapXY_swapXY]
  have hrhs : fluidPrimToConsCLM γ W (fun i ↦ fluidPrimRightEigenvectorsY γ W i k) =
      Internal.swapXY (fluidPrimToConsCLM γ (Internal.swapXY W)
        (fun i ↦ fluidPrimRightEigenvectorsX γ (Internal.swapXY W) i k)) := by
    have h := Internal.fluidPrimToConsCLM_swapXY γ W
      (Internal.swapXY (fun i ↦ fluidPrimRightEigenvectorsX γ (Internal.swapXY W) i k))
    rw [Internal.swapXY_swapXY] at h; rw [hcol, h, Internal.swapXY_swapXY]
  rw [hlhs, hrhs, hx']

private lemma fluidPrimRightEigenvectorsY_col_swapXY (γ : ℝ) (W : Fin 5 → ℝ)
    {k : Fin 5} (hk : k = 0 ∨ k = 4) :
    (fun i ↦ fluidPrimRightEigenvectorsY γ W i k) =
      Internal.swapXY (fun i ↦ fluidPrimRightEigenvectorsX γ (Internal.swapXY W) i k) := by
  rcases hk with rfl | rfl
  all_goals
    apply Internal.fin5_ext
    · simp only [fluidPrimRightEigenvectorsY_def, fluidPrimRightEigenvectorsX_def, Matrix.of_apply,
        Matrix.cons_val_zero, Internal.swapXY_zero, Internal.fluidSoundSpeedSq_swapXY,
        Internal.fluidEnthalpy_swapXY]
    · simp only [fluidPrimRightEigenvectorsY_def, fluidPrimRightEigenvectorsX_def, Matrix.of_apply,
        Internal.swapXY_one, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.tail_cons, Internal.fluidSoundSpeedSq_swapXY,
        Internal.fluidEnthalpy_swapXY, Internal.lorentzFactor_swapXY, fluidQx_swapXY,
        Internal.swapXY_zero, Internal.swapXY_two]
    · simp only [fluidPrimRightEigenvectorsY_def, fluidPrimRightEigenvectorsX_def, Matrix.of_apply,
        Internal.swapXY_two, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.tail_cons, Internal.fluidSoundSpeedSq_swapXY,
        Internal.fluidEnthalpy_swapXY, Internal.lorentzFactor_swapXY, fluidQx_swapXY,
        Internal.swapXY_zero, Internal.swapXY_one]
    · simp only [fluidPrimRightEigenvectorsY_def, fluidPrimRightEigenvectorsX_def, Matrix.of_apply,
        Internal.swapXY_three, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Internal.fluidSoundSpeedSq_swapXY, Internal.fluidEnthalpy_swapXY,
        Internal.lorentzFactor_swapXY, fluidQx_swapXY, Internal.swapXY_zero, Internal.swapXY_one]
    · simp only [fluidPrimRightEigenvectorsY_def, fluidPrimRightEigenvectorsX_def, Matrix.of_apply,
        Internal.swapXY_four, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

/-- Each column `k` of `fluidPrimRightEigenvectorsY γ W` satisfies
`(∂f_\alpha^y / ∂W_\alpha) col = \lambda_k^y (∂U_\alpha / ∂W_\alpha) col`. -/
theorem fluidPrimFluxJacobianY_mulVec_col {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {W : Fin 5 → ℝ}
    (hW : AdmissibleFluidPrim W) (k : Fin 5) :
    fluidPrimFluxJacobianY γ W *ᵥ (fun i ↦ fluidPrimRightEigenvectorsY γ W i k) =
      fluidEigvalsY γ W k •
        (fluidPrimToConsMatrix γ W *ᵥ (fun i ↦ fluidPrimRightEigenvectorsY γ W i k)) := by
  rw [fluidPrimFluxJacobianY_mulVec, fluidPrimToConsMatrix_mulVec]
  revert k; refine Internal.fin5_forall ?_ ?_ ?_ ?_ ?_
  · exact fluidPrimFluxCLMY_swapXY_col hγ hW 0
      (fluidPrimRightEigenvectorsY_col_swapXY γ W (Or.inl rfl))
  · apply Internal.fin5_ext <;> simp [fluidPrimRightEigenvectorsY_def] <;> ring
  · apply Internal.fin5_ext <;> simp [fluidPrimRightEigenvectorsY_def] <;> ring
  · apply Internal.fin5_ext <;> simp [fluidPrimRightEigenvectorsY_def] <;> ring
  · exact fluidPrimFluxCLMY_swapXY_col hγ hW 4
      (fluidPrimRightEigenvectorsY_col_swapXY γ W (Or.inr rfl))

private lemma fluidFluxJacobian_eigenvector_aux {γ : ℝ} {U : Fin 5 → ℝ}
    {J R pR pJ : Matrix (Fin 5) (Fin 5) ℝ} {ev : Fin 5 → ℝ} (k : Fin 5)
    (hR : R = fluidPrimToConsMatrix γ (fluidPrimOfCons γ U) * pR)
    (hmul : J * fluidPrimToConsMatrix γ (fluidPrimOfCons γ U) = pJ)
    (hcol : pJ *ᵥ (fun i ↦ pR i k) = ev k • (fluidPrimToConsMatrix γ (fluidPrimOfCons γ U) *ᵥ
      (fun i ↦ pR i k))) :
    J *ᵥ (fun i ↦ R i k) = ev k • (fun i ↦ R i k) := by
  have hc : (fun i ↦ R i k) =
      fluidPrimToConsMatrix γ (fluidPrimOfCons γ U) *ᵥ (fun i ↦ pR i k) := by
    ext i; rw [hR, Matrix.mul_apply]; rfl
  rw [hc, Matrix.mulVec_mulVec, hmul]; exact hcol

/-- Conservative fluid `x`-flux eigenvector property for each column `k : Fin 5` on
`admissibleFluidConsSet γ`. -/
theorem fluidFluxJacobianX_eigenvector {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) (k : Fin 5) :
    fluidFluxJacobianX γ U *ᵥ (fun i ↦ fluidRightEigenvectorsX γ U i k) =
      fluidEigvalsX γ (fluidPrimOfCons γ U) k • (fun i ↦ fluidRightEigenvectorsX γ U i k) :=
  fluidFluxJacobian_eigenvector_aux k (by rw [fluidRightEigenvectorsX_def])
    (by nth_rw 1 [← fluidConsOfPrim_fluidPrimOfCons hU]
        exact fluidFluxJacobianX_mul_fluidPrimToConsMatrix hγ
          (admissibleFluidPrim_fluidPrimOfCons hU))
    (fluidPrimFluxJacobianX_mulVec_col hγ (admissibleFluidPrim_fluidPrimOfCons hU) k)

/-- Conservative fluid `y`-flux eigenvector property for each column `k : Fin 5` on
`admissibleFluidConsSet γ`. -/
theorem fluidFluxJacobianY_eigenvector {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) (k : Fin 5) :
    fluidFluxJacobianY γ U *ᵥ (fun i ↦ fluidRightEigenvectorsY γ U i k) =
      fluidEigvalsY γ (fluidPrimOfCons γ U) k • (fun i ↦ fluidRightEigenvectorsY γ U i k) :=
  fluidFluxJacobian_eigenvector_aux k (by rw [fluidRightEigenvectorsY_def])
    (by nth_rw 1 [← fluidConsOfPrim_fluidPrimOfCons hU]
        exact fluidFluxJacobianY_mul_fluidPrimToConsMatrix hγ
          (admissibleFluidPrim_fluidPrimOfCons hU))
    (fluidPrimFluxJacobianY_mulVec_col hγ (admissibleFluidPrim_fluidPrimOfCons hU) k)

/-- Invertibility (`IsUnit det`) of `fluidRightEigenvectorsX γ U` on `admissibleFluidConsSet γ`. -/
theorem isUnit_det_fluidRightEigenvectorsX {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) : IsUnit (fluidRightEigenvectorsX γ U).det := by
  have hW := admissibleFluidPrim_fluidPrimOfCons hU
  rw [fluidRightEigenvectorsX_def, Matrix.det_mul]
  exact (isUnit_det_fluidPrimToConsMatrix hγ hW).mul
    (Ne.isUnit (det_fluidPrimRightEigenvectorsX_ne_zero hγ hW))

/-- Invertibility (`IsUnit det`) of `fluidRightEigenvectorsY γ U` on `admissibleFluidConsSet γ`. -/
theorem isUnit_det_fluidRightEigenvectorsY {γ : ℝ} (hγ : γ ∈ Set.Ioc 1 2) {U : Fin 5 → ℝ}
    (hU : U ∈ admissibleFluidConsSet γ) : IsUnit (fluidRightEigenvectorsY γ U).det := by
  have hW := admissibleFluidPrim_fluidPrimOfCons hU
  rw [fluidRightEigenvectorsY_def, Matrix.det_mul]
  exact (isUnit_det_fluidPrimToConsMatrix hγ hW).mul
    (Ne.isUnit (det_fluidPrimRightEigenvectorsY_ne_zero hγ hW))

/-- Maxwell `x`-flux eigenvector property for each column `k : Fin 8`. -/
theorem maxwellFluxJacobianX_eigenvector (χ κ : ℝ) (k : Fin 8) :
    maxwellFluxJacobianX χ κ *ᵥ (fun i ↦ maxwellRightEigenvectorsX i k) =
      maxwellEigvals χ κ k • (fun i ↦ maxwellRightEigenvectorsX i k) := by
  rw [maxwellFluxJacobianX_mulVec]; fin_cases k <;> (ext i; fin_cases i <;> simp)

/-- Maxwell `y`-flux eigenvector property for each column `k : Fin 8`. -/
theorem maxwellFluxJacobianY_eigenvector (χ κ : ℝ) (k : Fin 8) :
    maxwellFluxJacobianY χ κ *ᵥ (fun i ↦ maxwellRightEigenvectorsY i k) =
      maxwellEigvals χ κ k • (fun i ↦ maxwellRightEigenvectorsY i k) := by
  rw [maxwellFluxJacobianY_mulVec]; fin_cases k <;> (ext i; fin_cases i <;> simp)

private lemma blockDiag18_eigenvector
    {Ai Ae Ri Re : Matrix (Fin 5) (Fin 5) ℝ} {Am Rm : Matrix (Fin 8) (Fin 8) ℝ}
    {li le : Fin 5 → ℝ} {lm : Fin 8 → ℝ}
    (hi : ∀ k, Ai *ᵥ (fun i ↦ Ri i k) = li k • (fun i ↦ Ri i k))
    (he : ∀ k, Ae *ᵥ (fun i ↦ Re i k) = le k • (fun i ↦ Re i k))
    (hm : ∀ k, Am *ᵥ (fun i ↦ Rm i k) = lm k • (fun i ↦ Rm i k)) (n : Fin 18) :
    blockDiag18 Ai Ae Am *ᵥ (fun i ↦ blockDiag18 Ri Re Rm i n) =
      fin18OfBlocks li le lm n • (fun i ↦ blockDiag18 Ri Re Rm i n) := by
  rw [blockDiag18_col]; split_ifs with h1 h2
  · rw [blockDiag18_mulVec_fin18OfBlocks, Matrix.mulVec_zero, Matrix.mulVec_zero, hi ⟨n.1, h1⟩]
    simp [fin18OfBlocks_smul, fin18OfBlocks_apply, h1]
  · rw [blockDiag18_mulVec_fin18OfBlocks, Matrix.mulVec_zero, Matrix.mulVec_zero,
      he ⟨n.1 - 5, by omega⟩]
    simp [fin18OfBlocks_smul, fin18OfBlocks_apply, h1, h2]
  · rw [blockDiag18_mulVec_fin18OfBlocks, Matrix.mulVec_zero, Matrix.mulVec_zero,
      hm ⟨n.1 - 10, by omega⟩]
    simp [fin18OfBlocks_smul, fin18OfBlocks_apply, h1, h2]

/-- **Lemma 1 (`x`-direction)**: Every column `n : Fin 18` of `plasmaRightEigenvectorsX γi γe U`
is an eigenvector of `plasmaFluxJacobianX γi γe χ κ U` with eigenvalue
`plasmaEigvalsX γi γe χ κ U n` for `\gamma_i, \gamma_e \in (1, 2]` and
`U ∈ admissiblePlasmaConsSet γi γe`. -/
theorem plasmaFluxJacobianX_eigenvector {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) {U : Fin 18 → ℝ}
    (hU : U ∈ admissiblePlasmaConsSet γi γe) (n : Fin 18) :
    plasmaFluxJacobianX γi γe χ κ U *ᵥ (fun i ↦ plasmaRightEigenvectorsX γi γe U i n) =
      plasmaEigvalsX γi γe χ κ U n • (fun i ↦ plasmaRightEigenvectorsX γi γe U i n) := by
  rw [plasmaFluxJacobianX_def, plasmaRightEigenvectorsX_def, plasmaEigvalsX_def]
  exact blockDiag18_eigenvector (fluidFluxJacobianX_eigenvector hγi hU.1)
    (fluidFluxJacobianX_eigenvector hγe hU.2) (maxwellFluxJacobianX_eigenvector χ κ) n

/-- **Lemma 1 (`y`-direction)**: Every column `n : Fin 18` of `plasmaRightEigenvectorsY γi γe U`
is an eigenvector of `plasmaFluxJacobianY γi γe χ κ U` with eigenvalue
`plasmaEigvalsY γi γe χ κ U n` for `\gamma_i, \gamma_e \in (1, 2]` and
`U ∈ admissiblePlasmaConsSet γi γe`. -/
theorem plasmaFluxJacobianY_eigenvector {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) (χ κ : ℝ) {U : Fin 18 → ℝ}
    (hU : U ∈ admissiblePlasmaConsSet γi γe) (n : Fin 18) :
    plasmaFluxJacobianY γi γe χ κ U *ᵥ (fun i ↦ plasmaRightEigenvectorsY γi γe U i n) =
      plasmaEigvalsY γi γe χ κ U n • (fun i ↦ plasmaRightEigenvectorsY γi γe U i n) := by
  rw [plasmaFluxJacobianY_def, plasmaRightEigenvectorsY_def, plasmaEigvalsY_def]
  exact blockDiag18_eigenvector (fluidFluxJacobianY_eigenvector hγi hU.1)
    (fluidFluxJacobianY_eigenvector hγe hU.2) (maxwellFluxJacobianY_eigenvector χ κ) n

/-- **Lemma 1 (Completeness, `x`-direction)**: `plasmaRightEigenvectorsX γi γe U` has unit
determinant for `\gamma_i, \gamma_e \in (1, 2]` and `U ∈ admissiblePlasmaConsSet γi γe`. -/
theorem isUnit_det_plasmaRightEigenvectorsX {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : Fin 18 → ℝ} (hU : U ∈ admissiblePlasmaConsSet γi γe) :
    IsUnit (plasmaRightEigenvectorsX γi γe U).det := by
  rw [plasmaRightEigenvectorsX_def]
  exact isUnit_det_blockDiag18 (isUnit_det_fluidRightEigenvectorsX hγi hU.1)
    (isUnit_det_fluidRightEigenvectorsX hγe hU.2) isUnit_det_maxwellRightEigenvectorsX

/-- **Lemma 1 (Completeness, `y`-direction)**: `plasmaRightEigenvectorsY γi γe U` has unit
determinant for `\gamma_i, \gamma_e \in (1, 2]` and `U ∈ admissiblePlasmaConsSet γi γe`. -/
theorem isUnit_det_plasmaRightEigenvectorsY {γi γe : ℝ} (hγi : γi ∈ Set.Ioc 1 2)
    (hγe : γe ∈ Set.Ioc 1 2) {U : Fin 18 → ℝ} (hU : U ∈ admissiblePlasmaConsSet γi γe) :
    IsUnit (plasmaRightEigenvectorsY γi γe U).det := by
  rw [plasmaRightEigenvectorsY_def]
  exact isUnit_det_blockDiag18 (isUnit_det_fluidRightEigenvectorsY hγi hU.1)
    (isUnit_det_fluidRightEigenvectorsY hγe hU.2) isUnit_det_maxwellRightEigenvectorsY

end RightEigenvectors

/-! ### Appendix A: Conservative-to-primitive quartic polynomial -/
section Cons2PrimQuartic

/-- Quartic polynomial `\eqref{polynomial}` in `v = |\mathbf{v}|` for conservative-to-primitive
recovery (`main.tex` lines 1838–1849). -/
noncomputable def cons2PrimQuartic (γ D M E : ℝ) : Polynomial ℝ :=
  let denom := (γ - 1) ^ 2 * (M ^ 2 + D ^ 2); let c3 := -(2 * γ * (γ - 1) * M * E) / denom
  let c2 := (γ ^ 2 * E ^ 2 + 2 * (γ - 1) * M ^ 2 - (γ - 1) ^ 2 * D ^ 2) / denom
  let c1 := -(2 * γ * M * E) / denom; let c0 := M ^ 2 / denom
  Polynomial.X ^ 4 + Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
    Polynomial.C c1 * Polynomial.X + Polynomial.C c0
lemma cons2PrimQuartic_def : cons2PrimQuartic = fun γ D M E ↦
    let denom := (γ - 1) ^ 2 * (M ^ 2 + D ^ 2); let c3 := -(2 * γ * (γ - 1) * M * E) / denom
    let c2 := (γ ^ 2 * E ^ 2 + 2 * (γ - 1) * M ^ 2 - (γ - 1) ^ 2 * D ^ 2) / denom
    let c1 := -(2 * γ * M * E) / denom; let c0 := M ^ 2 / denom
    Polynomial.X ^ 4 + Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.C c1 * Polynomial.X + Polynomial.C c0 := rfl
@[simp, grind =] lemma cons2PrimQuartic_eval (γ D M E v : ℝ) :
    (cons2PrimQuartic γ D M E).eval v =
      v ^ 4 + (-(2 * γ * (γ - 1) * M * E) / ((γ - 1) ^ 2 * (M ^ 2 + D ^ 2))) * v ^ 3 +
        ((γ ^ 2 * E ^ 2 + 2 * (γ - 1) * M ^ 2 - (γ - 1) ^ 2 * D ^ 2) /
          ((γ - 1) ^ 2 * (M ^ 2 + D ^ 2))) * v ^ 2 +
        (-(2 * γ * M * E) / ((γ - 1) ^ 2 * (M ^ 2 + D ^ 2))) * v +
        M ^ 2 / ((γ - 1) ^ 2 * (M ^ 2 + D ^ 2)) := by
  simp only [cons2PrimQuartic_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_X_pow]

/-- On any admissible fluid state `W` with `\gamma \in (1, 2]`, `v = |\mathbf{v}|` is a root of
`cons2PrimQuartic γ (U 0) M (U 4)`. -/
theorem cons2PrimQuartic_eval_eq_zero {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) :
    let U := fluidConsOfPrim γ W; let M := Real.sqrt (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2)
    let v := Real.sqrt (fluidVelSq W)
    (cons2PrimQuartic γ (U 0) M (U 4)).eval v = 0 := by
  intro U M v; set q := W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2
  have hv_sq : v ^ 2 = fluidVelSq W := Real.sq_sqrt (fluidVelSq_nonneg W)
  have hM_eq : M = q * v := Internal.fluid_momentumNorm_eq hγ.1 hW
  have hΓ2 : (1 - v ^ 2) * lorentzFactor W ^ 2 = 1 := by
    rw [hv_sq]; exact one_sub_velSq_mul_lorentzFactor_sq hW
  have hD2 : U 0 ^ 2 * (1 - v ^ 2) = W 0 ^ 2 := by
    rw [show U 0 = W 0 * lorentzFactor W from fluidConsOfPrim_zero γ W]
    calc (W 0 * lorentzFactor W) ^ 2 * (1 - v ^ 2)
        = W 0 ^ 2 * ((1 - v ^ 2) * lorentzFactor W ^ 2) := by ring
      _ = W 0 ^ 2 := by rw [hΓ2, mul_one]
  have hrel : (γ - 1) * W 0 = γ * U 4 - q * (1 + (γ - 1) * v ^ 2) := by
    have hq_v := Internal.fluid_q_one_sub_velSq (γ := γ) hW
    rw [← hv_sq] at hq_v; change q * (1 - v ^ 2) = W 0 + fluidAdiabaticRatio γ * W 4 at hq_v
    have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ.1).ne'
    rw [fluidAdiabaticRatio_apply] at hq_v
    rw [show U 4 = q - W 4 from fluidConsOfPrim_four γ W]; field_simp at hq_v; linarith
  rw [cons2PrimQuartic_eval, hM_eq]
  exact Internal.cons2Prim_quartic_algebra (sub_pos.mpr hγ.1).ne'
    (fluidConsOfPrim_zero_pos γ hW) hD2 hrel

/-- Recovery of primitive variables `(\rho, v_x, v_y, v_z, p)` from conservative variables
`U = fluidConsOfPrim γ W` and speed `v = |\mathbf{v}|` (`main.tex` lines 1868–1872). -/
theorem cons2Prim_recovery {γ : ℝ} {W : Fin 5 → ℝ} (hγ : γ ∈ Set.Ioc 1 2)
    (hW : AdmissibleFluidPrim W) :
    let U := fluidConsOfPrim γ W; let M := Real.sqrt (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2)
    let v := Real.sqrt (fluidVelSq W)
    W 0 = U 0 / lorentzFactor W ∧
      W 4 = (γ - 1) * (U 4 - (U 1 * W 1 + U 2 * W 2 + U 3 * W 3) - W 0) ∧
      (M ≠ 0 → ∀ k : Fin 5, k = 1 ∨ k = 2 ∨ k = 3 → W k = (U k / M) * v) := by
  intro U M v
  have hΓ_ne : lorentzFactor W ≠ 0 := (lorentzFactor_pos hW).ne'
  set q := W 0 * fluidEnthalpy γ W * lorentzFactor W ^ 2
  have hq_pos : 0 < q := mul_pos (mul_pos hW.rho_pos (fluidEnthalpy_pos hγ.1 hW))
    (sq_pos_of_pos (lorentzFactor_pos hW))
  refine ⟨by dsimp only [U]; rw [fluidConsOfPrim_zero]; field_simp, ?_, ?_⟩
  · have hq1 := Internal.fluid_q_one_sub_velSq (γ := γ) hW
    change q * (1 - fluidVelSq W) = W 0 + fluidAdiabaticRatio γ * W 4 at hq1
    have hdot : U 1 * W 1 + U 2 * W 2 + U 3 * W 3 = q * fluidVelSq W := by
      dsimp only [U, q]
      rw [fluidConsOfPrim_one, fluidConsOfPrim_two, fluidConsOfPrim_three, fluidVelSq_apply]; ring
    have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ.1).ne'
    rw [show U 4 = q - W 4 from fluidConsOfPrim_four γ W, hdot]
    rw [fluidAdiabaticRatio_apply] at hq1; field_simp at hq1; linarith
  · intro hM k hk
    have hM_eq : M = q * v := Internal.fluid_momentumNorm_eq hγ.1 hW
    have hv_ne : v ≠ 0 := right_ne_zero_of_mul (hM_eq ▸ hM)
    rw [hM_eq]; rcases hk with rfl | rfl | rfl
    · rw [show U 1 = q * W 1 from fluidConsOfPrim_one γ W]; field_simp [hq_pos.ne', hv_ne]
    · rw [show U 2 = q * W 2 from fluidConsOfPrim_two γ W]; field_simp [hq_pos.ne', hv_ne]
    · rw [show U 3 = q * W 3 from fluidConsOfPrim_three γ W]; field_simp [hq_pos.ne', hv_ne]

end Cons2PrimQuartic

/-! ### Non-vacuity witnesses -/
section NonVacuity

/-- Exact `fluidQx` value `16 / 25` at `γ = 4/3` and `sampleFluidPrim`. -/
theorem fluidQx_sampleFluidPrim : fluidQx (4 / 3) sampleFluidPrim = 16 / 25 := by
  rw [fluidQx_apply, sampleFluidPrim_one, sampleFluidPrim_two, sampleFluidPrim_three]; norm_num
/-- Exact `fluidQy` value `113 / 125` at `γ = 4/3` and `sampleFluidPrim`. -/
theorem fluidQy_sampleFluidPrim : fluidQy (4 / 3) sampleFluidPrim = 113 / 125 := by
  rw [fluidQy_apply, fluidSoundSpeedSq_sampleFluidPrim, sampleFluidPrim_one, sampleFluidPrim_two,
    sampleFluidPrim_three]; norm_num
/-- Concrete non-vacuity of eigenvalue subluminality and strict ordering at `sampleFluidPrim`. -/
theorem fluidEigvalsX_sampleFluidPrim_witness :
    fluidEigvalsX (4 / 3) sampleFluidPrim 0 < fluidEigvalsX (4 / 3) sampleFluidPrim 1 ∧
      fluidEigvalsX (4 / 3) sampleFluidPrim 1 < fluidEigvalsX (4 / 3) sampleFluidPrim 4 ∧
      ∀ k, |fluidEigvalsX (4 / 3) sampleFluidPrim k| < 1 := by
  have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  exact ⟨fluidEigvalsX_zero_lt_one hγ admissibleFluidPrim_sampleFluidPrim,
    fluidEigvalsX_one_lt_four hγ admissibleFluidPrim_sampleFluidPrim,
    abs_fluidEigvalsX_lt_one hγ admissibleFluidPrim_sampleFluidPrim⟩
/-- Concrete non-vacuity of the Appendix A quartic at `γ = 4/3` and `sampleFluidPrim`. -/
theorem cons2PrimQuartic_eval_sampleFluidPrim :
    let U := fluidConsOfPrim (4 / 3) sampleFluidPrim
    let M := Real.sqrt (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2)
    (cons2PrimQuartic (4 / 3) (U 0) M (U 4)).eval (3 / 5) = 0 := by
  have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  have hv : Real.sqrt (fluidVelSq sampleFluidPrim) = 3 / 5 := by
    rw [fluidVelSq_apply, sampleFluidPrim_one, sampleFluidPrim_two, sampleFluidPrim_three,
      show (3 / 5 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  simpa only [hv] using cons2PrimQuartic_eval_eq_zero hγ admissibleFluidPrim_sampleFluidPrim
/-- Concrete non-vacuity of Lemma 1 (`x` and `y` hyperbolicity) at `samplePlasmaCons`. -/
theorem samplePlasmaCons_hyperbolic_witness (n : Fin 18) :
    (plasmaFluxJacobianX (4 / 3) (4 / 3) 1 1 samplePlasmaCons *ᵥ
        (fun i ↦ plasmaRightEigenvectorsX (4 / 3) (4 / 3) samplePlasmaCons i n) =
      plasmaEigvalsX (4 / 3) (4 / 3) 1 1 samplePlasmaCons n •
        (fun i ↦ plasmaRightEigenvectorsX (4 / 3) (4 / 3) samplePlasmaCons i n)) ∧
      IsUnit (plasmaRightEigenvectorsX (4 / 3) (4 / 3) samplePlasmaCons).det ∧
      IsUnit (plasmaRightEigenvectorsY (4 / 3) (4 / 3) samplePlasmaCons).det := by
  have hγ : (4 / 3 : ℝ) ∈ Set.Ioc 1 2 := by norm_num
  exact ⟨plasmaFluxJacobianX_eigenvector hγ hγ 1 1 samplePlasmaCons_mem_admissiblePlasmaConsSet n,
    isUnit_det_plasmaRightEigenvectorsX hγ hγ samplePlasmaCons_mem_admissiblePlasmaConsSet,
    isUnit_det_plasmaRightEigenvectorsY hγ hγ samplePlasmaCons_mem_admissiblePlasmaConsSet⟩

end NonVacuity

end Papers.arxiv_2310_09566
