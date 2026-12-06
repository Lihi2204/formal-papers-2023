module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Liflyand, A. Mirotin, "Algebras of
   Hausdorff Operators on the Real Line", arXiv:2306.14000, https://arxiv.org/abs/2306.14000,
   DOI: https://doi.org/10.1007/s10958-023-06275-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.HolomorphicCalculus
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Basic
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
public import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Matrix-Symbol Multiplication Operators and Circulant Holomorphic Calculus

For a $2 \times 2$ complex matrix-valued symbol $\Phi \colon \mathbb{R} \to M_2(\mathbb{C})$ that is
bounded and continuous (or vanishes at infinity), this module constructs the multiplication operator
$M_\Phi$ acting on $L^2(\mathbb{R}, \mathbb{C}^2)$ (`Lp (EuclideanSpace ℂ (Fin 2)) 2 volume`),
proves the exact operator-norm isometry $\|M_\Phi\| = \|\Phi\| = \sup_{s \in \mathbb{R}}
\|\Phi(s)\|_{\mathrm{op}}$, establishes the unitary Hadamard diagonalization of $2 \times 2$
circulant symbols, characterizes the spectrum
$\sigma(M_\Phi) = \overline{(\varphi_1 + \varphi_2)(\mathbb{R}) \cup (\varphi_1 -
\varphi_2)(\mathbb{R})}$,
and evaluates the Riesz–Dunford holomorphic functional calculus $F(M_\Phi) = M_{F(\Phi)}$
along with the partial-fraction Cauchy contour integral formulas for circulant symbols.

## Main declarations

* `toEuclideanCLMBCF`, `matrixMulOpBCF`,
  `matrixMulOp`, `mat2C0StarAlgEquiv`: $2 \times 2$
  matrix-symbol multiplication operators on $L^2(\mathbb{R}, \mathbb{C}^2)$ for bounded continuous
  symbols and symbols in $C_0(\mathbb{R}, M_2(\mathbb{C})) \simeq⋆_{\mathbb{C}}
  M_2(C_0(\mathbb{R}))$.
* `norm_matrixMulOpBCF`, `norm_matrixMulOp`: exact
  operator-norm isometry $\|M_\Phi\| = \|\Phi\|$.
* `circulantMat`, `circulantBCF`,
  `circulantC₀`, `hadamardMat`,
  `hadamardMat_mul_self`, `hadamardMat_conjTranspose`,
  `hadamardMat_mul_circulantMat_mul_hadamardMat`,
  `norm_circulantMat`, `resolvent_circulantMat`:
  $2 \times 2$ circulant matrices and Hadamard unitary diagonalization.
* `prodDiagOp`, `spectrum_prodDiagOp`,
  `lpTwoFinTwoEquiv`, `hadamardLpEquiv`,
  `conjStarAlgEquiv_hadamardLpEquiv_matrixMulOpBCF_circulant`:
  unitary diagonalization of circulant matrix multiplication on $L^2(\mathbb{R}, \mathbb{C}^2)$.
* `spectrum_multiplicationOperator_toLpTop`,
  `spectrum_matrixMulOpBCF_circulant`,
  `zero_mem_spectrum_matrixMulOp_circulant`:
  spectrum of bounded continuous scalar and circulant matrix multiplication operators.
* `holoCalc_eq_holomorphicCalculusOn`,
  `holoCalc_multiplicationOperator_toLpTop`,
  `holoCalc_prodDiagOp`, `holoCalc_matrixMulOpBCF_circulant`,
  `cauchyIntegral_circulant_diag`,
  `cauchyIntegral_circulant_offDiag`,
  `cauchyIntegral_circulant_offDiag_neg`:
  Riesz–Dunford holomorphic calculus evaluation and partial-fraction Cauchy contour formulas.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.14000v1`):
* Section 2 (Lemma 1, `main.tex:145-155`): `matrixMulOpBCF`, `matrixMulOp`, `mat2C0StarAlgEquiv`,
  `norm_matrixMulOpBCF`, `norm_matrixMulOp`.
* Section 3 (proof of Theorem 4 / `"Theorem 3.4"` at `main.tex:136`): `circulantMat`,
  `circulantBCF`, `circulantC₀`, `hadamardMat`,
  `hadamardMat_mul_self`, `hadamardMat_conjTranspose`,
  `hadamardMat_mul_circulantMat_mul_hadamardMat`, `norm_circulantMat`, `lpTwoFinTwoEquiv`,
  `hadamardLpEquiv`, `spectrum_multiplicationOperator_toLpTop`,
  `spectrum_matrixMulOpBCF_circulant`, `zero_mem_spectrum_matrixMulOp_circulant`,
  `holoCalc_eq_holomorphicCalculusOn`, `holoCalc_matrixMulOpBCF_circulant`,
  `cauchyIntegral_circulant_diag`, `cauchyIntegral_circulant_offDiag`.

## Formalization notes

* Statement discrepancy in `arXiv:2306.14000v1`, Section 3 (proof of Theorem 3.4, lines 273–296):
  the off-diagonal entry of $(\lambda - \Phi)^{-1}$ is written as $-\varphi_- / \Delta$ and the
  corresponding contour function $F_2(z_1, z_2)$ carries prefactor $-z_1 / (2\pi i)$. Because
  $\lambda I_2 - \Phi = \begin{pmatrix} \lambda - \varphi_+ & -\varphi_- \\ -\varphi_- &
  \lambda - \varphi_+ \end{pmatrix}$, its adjugate has off-diagonal entry $+\varphi_-$, so the
  true resolvent has $+\varphi_- / \Delta$ and the off-diagonal entry of $F(\Phi)$ is obtained
  using $+z_1 / (2\pi i)$ (`resolvent_circulantMat`, `cauchyIntegral_circulant_offDiag`). Using
  $-z_1 / (2\pi i)$ yields the negative of the true off-diagonal entry
  (`cauchyIntegral_circulant_offDiag_neg`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology TopologicalSpace TauCeti.Contour
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator
  Real ZeroAtInfty

namespace Papers.arxiv_2306_14000

/-! ## Matrix-symbol multiplication operators on `L²(ℝ, ℂ²)` -/

section MatrixMulOp
private abbrev mat2ToEucl :
    Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

private theorem continuous_mat2ToEucl : Continuous mat2ToEucl :=
  AddMonoidHomClass.continuous_of_bound mat2ToEucl 1 fun A ↦ by
    rw [Matrix.l2_opNorm_toEuclideanCLM, one_mul]

private theorem continuous_mat2ToEucl_symm : Continuous mat2ToEucl.symm :=
  AddMonoidHomClass.continuous_of_bound mat2ToEucl.symm 1 fun T ↦ by
    have hnorm : ‖mat2ToEucl.symm T‖ = ‖T‖ := by
      simpa [mat2ToEucl] using (Matrix.l2_opNorm_toEuclideanCLM (mat2ToEucl.symm T)).symm
    rw [hnorm, one_mul]

/-- Lift `Matrix.toEuclideanCLM` pointwise to bounded continuous matrix symbols on `ℝ`. -/
def toEuclideanCLMBCF :
    (ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ) ≃⋆ₐ[ℂ]
      (ℝ →ᵇ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) where
  toFun Φ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s ↦ mat2ToEucl (Φ s))
    (continuous_mat2ToEucl.comp Φ.continuous)
    ‖Φ‖ fun s ↦ by rw [Matrix.l2_opNorm_toEuclideanCLM]; exact Φ.norm_coe_le_norm s
  invFun Ψ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s ↦ mat2ToEucl.symm (Ψ s))
    (continuous_mat2ToEucl_symm.comp Ψ.continuous)
    ‖Ψ‖ fun s ↦ by
      have hnorm : ‖mat2ToEucl.symm (Ψ s)‖ = ‖Ψ s‖ := by
        simpa [mat2ToEucl] using (Matrix.l2_opNorm_toEuclideanCLM (mat2ToEucl.symm (Ψ s))).symm
      rw [hnorm]; exact Ψ.norm_coe_le_norm s
  left_inv Φ := by ext s; simp
  right_inv Ψ := by ext s; simp
  map_mul' Φ Ψ := by ext s; simp [map_mul]
  map_add' Φ Ψ := by ext s; simp
  map_smul' c Φ := by ext s; simp
  map_star' Φ := by ext s; simp [map_star]

@[simp] theorem toEuclideanCLMBCF_apply (Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) :
    toEuclideanCLMBCF Φ s = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Φ s) := by
  rw [toEuclideanCLMBCF]; rfl

@[simp] theorem toEuclideanCLMBCF_symm_apply
    (Ψ : ℝ →ᵇ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) (s : ℝ) :
    toEuclideanCLMBCF.symm Ψ s = (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm (Ψ s) := by
  rw [toEuclideanCLMBCF]; rfl

@[simp] theorem norm_toEuclideanCLMBCF (Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ) :
    ‖toEuclideanCLMBCF Φ‖ = ‖Φ‖ := by
  refine le_antisymm ?_ ?_
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg Φ)).2 fun s ↦ ?_
    rw [toEuclideanCLMBCF_apply, Matrix.l2_opNorm_toEuclideanCLM]
    exact Φ.norm_coe_le_norm s
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun s ↦ ?_
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ← toEuclideanCLMBCF_apply]
    exact (toEuclideanCLMBCF Φ).norm_coe_le_norm s

/-- Multiplication operator `M_Φ` on `L²(ℝ, ℂ²)` associated to a bounded continuous matrix symbol
`Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ`, as a unital `ℂ`-star-algebra homomorphism. -/
def matrixMulOpBCF :
    (ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ) →⋆ₐ[ℂ]
      (Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ) →L[ℂ]
        Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ)) :=
  (BoundedContinuousFunction.mulL2StarAlgHom (volume : Measure ℝ)).comp
    toEuclideanCLMBCF.toStarAlgHom

/-- Pointwise a.e. action of `matrixMulOpBCF`. -/
theorem coeFn_matrixMulOpBCF (Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ)
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ)) :
    matrixMulOpBCF Φ f =ᵐ[volume] fun s ↦
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Φ s) (f s) := by
  rw [matrixMulOpBCF, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
    BoundedContinuousFunction.mulL2StarAlgHom_apply]
  filter_upwards [(toEuclideanCLMBCF Φ).coeFn_mulLp ENNReal.ofNat_ne_top f] with s hs
  rw [hs, toEuclideanCLMBCF_apply]

/-- A class in `L²(ℝ, ℂ²)` equals `matrixMulOpBCF Φ f` iff it agrees with `s ↦ Φ s (f s)` a.e. -/
theorem matrixMulOpBCF_eq_iff {Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ}
    {f g : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ)} :
    matrixMulOpBCF Φ f = g ↔
      (fun s ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Φ s) (f s)) =ᵐ[volume] g := by
  rw [matrixMulOpBCF, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
    BoundedContinuousFunction.mulL2StarAlgHom_apply, BoundedContinuousFunction.mulLp_eq_iff]
  simp only [toEuclideanCLMBCF_apply]

private def toBCFNonUnitalStarAlgHom {α A : Type*} [TopologicalSpace α]
    [NonUnitalNormedRing A] [StarRing A] [NormedStarGroup A] [NormedSpace ℂ A]
    [IsTopologicalRing A] [ContinuousStar A] :
    C₀(α, A) →⋆ₙₐ[ℂ] (α →ᵇ A) where
  toFun := ZeroAtInftyContinuousMap.toBCF
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Multiplication operator `M_Φ` on `L²(ℝ, ℂ²)` associated to a matrix symbol
`Φ : C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ)` vanishing at infinity, as a non-unital `ℂ`-star-algebra
homomorphism. -/
def matrixMulOp :
    C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) →⋆ₙₐ[ℂ]
      (Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ) →L[ℂ]
        Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ)) :=
  matrixMulOpBCF.toNonUnitalStarAlgHom.comp toBCFNonUnitalStarAlgHom

/-- Compatibility between `matrixMulOp` and `matrixMulOpBCF`. -/
theorem matrixMulOp_eq_matrixMulOpBCF (Φ : C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) :
    matrixMulOp Φ = matrixMulOpBCF Φ.toBCF := by
  rw [matrixMulOp]; rfl

/-- Pointwise a.e. action of `matrixMulOp`. -/
theorem coeFn_matrixMulOp (Φ : C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ)) :
    matrixMulOp Φ f =ᵐ[volume] fun s ↦
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Φ s) (f s) := by
  rw [matrixMulOp_eq_matrixMulOpBCF]
  exact coeFn_matrixMulOpBCF Φ.toBCF f

private def mat2EntryLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def piToMat2LM : (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun M := Matrix.of M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem matrix_continuous_iff {α : Type*} [TopologicalSpace α]
    (f : α → Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous f ↔ ∀ i j : Fin 2, Continuous (fun s ↦ f s i j) := by
  refine ⟨fun hf i j ↦ (mat2EntryLM i j).continuous_of_finiteDimensional.comp hf, fun h ↦ ?_⟩
  exact piToMat2LM.continuous_of_finiteDimensional.comp
    (continuous_pi fun i ↦ continuous_pi fun j ↦ h i j)

private theorem matrix_tendsto_zero_iff {α : Type*} {l : Filter α}
    (f : α → Matrix (Fin 2) (Fin 2) ℂ) :
    Tendsto f l (𝓝 0) ↔ ∀ i j : Fin 2, Tendsto (fun s ↦ f s i j) l (𝓝 0) := by
  refine ⟨fun hf i j ↦ ?_, fun h ↦ ?_⟩
  · change Tendsto (fun s ↦ mat2EntryLM i j (f s)) l (𝓝 (mat2EntryLM i j 0))
    exact (mat2EntryLM i j).continuous_of_finiteDimensional.continuousAt.tendsto.comp hf
  · change Tendsto (fun s ↦ piToMat2LM (fun i j ↦ f s i j)) l (𝓝 (piToMat2LM 0))
    exact piToMat2LM.continuous_of_finiteDimensional.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j)

/-- Identification `C₀(ℝ, M_2(ℂ)) ≃⋆ₐ[ℂ] M_2(C₀(ℝ, ℂ))`. -/
def mat2C0StarAlgEquiv :
    C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) C₀(ℝ, ℂ) where
  toFun Φ := Matrix.of fun i j ↦
    { toFun := fun s ↦ Φ s i j
      continuous_toFun := (matrix_continuous_iff Φ).mp Φ.continuous i j
      zero_at_infty' := (matrix_tendsto_zero_iff Φ).mp (zero_at_infty Φ) i j }
  invFun M :=
    { toFun := fun s ↦ Matrix.of fun i j ↦ M i j s
      continuous_toFun := (matrix_continuous_iff _).mpr fun i j ↦ (M i j).continuous
      zero_at_infty' := (matrix_tendsto_zero_iff _).mpr fun i j ↦ zero_at_infty (M i j) }
  left_inv Φ := by ext s i j; rfl
  right_inv M := by ext i j s; rfl
  map_mul' Φ Ψ := by ext i j s; simp [Matrix.mul_apply]
  map_add' Φ Ψ := by ext i j s; rfl
  map_smul' c Φ := by ext i j s; rfl
  map_star' Φ := by ext i j s; simp [Matrix.star_apply]

@[simp] theorem mat2C0StarAlgEquiv_apply (Φ : C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
    (i j : Fin 2) (s : ℝ) : mat2C0StarAlgEquiv Φ i j s = Φ s i j := by
  rw [mat2C0StarAlgEquiv]; rfl

@[simp] theorem mat2C0StarAlgEquiv_symm_apply (M : Matrix (Fin 2) (Fin 2) C₀(ℝ, ℂ))
    (s : ℝ) (i j : Fin 2) : mat2C0StarAlgEquiv.symm M s i j = M i j s := by
  rw [mat2C0StarAlgEquiv]; rfl
end MatrixMulOp

/-! ## Exact operator norm isometry -/

section NormIsometry
private theorem volume_real_Ioo_pos {s₀ δ : ℝ} (hδ : 0 < δ) :
    0 < volume.real (Set.Ioo (s₀ - δ) (s₀ + δ)) := by
  rw [measureReal_def, Real.volume_Ioo]
  have hlen : 0 < s₀ + δ - (s₀ - δ) := by linarith
  rw [ENNReal.toReal_ofReal hlen.le]
  exact hlen

private theorem dist_lt_of_mem_Ioo {s₀ δ s : ℝ} (hs : s ∈ Set.Ioo (s₀ - δ) (s₀ + δ)) :
    dist s s₀ < δ := by
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Upper bound `‖matrixMulOpBCF Φ‖ ≤ ‖Φ‖`. -/
theorem norm_matrixMulOpBCF_le (Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ) :
    ‖matrixMulOpBCF Φ‖ ≤ ‖Φ‖ := by
  rw [matrixMulOpBCF, StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
    BoundedContinuousFunction.mulL2StarAlgHom_apply, ← norm_toEuclideanCLMBCF Φ]
  exact (toEuclideanCLMBCF Φ).norm_mulLp_le (μ := volume) (p := 2)

/-- **Exact operator-norm isometry for bounded continuous matrix symbols**:
`‖matrixMulOpBCF Φ‖ = ‖Φ‖ = sup_{s ∈ ℝ} ‖Φ(s)‖_op`. -/
theorem norm_matrixMulOpBCF (Φ : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ) :
    ‖matrixMulOpBCF Φ‖ = ‖Φ‖ := by
  refine le_antisymm (norm_matrixMulOpBCF_le Φ) ?_
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun s₀ ↦ ?_
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont : ContinuousAt (fun s ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Φ s) v) s₀ :=
    ((continuous_mat2ToEucl.comp Φ.continuous).clm_apply continuous_const).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let I : Set ℝ := Set.Ioo (s₀ - δ) (s₀ + δ)
  have hI_meas : MeasurableSet I := measurableSet_Ioo
  have hI_ne_top : volume I ≠ ∞ := measure_Ioo_lt_top.ne
  let c : ℝ := volume.real I ^ (1 / (2 : ℝ≥0∞).toReal)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (volume_real_Ioo_pos hδ_pos) _
  let f := indicatorConstLp 2 hI_meas hI_ne_top v
  let g := indicatorConstLp 2 hI_meas hI_ne_top
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Φ s₀) v)
  let eLp := indicatorConstLp 2 hI_meas hI_ne_top ε
  have hf_norm : ‖f‖ = c * ‖v‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, mul_comm]
  have hg_norm : ‖g‖ = c * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Φ s₀) v‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, mul_comm]
  have he_norm : ‖eLp‖ = c * ε := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Real.norm_of_nonneg hε.le, mul_comm]
  have hdiff_ae : ∀ᵐ s ∂volume, ‖(g - matrixMulOpBCF Φ f) s‖ ≤ ‖eLp s‖ := by
    filter_upwards [Lp.coeFn_sub g (matrixMulOpBCF Φ f),
      indicatorConstLp_coeFn (p := 2) (hs := hI_meas) (hμs := hI_ne_top)
        (c := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Φ s₀) v),
      coeFn_matrixMulOpBCF Φ f,
      indicatorConstLp_coeFn (p := 2) (hs := hI_meas) (hμs := hI_ne_top) (c := v),
      indicatorConstLp_coeFn (p := 2) (hs := hI_meas) (hμs := hI_ne_top) (c := ε)]
      with s hsub hg_s hmul hf_s he_s
    rw [hsub, Pi.sub_apply, hg_s, hmul, hf_s, he_s]
    by_cases hs : s ∈ I
    · have hbound := (hδ (dist_lt_of_mem_Ioo hs)).le
      rw [dist_eq_norm, norm_sub_rev] at hbound
      simpa only [Set.indicator_of_mem hs, Real.norm_of_nonneg hε.le] using hbound
    · simp [Set.indicator_of_notMem hs]
  have hmul_le : c * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Φ s₀) v‖ ≤
      c * (‖matrixMulOpBCF Φ‖ * ‖v‖ + ε) := calc
    c * ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Φ s₀) v‖ = ‖g‖ := hg_norm.symm
    _ ≤ ‖matrixMulOpBCF Φ f‖ + ‖g - matrixMulOpBCF Φ f‖ := by
        simpa [sub_add_cancel] using norm_add_le (matrixMulOpBCF Φ f) (g - matrixMulOpBCF Φ f)
    _ ≤ ‖matrixMulOpBCF Φ‖ * ‖f‖ + c * ε :=
        add_le_add ((matrixMulOpBCF Φ).le_opNorm f)
          ((Lp.norm_le_norm_of_ae_le hdiff_ae).trans_eq he_norm)
    _ = c * (‖matrixMulOpBCF Φ‖ * ‖v‖ + ε) := by rw [hf_norm]; ring
  exact le_of_mul_le_mul_left hmul_le hc_pos

/-- **Exact operator-norm isometry for `C₀` matrix symbols**:
`‖matrixMulOp Φ‖ = ‖Φ‖ = sup_{s ∈ ℝ} ‖Φ(s)‖_op`. -/
theorem norm_matrixMulOp (Φ : C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) :
    ‖matrixMulOp Φ‖ = ‖Φ‖ := by
  rw [matrixMulOp_eq_matrixMulOpBCF, norm_matrixMulOpBCF,
    ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
end NormIsometry

/-! ## Circulant `2 × 2` matrices and Hadamard unitary diagonalization -/

section CirculantHadamard
/-- The `2 × 2` complex circulant matrix `[[a, b], [b, a]]`. -/
def circulantMat (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then a else b

@[simp] theorem circulantMat_apply (a b : ℂ) (i j : Fin 2) :
    circulantMat a b i j = if i = j then a else b := by rw [circulantMat]; rfl

@[simp] theorem circulantMat_zero : circulantMat 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem circulantMat_one : circulantMat 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem circulantMat_add (a₁ b₁ a₂ b₂ : ℂ) :
    circulantMat a₁ b₁ + circulantMat a₂ b₂ = circulantMat (a₁ + a₂) (b₁ + b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem circulantMat_sub (a₁ b₁ a₂ b₂ : ℂ) :
    circulantMat a₁ b₁ - circulantMat a₂ b₂ = circulantMat (a₁ - a₂) (b₁ - b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem circulantMat_smul (c a b : ℂ) :
    c • circulantMat a b = circulantMat (c * a) (c * b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem circulantMat_mul (a₁ b₁ a₂ b₂ : ℂ) :
    circulantMat a₁ b₁ * circulantMat a₂ b₂ =
      circulantMat (a₁ * a₂ + b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm, mul_comm]

@[simp] theorem circulantMat_star (a b : ℂ) :
    star (circulantMat a b) = circulantMat (star a) (star b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

/-- The `2 × 2` unitary Hadamard matrix `2⁻¹/² [[1, 1], [1, -1]]`. -/
def hadamardMat : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, hsq]

private theorem inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, inv_sqrt_two_mul_self]

/-- The Hadamard matrix squares to the identity: `hadamardMat * hadamardMat = 1`. -/
theorem hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  ext i j
  rw [hadamardMat]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt_two_mul_self]
  norm_num

/-- The Hadamard matrix is Hermitian: `hadamardMatᴴ = hadamardMat`. -/
theorem hadamardMat_conjTranspose : hadamardMatᴴ = hadamardMat := by
  ext i j; rw [hadamardMat]; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- Conjugation by `hadamardMat` diagonalizes every `2 × 2` circulant matrix with eigenvalues
`a + b` and `a - b`. -/
theorem hadamardMat_mul_circulantMat_mul_hadamardMat (a b : ℂ) :
    hadamardMat * circulantMat a b * hadamardMat =
      Matrix.diagonal (Fin.cases (motive := fun _ ↦ ℂ) (a + b) (fun _ ↦ a - b)) := by
  ext i j
  rw [hadamardMat]
  fin_cases i <;> fin_cases j
  · suffices h : ((Real.sqrt 2 : ℂ)⁻¹ * a + (Real.sqrt 2 : ℂ)⁻¹ * b) * (Real.sqrt 2 : ℂ)⁻¹ +
        ((Real.sqrt 2 : ℂ)⁻¹ * b + (Real.sqrt 2 : ℂ)⁻¹ * a) * (Real.sqrt 2 : ℂ)⁻¹ = a + b by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    ring_nf; rw [inv_sqrt_two_sq]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · suffices h : ((Real.sqrt 2 : ℂ)⁻¹ * a + -((Real.sqrt 2 : ℂ)⁻¹ * b)) * (Real.sqrt 2 : ℂ)⁻¹ +
        -(((Real.sqrt 2 : ℂ)⁻¹ * b + -((Real.sqrt 2 : ℂ)⁻¹ * a)) * (Real.sqrt 2 : ℂ)⁻¹) =
        a - b by
      change _ = a - b
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h
    ring_nf; rw [inv_sqrt_two_sq]; ring

private theorem norm_hadamardMat : ‖hadamardMat‖ = 1 := by
  have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
    rw [← Matrix.diagonal_one (n := Fin 2) (α := ℂ), Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp) ?_
    simp
  have hsq : ‖hadamardMat‖ * ‖hadamardMat‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hadamardMat_conjTranspose,
      hadamardMat_mul_self, h1]
  nlinarith [norm_nonneg hadamardMat]

private theorem norm_conj_hadamardMat (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖hadamardMat * A * hadamardMat‖ = ‖A‖ := by
  have hbound (B : Matrix (Fin 2) (Fin 2) ℂ) : ‖hadamardMat * B * hadamardMat‖ ≤ ‖B‖ := by
    calc ‖hadamardMat * B * hadamardMat‖
        ≤ ‖hadamardMat * B‖ * ‖hadamardMat‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖hadamardMat‖ * ‖B‖) * ‖hadamardMat‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖B‖ := by rw [norm_hadamardMat, one_mul, mul_one]
  refine le_antisymm (hbound A) ?_
  have hA : A = hadamardMat * (hadamardMat * A * hadamardMat) * hadamardMat := by
    calc A = (hadamardMat * hadamardMat) * A * (hadamardMat * hadamardMat) := by
          rw [hadamardMat_mul_self, one_mul, mul_one]
      _ = hadamardMat * (hadamardMat * A * hadamardMat) * hadamardMat := by
          simp only [Matrix.mul_assoc]
  conv_lhs => rw [hA]
  exact hbound _

/-- Exact `L²`-operator norm of a `2 × 2` complex circulant matrix:
`‖circulantMat a b‖ = max ‖a + b‖ ‖a - b‖`. -/
theorem norm_circulantMat (a b : ℂ) :
    ‖circulantMat a b‖ = max ‖a + b‖ ‖a - b‖ := by
  rw [← norm_conj_hadamardMat, hadamardMat_mul_circulantMat_mul_hadamardMat,
    Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · let v : Fin 2 → ℂ := Fin.cases (motive := fun _ ↦ ℂ) (a + b) (fun _ ↦ a - b)
    have h0 : ‖a + b‖ ≤ ‖v‖ := by simpa [v] using norm_le_pi_norm v 0
    have h1 : ‖a - b‖ ≤ ‖v‖ := by
      have hv := norm_le_pi_norm v 1
      dsimp only [v] at hv
      rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ] at hv
      exact hv
    exact max_le h0 h1

/-- Explicit resolvent formula for `circulantMat a b`: when `(lam - a) ^ 2 - b ^ 2 ≠ 0`,
`(lam • 1 - circulantMat a b)⁻¹ = ((lam - a) ^ 2 - b ^ 2)⁻¹ • circulantMat (lam - a) b`
(with `+b`, rather than `-b`, on the off-diagonal). -/
theorem resolvent_circulantMat {lam a b : ℂ} (hdet : (lam - a) ^ 2 - b ^ 2 ≠ 0) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - circulantMat a b) *
      (((lam - a) ^ 2 - b ^ 2)⁻¹ • circulantMat (lam - a) b) = 1 := by
  rw [← circulantMat_one, circulantMat_smul, mul_one, mul_zero, circulantMat_sub,
    mul_smul_comm, circulantMat_mul, zero_sub]
  have h1 : (lam - a) * (lam - a) + -b * b = (lam - a) ^ 2 - b ^ 2 := by ring
  have h2 : (lam - a) * b + -b * (lam - a) = 0 := by ring
  rw [h1, h2, circulantMat_smul, inv_mul_cancel₀ hdet, mul_zero, circulantMat_one]

/-- A `2 × 2` circulant symbol in `ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ`. -/
def circulantBCF (φ₁ φ₂ : ℝ →ᵇ ℂ) : ℝ →ᵇ Matrix (Fin 2) (Fin 2) ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s ↦ circulantMat (φ₁ s) (φ₂ s))
    ((matrix_continuous_iff _).mpr fun i j ↦ by
      by_cases hij : i = j <;> simp only [circulantMat_apply, hij, ↓reduceIte]
      · exact φ₁.continuous
      · exact φ₂.continuous)
    (‖φ₁‖ + ‖φ₂‖) fun s ↦ by
      rw [norm_circulantMat]
      exact max_le
        ((norm_add_le _ _).trans (add_le_add (φ₁.norm_coe_le_norm s) (φ₂.norm_coe_le_norm s)))
        ((norm_sub_le _ _).trans (add_le_add (φ₁.norm_coe_le_norm s) (φ₂.norm_coe_le_norm s)))

@[simp] theorem circulantBCF_apply (φ₁ φ₂ : ℝ →ᵇ ℂ) (s : ℝ) :
    circulantBCF φ₁ φ₂ s = circulantMat (φ₁ s) (φ₂ s) := by rw [circulantBCF]; rfl

/-- A `2 × 2` circulant symbol in `C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ)`. -/
def circulantC₀ (φ₁ φ₂ : C₀(ℝ, ℂ)) : C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) where
  toFun s := circulantMat (φ₁ s) (φ₂ s)
  continuous_toFun := (matrix_continuous_iff _).mpr fun i j ↦ by
    by_cases hij : i = j <;> simp only [circulantMat_apply, hij, ↓reduceIte]
    · exact φ₁.continuous
    · exact φ₂.continuous
  zero_at_infty' := (matrix_tendsto_zero_iff _).mpr fun i j ↦ by
    by_cases hij : i = j <;> simp only [circulantMat_apply, hij, ↓reduceIte]
    · exact zero_at_infty φ₁
    · exact zero_at_infty φ₂

@[simp] theorem circulantC₀_apply (φ₁ φ₂ : C₀(ℝ, ℂ)) (s : ℝ) :
    circulantC₀ φ₁ φ₂ s = circulantMat (φ₁ s) (φ₂ s) := by rw [circulantC₀]; rfl

@[simp] theorem circulantC₀_toBCF (φ₁ φ₂ : C₀(ℝ, ℂ)) :
    (circulantC₀ φ₁ φ₂).toBCF = circulantBCF φ₁.toBCF φ₂.toBCF := by ext s i j; simp

/-! ### Block-diagonal operators on `WithLp 2 (E × F)` and `L²` unitary conjugation -/

section ProdDiagOp
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] in
private lemma withLp_prod_ext {p q : WithLp 2 (E × F)}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  (WithLp.equiv 2 (E × F)).injective (Prod.ext h1 h2)

/-- Block-diagonal operator `(x, y) ↦ (T₁ x, T₂ y)` on `WithLp 2 (E × F)`. -/
def prodDiagOp (T₁ : E →L[ℂ] E) (T₂ : F →L[ℂ] F) :
    WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap ∘L
    (T₁.prodMap T₂) ∘L (WithLp.prodContinuousLinearEquiv 2 ℂ E F).toContinuousLinearMap

theorem prodDiagOp_apply (T₁ : E →L[ℂ] E) (T₂ : F →L[ℂ] F) (x : E) (y : F) :
    prodDiagOp T₁ T₂ (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (T₁ x, T₂ y) := by
  rw [prodDiagOp]; rfl

@[simp] theorem prodDiagOp_apply_ofLp (T₁ : E →L[ℂ] E) (T₂ : F →L[ℂ] F)
    (p : WithLp 2 (E × F)) :
    prodDiagOp T₁ T₂ p = WithLp.toLp 2 (T₁ p.fst, T₂ p.snd) := by rw [prodDiagOp]; rfl

@[simp] theorem prodDiagOp_one : prodDiagOp (1 : E →L[ℂ] E) (1 : F →L[ℂ] F) = 1 := by
  ext p; refine withLp_prod_ext ?_ ?_ <;> simp [prodDiagOp_apply_ofLp]

@[simp] theorem prodDiagOp_zero : prodDiagOp (0 : E →L[ℂ] E) (0 : F →L[ℂ] F) = 0 := by
  ext p; refine withLp_prod_ext ?_ ?_ <;> simp [prodDiagOp_apply_ofLp]

@[simp] theorem prodDiagOp_add (T₁ S₁ : E →L[ℂ] E) (T₂ S₂ : F →L[ℂ] F) :
    prodDiagOp (T₁ + S₁) (T₂ + S₂) = prodDiagOp T₁ T₂ + prodDiagOp S₁ S₂ := by
  ext p; refine withLp_prod_ext ?_ ?_ <;> simp [prodDiagOp_apply_ofLp]

@[simp] theorem prodDiagOp_sub (T₁ S₁ : E →L[ℂ] E) (T₂ S₂ : F →L[ℂ] F) :
    prodDiagOp (T₁ - S₁) (T₂ - S₂) = prodDiagOp T₁ T₂ - prodDiagOp S₁ S₂ := by
  ext p; refine withLp_prod_ext ?_ ?_ <;> simp [prodDiagOp_apply_ofLp]

@[simp] theorem prodDiagOp_smul (c : ℂ) (T₁ : E →L[ℂ] E) (T₂ : F →L[ℂ] F) :
    prodDiagOp (c • T₁) (c • T₂) = c • prodDiagOp T₁ T₂ := by
  ext p; refine withLp_prod_ext ?_ ?_ <;> simp [prodDiagOp_apply_ofLp]

@[simp] theorem prodDiagOp_mul (T₁ S₁ : E →L[ℂ] E) (T₂ S₂ : F →L[ℂ] F) :
    prodDiagOp (T₁ * S₁) (T₂ * S₂) = prodDiagOp T₁ T₂ * prodDiagOp S₁ S₂ := by
  ext p; refine withLp_prod_ext ?_ ?_ <;> simp [prodDiagOp_apply_ofLp]

/-- Norm bound `‖prodDiagOp T₁ T₂‖ ≤ ‖(T₁, T₂)‖`. -/
theorem norm_prodDiagOp_le (T₁ : E →L[ℂ] E) (T₂ : F →L[ℂ] F) :
    ‖prodDiagOp T₁ T₂‖ ≤ ‖(T₁, T₂)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p ↦ ?_
  have hsq : ‖prodDiagOp T₁ T₂ p‖ ^ 2 ≤ (‖(T₁, T₂)‖ * ‖p‖) ^ 2 := by
    rw [prodDiagOp_apply_ofLp, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    have h1 : ‖T₁ p.fst‖ ^ 2 ≤ ‖(T₁, T₂)‖ ^ 2 * ‖p.fst‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((T₁.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_fst_le (T₁, T₂)) (norm_nonneg _))) 2
    have h2 : ‖T₂ p.snd‖ ^ 2 ≤ ‖(T₁, T₂)‖ ^ 2 * ‖p.snd‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((T₂.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_snd_le (T₁, T₂)) (norm_nonneg _))) 2
    change ‖T₁ p.fst‖ ^ 2 + ‖T₂ p.snd‖ ^ 2 ≤ ‖(T₁, T₂)‖ ^ 2 * (‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2)
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Bundled continuous linear map `(T₁, T₂) ↦ prodDiagOp T₁ T₂`. -/
def prodDiagOpCLM :
    ((E →L[ℂ] E) × (F →L[ℂ] F)) →L[ℂ] (WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) :=
  let L : ((E →L[ℂ] E) × (F →L[ℂ] F)) →ₗ[ℂ]
      (WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) :=
    { toFun p := prodDiagOp p.1 p.2
      map_add' p q := prodDiagOp_add p.1 q.1 p.2 q.2
      map_smul' c p := prodDiagOp_smul c p.1 p.2 }
  LinearMap.mkContinuous L 1 fun p ↦ (one_mul ‖p‖).symm ▸ norm_prodDiagOp_le p.1 p.2

@[simp]
theorem prodDiagOpCLM_apply (p : (E →L[ℂ] E) × (F →L[ℂ] F)) :
    prodDiagOpCLM p = prodDiagOp p.1 p.2 := by
  rw [prodDiagOpCLM]; rfl

private theorem isUnit_fst_of_isUnit_prodDiagOp {A₁ : E →L[ℂ] E} {A₂ : F →L[ℂ] F}
    (h : IsUnit (prodDiagOp A₁ A₂)) : IsUnit A₁ := by
  obtain ⟨u, hu⟩ := h
  let ι₁ := (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℂ E F
  let π₁ := WithLp.fstL 2 ℂ E F
  refine ⟨⟨A₁, π₁ ∘L u.inv ∘L ι₁, ?_, ?_⟩, rfl⟩
  · ext x
    have h0 : prodDiagOp A₁ A₂ (u.inv (ι₁ x)) = ι₁ x := by
      simpa [hu] using DFunLike.congr_fun u.val_inv (ι₁ x)
    simpa [π₁, ι₁, prodDiagOp_apply_ofLp] using
      congrArg (fun p : WithLp 2 (E × F) ↦ p.fst) h0
  · ext x
    have hι : prodDiagOp A₁ A₂ (ι₁ x) = ι₁ (A₁ x) :=
      withLp_prod_ext (by simp [ι₁, prodDiagOp_apply_ofLp]) (by simp [ι₁, prodDiagOp_apply_ofLp])
    have h0 : u.inv (prodDiagOp A₁ A₂ (ι₁ x)) = ι₁ x := by
      simpa [hu] using DFunLike.congr_fun u.inv_val (ι₁ x)
    rw [hι] at h0
    simpa [π₁, ι₁] using congrArg (fun p : WithLp 2 (E × F) ↦ p.fst) h0

private theorem isUnit_snd_of_isUnit_prodDiagOp {A₁ : E →L[ℂ] E} {A₂ : F →L[ℂ] F}
    (h : IsUnit (prodDiagOp A₁ A₂)) : IsUnit A₂ := by
  obtain ⟨u, hu⟩ := h
  let ι₂ := (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℂ E F
  let π₂ := WithLp.sndL 2 ℂ E F
  refine ⟨⟨A₂, π₂ ∘L u.inv ∘L ι₂, ?_, ?_⟩, rfl⟩
  · ext y
    have h0 : prodDiagOp A₁ A₂ (u.inv (ι₂ y)) = ι₂ y := by
      simpa [hu] using DFunLike.congr_fun u.val_inv (ι₂ y)
    simpa [π₂, ι₂, prodDiagOp_apply_ofLp] using
      congrArg (fun p : WithLp 2 (E × F) ↦ p.snd) h0
  · ext y
    have hι : prodDiagOp A₁ A₂ (ι₂ y) = ι₂ (A₂ y) :=
      withLp_prod_ext (by simp [ι₂, prodDiagOp_apply_ofLp]) (by simp [ι₂, prodDiagOp_apply_ofLp])
    have h0 : u.inv (prodDiagOp A₁ A₂ (ι₂ y)) = ι₂ y := by
      simpa [hu] using DFunLike.congr_fun u.inv_val (ι₂ y)
    rw [hι] at h0
    simpa [π₂, ι₂] using congrArg (fun p : WithLp 2 (E × F) ↦ p.snd) h0

/-- The spectrum of a block-diagonal operator on `WithLp 2 (E × F)` is the union of the spectra
of its diagonal blocks. -/
theorem spectrum_prodDiagOp (T₁ : E →L[ℂ] E) (T₂ : F →L[ℂ] F) :
    spectrum ℂ (prodDiagOp T₁ T₂) = spectrum ℂ T₁ ∪ spectrum ℂ T₂ := by
  ext z
  simp only [Set.mem_union, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hsub : z • (1 : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) - prodDiagOp T₁ T₂ =
      prodDiagOp (z • 1 - T₁) (z • 1 - T₂) := by
    rw [← prodDiagOp_one, ← prodDiagOp_smul, prodDiagOp_sub]
  rw [hsub, ← not_and_or]
  refine not_iff_not.mpr ⟨fun h ↦ ⟨isUnit_fst_of_isUnit_prodDiagOp h,
      isUnit_snd_of_isUnit_prodDiagOp h⟩, ?_⟩
  rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
  refine ⟨⟨prodDiagOp u₁.val u₂.val, prodDiagOp u₁.inv u₂.inv, ?_, ?_⟩, ?_⟩
  · rw [← prodDiagOp_mul, u₁.val_inv, u₂.val_inv, prodDiagOp_one]
  · rw [← prodDiagOp_mul, u₁.inv_val, u₂.inv_val, prodDiagOp_one]
  · dsimp only; rw [hu₁, hu₂]

/-- Resolvent formula for `prodDiagOp`: off `spectrum ℂ T₁ ∪ spectrum ℂ T₂`,
`resolvent (prodDiagOp T₁ T₂) z = prodDiagOp (resolvent T₁ z) (resolvent T₂ z)`. -/
theorem resolvent_prodDiagOp {T₁ : E →L[ℂ] E} {T₂ : F →L[ℂ] F} {z : ℂ}
    (hz₁ : z ∈ _root_.resolventSet ℂ T₁) (hz₂ : z ∈ _root_.resolventSet ℂ T₂) :
    _root_.resolvent (prodDiagOp T₁ T₂) z =
      prodDiagOp (_root_.resolvent T₁ z) (_root_.resolvent T₂ z) := by
  have hz : z ∈ _root_.resolventSet ℂ (prodDiagOp T₁ T₂) := by
    rw [_root_.spectrum.mem_resolventSet_iff, ← _root_.spectrum.notMem_iff, spectrum_prodDiagOp,
      Set.mem_union]
    exact not_or.mpr ⟨_root_.spectrum.notMem_iff.mpr (_root_.spectrum.mem_resolventSet_iff.mp hz₁),
      _root_.spectrum.notMem_iff.mpr (_root_.spectrum.mem_resolventSet_iff.mp hz₂)⟩
  have hunit := _root_.spectrum.mem_resolventSet_iff.mp hz
  have hmul : (algebraMap ℂ (WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) z - prodDiagOp T₁ T₂) *
      prodDiagOp (_root_.resolvent T₁ z) (_root_.resolvent T₂ z) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, ← prodDiagOp_one, ← prodDiagOp_smul, ← prodDiagOp_sub,
      ← prodDiagOp_mul, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
    rw [_root_.resolvent, _root_.resolvent,
      Ring.mul_inverse_cancel _ (_root_.spectrum.mem_resolventSet_iff.mp hz₁),
      Ring.mul_inverse_cancel _ (_root_.spectrum.mem_resolventSet_iff.mp hz₂), prodDiagOp_one]
  rw [_root_.resolvent, ← mul_one (Ring.inverse _), ← hmul, ← mul_assoc,
    Ring.inverse_mul_cancel _ hunit, one_mul]
end ProdDiagOp

private def euclCoordProj (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
  EuclideanSpace.proj i

private def euclCoordInj (i : Fin 2) : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i (1 : ℂ))

@[simp]
private theorem euclCoordInj_apply (i : Fin 2) (z : ℂ) :
    euclCoordInj i z = z • EuclideanSpace.single i (1 : ℂ) := rfl

private theorem euclCoordProj_inj_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (i j : Fin 2) (p : Lp ℂ 2 μ) :
    (euclCoordProj i).compLpL 2 μ ((euclCoordInj j).compLpL 2 μ p) =ᵐ[μ]
      if i = j then p else 0 := by
  filter_upwards [(euclCoordProj i).coeFn_compLpL (p := 2) (μ := μ)
      ((euclCoordInj j).compLpL 2 μ p),
    (euclCoordInj j).coeFn_compLpL (p := 2) (μ := μ) p, Lp.coeFn_zero ℂ 2 μ] with x hpr hinj hz
  rw [hpr, hinj, euclCoordInj_apply]
  change (p x • EuclideanSpace.single j (1 : ℂ)) i = _
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs with hij
  · subst hij; simp
  · simp

/-- Canonical unitary identification `L²(μ, ℂ²) ≃ₗᵢ[ℂ] L²(μ, ℂ) ⊕₂ L²(μ, ℂ)`. -/
def lpTwoFinTwoEquiv {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Lp (EuclideanSpace ℂ (Fin 2)) 2 μ ≃ₗᵢ[ℂ] WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ) where
  toFun f := WithLp.toLp 2
    ((euclCoordProj 0).compLpL 2 μ f, (euclCoordProj 1).compLpL 2 μ f)
  invFun p :=
    (euclCoordInj 0).compLpL 2 μ p.fst + (euclCoordInj 1).compLpL 2 μ p.snd
  left_inv f := Lp.ext <| by
    change ((euclCoordInj 0).compLpL 2 μ ((euclCoordProj 0).compLpL 2 μ f) +
        (euclCoordInj 1).compLpL 2 μ ((euclCoordProj 1).compLpL 2 μ f) : α → _) =ᵐ[μ] f
    filter_upwards [(euclCoordInj 0).coeFn_compLpL (p := 2) (μ := μ)
        ((euclCoordProj 0).compLpL 2 μ f),
      (euclCoordInj 1).coeFn_compLpL (p := 2) (μ := μ)
        ((euclCoordProj 1).compLpL 2 μ f),
      (euclCoordProj 0).coeFn_compLpL (p := 2) (μ := μ) f,
      (euclCoordProj 1).coeFn_compLpL (p := 2) (μ := μ) f,
      Lp.coeFn_add ((euclCoordInj 0).compLpL 2 μ ((euclCoordProj 0).compLpL 2 μ f))
        ((euclCoordInj 1).compLpL 2 μ ((euclCoordProj 1).compLpL 2 μ f))]
      with x h0 h1 hp0 hp1 hadd
    rw [hadd, Pi.add_apply, h0, h1, hp0, hp1, euclCoordInj_apply, euclCoordInj_apply]
    ext i; fin_cases i <;> simp [euclCoordProj]
  right_inv p := by
    apply (WithLp.equiv 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)).injective
    ext1
    · refine Lp.ext ?_
      change ((euclCoordProj 0).compLpL 2 μ
          ((euclCoordInj 0).compLpL 2 μ p.fst + (euclCoordInj 1).compLpL 2 μ p.snd) : α → _) =ᵐ[μ]
        p.fst
      rw [map_add]
      filter_upwards [Lp.coeFn_add
          ((euclCoordProj 0).compLpL 2 μ ((euclCoordInj 0).compLpL 2 μ p.fst))
          ((euclCoordProj 0).compLpL 2 μ ((euclCoordInj 1).compLpL 2 μ p.snd)),
        euclCoordProj_inj_ae μ 0 0 p.fst, euclCoordProj_inj_ae μ 0 1 p.snd] with x hadd h0 h1
      rw [hadd, Pi.add_apply, h0, h1]; simp
    · refine Lp.ext ?_
      change ((euclCoordProj 1).compLpL 2 μ
          ((euclCoordInj 0).compLpL 2 μ p.fst + (euclCoordInj 1).compLpL 2 μ p.snd) : α → _) =ᵐ[μ]
        p.snd
      rw [map_add]
      filter_upwards [Lp.coeFn_add
          ((euclCoordProj 1).compLpL 2 μ ((euclCoordInj 0).compLpL 2 μ p.fst))
          ((euclCoordProj 1).compLpL 2 μ ((euclCoordInj 1).compLpL 2 μ p.snd)),
        euclCoordProj_inj_ae μ 1 0 p.fst, euclCoordProj_inj_ae μ 1 1 p.snd] with x hadd h0 h1
      rw [hadd, Pi.add_apply, h0, h1]; simp
  map_add' f g := by
    apply (WithLp.equiv 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)).injective; simp [map_add]
  map_smul' c f := by
    apply (WithLp.equiv 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)).injective; simp [map_smul]
  norm_map' f := by
    let f₀ : Lp ℂ 2 μ := (euclCoordProj 0).compLpL 2 μ f
    let f₁ : Lp ℂ 2 μ := (euclCoordProj 1).compLpL 2 μ f
    have hsq : ‖WithLp.toLp 2 (f₀, f₁)‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖f₀‖ ^ 2 + ‖f₁‖ ^ 2 = ‖f‖ ^ 2
      rw [← Lp.integral_norm_sq_eq_norm_sq f₀, ← Lp.integral_norm_sq_eq_norm_sq f₁,
        ← Lp.integral_norm_sq_eq_norm_sq f,
        ← integral_add ((Lp.memLp f₀).integrable_norm_pow two_ne_zero)
          ((Lp.memLp f₁).integrable_norm_pow two_ne_zero)]
      refine integral_congr_ae ?_
      filter_upwards [(euclCoordProj 0).coeFn_compLpL (p := 2) (μ := μ) f,
        (euclCoordProj 1).coeFn_compLpL (p := 2) (μ := μ) f] with x h0 h1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖f₀ x‖ ^ 2 + ‖f₁ x‖ ^ 2 = ‖f x 0‖ ^ 2 + ‖f x 1‖ ^ 2
      rw [h0, h1]; rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp] theorem coeFn_lpTwoFinTwoEquiv_fst {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μ) : (lpTwoFinTwoEquiv μ f).fst =ᵐ[μ] fun x ↦ f x 0 := by
  rw [lpTwoFinTwoEquiv]; exact (euclCoordProj 0).coeFn_compLpL (p := 2) (μ := μ) f

@[simp] theorem coeFn_lpTwoFinTwoEquiv_snd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μ) : (lpTwoFinTwoEquiv μ f).snd =ᵐ[μ] fun x ↦ f x 1 := by
  rw [lpTwoFinTwoEquiv]; exact (euclCoordProj 1).coeFn_compLpL (p := 2) (μ := μ) f

@[simp] theorem coeFn_lpTwoFinTwoEquiv_symm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)) : (lpTwoFinTwoEquiv μ).symm p =ᵐ[μ] fun x ↦
      p.fst x • EuclideanSpace.single 0 (1 : ℂ) + p.snd x • EuclideanSpace.single 1 (1 : ℂ) := by
  have hdef : (lpTwoFinTwoEquiv μ).symm p =
      (euclCoordInj 0).compLpL 2 μ p.fst + (euclCoordInj 1).compLpL 2 μ p.snd := by
    rw [lpTwoFinTwoEquiv]; rfl
  rw [hdef]
  filter_upwards [Lp.coeFn_add ((euclCoordInj 0).compLpL 2 μ p.fst)
      ((euclCoordInj 1).compLpL 2 μ p.snd),
    (euclCoordInj 0).coeFn_compLpL (p := 2) (μ := μ) p.fst,
    (euclCoordInj 1).coeFn_compLpL (p := 2) (μ := μ) p.snd] with x hadd h0 h1
  rw [hadd, Pi.add_apply, h0, h1, euclCoordInj_apply, euclCoordInj_apply]

private def hadamardEuclEquiv :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toLinearEquiv :=
    { toFun := mat2ToEucl hadamardMat
      invFun := mat2ToEucl hadamardMat
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv x := by
        change (mat2ToEucl hadamardMat * mat2ToEucl hadamardMat) x = x
        rw [← map_mul, hadamardMat_mul_self, map_one]; rfl
      right_inv x := by
        change (mat2ToEucl hadamardMat * mat2ToEucl hadamardMat) x = x
        rw [← map_mul, hadamardMat_mul_self, map_one]; rfl }
  norm_map' x := by
    have hnorm : ‖mat2ToEucl hadamardMat‖ = 1 := by
      change ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) hadamardMat‖ = 1
      rw [Matrix.l2_opNorm_toEuclideanCLM, norm_hadamardMat]
    refine le_antisymm ?_ ?_
    · simpa [hnorm] using (mat2ToEucl hadamardMat).le_opNorm x
    · have hx : mat2ToEucl hadamardMat (mat2ToEucl hadamardMat x) = x := by
        change (mat2ToEucl hadamardMat * mat2ToEucl hadamardMat) x = x
        rw [← map_mul, hadamardMat_mul_self, map_one]; rfl
      calc ‖x‖ = ‖mat2ToEucl hadamardMat (mat2ToEucl hadamardMat x)‖ := by rw [hx]
        _ ≤ ‖mat2ToEucl hadamardMat‖ * ‖mat2ToEucl hadamardMat x‖ :=
            (mat2ToEucl hadamardMat).le_opNorm _
        _ = ‖mat2ToEucl hadamardMat x‖ := by rw [hnorm, one_mul]

private abbrev hadamardCLM :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  hadamardEuclEquiv.toContinuousLinearEquiv.toContinuousLinearMap

private lemma hadamardCLM_compLpL_self
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ)) :
    hadamardCLM.compLpL 2 volume (hadamardCLM.compLpL 2 volume f) = f := Lp.ext <| by
  filter_upwards [hadamardCLM.coeFn_compLpL (p := 2) (μ := volume)
      (hadamardCLM.compLpL 2 volume f),
    hadamardCLM.coeFn_compLpL (p := 2) (μ := volume) f] with s h1 h2
  rw [h1, h2]; exact hadamardEuclEquiv.left_inv (f s)

private def hadamardSelfLpEquiv :
    Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ]
      Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ) where
  toLinearEquiv :=
    { toFun := hadamardCLM.compLpL 2 volume
      invFun := hadamardCLM.compLpL 2 volume
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := hadamardCLM_compLpL_self
      right_inv := hadamardCLM_compLpL_self }
  norm_map' f := by
    have hae : ∀ᵐ s ∂volume, ‖(hadamardCLM.compLpL 2 volume f) s‖ = ‖f s‖ := by
      filter_upwards [hadamardCLM.coeFn_compLpL (p := 2) (μ := volume) f] with s hs
      rw [hs]; exact hadamardEuclEquiv.norm_map (f s)
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.le))
      (Lp.norm_le_norm_of_ae_le (hae.mono fun _ h ↦ h.ge))

/-- Unitary Hadamard diagonalizing equivalence
`L²(ℝ, ℂ²) ≃ₗᵢ[ℂ] L²(ℝ, ℂ) ⊕₂ L²(ℝ, ℂ)`. -/
def hadamardLpEquiv :
    Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ]
      WithLp 2 (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ)) :=
  hadamardSelfLpEquiv.trans (lpTwoFinTwoEquiv volume)

private theorem hadamardSelfLpEquiv_ae
    (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure ℝ)) :
    hadamardSelfLpEquiv f =ᵐ[volume] fun s ↦ mat2ToEucl hadamardMat (f s) := by
  rw [hadamardSelfLpEquiv]
  exact hadamardCLM.coeFn_compLpL (p := 2) (μ := volume) f

private theorem hadamard_circulant_diag_apply (a b : ℂ) (v : EuclideanSpace ℂ (Fin 2)) :
    mat2ToEucl hadamardMat (mat2ToEucl (circulantMat a b) (mat2ToEucl hadamardMat v)) =
      mat2ToEucl (Matrix.diagonal (Fin.cases (motive := fun _ ↦ ℂ) (a + b) (fun _ ↦ a - b))) v := by
  change (mat2ToEucl hadamardMat * mat2ToEucl (circulantMat a b) * mat2ToEucl hadamardMat) v = _
  rw [← map_mul, ← map_mul, hadamardMat_mul_circulantMat_mul_hadamardMat]

private theorem toEuclideanCLM_diagonal_apply (d : Fin 2 → ℂ) (v : EuclideanSpace ℂ (Fin 2))
    (i : Fin 2) : mat2ToEucl (Matrix.diagonal d) v i = d i * v i := by
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

private theorem conj_circulant_eucl_ae (φ₁ φ₂ : ℝ →ᵇ ℂ)
    (p : WithLp 2 (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ))) :
    hadamardSelfLpEquiv (matrixMulOpBCF (circulantBCF φ₁ φ₂) (hadamardLpEquiv.symm p)) =ᵐ[volume]
      fun s ↦ mat2ToEucl (Matrix.diagonal (Fin.cases (motive := fun _ ↦ ℂ)
        (φ₁ s + φ₂ s) (fun _ ↦ φ₁ s - φ₂ s)))
        (p.fst s • EuclideanSpace.single 0 (1 : ℂ) +
          p.snd s • EuclideanSpace.single 1 (1 : ℂ)) := by
  have hsymm_def :
      hadamardLpEquiv.symm p = hadamardSelfLpEquiv ((lpTwoFinTwoEquiv volume).symm p) := by
    rw [hadamardLpEquiv]; rfl
  filter_upwards [hadamardSelfLpEquiv_ae
      (matrixMulOpBCF (circulantBCF φ₁ φ₂) (hadamardLpEquiv.symm p)),
    coeFn_matrixMulOpBCF (circulantBCF φ₁ φ₂) (hadamardLpEquiv.symm p),
    hadamardSelfLpEquiv_ae ((lpTwoFinTwoEquiv volume).symm p),
    coeFn_lpTwoFinTwoEquiv_symm volume p] with s hH1 hmul hH2 hsymm
  rw [hH1, hmul, circulantBCF_apply, hsymm_def, hH2, hadamard_circulant_diag_apply, hsymm]

/-- Unitary Hadamard diagonalization of `matrixMulOpBCF (circulantBCF φ₁ φ₂)`: conjugation by
`hadamardLpEquiv` turns circulant matrix multiplication into the block-diagonal pair of scalar
multiplications by `φ₁ + φ₂` and `φ₁ - φ₂`. -/
theorem conjStarAlgEquiv_hadamardLpEquiv_matrixMulOpBCF_circulant (φ₁ φ₂ : ℝ →ᵇ ℂ) :
    hadamardLpEquiv.conjStarAlgEquiv (matrixMulOpBCF (circulantBCF φ₁ φ₂)) =
      prodDiagOp
        (MeasureTheory.Lp.multiplicationOperator (E := ℂ)
          ((φ₁ + φ₂).toLpTop (volume : Measure ℝ) ℂ))
        (MeasureTheory.Lp.multiplicationOperator (E := ℂ)
          ((φ₁ - φ₂).toLpTop (volume : Measure ℝ) ℂ)) := by
  ext1 p
  refine withLp_prod_ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [coeFn_lpTwoFinTwoEquiv_fst volume
        (hadamardSelfLpEquiv (matrixMulOpBCF (circulantBCF φ₁ φ₂) (hadamardLpEquiv.symm p))),
      conj_circulant_eucl_ae φ₁ φ₂ p,
      MeasureTheory.Lp.multiplicationOperator_ae
        ((φ₁ + φ₂).toLpTop (volume : Measure ℝ) ℂ) p.fst,
      (φ₁ + φ₂).coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℂ)] with s hfst heucl hmult htop
    have hlhs : (hadamardLpEquiv.conjStarAlgEquiv
        (matrixMulOpBCF (circulantBCF φ₁ φ₂)) p).fst s =
        (lpTwoFinTwoEquiv volume (hadamardSelfLpEquiv
          (matrixMulOpBCF (circulantBCF φ₁ φ₂) (hadamardLpEquiv.symm p)))).fst s := by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hadamardLpEquiv]; rfl
    rw [hlhs, hfst, heucl, toEuclideanCLM_diagonal_apply]
    change Fin.cases (motive := fun _ ↦ ℂ) (φ₁ s + φ₂ s) (fun _ ↦ φ₁ s - φ₂ s) 0 *
        ((p.fst s • EuclideanSpace.single 0 (1 : ℂ) +
          p.snd s • EuclideanSpace.single 1 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) 0) =
      (MeasureTheory.Lp.multiplicationOperator (E := ℂ)
        ((φ₁ + φ₂).toLpTop (volume : Measure ℝ) ℂ) p.fst) s
    rw [hmult, smul_eq_mul, htop, add_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.cases_zero,
      Fin.isValue, ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero]
  · filter_upwards [coeFn_lpTwoFinTwoEquiv_snd volume
        (hadamardSelfLpEquiv (matrixMulOpBCF (circulantBCF φ₁ φ₂) (hadamardLpEquiv.symm p))),
      conj_circulant_eucl_ae φ₁ φ₂ p,
      MeasureTheory.Lp.multiplicationOperator_ae
        ((φ₁ - φ₂).toLpTop (volume : Measure ℝ) ℂ) p.snd,
      (φ₁ - φ₂).coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℂ)] with s hsnd heucl hmult htop
    have hlhs : (hadamardLpEquiv.conjStarAlgEquiv
        (matrixMulOpBCF (circulantBCF φ₁ φ₂)) p).snd s =
        (lpTwoFinTwoEquiv volume (hadamardSelfLpEquiv
          (matrixMulOpBCF (circulantBCF φ₁ φ₂) (hadamardLpEquiv.symm p)))).snd s := by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hadamardLpEquiv]; rfl
    rw [hlhs, hsnd, heucl, toEuclideanCLM_diagonal_apply]
    change Fin.cases (motive := fun _ ↦ ℂ) (φ₁ s + φ₂ s) (fun _ ↦ φ₁ s - φ₂ s) 1 *
        ((p.fst s • EuclideanSpace.single 0 (1 : ℂ) +
          p.snd s • EuclideanSpace.single 1 (1 : ℂ) : EuclideanSpace ℂ (Fin 2)) 1) =
      (MeasureTheory.Lp.multiplicationOperator (E := ℂ)
        ((φ₁ - φ₂).toLpTop (volume : Measure ℝ) ℂ) p.snd) s
    rw [hmult, smul_eq_mul, htop, sub_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add]
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
end CirculantHadamard

/-! ## Spectrum characterization -/

section Spectrum
private def bcfMulStarAlgHom :
    (ℝ →ᵇ ℂ) →⋆ₐ[ℂ] (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) where
  toFun g := MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g.toLpTop volume ℂ)
  map_one' := by
    have h1 : (1 : ℝ →ᵇ ℂ).toLpTop (volume : Measure ℝ) ℂ = 1 :=
      Lp.ext ((BoundedContinuousFunction.coeFn_toLpTop volume (1 : ℝ →ᵇ ℂ)).trans
        Lp.coeFn_one.symm)
    rw [h1]
    simpa [ContinuousLinearMap.one_def] using
      MeasureTheory.Lp.multiplicationOperator_algebraMap (E := ℂ) (μ := (volume : Measure ℝ)) 1
  map_mul' g₁ g₂ := by
    have hmul : (g₁ * g₂).toLpTop (volume : Measure ℝ) ℂ =
        g₁.toLpTop volume ℂ * g₂.toLpTop volume ℂ := by
      refine Lp.ext ?_
      filter_upwards [(g₁ * g₂).coeFn_toLpTop volume (𝕜 := ℂ),
        MeasureTheory.Lp.coeFn_mul (g₁.toLpTop volume ℂ) (g₂.toLpTop volume ℂ),
        g₁.coeFn_toLpTop volume (𝕜 := ℂ), g₂.coeFn_toLpTop volume (𝕜 := ℂ)] with s hs hm h1 h2
      rw [hs, hm, Pi.mul_apply, h1, h2, mul_apply]
    rw [hmul, ← MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator]; rfl
  map_zero' := by simp
  map_add' g₁ g₂ := by simp
  commutes' c := by
    have hc : (algebraMap ℂ (ℝ →ᵇ ℂ) c).toLpTop (volume : Measure ℝ) ℂ =
        algebraMap ℂ (Lp ℂ ∞ (volume : Measure ℝ)) c := by
      refine Lp.ext ?_
      filter_upwards [(algebraMap ℂ (ℝ →ᵇ ℂ) c).coeFn_toLpTop volume (𝕜 := ℂ),
        MeasureTheory.Lp.coeFn_algebraMap (R := ℂ) (μ := (volume : Measure ℝ)) c] with s hs ha
      rw [hs, ha, Algebra.algebraMap_self_apply]; rfl
    rw [hc, MeasureTheory.Lp.multiplicationOperator_algebraMap, Algebra.algebraMap_eq_smul_one]; rfl
  map_star' g := by
    have hstar : (star g).toLpTop (volume : Measure ℝ) ℂ = star (g.toLpTop volume ℂ) := by
      refine Lp.ext ?_
      filter_upwards [(star g).coeFn_toLpTop volume (𝕜 := ℂ),
        Lp.coeFn_star (g.toLpTop volume ℂ), g.coeFn_toLpTop volume (𝕜 := ℂ)] with s hs hst hg
      rw [hs, hst, Pi.star_apply, hg, BoundedContinuousFunction.star_apply]
    rw [hstar, ContinuousLinearMap.star_eq_adjoint, MeasureTheory.Lp.adjoint_multiplicationOperator]

private theorem norm_bcfMulStarAlgHom_le (g : ℝ →ᵇ ℂ) : ‖bcfMulStarAlgHom g‖ ≤ ‖g‖ := by
  change ‖MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g.toLpTop volume ℂ)‖ ≤ ‖g‖
  rw [MeasureTheory.Lp.norm_multiplicationOperator, BoundedContinuousFunction.norm_toLpTop]

private theorem bcfMulStarAlgHom_algebraMap (z : ℂ) :
    bcfMulStarAlgHom (algebraMap ℂ (ℝ →ᵇ ℂ) z) =
      algebraMap ℂ (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) z :=
  bcfMulStarAlgHom.commutes z

private theorem isUnit_sub_bcf_of_notMem_closure_range {g : ℝ →ᵇ ℂ} {z : ℂ}
    (hnot : z ∉ closure (Set.range g)) : IsUnit (algebraMap ℂ (ℝ →ᵇ ℂ) z - g) := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hnot
  have hdist : ∀ s : ℝ, δ ≤ ‖z - g s‖ := fun s ↦ by
    by_contra hlt
    exact hball (by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using not_le.mp hlt)
      (subset_closure ⟨s, rfl⟩)
  let invG : ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s ↦ (z - g s)⁻¹)
    ((continuous_const.sub g.continuous).inv₀ fun s h0 ↦ by
      have h0' : z - g s = 0 := h0
      have hle := hdist s; rw [h0', norm_zero] at hle; linarith)
    δ⁻¹ fun s ↦ by rw [norm_inv]; exact inv_anti₀ hδ_pos (hdist s)
  have hprod : (algebraMap ℂ (ℝ →ᵇ ℂ) z - g) * invG = 1 := by
    ext s
    have hne : z - g s ≠ 0 := fun h0 ↦ by have hle := hdist s; rw [h0, norm_zero] at hle; linarith
    simp [invG, mul_inv_cancel₀ hne]
  exact ⟨⟨algebraMap ℂ (ℝ →ᵇ ℂ) z - g, invG, hprod, mul_comm invG _ ▸ hprod⟩, rfl⟩

/-- Spectrum of multiplication on `L²(ℝ, ℂ)` by a bounded continuous symbol `g : ℝ →ᵇ ℂ`:
`σ(M_g) = closure (Set.range g)`. -/
theorem spectrum_multiplicationOperator_toLpTop (g : ℝ →ᵇ ℂ) :
    spectrum ℂ (MeasureTheory.Lp.multiplicationOperator (E := ℂ)
      (g.toLpTop (volume : Measure ℝ) ℂ)) = closure (Set.range g) := by
  ext z
  constructor
  · intro hz
    by_contra hnot
    have hunit_bcf := isUnit_sub_bcf_of_notMem_closure_range hnot
    have hunit_op : IsUnit (algebraMap ℂ
        (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) z -
        bcfMulStarAlgHom g) := by
      have heq : algebraMap ℂ
          (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) z -
          bcfMulStarAlgHom g = bcfMulStarAlgHom (algebraMap ℂ (ℝ →ᵇ ℂ) z - g) := by
        rw [map_sub, bcfMulStarAlgHom_algebraMap]
      rw [heq]
      exact hunit_bcf.map bcfMulStarAlgHom
    exact spectrum.mem_iff.mp hz hunit_op
  · intro hz
    refine (spectrum.isClosed _).closure_subset_iff.mpr ?_ hz
    rintro _ ⟨s₀, rfl⟩
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    let B : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := u.inv
    have hC_pos : 0 < ‖B‖ + 1 := by positivity
    have hC (f : Lp ℂ 2 (volume : Measure ℝ)) : ‖f‖ ≤ (‖B‖ + 1) * ‖u.val f‖ := by
      have hBf : B (u.val f) = f := DFunLike.congr_fun u.inv_val f
      calc ‖f‖ = ‖B (u.val f)‖ := by rw [hBf]
        _ ≤ ‖B‖ * ‖u.val f‖ := B.le_opNorm _
        _ ≤ (‖B‖ + 1) * ‖u.val f‖ := by gcongr; linarith
    let ε : ℝ := (2 * (‖B‖ + 1))⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp g.continuous.continuousAt ε hε_pos
    let I : Set ℝ := Set.Ioo (s₀ - δ) (s₀ + δ)
    have hI_meas : MeasurableSet I := measurableSet_Ioo
    have hI_ne_top : volume I ≠ ∞ := measure_Ioo_lt_top.ne
    let f : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hI_meas hI_ne_top (1 : ℂ)
    have hf_pos : 0 < ‖f‖ := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
      exact Real.rpow_pos_of_pos (volume_real_Ioo_pos hδ_pos) _
    have hu_apply : u.val f =
        g s₀ • f - MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g.toLpTop volume ℂ) f := by
      have h : (u.val : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
          g s₀ • ContinuousLinearMap.id ℂ _ -
            MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g.toLpTop volume ℂ) := by
        rw [hu, Algebra.algebraMap_eq_smul_one]; rfl
      rw [h]; rfl
    have hbound : ‖u.val f‖ ≤ ε * ‖f‖ := by
      have hpoint : ∀ᵐ s ∂volume, ‖(u.val f) s‖ ≤ ‖((ε : ℂ) • f) s‖ := by
        filter_upwards [Lp.coeFn_sub (g s₀ • f)
            (MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g.toLpTop volume ℂ) f),
          Lp.coeFn_smul (g s₀) f,
          MeasureTheory.Lp.multiplicationOperator_ae (g.toLpTop volume ℂ) f,
          g.coeFn_toLpTop (volume : Measure ℝ) (𝕜 := ℂ),
          Lp.coeFn_smul (ε : ℂ) f,
          indicatorConstLp_coeFn (p := 2) (hs := hI_meas) (hμs := hI_ne_top) (c := (1 : ℂ))]
          with s hsub hsmul hmult htop hεf hind
        rw [hu_apply, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hmult, htop,
          smul_eq_mul, ← sub_mul, norm_mul, hεf, Pi.smul_apply, smul_eq_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
        by_cases hs : s ∈ I
        · have hle := (hδ (dist_lt_of_mem_Ioo hs)).le
          rw [dist_eq_norm, norm_sub_rev] at hle
          exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        · simp [f, hind, Set.indicator_of_notMem hs]
      calc ‖u.val f‖ ≤ ‖(ε : ℂ) • f‖ := Lp.norm_le_norm_of_ae_le hpoint
        _ = ε * ‖f‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
    have hcontra : ‖f‖ ≤ (1 / 2 : ℝ) * ‖f‖ := calc
      ‖f‖ ≤ (‖B‖ + 1) * ‖u.val f‖ := hC f
      _ ≤ (‖B‖ + 1) * (ε * ‖f‖) := mul_le_mul_of_nonneg_left hbound hC_pos.le
      _ = (1 / 2 : ℝ) * ‖f‖ := by dsimp [ε]; field_simp [hC_pos.ne']
    linarith

/-- Spectrum of the multiplication operator of a `2 × 2` circulant symbol:
`σ(M_Φ) = closure (range (φ₁ + φ₂) ∪ range (φ₁ - φ₂))`. -/
theorem spectrum_matrixMulOpBCF_circulant (φ₁ φ₂ : ℝ →ᵇ ℂ) :
    spectrum ℂ (matrixMulOpBCF (circulantBCF φ₁ φ₂)) =
      closure (Set.range (fun s ↦ φ₁ s + φ₂ s) ∪ Set.range (fun s ↦ φ₁ s - φ₂ s)) := by
  have hconj : spectrum ℂ (hadamardLpEquiv.conjStarAlgEquiv (matrixMulOpBCF (circulantBCF φ₁ φ₂))) =
      spectrum ℂ (matrixMulOpBCF (circulantBCF φ₁ φ₂)) :=
    AlgEquiv.spectrum_eq hadamardLpEquiv.conjStarAlgEquiv.toAlgEquiv _
  rw [← hconj, conjStarAlgEquiv_hadamardLpEquiv_matrixMulOpBCF_circulant, spectrum_prodDiagOp,
    spectrum_multiplicationOperator_toLpTop (φ₁ + φ₂),
    spectrum_multiplicationOperator_toLpTop (φ₁ - φ₂), ← closure_union]
  rfl

/-- Zero belongs to the spectrum of every `2 × 2` circulant multiplication operator whose symbol
vanishes at infinity. -/
theorem zero_mem_spectrum_matrixMulOp_circulant (φ₁ φ₂ : C₀(ℝ, ℂ)) :
    (0 : ℂ) ∈ spectrum ℂ (matrixMulOp (circulantC₀ φ₁ φ₂)) := by
  rw [matrixMulOp_eq_matrixMulOpBCF, circulantC₀_toBCF, spectrum_matrixMulOpBCF_circulant]
  have htend : Tendsto (fun n : ℕ ↦ φ₁ (n : ℝ) + φ₂ (n : ℝ)) atTop (𝓝 0) :=
    (zero_at_infty (φ₁ + φ₂)).comp (tendsto_natCast_atTop_atTop.mono_right atTop_le_cocompact)
  exact closure_mono Set.subset_union_left
    (mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ⟨(n : ℝ), rfl⟩))
end Spectrum

/-! ## Holomorphic functional calculus bridge, evaluation, and contour formulas -/

section HolomorphicCalculus
private theorem isSpectralCycle_of_isIn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} {U : Set ℂ} {C : Cycle}
    (hCin : C.IsIn (U \ spectrum ℂ T)) (hw : ∀ z ∈ spectrum ℂ T, Cycle.windingNumber z C = 1) :
    (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T) C :=
  { isIn_resolventSet := Cycle.isIn_iff.mpr fun z hz ↦ by
      rw [T.mem_resolventSet_toPMap_top_iff, _root_.spectrum.mem_resolventSet_iff,
        ← _root_.spectrum.notMem_iff]
      exact (Cycle.isIn_iff.mp hCin hz).2
    subset_spectrum := by rw [T.spectrum_toPMap_top]
    isCompact := _root_.spectrum.isCompact T
    isClosed_sdiff := by rw [T.spectrum_toPMap_top, Set.sdiff_self]; exact isClosed_empty
    windingNumber_eq_one := hw
    windingNumber_eq_zero := fun s hs ↦ by
      rw [T.spectrum_toPMap_top, Set.sdiff_self] at hs; exact hs.elim }

/-- Agreement between `ContinuousLinearMap.holoCalc` and `TauCeti.holomorphicCalculusOn` on any
open neighborhood `U` of `spectrum ℂ T`. -/
theorem holoCalc_eq_holomorphicCalculusOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) (U : Opens ℂ)
    (hTU : spectrum ℂ T ⊆ U) (F : TauCeti.holomorphicFunctions U) :
    ContinuousLinearMap.holoCalc (U : Set ℂ)
        (fun z ↦ TauCeti.HolomorphicFunctions.extend F z) T =
      TauCeti.holomorphicCalculusOn T U hTU F := by
  obtain ⟨C, hCin, hnull, hw⟩ :=
    (_root_.spectrum.isCompact T).exists_cycle_windingNumber_eq_one U.isOpen hTU
  have hCU : C.IsIn (U : Set ℂ) := Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hCin).trans sdiff_subset)
  rw [ContinuousLinearMap.holoCalc_eq_rieszIntegral U.isOpen
      (TauCeti.HolomorphicFunctions.differentiableOn_extend F)
      (isSpectralCycle_of_isIn hCin hw) hCU hnull,
    LinearPMap.rieszIntegral_def,
    TauCeti.holomorphicCalculusOn_eq_integral T U hTU F C hCin hnull hw]
  congr 1
  refine Cycle.integral_congr fun z hz ↦ ?_
  have hzR : z ∈ _root_.resolventSet ℂ T :=
    _root_.spectrum.mem_resolventSet_iff.mpr
      (_root_.spectrum.notMem_iff.mp (Cycle.isIn_iff.mp hCin hz).2)
  rw [T.resolvent_toPMap_top hzR]

private theorem spectrum_bcf_eq_closure_range (g : ℝ →ᵇ ℂ) :
    spectrum ℂ g = closure (Set.range g) := by
  refine subset_antisymm (fun z hz ↦ by_contra fun hnot ↦
      spectrum.mem_iff.mp hz (isUnit_sub_bcf_of_notMem_closure_range hnot)) ?_
  have hsub : spectrum ℂ (bcfMulStarAlgHom g) ⊆ spectrum ℂ g := fun z hz hmem ↦
    hz (by
      rw [_root_.spectrum.mem_resolventSet_iff, ← bcfMulStarAlgHom_algebraMap z, ← map_sub]
      exact (_root_.spectrum.mem_resolventSet_iff.mp hmem).map bcfMulStarAlgHom)
  rw [show bcfMulStarAlgHom g =
      MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g.toLpTop volume ℂ) from rfl,
    spectrum_multiplicationOperator_toLpTop g] at hsub
  exact hsub

private theorem resolvent_bcfMulStarAlgHom {g : ℝ →ᵇ ℂ} {z : ℂ}
    (hz : z ∈ _root_.resolventSet ℂ g) :
    _root_.resolvent (bcfMulStarAlgHom g) z = bcfMulStarAlgHom (_root_.resolvent g z) := by
  have hz_unit := _root_.spectrum.mem_resolventSet_iff.mp hz
  have h1 : (algebraMap ℂ (ℝ →ᵇ ℂ) z - g) * _root_.resolvent g z = 1 :=
    Ring.mul_inverse_cancel _ hz_unit
  have hsub : algebraMap ℂ (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) z -
      bcfMulStarAlgHom g = bcfMulStarAlgHom (algebraMap ℂ (ℝ →ᵇ ℂ) z - g) := by
    rw [map_sub, bcfMulStarAlgHom_algebraMap]
  have hmul : (algebraMap ℂ
      (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) z -
      bcfMulStarAlgHom g) * bcfMulStarAlgHom (_root_.resolvent g z) = 1 := by
    rw [hsub, ← map_mul, h1, map_one]
  have hunit_op : IsUnit (algebraMap ℂ
      (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) z -
      bcfMulStarAlgHom g) := by
    rw [hsub]; exact hz_unit.map bcfMulStarAlgHom
  rw [_root_.resolvent, ← mul_one (Ring.inverse _), ← hmul, ← mul_assoc,
    Ring.inverse_mul_cancel _ hunit_op, one_mul]

private def bcfMulCLM :
    (ℝ →ᵇ ℂ) →L[ℂ] (Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :=
  LinearMap.mkContinuous bcfMulStarAlgHom.toLinearMap 1 fun g ↦
    (one_mul ‖g‖).symm ▸ norm_bcfMulStarAlgHom_le g

/-- Holomorphic functional calculus evaluation for bounded continuous scalar multiplication
operators on `L²(ℝ, ℂ)`: if `σ(M_g) ⊆ U`, `F` is holomorphic on `U`, and `h : ℝ →ᵇ ℂ` satisfies
`h s = F (g s)`, then `holoCalc U F M_g = M_h`. -/
theorem holoCalc_multiplicationOperator_toLpTop (g : ℝ →ᵇ ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hgU : spectrum ℂ (MeasureTheory.Lp.multiplicationOperator (E := ℂ)
      (g.toLpTop (volume : Measure ℝ) ℂ)) ⊆ U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    (h : ℝ →ᵇ ℂ) (hh : ∀ s : ℝ, h s = F (g s)) :
    ContinuousLinearMap.holoCalc U F
        (MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g.toLpTop (volume : Measure ℝ) ℂ)) =
      MeasureTheory.Lp.multiplicationOperator (E := ℂ) (h.toLpTop (volume : Measure ℝ) ℂ) := by
  let T := MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g.toLpTop (volume : Measure ℝ) ℂ)
  obtain ⟨C, hC, hCU, hnull⟩ := ContinuousLinearMap.exists_isSpectralCycle_spectrum hU hgU
  rw [ContinuousLinearMap.holoCalc_eq_rieszIntegral hU hF hC hCU hnull,
    LinearPMap.rieszIntegral_def]
  have hres_trace : ∀ z ∈ C.trace, z ∈ _root_.resolventSet ℂ g ∧ z ∈ _root_.resolventSet ℂ T := by
    intro z hz
    have hzT : z ∈ _root_.resolventSet ℂ T :=
      (T.mem_resolventSet_toPMap_top_iff z).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hz)
    have hnotT : z ∉ spectrum ℂ T :=
      _root_.spectrum.notMem_iff.mpr (_root_.spectrum.mem_resolventSet_iff.mp hzT)
    have hspec : spectrum ℂ g = spectrum ℂ T := by
      rw [spectrum_bcf_eq_closure_range, spectrum_multiplicationOperator_toLpTop]
    exact ⟨_root_.spectrum.mem_resolventSet_iff.mpr (_root_.spectrum.notMem_iff.mp (hspec ▸ hnotT)),
      hzT⟩
  have hcongr : Cycle.integral (fun z ↦ F z • (T.toLinearMap.toPMap ⊤).resolvent z) C =
      Cycle.integral (fun z ↦ bcfMulCLM (F z • _root_.resolvent g z)) C := by
    refine Cycle.integral_congr fun z hz ↦ ?_
    obtain ⟨hzg, hzT⟩ := hres_trace z hz
    rw [T.resolvent_toPMap_top hzT]
    change F z • _root_.resolvent (bcfMulStarAlgHom g) z = bcfMulCLM (F z • _root_.resolvent g z)
    rw [resolvent_bcfMulStarAlgHom hzg]
    exact (map_smul bcfMulCLM (F z) (_root_.resolvent g z)).symm
  have hcont_g : ContinuousOn (fun z ↦ F z • _root_.resolvent g z) C.trace :=
    (hF.continuousOn.mono (Cycle.isIn_iff.mp hCU)).smul
      ((_root_.spectrum.differentiableOn_resolvent g).continuousOn.mono
        fun z hz ↦ (hres_trace z hz).1)
  have hint_g : ∀ γ ∈ FreeAbelianGroup.support C,
      IntervalIntegrable (fun t ↦ deriv γ t • (F (γ t) • _root_.resolvent g (γ t)))
        volume γ.a γ.b :=
    fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_g hγ
  rw [hcongr, Cycle.integral_comp_comm (f := fun z ↦ F z • _root_.resolvent g z) hint_g bcfMulCLM,
    ← map_smul bcfMulCLM]
  refine congrArg bcfMulStarAlgHom ?_
  ext s
  let ev : (ℝ →ᵇ ℂ) →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ s
  have hev_comm := Cycle.integral_comp_comm (f := fun z ↦ F z • _root_.resolvent g z) hint_g ev
  have hgs_spec : g s ∈ spectrum ℂ T := by
    rw [spectrum_multiplicationOperator_toLpTop]; exact subset_closure ⟨s, rfl⟩
  have hgs_off : g s ∉ C.trace := fun hmem ↦ _root_.spectrum.mem_iff.mp hgs_spec
    (_root_.spectrum.mem_resolventSet_iff.mp (hres_trace _ hmem).2)
  have hgs_wind : Cycle.windingNumber (g s) C = 1 := hC.windingNumber_eq_one (g s) hgs_spec
  have heval_pt : ∀ z ∈ C.trace, ev (F z • _root_.resolvent g z) = F z / (z - g s) := fun z hz ↦ by
    have h1 : (algebraMap ℂ (ℝ →ᵇ ℂ) z - g) * _root_.resolvent g z = 1 :=
      Ring.mul_inverse_cancel _ (_root_.spectrum.mem_resolventSet_iff.mp (hres_trace z hz).1)
    have h1s : (z - g s) * _root_.resolvent g z s = 1 := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg (fun k : ℝ →ᵇ ℂ ↦ k s) h1
    change F z * (_root_.resolvent g z s) = F z / (z - g s)
    rw [eq_inv_of_mul_eq_one_right h1s, div_eq_mul_inv]
  change ev ((2 * Real.pi * Complex.I)⁻¹ •
    Cycle.integral (fun z ↦ F z • _root_.resolvent g z) C) = h s
  rw [map_smul, ← hev_comm, Cycle.integral_congr heval_pt,
    Cycle.cauchyIntegralFormula_nullHomologous hU hF hCU hnull hgs_off, hgs_wind, mul_one,
    smul_eq_mul, inv_mul_cancel_left₀ two_pi_I_ne_zero, hh s]

/-- Holomorphic functional calculus commutes with block-diagonal decomposition `prodDiagOp`. -/
theorem holoCalc_prodDiagOp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set ℂ} (hU : IsOpen U) {T₁ : E →L[ℂ] E} {T₂ : F →L[ℂ] F}
    (hTU : spectrum ℂ (prodDiagOp T₁ T₂) ⊆ U) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ U) :
    ContinuousLinearMap.holoCalc U φ (prodDiagOp T₁ T₂) =
      prodDiagOp (ContinuousLinearMap.holoCalc U φ T₁) (ContinuousLinearMap.holoCalc U φ T₂) := by
  obtain ⟨C, hC, hCU, hnull⟩ := ContinuousLinearMap.exists_isSpectralCycle_spectrum hU hTU
  have hres_trace : ∀ z ∈ C.trace,
      z ∈ _root_.resolventSet ℂ T₁ ∧ z ∈ _root_.resolventSet ℂ T₂ ∧
        z ∈ _root_.resolventSet ℂ (prodDiagOp T₁ T₂) := fun z hz ↦ by
    have hzP : z ∈ _root_.resolventSet ℂ (prodDiagOp T₁ T₂) :=
      ((prodDiagOp T₁ T₂).mem_resolventSet_toPMap_top_iff z).mp
        (Cycle.isIn_iff.mp hC.isIn_resolventSet hz)
    have hnot : z ∉ spectrum ℂ (prodDiagOp T₁ T₂) :=
      _root_.spectrum.notMem_iff.mpr (_root_.spectrum.mem_resolventSet_iff.mp hzP)
    rw [spectrum_prodDiagOp, Set.mem_union, not_or] at hnot
    exact ⟨_root_.spectrum.mem_resolventSet_iff.mpr (_root_.spectrum.notMem_iff.mp hnot.1),
      _root_.spectrum.mem_resolventSet_iff.mpr (_root_.spectrum.notMem_iff.mp hnot.2), hzP⟩
  have hC₁ := isSpectralCycle_of_isIn (Cycle.isIn_iff.mpr fun z hz ↦ ⟨Cycle.isIn_iff.mp hCU hz,
    _root_.spectrum.notMem_iff.mpr (_root_.spectrum.mem_resolventSet_iff.mp (hres_trace z hz).1)⟩)
    fun z hz ↦ hC.windingNumber_eq_one z (by rw [spectrum_prodDiagOp]; exact Or.inl hz)
  have hC₂ := isSpectralCycle_of_isIn (Cycle.isIn_iff.mpr fun z hz ↦ ⟨Cycle.isIn_iff.mp hCU hz,
    _root_.spectrum.notMem_iff.mpr (_root_.spectrum.mem_resolventSet_iff.mp (hres_trace z hz).2.1)⟩)
    fun z hz ↦ hC.windingNumber_eq_one z (by rw [spectrum_prodDiagOp]; exact Or.inr hz)
  rw [ContinuousLinearMap.holoCalc_eq_rieszIntegral hU hφ hC hCU hnull,
    ContinuousLinearMap.holoCalc_eq_rieszIntegral hU hφ hC₁ hCU hnull,
    ContinuousLinearMap.holoCalc_eq_rieszIntegral hU hφ hC₂ hCU hnull,
    LinearPMap.rieszIntegral_def, LinearPMap.rieszIntegral_def, LinearPMap.rieszIntegral_def]
  let G : ℂ → (E →L[ℂ] E) × (F →L[ℂ] F) := fun z ↦
    (φ z • _root_.resolvent T₁ z, φ z • _root_.resolvent T₂ z)
  have hcont_pair : ContinuousOn G C.trace :=
    ((hφ.continuousOn.mono (Cycle.isIn_iff.mp hCU)).smul
      ((_root_.spectrum.differentiableOn_resolvent T₁).continuousOn.mono
        fun z hz ↦ (hres_trace z hz).1)).prodMk
      ((hφ.continuousOn.mono (Cycle.isIn_iff.mp hCU)).smul
        ((_root_.spectrum.differentiableOn_resolvent T₂).continuousOn.mono
          fun z hz ↦ (hres_trace z hz).2.1))
  have hint_pair : ∀ γ ∈ FreeAbelianGroup.support C,
      IntervalIntegrable (fun t ↦ deriv γ t • G (γ t)) volume γ.a γ.b :=
    fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont_pair hγ
  have hcongr : Cycle.integral
      (fun z ↦ φ z • ((prodDiagOp T₁ T₂).toLinearMap.toPMap ⊤).resolvent z) C =
      Cycle.integral (fun z ↦ prodDiagOpCLM (G z)) C := by
    refine Cycle.integral_congr fun z hz ↦ ?_
    obtain ⟨hz₁, hz₂, hzP⟩ := hres_trace z hz
    rw [(prodDiagOp T₁ T₂).resolvent_toPMap_top hzP, resolvent_prodDiagOp hz₁ hz₂,
      prodDiagOpCLM_apply, prodDiagOp_smul]
  rw [hcongr, Cycle.integral_comp_comm hint_pair prodDiagOpCLM, ← map_smul prodDiagOpCLM,
    prodDiagOpCLM_apply]
  congr 1
  · have hfst := Cycle.integral_comp_comm hint_pair
        (ContinuousLinearMap.fst ℂ (E →L[ℂ] E) (F →L[ℂ] F))
    change Cycle.integral (fun z ↦ (G z).1) C = (Cycle.integral G C).1 at hfst
    change (2 * Real.pi * Complex.I)⁻¹ • (Cycle.integral G C).1 = _
    rw [← hfst]
    exact congrArg _ (Cycle.integral_congr fun z hz ↦ by
      rw [T₁.resolvent_toPMap_top (hres_trace z hz).1])
  · have hsnd := Cycle.integral_comp_comm hint_pair
        (ContinuousLinearMap.snd ℂ (E →L[ℂ] E) (F →L[ℂ] F))
    change Cycle.integral (fun z ↦ (G z).2) C = (Cycle.integral G C).2 at hsnd
    change (2 * Real.pi * Complex.I)⁻¹ • (Cycle.integral G C).2 = _
    rw [← hsnd]
    exact congrArg _ (Cycle.integral_congr fun z hz ↦ by
      rw [T₂.resolvent_toPMap_top (hres_trace z hz).2.1])

/-- **Holomorphic functional calculus evaluation for `2 × 2` circulant matrix multiplication**:
`F(M_Φ) = M_{F(Φ)}`. -/
theorem holoCalc_matrixMulOpBCF_circulant (φ₁ φ₂ : ℝ →ᵇ ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hTU : spectrum ℂ (matrixMulOpBCF (circulantBCF φ₁ φ₂)) ⊆ U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) (ψ₁ ψ₂ : ℝ →ᵇ ℂ)
    (hψ₁ : ∀ s : ℝ, ψ₁ s = (F (φ₁ s + φ₂ s) + F (φ₁ s - φ₂ s)) / 2)
    (hψ₂ : ∀ s : ℝ, ψ₂ s = (F (φ₁ s + φ₂ s) - F (φ₁ s - φ₂ s)) / 2) :
    ContinuousLinearMap.holoCalc U F (matrixMulOpBCF (circulantBCF φ₁ φ₂)) =
      matrixMulOpBCF (circulantBCF ψ₁ ψ₂) := by
  let e := hadamardLpEquiv
  refine e.conjStarAlgEquiv.injective ?_
  change e.conjStarAlgEquiv
      (ContinuousLinearMap.holoCalc U F (matrixMulOpBCF (circulantBCF φ₁ φ₂))) =
    e.conjStarAlgEquiv (matrixMulOpBCF (circulantBCF ψ₁ ψ₂))
  have hconj_calc : e.conjStarAlgEquiv
      (ContinuousLinearMap.holoCalc U F (matrixMulOpBCF (circulantBCF φ₁ φ₂))) =
      ContinuousLinearMap.holoCalc U F
        (e.conjStarAlgEquiv (matrixMulOpBCF (circulantBCF φ₁ φ₂))) :=
    (ContinuousLinearMap.holoCalc_conj e.toContinuousLinearEquiv hU hTU hF).symm
  rw [hconj_calc, conjStarAlgEquiv_hadamardLpEquiv_matrixMulOpBCF_circulant,
    conjStarAlgEquiv_hadamardLpEquiv_matrixMulOpBCF_circulant]
  have hspec_diag : spectrum ℂ (prodDiagOp
      (MeasureTheory.Lp.multiplicationOperator (E := ℂ) ((φ₁ + φ₂).toLpTop volume ℂ))
      (MeasureTheory.Lp.multiplicationOperator (E := ℂ) ((φ₁ - φ₂).toLpTop volume ℂ))) ⊆ U := by
    have hconj_spec : spectrum ℂ (e.conjStarAlgEquiv (matrixMulOpBCF (circulantBCF φ₁ φ₂))) =
        spectrum ℂ (matrixMulOpBCF (circulantBCF φ₁ φ₂)) :=
      AlgEquiv.spectrum_eq e.conjStarAlgEquiv.toAlgEquiv _
    rw [← conjStarAlgEquiv_hadamardLpEquiv_matrixMulOpBCF_circulant]
    exact hconj_spec.symm ▸ hTU
  rw [holoCalc_prodDiagOp hU hspec_diag hF]
  rw [spectrum_prodDiagOp] at hspec_diag
  have hspec_plus : spectrum ℂ (MeasureTheory.Lp.multiplicationOperator (E := ℂ)
      ((φ₁ + φ₂).toLpTop volume ℂ)) ⊆ U :=
    subset_union_left.trans hspec_diag
  have hspec_minus : spectrum ℂ (MeasureTheory.Lp.multiplicationOperator (E := ℂ)
      ((φ₁ - φ₂).toLpTop volume ℂ)) ⊆ U :=
    subset_union_right.trans hspec_diag
  rw [holoCalc_multiplicationOperator_toLpTop (φ₁ + φ₂) hU hspec_plus hF (ψ₁ + ψ₂) fun s ↦ by
      simp [hψ₁ s, hψ₂ s]; ring,
    holoCalc_multiplicationOperator_toLpTop (φ₁ - φ₂) hU hspec_minus hF (ψ₁ - ψ₂) fun s ↦ by
      simp [hψ₁ s, hψ₂ s]; ring]

private theorem cauchyIntegral_circulant_aux {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) {C : Cycle} (hCU : C.IsIn U) (hnull : C.IsNullHomologous U)
    {z₁ z₂ : ℂ} (hplus : z₂ + z₁ ∉ C.trace) (hminus : z₂ - z₁ ∉ C.trace)
    (hw_plus : Cycle.windingNumber (z₂ + z₁) C = 1)
    (hw_minus : Cycle.windingNumber (z₂ - z₁) C = 1) (sgn : ℂ) :
    (2 * Real.pi * Complex.I)⁻¹ • Cycle.integral (fun w ↦
        (2 : ℂ)⁻¹ • (F w / (w - (z₂ + z₁)) + sgn * (F w / (w - (z₂ - z₁))))) C =
      (F (z₂ + z₁) + sgn * F (z₂ - z₁)) / 2 := by
  have hne_plus : ∀ w ∈ C.trace, w - (z₂ + z₁) ≠ 0 :=
    fun w hw h0 ↦ hplus (sub_eq_zero.mp h0 ▸ hw)
  have hne_minus : ∀ w ∈ C.trace, w - (z₂ - z₁) ≠ 0 :=
    fun w hw h0 ↦ hminus (sub_eq_zero.mp h0 ▸ hw)
  have hFC : ContinuousOn F C.trace := hF.continuousOn.mono (Cycle.isIn_iff.mp hCU)
  have hc1 : ContinuousOn (fun w ↦ F w / (w - (z₂ + z₁))) C.trace :=
    hFC.div (continuousOn_id.sub continuousOn_const) hne_plus
  have hc2 : ContinuousOn (fun w ↦ sgn * (F w / (w - (z₂ - z₁)))) C.trace :=
    continuousOn_const.mul (hFC.div (continuousOn_id.sub continuousOn_const) hne_minus)
  have hadd := Cycle.integral_add hc1 hc2
  have hsmul : Cycle.integral (fun w ↦ sgn * (F w / (w - (z₂ - z₁)))) C =
      sgn • Cycle.integral (fun w ↦ F w / (w - (z₂ - z₁))) C :=
    Cycle.integral_smul sgn (fun w ↦ F w / (w - (z₂ - z₁))) C
  rw [Cycle.integral_smul, hadd, hsmul,
    Cycle.cauchyIntegralFormula_nullHomologous hU hF hCU hnull hplus,
    Cycle.cauchyIntegralFormula_nullHomologous hU hF hCU hnull hminus, hw_plus, hw_minus]
  simp only [smul_eq_mul, mul_one]
  field_simp [two_pi_I_ne_zero]

private lemma partial_fraction_diag_eq {w z₁ z₂ : ℂ} (h1 : w - (z₂ + z₁) ≠ 0)
    (h2 : w - (z₂ - z₁) ≠ 0) :
    (w - z₂) / ((w - z₂) ^ 2 - z₁ ^ 2) =
      (2 : ℂ)⁻¹ * (1 / (w - (z₂ + z₁)) + 1 * (1 / (w - (z₂ - z₁)))) := by
  have hfac : (w - z₂) ^ 2 - z₁ ^ 2 = (w - (z₂ + z₁)) * (w - (z₂ - z₁)) := by ring
  rw [hfac]; field_simp [h1, h2]; ring

private lemma partial_fraction_offDiag_eq {w z₁ z₂ : ℂ} (h1 : w - (z₂ + z₁) ≠ 0)
    (h2 : w - (z₂ - z₁) ≠ 0) :
    z₁ / ((w - z₂) ^ 2 - z₁ ^ 2) =
      (2 : ℂ)⁻¹ * (1 / (w - (z₂ + z₁)) + (-1) * (1 / (w - (z₂ - z₁)))) := by
  have hfac : (w - z₂) ^ 2 - z₁ ^ 2 = (w - (z₂ + z₁)) * (w - (z₂ - z₁)) := by ring
  rw [hfac]; field_simp [h1, h2]; ring

/-- Partial-fraction Cauchy contour integral formula for the diagonal entry `F₁(z₁, z₂)`:
`(2πi)⁻¹ ∮_C F(λ) (λ - z₂) / ((λ - z₂)² - z₁²) dλ = (F(z₂ + z₁) + F(z₂ - z₁)) / 2`. -/
theorem cauchyIntegral_circulant_diag {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) {C : Cycle} (hCU : C.IsIn U) (hnull : C.IsNullHomologous U)
    {z₁ z₂ : ℂ} (hplus : z₂ + z₁ ∉ C.trace) (hminus : z₂ - z₁ ∉ C.trace)
    (hw_plus : Cycle.windingNumber (z₂ + z₁) C = 1)
    (hw_minus : Cycle.windingNumber (z₂ - z₁) C = 1) :
    (2 * Real.pi * Complex.I)⁻¹ •
        Cycle.integral (fun w ↦ F w * ((w - z₂) / ((w - z₂) ^ 2 - z₁ ^ 2))) C =
      (F (z₂ + z₁) + F (z₂ - z₁)) / 2 := by
  have hcongr : Cycle.integral (fun w ↦ F w * ((w - z₂) / ((w - z₂) ^ 2 - z₁ ^ 2))) C =
      Cycle.integral (fun w ↦ (2 : ℂ)⁻¹ •
        (F w / (w - (z₂ + z₁)) + 1 * (F w / (w - (z₂ - z₁))))) C :=
    Cycle.integral_congr fun w hw ↦ by
      rw [partial_fraction_diag_eq (fun h ↦ hplus (sub_eq_zero.mp h ▸ hw))
        (fun h ↦ hminus (sub_eq_zero.mp h ▸ hw)), smul_eq_mul]; ring
  rw [hcongr, cauchyIntegral_circulant_aux hU hF hCU hnull hplus hminus hw_plus hw_minus 1, one_mul]

/-- Partial-fraction Cauchy contour integral formula for the corrected off-diagonal entry
`F₂⁺(z₁, z₂)` (using `+z₁`):
`(2πi)⁻¹ ∮_C F(λ) z₁ / ((λ - z₂)² - z₁²) dλ = (F(z₂ + z₁) - F(z₂ - z₁)) / 2`. -/
theorem cauchyIntegral_circulant_offDiag {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) {C : Cycle} (hCU : C.IsIn U) (hnull : C.IsNullHomologous U)
    {z₁ z₂ : ℂ} (hplus : z₂ + z₁ ∉ C.trace) (hminus : z₂ - z₁ ∉ C.trace)
    (hw_plus : Cycle.windingNumber (z₂ + z₁) C = 1)
    (hw_minus : Cycle.windingNumber (z₂ - z₁) C = 1) :
    (2 * Real.pi * Complex.I)⁻¹ •
        Cycle.integral (fun w ↦ F w * (z₁ / ((w - z₂) ^ 2 - z₁ ^ 2))) C =
      (F (z₂ + z₁) - F (z₂ - z₁)) / 2 := by
  have hcongr : Cycle.integral (fun w ↦ F w * (z₁ / ((w - z₂) ^ 2 - z₁ ^ 2))) C =
      Cycle.integral (fun w ↦ (2 : ℂ)⁻¹ •
        (F w / (w - (z₂ + z₁)) + (-1) * (F w / (w - (z₂ - z₁))))) C :=
    Cycle.integral_congr fun w hw ↦ by
      rw [partial_fraction_offDiag_eq (fun h ↦ hplus (sub_eq_zero.mp h ▸ hw))
        (fun h ↦ hminus (sub_eq_zero.mp h ▸ hw)), smul_eq_mul]; ring
  rw [hcongr, cauchyIntegral_circulant_aux hU hF hCU hnull hplus hminus hw_plus hw_minus (-1)]
  ring

/-- Evaluation of the negated off-diagonal contour integral with `-z₁`:
`(2πi)⁻¹ ∮_C F(λ) (-z₁) / ((λ - z₂)² - z₁²) dλ = -(F(z₂ + z₁) - F(z₂ - z₁)) / 2`. -/
theorem cauchyIntegral_circulant_offDiag_neg {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) {C : Cycle} (hCU : C.IsIn U) (hnull : C.IsNullHomologous U)
    {z₁ z₂ : ℂ} (hplus : z₂ + z₁ ∉ C.trace) (hminus : z₂ - z₁ ∉ C.trace)
    (hw_plus : Cycle.windingNumber (z₂ + z₁) C = 1)
    (hw_minus : Cycle.windingNumber (z₂ - z₁) C = 1) :
    (2 * Real.pi * Complex.I)⁻¹ •
        Cycle.integral (fun w ↦ F w * (-z₁ / ((w - z₂) ^ 2 - z₁ ^ 2))) C =
      -(F (z₂ + z₁) - F (z₂ - z₁)) / 2 := by
  have hcongr : Cycle.integral (fun w ↦ F w * (-z₁ / ((w - z₂) ^ 2 - z₁ ^ 2))) C =
      (-1 : ℂ) • Cycle.integral (fun w ↦ F w * (z₁ / ((w - z₂) ^ 2 - z₁ ^ 2))) C := by
    rw [← Cycle.integral_smul]
    refine Cycle.integral_congr fun w _ ↦ ?_
    simp only [smul_eq_mul, neg_div]; ring
  rw [hcongr, smul_comm, cauchyIntegral_circulant_offDiag hU hF hCU hnull hplus hminus hw_plus
    hw_minus]
  simp only [smul_eq_mul, neg_one_mul, neg_div]
end HolomorphicCalculus
end Papers.arxiv_2306_14000

end
