module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengjing Wang, Peipei Tang, Wenling He,
   Meixia Lin, "Learning the Hub Graphical Lasso Model with the Structured Sparsity via an
   Efficient Algorithm", arXiv:2308.08852, https://arxiv.org/abs/2308.08852, DOI:
   https://doi.org/10.1007/s10915-025-02922-0. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_08852/README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

/-!
# Hub Graphical Lasso Spaces, Operators, Penalties, and Variational Formulations

This module defines the Euclidean matrix and product spaces, symmetrization and off-diagonal
column-stacking continuous linear operators together with their Hilbert adjoints, the graphical
lasso and discriminated hub group-lasso regularizers, Fenchel conjugates, primal and dual
optimization problems, Lagrangians, augmented Lagrangians, constraint qualifications, and
Karush–Kuhn–Tucker optimality conditions for the discriminated hub graphical lasso model. All
declarations and proofs rely solely on standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_08852

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius NNReal

/-! ### Matrix and Product Euclidean Spaces -/

/-- Scoped Frobenius inner product on real matrices aligned with `Matrix.frobeniusNormedSpace`. -/
scoped instance (priority := default + 1) instMatrixFrobeniusInnerProductSpace
    (m n : Type*) [Fintype m] [Fintype n] : InnerProductSpace ℝ (Matrix m n ℝ) where
  norm_smul_le := Matrix.frobeniusNormedSpace.norm_smul_le
  inner A B := ∑ i, ∑ j, A i j * B i j
  norm_sq_eq_re_inner A := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp [Real.norm_eq_abs, sq]
  conj_inner_symm _ _ := by
    simpa only [conj_trivial] using
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  add_left _ _ _ := by simp [add_mul, Finset.sum_add_distrib]
  smul_left _ _ _ := by simp [mul_assoc, Finset.mul_sum]

@[grind =] theorem inner_matrix_apply {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = ∑ i, ∑ j, A i j * B i j := by rfl

/-- Space of real symmetric `p × p` matrices equipped with the Frobenius inner product and norm. -/
abbrev SymMatrix (p : ℕ) : Type := selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)

/-- Align `SeminormedAddCommGroup` on `SymMatrix p` with `TauCeti`'s Frobenius norm. -/
scoped instance (priority := default + 1) instSymMatrixSeminormedAddCommGroup (p : ℕ) :
    SeminormedAddCommGroup (SymMatrix p) :=
  (TauCeti.symmetricMatrixNormedAddCommGroup p).toSeminormedAddCommGroup

/-- Block-column Euclidean space of `p` column vectors in `ℝ^p` under the `ℓ₂` product norm. -/
abbrev OffDiagBlockSpace (p : ℕ) : Type := PiLp 2 (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin p))
/-- Primal Hilbert space `𝕊^p × 𝕊^p × 𝕄^p` for triples `(Θ, Z, V)` under the `ℓ₂` product norm. -/
abbrev PrimalSpace (p : ℕ) : Type :=
  WithLp 2 (SymMatrix p × WithLp 2 (SymMatrix p × Matrix (Fin p) (Fin p) ℝ))
/-- Dual Hilbert space `𝕊^p × 𝕊^p × 𝕊^p × 𝕄^p` for quadruples `(Y, Ω, Γ, Λ)` under `ℓ₂`. -/
abbrev DualSpace (p : ℕ) : Type :=
  WithLp 2
    (SymMatrix p × WithLp 2 (SymMatrix p × WithLp 2 (SymMatrix p × Matrix (Fin p) (Fin p) ℝ)))

section
variable {p : ℕ}
theorem isSymm_coe_symMatrix (X : SymMatrix p) : (X : Matrix (Fin p) (Fin p) ℝ).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (selfAdjoint.isHermitian_coe X)
@[simp, grind =] theorem norm_coe_symMatrix (X : SymMatrix p) :
    ‖(X : Matrix (Fin p) (Fin p) ℝ)‖ = ‖X‖ := by rfl
@[simp, grind =] theorem coe_inner_symMatrix (A B : SymMatrix p) :
    ⟪(A : Matrix (Fin p) (Fin p) ℝ), (B : Matrix (Fin p) (Fin p) ℝ)⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [selfAdjoint.coe_inner, Matrix.frobenius_real_inner_eq_sum_mul, inner_matrix_apply]

/-- Constructor assembling `(Θ, Z, V)` into an element of `PrimalSpace p`. -/
def mkPrimal (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) : PrimalSpace p :=
  WithLp.toLp 2 (Θ, WithLp.toLp 2 (Z, V))
/-- First symmetric matrix component `Θ` of a primal triple in `PrimalSpace p`. -/
def primalTheta (X : PrimalSpace p) : SymMatrix p := (WithLp.ofLp X).1
/-- Second symmetric matrix component `Z` of a primal triple in `PrimalSpace p`. -/
def primalZ (X : PrimalSpace p) : SymMatrix p := (WithLp.ofLp (WithLp.ofLp X).2).1
/-- Square matrix component `V` of a primal triple in `PrimalSpace p`. -/
def primalV (X : PrimalSpace p) : Matrix (Fin p) (Fin p) ℝ := (WithLp.ofLp (WithLp.ofLp X).2).2

section
variable (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (X Y : PrimalSpace p)
theorem mkPrimal_def : mkPrimal Θ Z V = WithLp.toLp 2 (Θ, WithLp.toLp 2 (Z, V)) := by rfl
theorem primalTheta_def : primalTheta X = (WithLp.ofLp X).1 := by rfl
theorem primalZ_def : primalZ X = (WithLp.ofLp (WithLp.ofLp X).2).1 := by rfl
theorem primalV_def : primalV X = (WithLp.ofLp (WithLp.ofLp X).2).2 := by rfl
@[simp, grind =] theorem primalTheta_mkPrimal : primalTheta (mkPrimal Θ Z V) = Θ := by rfl
@[simp, grind =] theorem primalZ_mkPrimal : primalZ (mkPrimal Θ Z V) = Z := by rfl
@[simp, grind =] theorem primalV_mkPrimal : primalV (mkPrimal Θ Z V) = V := by rfl
@[simp, grind =] theorem mkPrimal_eta : mkPrimal (primalTheta X) (primalZ X) (primalV X) = X := by
  rfl
@[simp] theorem primalTheta_sub : primalTheta (X - Y) = primalTheta X - primalTheta Y := by rfl
@[simp] theorem primalZ_sub : primalZ (X - Y) = primalZ X - primalZ Y := by rfl
@[simp] theorem primalV_sub : primalV (X - Y) = primalV X - primalV Y := by rfl
theorem inner_primalSpace : ⟪X, Y⟫_ℝ = ⟪primalTheta X, primalTheta Y⟫_ℝ +
    ⟪primalZ X, primalZ Y⟫_ℝ + ⟪primalV X, primalV Y⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, ← add_assoc]; rfl
theorem norm_primalSpace_sq :
    ‖X‖ ^ 2 = ‖primalTheta X‖ ^ 2 + ‖primalZ X‖ ^ 2 + ‖primalV X‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, ← add_assoc]; rfl
@[simp, grind =] theorem norm_mkPrimal_sq :
    ‖mkPrimal Θ Z V‖ ^ 2 = ‖Θ‖ ^ 2 + ‖Z‖ ^ 2 + ‖V‖ ^ 2 := norm_primalSpace_sq (mkPrimal Θ Z V)
end
theorem primalSpace_ext {X Y : PrimalSpace p} (hΘ : primalTheta X = primalTheta Y)
    (hZ : primalZ X = primalZ Y) (hV : primalV X = primalV Y) : X = Y := by
  rw [← mkPrimal_eta X, ← mkPrimal_eta Y, hΘ, hZ, hV]

/-- Constructor assembling `(Y, Ω, Γ, Λ)` into an element of `DualSpace p`. -/
def mkDual (Y Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) : DualSpace p :=
  WithLp.toLp 2 (Y, WithLp.toLp 2 (Ω, WithLp.toLp 2 (Γ, Λ)))
/-- Multiplier component `Y` of a dual quadruple in `DualSpace p`. -/
def dualY (X : DualSpace p) : SymMatrix p := (WithLp.ofLp X).1
/-- Positive-definite barrier variable `Ω` of a dual quadruple in `DualSpace p`. -/
def dualOmega (X : DualSpace p) : SymMatrix p := (WithLp.ofLp (WithLp.ofLp X).2).1
/-- Graphical-lasso conjugate variable `Γ` of a dual quadruple in `DualSpace p`. -/
def dualGamma (X : DualSpace p) : SymMatrix p := (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp X).2).2).1
/-- Hub-penalty conjugate variable `Λ` of a dual quadruple in `DualSpace p`. -/
def dualLambda (X : DualSpace p) : Matrix (Fin p) (Fin p) ℝ :=
  (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp X).2).2).2
section
variable (Y Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) (X X' : DualSpace p)
theorem mkDual_def :
    mkDual Y Ω Γ Λ = WithLp.toLp 2 (Y, WithLp.toLp 2 (Ω, WithLp.toLp 2 (Γ, Λ))) := by rfl
theorem dualY_def : dualY X = (WithLp.ofLp X).1 := by rfl
theorem dualOmega_def : dualOmega X = (WithLp.ofLp (WithLp.ofLp X).2).1 := by rfl
theorem dualGamma_def : dualGamma X = (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp X).2).2).1 := by rfl
theorem dualLambda_def : dualLambda X = (WithLp.ofLp (WithLp.ofLp (WithLp.ofLp X).2).2).2 := by rfl
@[simp, grind =] theorem dualY_mkDual : dualY (mkDual Y Ω Γ Λ) = Y := by rfl
@[simp, grind =] theorem dualOmega_mkDual : dualOmega (mkDual Y Ω Γ Λ) = Ω := by rfl
@[simp, grind =] theorem dualGamma_mkDual : dualGamma (mkDual Y Ω Γ Λ) = Γ := by rfl
@[simp, grind =] theorem dualLambda_mkDual : dualLambda (mkDual Y Ω Γ Λ) = Λ := by rfl
@[simp, grind =] theorem mkDual_eta :
    mkDual (dualY X) (dualOmega X) (dualGamma X) (dualLambda X) = X := by rfl
@[simp] theorem dualY_sub : dualY (X - X') = dualY X - dualY X' := by rfl
@[simp] theorem dualOmega_sub : dualOmega (X - X') = dualOmega X - dualOmega X' := by rfl
@[simp] theorem dualGamma_sub : dualGamma (X - X') = dualGamma X - dualGamma X' := by rfl
@[simp] theorem dualLambda_sub : dualLambda (X - X') = dualLambda X - dualLambda X' := by rfl
theorem inner_dualSpace : ⟪X, X'⟫_ℝ = ⟪dualY X, dualY X'⟫_ℝ + ⟪dualOmega X, dualOmega X'⟫_ℝ +
    ⟪dualGamma X, dualGamma X'⟫_ℝ + ⟪dualLambda X, dualLambda X'⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
    ← add_assoc, ← add_assoc]; rfl
theorem norm_dualSpace_sq :
    ‖X‖ ^ 2 = ‖dualY X‖ ^ 2 + ‖dualOmega X‖ ^ 2 + ‖dualGamma X‖ ^ 2 + ‖dualLambda X‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2, ← add_assoc, ← add_assoc]; rfl
@[simp, grind =] theorem norm_mkDual_sq :
    ‖mkDual Y Ω Γ Λ‖ ^ 2 = ‖Y‖ ^ 2 + ‖Ω‖ ^ 2 + ‖Γ‖ ^ 2 + ‖Λ‖ ^ 2 :=
  norm_dualSpace_sq (mkDual Y Ω Γ Λ)
end
theorem dualSpace_ext {X X' : DualSpace p} (hY : dualY X = dualY X')
    (hΩ : dualOmega X = dualOmega X') (hΓ : dualGamma X = dualGamma X')
    (hΛ : dualLambda X = dualLambda X') : X = X' := by
  rw [← mkDual_eta X, ← mkDual_eta X', hY, hΩ, hΓ, hΛ]

/-- Bundle a real symmetric `p × p` matrix into `SymMatrix p`. -/
def symOfIsSymm {X : Matrix (Fin p) (Fin p) ℝ} (hX : X.IsSymm) : SymMatrix p :=
  ⟨X, Matrix.isHermitian_iff_isSymm.mpr hX⟩
theorem symOfIsSymm_def {X : Matrix (Fin p) (Fin p) ℝ} (hX : X.IsSymm) :
    symOfIsSymm hX = ⟨X, Matrix.isHermitian_iff_isSymm.mpr hX⟩ := by rfl
@[simp, grind =] theorem coe_symOfIsSymm {X : Matrix (Fin p) (Fin p) ℝ} (hX : X.IsSymm) :
    ((symOfIsSymm hX : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) = X := by rfl
/-- Symmetric part `(1 / 2) • (X + Xᵀ)` of a square real matrix `X` in `SymMatrix p`. -/
def symPart (X : Matrix (Fin p) (Fin p) ℝ) : SymMatrix p :=
  symOfIsSymm (X := (1 / 2 : ℝ) • (X + Xᵀ)) (by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm])
theorem symPart_def (X : Matrix (Fin p) (Fin p) ℝ) :
    ((symPart X : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) = (1 / 2 : ℝ) • (X + Xᵀ) := by rfl
@[simp, grind =] theorem coe_symPart (X : Matrix (Fin p) (Fin p) ℝ) :
    ((symPart X : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) = (1 / 2 : ℝ) • (X + Xᵀ) := by rfl
@[simp] theorem symPart_coe (Y : SymMatrix p) : symPart (Y : Matrix (Fin p) (Fin p) ℝ) = Y := by
  ext i j; simp [coe_symPart]; ring
@[simp] theorem symPart_transpose (X : Matrix (Fin p) (Fin p) ℝ) : symPart Xᵀ = symPart X := by
  ext i j; simp [coe_symPart, add_comm]
/-- Diagonal matrix `Matrix.diagonal d` bundled in `SymMatrix p`. -/
def symDiag (d : Fin p → ℝ) : SymMatrix p := symOfIsSymm (Matrix.isSymm_diagonal d)
theorem symDiag_def (d : Fin p → ℝ) : symDiag d = symOfIsSymm (Matrix.isSymm_diagonal d) := by rfl
@[simp, grind =] theorem coe_symDiag (d : Fin p → ℝ) :
    ((symDiag d : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) = Matrix.diagonal d := by rfl
/-- Off-diagonal part `X - diag(X)` obtained by zeroing all diagonal entries of `X`. -/
def offDiagMatrix (X : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  X - Matrix.diagonal (Matrix.diag X)
theorem offDiagMatrix_def (X : Matrix (Fin p) (Fin p) ℝ) :
    offDiagMatrix X = X - Matrix.diagonal (Matrix.diag X) := by rfl
@[simp, grind =] theorem offDiagMatrix_apply (X : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    offDiagMatrix X i j = if i = j then 0 else X i j := by
  rw [offDiagMatrix_def, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diag_apply]
  split_ifs with h <;> simp [h]
@[simp] theorem offDiagMatrix_zero : offDiagMatrix (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  ext i j; simp
@[simp] theorem offDiagMatrix_transpose (X : Matrix (Fin p) (Fin p) ℝ) :
    (offDiagMatrix X)ᵀ = offDiagMatrix Xᵀ := by ext i j; simp [eq_comm]
@[simp] theorem offDiagMatrix_idem (X : Matrix (Fin p) (Fin p) ℝ) :
    offDiagMatrix (offDiagMatrix X) = offDiagMatrix X := by
  ext i j; by_cases hij : i = j <;> simp [hij]
end
/-- Identity matrix in `SymMatrix p`. -/
def symOne (p : ℕ) : SymMatrix p := symOfIsSymm Matrix.isSymm_one
theorem symOne_def (p : ℕ) : symOne p = symOfIsSymm Matrix.isSymm_one := by rfl
@[simp, grind =] theorem coe_symOne (p : ℕ) :
    ((symOne p : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) = 1 := by rfl

/-! ### Symmetrization and Off-Diagonal Column-Stacking Operators -/
private lemma frobenius_norm_sq_real {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin p, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_matrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm
/-- Continuous linear symmetrization sum operator `V ↦ V + Vᵀ` from `𝕄^p` into `𝕊^p`. -/
def symSumCLM (p : ℕ) : Matrix (Fin p) (Fin p) ℝ →L[ℝ] SymMatrix p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦ symOfIsSymm (X := V + Vᵀ) (by
        rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_transpose, add_comm])
      map_add' := fun _ _ ↦ by ext i j; simp [add_add_add_comm]
      map_smul' := fun _ _ ↦ by ext i j; simp [mul_add] }
theorem symSumCLM_def (p : ℕ) (V : Matrix (Fin p) (Fin p) ℝ) :
    ((symSumCLM p V : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) = V + Vᵀ := by rfl
/-- Continuous linear Hilbert adjoint `Y ↦ 2 • Y` of `symSumCLM p` from `𝕊^p` into `𝕄^p`. -/
def symSumAdjCLM (p : ℕ) : SymMatrix p →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ (2 : ℝ) • (Y : Matrix (Fin p) (Fin p) ℝ)
      map_add' := fun _ _ ↦ by rw [Submodule.coe_add, smul_add]
      map_smul' := fun _ _ ↦ by
        rw [Submodule.coe_smul, smul_smul, mul_comm, ← smul_smul, RingHom.id_apply] }
theorem symSumAdjCLM_def (p : ℕ) (Y : SymMatrix p) :
    symSumAdjCLM p Y = (2 : ℝ) • (Y : Matrix (Fin p) (Fin p) ℝ) := by rfl
section
variable {p : ℕ}
@[simp, grind =] theorem coe_symSumCLM_apply (V : Matrix (Fin p) (Fin p) ℝ) :
    ((symSumCLM p V : SymMatrix p) : Matrix (Fin p) (Fin p) ℝ) = V + Vᵀ := by rfl
@[simp] theorem symSumCLM_coe (Y : SymMatrix p) :
    symSumCLM p (Y : Matrix (Fin p) (Fin p) ℝ) = (2 : ℝ) • Y := by
  ext i j; simp [coe_symSumCLM_apply]; ring
@[simp, grind =] theorem symSumAdjCLM_apply (Y : SymMatrix p) :
    symSumAdjCLM p Y = (2 : ℝ) • (Y : Matrix (Fin p) (Fin p) ℝ) := by rfl
theorem isSymm_symSumAdjCLM (Y : SymMatrix p) : (symSumAdjCLM p Y).IsSymm := by
  rw [symSumAdjCLM_apply, Matrix.IsSymm, Matrix.transpose_smul, selfAdjoint.transpose_coe]
theorem transpose_symSumAdjCLM (Y : SymMatrix p) :
    (symSumAdjCLM p Y)ᵀ = symSumAdjCLM p Y := (isSymm_symSumAdjCLM Y).eq
theorem inner_symSumCLM_eq (V : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) :
    ⟪symSumCLM p V, Y⟫_ℝ = ⟪V, symSumAdjCLM p Y⟫_ℝ := by
  simp only [← coe_inner_symMatrix, coe_symSumCLM_apply, symSumAdjCLM_apply, inner_matrix_apply,
    Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib]
  have hswap : (∑ i : Fin p, ∑ j : Fin p, V j i * (Y : Matrix (Fin p) (Fin p) ℝ) i j) =
      ∑ i : Fin p, ∑ j : Fin p, V i j * (Y : Matrix (Fin p) (Fin p) ℝ) i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [selfAdjoint.coe_apply_comm Y j i]
  rw [hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem symSumCLM_symSumAdjCLM (Y : SymMatrix p) :
    symSumCLM p (symSumAdjCLM p Y) = (4 : ℝ) • Y := by
  rw [symSumAdjCLM_apply, map_smul, symSumCLM_coe, smul_smul]; norm_num
theorem norm_symSumAdjCLM (Y : SymMatrix p) : ‖symSumAdjCLM p Y‖ = 2 * ‖Y‖ := by
  rw [symSumAdjCLM_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    norm_coe_symMatrix]
/-- Continuous linear map extracting column `j` of `X` with diagonal entry `(j, j)` set to zero. -/
def offDiagColCLM (j : Fin p) : Matrix (Fin p) (Fin p) ℝ →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 fun i : Fin p ↦ if i = j then 0 else X i j
      map_add' := fun _ _ ↦ by ext i; by_cases hij : i = j <;> simp [hij]
      map_smul' := fun _ _ ↦ by ext i; by_cases hij : i = j <;> simp [hij] }
theorem offDiagColCLM_def (j : Fin p) (X : Matrix (Fin p) (Fin p) ℝ) :
    offDiagColCLM j X = WithLp.toLp 2 (fun i : Fin p ↦ if i = j then 0 else X i j) := by rfl
@[simp, grind =] theorem offDiagColCLM_apply (j : Fin p) (X : Matrix (Fin p) (Fin p) ℝ)
    (i : Fin p) : offDiagColCLM j X i = if i = j then 0 else X i j := by rfl
@[simp] theorem offDiagColCLM_offDiagMatrix (j : Fin p) (X : Matrix (Fin p) (Fin p) ℝ) :
    offDiagColCLM j (offDiagMatrix X) = offDiagColCLM j X := by
  ext i; by_cases hij : i = j <;> simp [hij]
theorem norm_offDiagColCLM_eq_colL2Norm (j : Fin p) (X : Matrix (Fin p) (Fin p) ℝ) :
    ‖offDiagColCLM j X‖ = (offDiagMatrix X).colL2Norm j := by
  refine (sq_eq_sq₀ (norm_nonneg _) ((offDiagMatrix X).colL2Norm_nonneg j)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Matrix.colL2Norm_sq]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Continuous linear Hilbert adjoint of `offDiagColCLM j`, placing `x` into column `j` off-diag. -/
def offDiagColAdjCLM (j : Fin p) : EuclideanSpace ℝ (Fin p) →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ Matrix.of fun i k ↦ if k = j ∧ i ≠ j then x i else 0
      map_add' := fun _ _ ↦ by ext i k; by_cases h : k = j ∧ i ≠ j <;> simp [h]
      map_smul' := fun _ _ ↦ by ext i k; by_cases h : k = j ∧ i ≠ j <;> simp [h] }
theorem offDiagColAdjCLM_def (j : Fin p) (x : EuclideanSpace ℝ (Fin p)) :
    offDiagColAdjCLM j x = Matrix.of (fun i k ↦ if k = j ∧ i ≠ j then x i else 0) := by rfl
@[simp, grind =] theorem offDiagColAdjCLM_apply (j : Fin p) (x : EuclideanSpace ℝ (Fin p))
    (i k : Fin p) : offDiagColAdjCLM j x i k = if k = j ∧ i ≠ j then x i else 0 := by rfl
theorem inner_offDiagColCLM_eq (j : Fin p) (X : Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ⟪offDiagColCLM j X, x⟫_ℝ = ⟪X, offDiagColAdjCLM j x⟫_ℝ := by
  rw [PiLp.inner_apply, inner_matrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · by_cases hij : i = j <;> simp [hij, mul_comm]
  · intro k _ hkj; simp [hkj]
  · exact fun h ↦ absurd (Finset.mem_univ j) h
@[simp] theorem adjoint_offDiagColCLM (j : Fin p) :
    ContinuousLinearMap.adjoint (offDiagColCLM j) = offDiagColAdjCLM j :=
  ((ContinuousLinearMap.eq_adjoint_iff (offDiagColAdjCLM j) (offDiagColCLM j)).mpr fun x X ↦
    (real_inner_comm X (offDiagColAdjCLM j x)).trans
      ((inner_offDiagColCLM_eq j X x).symm.trans (real_inner_comm x (offDiagColCLM j X)))).symm
end
@[simp] theorem adjoint_symSumCLM (p : ℕ) :
    ContinuousLinearMap.adjoint (symSumCLM p) = symSumAdjCLM p :=
  ((ContinuousLinearMap.eq_adjoint_iff (symSumAdjCLM p) (symSumCLM p)).mpr fun Y V ↦
    (real_inner_comm V (symSumAdjCLM p Y)).trans
      ((inner_symSumCLM_eq V Y).symm.trans (real_inner_comm Y (symSumCLM p V)))).symm
/-- Continuous linear operator stacking all `p` off-diagonal columns into `OffDiagBlockSpace p`. -/
def offDiagStackCLM (p : ℕ) : Matrix (Fin p) (Fin p) ℝ →L[ℝ] OffDiagBlockSpace p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 fun j : Fin p ↦ offDiagColCLM j X
      map_add' := fun _ _ ↦ by ext j i; simp [map_add]
      map_smul' := fun _ _ ↦ by ext j i; simp [map_smul] }
theorem offDiagStackCLM_def (p : ℕ) (X : Matrix (Fin p) (Fin p) ℝ) :
    offDiagStackCLM p X = WithLp.toLp 2 (fun j : Fin p ↦ offDiagColCLM j X) := by rfl
/-- Continuous linear Hilbert adjoint of `offDiagStackCLM p`, assembling `u` into an off-diagonal
matrix with `(i, j)`-entry `u j i` for `i ≠ j`. -/
def offDiagStackAdjCLM (p : ℕ) : OffDiagBlockSpace p →L[ℝ] Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ Matrix.of fun i j ↦ if i = j then 0 else u j i
      map_add' := fun _ _ ↦ by ext i j; by_cases hij : i = j <;> simp [hij]
      map_smul' := fun _ _ ↦ by ext i j; by_cases hij : i = j <;> simp [hij] }
theorem offDiagStackAdjCLM_def (p : ℕ) (u : OffDiagBlockSpace p) :
    offDiagStackAdjCLM p u = Matrix.of (fun i j ↦ if i = j then 0 else u j i) := by rfl
section
variable {p : ℕ}
@[simp, grind =] theorem offDiagStackCLM_apply (X : Matrix (Fin p) (Fin p) ℝ) (j : Fin p) :
    offDiagStackCLM p X j = offDiagColCLM j X := by rfl
@[simp, grind =] theorem offDiagStackAdjCLM_apply (u : OffDiagBlockSpace p) (i j : Fin p) :
    offDiagStackAdjCLM p u i j = if i = j then 0 else u j i := by rfl
theorem offDiagStackAdjCLM_eq_sum (u : OffDiagBlockSpace p) :
    offDiagStackAdjCLM p u = ∑ k : Fin p, offDiagColAdjCLM k (u k) := by
  ext i j; rw [Matrix.sum_apply, Finset.sum_eq_single j]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hkj; simp [Ne.symm hkj]
  · exact fun h ↦ absurd (Finset.mem_univ j) h
theorem inner_offDiagStackCLM_eq (X : Matrix (Fin p) (Fin p) ℝ) (u : OffDiagBlockSpace p) :
    ⟪offDiagStackCLM p X, u⟫_ℝ = ⟪X, offDiagStackAdjCLM p u⟫_ℝ := by
  rw [PiLp.inner_apply, offDiagStackAdjCLM_eq_sum, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ inner_offDiagColCLM_eq j X (u j)
@[simp, grind =] theorem offDiagStackAdjCLM_offDiagStackCLM (X : Matrix (Fin p) (Fin p) ℝ) :
    offDiagStackAdjCLM p (offDiagStackCLM p X) = offDiagMatrix X := by
  ext i j; by_cases hij : i = j <;> simp [hij]
@[grind =] theorem offDiagStackCLM_offDiagStackAdjCLM_apply (u : OffDiagBlockSpace p)
    (i j : Fin p) :
    offDiagStackCLM p (offDiagStackAdjCLM p u) i j = if j = i then 0 else u i j := by
  by_cases hji : j = i <;> simp [hji]
theorem offDiagStackCLM_offDiagStackAdjCLM_of_diag_zero {u : OffDiagBlockSpace p}
    (hu : ∀ i : Fin p, u i i = 0) : offDiagStackCLM p (offDiagStackAdjCLM p u) = u := by
  ext i j; by_cases hji : j = i
  · subst hji; simp [hu j]
  · simp [hji]
theorem norm_offDiagStackCLM (X : Matrix (Fin p) (Fin p) ℝ) :
    ‖offDiagStackCLM p X‖ = ‖offDiagMatrix X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, frobenius_norm_sq_real, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [offDiagStackCLM_apply, norm_offDiagColCLM_eq_colL2Norm, Matrix.colL2Norm_sq]
end
@[simp] theorem adjoint_offDiagStackCLM (p : ℕ) :
    ContinuousLinearMap.adjoint (offDiagStackCLM p) = offDiagStackAdjCLM p :=
  ((ContinuousLinearMap.eq_adjoint_iff (offDiagStackAdjCLM p) (offDiagStackCLM p)).mpr fun u X ↦
    (real_inner_comm X (offDiagStackAdjCLM p u)).trans
      ((inner_offDiagStackCLM_eq X u).symm.trans (real_inner_comm u (offDiagStackCLM p X)))).symm

/-! ### Regularizers, Hub Penalties, and Negative Log-Determinant Barrier -/
private lemma sum_ite_mem_mul {p : ℕ} (D : Finset (Fin p)) (a b : ℝ) (f : Fin p → ℝ) :
    (∑ j : Fin p, (if j ∈ D then b else a) * f j) = a * (∑ j ∈ Dᶜ, f j) + b * ∑ j ∈ D, f j := by
  rw [← Finset.sum_add_sum_compl D, Finset.mul_sum, Finset.mul_sum, add_comm]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_compl.mp hj])
    (Finset.sum_congr rfl fun j hj ↦ by simp [hj])
section
variable {p : ℕ}
/-- Extended-real negative log-determinant barrier on `SymMatrix p`. -/
def symNegLogDet (X : SymMatrix p) : EReal :=
  Matrix.negLogDetEReal (X : Matrix (Fin p) (Fin p) ℝ)
theorem symNegLogDet_def (X : SymMatrix p) :
    symNegLogDet X = Matrix.negLogDetEReal (X : Matrix (Fin p) (Fin p) ℝ) := by rfl
@[simp, grind =] theorem symNegLogDet_of_posDef {X : SymMatrix p}
    (hX : (X : Matrix (Fin p) (Fin p) ℝ).PosDef) :
    symNegLogDet X = ((-Real.log (X : Matrix (Fin p) (Fin p) ℝ).det : ℝ) : EReal) :=
  Matrix.negLogDetEReal_of_posDef hX
@[simp, grind =] theorem symNegLogDet_of_not_posDef {X : SymMatrix p}
    (hX : ¬ (X : Matrix (Fin p) (Fin p) ℝ).PosDef) : symNegLogDet X = ⊤ :=
  Matrix.negLogDetEReal_of_not_posDef hX
@[simp] theorem symNegLogDet_ne_bot (X : SymMatrix p) : symNegLogDet X ≠ ⊥ :=
  Matrix.negLogDetEReal_ne_bot (X : Matrix (Fin p) (Fin p) ℝ)
@[simp] theorem symNegLogDet_lt_top_iff (X : SymMatrix p) :
    symNegLogDet X < ⊤ ↔ (X : Matrix (Fin p) (Fin p) ℝ).PosDef :=
  Matrix.negLogDetEReal_lt_top_iff (X : Matrix (Fin p) (Fin p) ℝ)
@[simp] theorem symNegLogDet_eq_top_iff (X : SymMatrix p) :
    symNegLogDet X = ⊤ ↔ ¬ (X : Matrix (Fin p) (Fin p) ℝ).PosDef :=
  Matrix.negLogDetEReal_eq_top_iff (X : Matrix (Fin p) (Fin p) ℝ)
/-- Off-diagonal `ℓ₁` graphical lasso regularizer `lam₁ * ‖Z - diag(Z)‖₁` on `SymMatrix p`. -/
def glPenalty (lam₁ : ℝ) (Z : SymMatrix p) : ℝ :=
  lam₁ * (offDiagMatrix (Z : Matrix (Fin p) (Fin p) ℝ)).entryL1Norm
theorem glPenalty_def (lam₁ : ℝ) (Z : SymMatrix p) :
    glPenalty lam₁ Z = lam₁ * (offDiagMatrix (Z : Matrix (Fin p) (Fin p) ℝ)).entryL1Norm := by rfl
@[simp] theorem glPenalty_zero_right (lam₁ : ℝ) : glPenalty lam₁ (0 : SymMatrix p) = 0 := by
  simp [glPenalty_def]
theorem glPenalty_nonneg {lam₁ : ℝ} (h₁ : 0 ≤ lam₁) (Z : SymMatrix p) : 0 ≤ glPenalty lam₁ Z :=
  mul_nonneg h₁ (Matrix.entryL1Norm_nonneg _)
theorem glPenalty_eq_sum_offDiagCol (lam₁ : ℝ) (Z : SymMatrix p) : glPenalty lam₁ Z =
    ∑ j : Fin p, lam₁ * ∑ i : Fin p, |offDiagColCLM j (Z : Matrix (Fin p) (Fin p) ℝ) i| := by
  rw [glPenalty_def, Matrix.entryL1Norm_def, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (lam₁ * ·)
    (Finset.sum_congr rfl fun i _ ↦ by simp)
/-- Columnwise `ℓ₁` hub-discriminated weight vector (`lam₄` on `D`, `lam₂` outside `D`). -/
def hubWeight1 (D : Finset (Fin p)) (lam₂ lam₄ : ℝ) (j : Fin p) : ℝ := if j ∈ D then lam₄ else lam₂
/-- Columnwise `ℓ₂` hub-discriminated weight vector (`lam₅` on `D`, `lam₃` outside `D`). -/
def hubWeight2 (D : Finset (Fin p)) (lam₃ lam₅ : ℝ) (j : Fin p) : ℝ := if j ∈ D then lam₅ else lam₃
theorem hubWeight1_def (D : Finset (Fin p)) (lam₂ lam₄ : ℝ) :
    hubWeight1 D lam₂ lam₄ = fun j ↦ if j ∈ D then lam₄ else lam₂ := by rfl
theorem hubWeight2_def (D : Finset (Fin p)) (lam₃ lam₅ : ℝ) :
    hubWeight2 D lam₃ lam₅ = fun j ↦ if j ∈ D then lam₅ else lam₃ := by rfl
@[simp, grind =] theorem hubWeight1_apply (D : Finset (Fin p)) (lam₂ lam₄ : ℝ) (j : Fin p) :
    hubWeight1 D lam₂ lam₄ j = if j ∈ D then lam₄ else lam₂ := by rfl
@[simp, grind =] theorem hubWeight2_apply (D : Finset (Fin p)) (lam₃ lam₅ : ℝ) (j : Fin p) :
    hubWeight2 D lam₃ lam₅ j = if j ∈ D then lam₅ else lam₃ := by rfl
/-- Weighted off-diagonal column-wise `ℓ₁` regularizer. -/
def psiPenalty (w₁ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ j : Fin p, w₁ j * ∑ i : Fin p, |offDiagColCLM j V i|
/-- Weighted off-diagonal column-wise `ℓ₂` regularizer. -/
def phiPenalty (w₂ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ j : Fin p, w₂ j * ‖offDiagColCLM j V‖
theorem psiPenalty_def (w₁ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) :
    psiPenalty w₁ V = ∑ j : Fin p, w₁ j * ∑ i : Fin p, |offDiagColCLM j V i| := by rfl
theorem phiPenalty_def (w₂ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) :
    phiPenalty w₂ V = ∑ j : Fin p, w₂ j * ‖offDiagColCLM j V‖ := by rfl
theorem phiPenalty_eq_sum_colL2Norm (w₂ : Fin p → ℝ) (V : Matrix (Fin p) (Fin p) ℝ) :
    phiPenalty w₂ V = ∑ j : Fin p, w₂ j * (offDiagMatrix V).colL2Norm j := by
  rw [phiPenalty_def]; exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_offDiagColCLM_eq_colL2Norm]
/-- Discriminated hub group-lasso regularizer `psiPenalty + phiPenalty` on square matrices. -/
def hubGroupPenalty (D : Finset (Fin p)) (lam₂ lam₃ lam₄ lam₅ : ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  psiPenalty (hubWeight1 D lam₂ lam₄) V + phiPenalty (hubWeight2 D lam₃ lam₅) V
theorem hubGroupPenalty_def (D : Finset (Fin p)) (lam₂ lam₃ lam₄ lam₅ : ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) : hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V =
      psiPenalty (hubWeight1 D lam₂ lam₄) V + phiPenalty (hubWeight2 D lam₃ lam₅) V := by rfl
@[simp] theorem hubGroupPenalty_zero (D : Finset (Fin p)) (lam₂ lam₃ lam₄ lam₅ : ℝ) :
    hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  simp [hubGroupPenalty_def, psiPenalty_def, phiPenalty_def]
theorem hubGroupPenalty_nonneg {D : Finset (Fin p)} {lam₂ lam₃ lam₄ lam₅ : ℝ}
    (h₂ : 0 ≤ lam₂) (h₃ : 0 ≤ lam₃) (h₄ : 0 ≤ lam₄) (h₅ : 0 ≤ lam₅)
    (V : Matrix (Fin p) (Fin p) ℝ) : 0 ≤ hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V := by
  rw [hubGroupPenalty_def, psiPenalty_def, phiPenalty_def]
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (norm_nonneg _))
  · simp only [hubWeight1_apply]; split_ifs <;> assumption
  · simp only [hubWeight2_apply]; split_ifs <;> assumption
theorem hubGroupPenalty_eq_split_sum (D : Finset (Fin p)) (lam₂ lam₃ lam₄ lam₅ : ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) : hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V =
      lam₂ * (∑ j ∈ Dᶜ, ∑ i : Fin p, |offDiagMatrix V i j|) +
        lam₃ * (∑ j ∈ Dᶜ, (offDiagMatrix V).colL2Norm j) +
        lam₄ * (∑ j ∈ D, ∑ i : Fin p, |offDiagMatrix V i j|) +
        lam₅ * (∑ j ∈ D, (offDiagMatrix V).colL2Norm j) := by
  have hpsi : psiPenalty (hubWeight1 D lam₂ lam₄) V =
      ∑ j : Fin p, hubWeight1 D lam₂ lam₄ j * ∑ i : Fin p, |offDiagMatrix V i j| :=
    Finset.sum_congr rfl fun j _ ↦ congrArg (hubWeight1 D lam₂ lam₄ j * ·)
      (Finset.sum_congr rfl fun i _ ↦ by simp)
  rw [hubGroupPenalty_def, hpsi, phiPenalty_eq_sum_colL2Norm]
  simp only [hubWeight1_apply, hubWeight2_apply, sum_ite_mem_mul]; ring
@[simp] theorem hubGroupPenalty_empty (lam₂ lam₃ lam₄ lam₅ : ℝ) (V : Matrix (Fin p) (Fin p) ℝ) :
    hubGroupPenalty ∅ lam₂ lam₃ lam₄ lam₅ V =
      lam₂ * (offDiagMatrix V).entryL1Norm + lam₃ * ∑ j : Fin p, (offDiagMatrix V).colL2Norm j := by
  rw [hubGroupPenalty_eq_split_sum, Matrix.entryL1Norm_def, Finset.sum_comm]; simp
/-- Undiscriminated hub graphical lasso penalty over `(Z, V)` with `Θ = Z + V + Vᵀ`. -/
def hglPenalty (lam₁ lam₂ lam₃ : ℝ) (Θ : SymMatrix p) : ℝ :=
  sInf {r : ℝ | ∃ (Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ), Θ = Z + symSumCLM p V ∧
    r = glPenalty lam₁ Z + lam₂ * (offDiagMatrix V).entryL1Norm +
      lam₃ * ∑ j : Fin p, (offDiagMatrix V).colL2Norm j}
/-- Discriminated hub graphical lasso penalty over `(Z, V)` with `Θ = Z + V + Vᵀ`. -/
def dhglPenalty (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) (Θ : SymMatrix p) : ℝ :=
  sInf {r : ℝ | ∃ (Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ), Θ = Z + symSumCLM p V ∧
    r = glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V}
theorem hglPenalty_def (lam₁ lam₂ lam₃ : ℝ) (Θ : SymMatrix p) : hglPenalty lam₁ lam₂ lam₃ Θ =
    sInf {r : ℝ | ∃ (Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ), Θ = Z + symSumCLM p V ∧
      r = glPenalty lam₁ Z + lam₂ * (offDiagMatrix V).entryL1Norm +
        lam₃ * ∑ j : Fin p, (offDiagMatrix V).colL2Norm j} := by rfl
theorem dhglPenalty_def (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) (Θ : SymMatrix p) :
    dhglPenalty D lam₁ lam₂ lam₃ lam₄ lam₅ Θ =
      sInf {r : ℝ | ∃ (Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ), Θ = Z + symSumCLM p V ∧
        r = glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V} := by rfl
@[simp, grind =] theorem dhglPenalty_empty (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) (Θ : SymMatrix p) :
    dhglPenalty ∅ lam₁ lam₂ lam₃ lam₄ lam₅ Θ = hglPenalty lam₁ lam₂ lam₃ Θ := by
  rw [dhglPenalty_def, hglPenalty_def]; congr 1; ext r; simp [hubGroupPenalty_empty, add_assoc]
end
@[simp] theorem symNegLogDet_symOne (p : ℕ) : symNegLogDet (symOne p) = 0 := by
  rw [symNegLogDet_def, coe_symOne, Matrix.negLogDetEReal_one]

/-! ### Conjugates, Primal/Dual Problems, Lagrangians, Constraint Qualifications, and KKT -/
private lemma ereal_neg_three_add_sub {a b c : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (r : ℝ) : -a - b - c + (r : EReal) = -(a + b + c - (r : EReal)) := by
  induction a using EReal.rec
  · exact absurd rfl ha
  · induction b using EReal.rec
    · exact absurd rfl hb
    · induction c using EReal.rec
      · exact absurd rfl hc
      · simp only [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
      · simp [sub_eq_add_neg, ← EReal.coe_add]
    · simp [sub_eq_add_neg, EReal.top_add_of_ne_bot hc]
  · simp [sub_eq_add_neg, EReal.top_add_of_ne_bot hb, EReal.top_add_of_ne_bot hc]
/-- Feasible set `{X = (Θ, Z, V) | Θ = Z + (V + Vᵀ) ∧ Θ ⪰ 0}` of the primal problem. -/
def primalFeasibleSet (p : ℕ) : Set (PrimalSpace p) :=
  {X | primalTheta X = primalZ X + symSumCLM p (primalV X) ∧
    (primalTheta X : Matrix (Fin p) (Fin p) ℝ).PosSemidef}
theorem primalFeasibleSet_def (p : ℕ) : primalFeasibleSet p =
    {X | primalTheta X = primalZ X + symSumCLM p (primalV X) ∧
      (primalTheta X : Matrix (Fin p) (Fin p) ℝ).PosSemidef} := by rfl
@[simp, grind =] theorem mem_primalFeasibleSet_iff {p : ℕ} (X : PrimalSpace p) :
    X ∈ primalFeasibleSet p ↔ primalTheta X = primalZ X + symSumCLM p (primalV X) ∧
      (primalTheta X : Matrix (Fin p) (Fin p) ℝ).PosSemidef := by rfl
section
variable {p : ℕ} (S : SymMatrix p) (D : Finset (Fin p)) (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ)
/-- Fenchel conjugate of `glPenalty lam₁` on `SymMatrix p`. -/
def glConjugate (Y : SymMatrix p) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (SymMatrix p)) (fun Z ↦ (glPenalty lam₁ Z : EReal)) Y
/-- Fenchel conjugate of `hubGroupPenalty D lam₂ lam₃ lam₄ lam₅` on `Matrix (Fin p) (Fin p) ℝ`. -/
def hubGroupConjugate (Λ : Matrix (Fin p) (Fin p) ℝ) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (Matrix (Fin p) (Fin p) ℝ))
    (fun V ↦ (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V : EReal)) Λ
theorem glConjugate_def (Y : SymMatrix p) : glConjugate lam₁ Y =
    TauCeti.fenchelConjugate (innerₗ (SymMatrix p)) (fun Z ↦ (glPenalty lam₁ Z : EReal)) Y := by rfl
theorem hubGroupConjugate_def (Λ : Matrix (Fin p) (Fin p) ℝ) :
    hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ =
      TauCeti.fenchelConjugate (innerₗ (Matrix (Fin p) (Fin p) ℝ))
        (fun V ↦ (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V : EReal)) Λ := by rfl
@[simp] theorem glConjugate_ne_bot (Y : SymMatrix p) : glConjugate lam₁ Y ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot <| by
    rw [glConjugate_def, TauCeti.fenchelConjugate_apply]; exact le_iSup_of_le 0 (by simp)
@[simp] theorem hubGroupConjugate_ne_bot (Λ : Matrix (Fin p) (Fin p) ℝ) :
    hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot <| by
    rw [hubGroupConjugate_def, TauCeti.fenchelConjugate_apply]; exact le_iSup_of_le 0 (by simp)
/-- Extended-real primal objective of the discriminated hub graphical lasso problem. -/
def primalObj (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) : EReal :=
  ((⟪S, Θ⟫_ℝ + glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V : ℝ) : EReal) +
    symNegLogDet Θ
theorem primalObj_def (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) :
    primalObj S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V =
      ((⟪S, Θ⟫_ℝ + glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V : ℝ) : EReal) +
        symNegLogDet Θ := by rfl
/-- Primal optimality predicate for `X = (Θ, Z, V)` in `PrimalSpace p`. -/
def IsPrimalOptimal (X : PrimalSpace p) : Prop :=
  X ∈ primalFeasibleSet p ∧
    IsMinOn (fun X' : PrimalSpace p ↦
      primalObj S D lam₁ lam₂ lam₃ lam₄ lam₅ (primalTheta X') (primalZ X') (primalV X'))
      {X' : PrimalSpace p | primalTheta X' = primalZ X' + symSumCLM p (primalV X')} X
@[simp, grind =] theorem isPrimalOptimal_iff (X : PrimalSpace p) :
    IsPrimalOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X ↔ X ∈ primalFeasibleSet p ∧
      IsMinOn (fun X' : PrimalSpace p ↦
        primalObj S D lam₁ lam₂ lam₃ lam₄ lam₅ (primalTheta X') (primalZ X') (primalV X'))
        {X' : PrimalSpace p | primalTheta X' = primalZ X' + symSumCLM p (primalV X')} X := by rfl
theorem isPrimalOptimal_iff_isMinOn_primalFeasibleSet (X : PrimalSpace p) :
    IsPrimalOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X ↔ X ∈ primalFeasibleSet p ∧
      IsMinOn (fun X' : PrimalSpace p ↦
        primalObj S D lam₁ lam₂ lam₃ lam₄ lam₅ (primalTheta X') (primalZ X') (primalV X'))
        (primalFeasibleSet p) X := by
  rw [isPrimalOptimal_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin X' hX' ↦ hmin hX'.1, fun hmin X' hX' ↦ ?_⟩
  by_cases hpsd : (primalTheta X' : Matrix (Fin p) (Fin p) ℝ).PosSemidef
  · exact hmin ⟨hX', hpsd⟩
  · simp [primalObj_def, symNegLogDet_of_not_posDef fun hpd ↦ hpsd hpd.posSemidef]
/-- Lagrangian associated with the primal problem. -/
def primalLagrangian (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) : EReal :=
  ((⟪S, Θ⟫_ℝ + glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V -
      ⟪Y, Z + symSumCLM p V - Θ⟫_ℝ : ℝ) : EReal) + symNegLogDet Θ
theorem primalLagrangian_def (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (Y : SymMatrix p) :
    primalLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y =
      ((⟪S, Θ⟫_ℝ + glPenalty lam₁ Z + hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V -
          ⟪Y, Z + symSumCLM p V - Θ⟫_ℝ : ℝ) : EReal) + symNegLogDet Θ := by rfl
/-- Dual maximization objective in extended reals. -/
def dualMaxObj (Y Ω : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) : EReal :=
  -symNegLogDet Ω - glConjugate lam₁ Y - hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ + (p : EReal)
/-- Equivalent dual minimization objective in extended reals. -/
def dualMinObj (Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) : EReal :=
  symNegLogDet Ω + glConjugate lam₁ Γ + hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ - (p : EReal)
theorem dualMaxObj_def (Y Ω : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    dualMaxObj D lam₁ lam₂ lam₃ lam₄ lam₅ Y Ω Λ =
      -symNegLogDet Ω - glConjugate lam₁ Y - hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ +
        (p : EReal) := by rfl
theorem dualMinObj_def (Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ =
      symNegLogDet Ω + glConjugate lam₁ Γ + hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ Λ -
        (p : EReal) := by rfl
theorem dualMaxObj_eq_neg_dualMinObj (Y Ω : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ) :
    dualMaxObj D lam₁ lam₂ lam₃ lam₄ lam₅ Y Ω Λ =
      -dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Y Λ := by
  rw [dualMaxObj_def, dualMinObj_def, ← EReal.coe_natCast (n := p)]
  exact ereal_neg_three_add_sub (symNegLogDet_ne_bot Ω) (glConjugate_ne_bot lam₁ Y)
    (hubGroupConjugate_ne_bot D lam₂ lam₃ lam₄ lam₅ Λ) p
/-- Feasible set of the dual minimization problem in `DualSpace p`. -/
def dualFeasibleSet : Set (DualSpace p) :=
  {X | S - dualOmega X + dualY X = 0 ∧ dualGamma X - dualY X = 0 ∧
    dualLambda X - symSumAdjCLM p (dualY X) = 0 ∧
    (dualOmega X : Matrix (Fin p) (Fin p) ℝ).PosSemidef}
theorem dualFeasibleSet_def : dualFeasibleSet S =
    {X | S - dualOmega X + dualY X = 0 ∧ dualGamma X - dualY X = 0 ∧
      dualLambda X - symSumAdjCLM p (dualY X) = 0 ∧
      (dualOmega X : Matrix (Fin p) (Fin p) ℝ).PosSemidef} := by rfl
@[simp, grind =] theorem mem_dualFeasibleSet_iff (X : DualSpace p) : X ∈ dualFeasibleSet S ↔
    S - dualOmega X + dualY X = 0 ∧ dualGamma X - dualY X = 0 ∧
      dualLambda X - symSumAdjCLM p (dualY X) = 0 ∧
      (dualOmega X : Matrix (Fin p) (Fin p) ℝ).PosSemidef := by rfl
/-- Dual optimality predicate for `X = (Y, Ω, Γ, Λ)` in `DualSpace p`. -/
def IsDualOptimal (X : DualSpace p) : Prop :=
  X ∈ dualFeasibleSet S ∧
    IsMinOn (fun X' : DualSpace p ↦
      dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ (dualOmega X') (dualGamma X') (dualLambda X'))
      (dualFeasibleSet S) X
@[simp, grind =] theorem isDualOptimal_iff (X : DualSpace p) :
    IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X ↔ X ∈ dualFeasibleSet S ∧
      IsMinOn (fun X' : DualSpace p ↦
        dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ (dualOmega X') (dualGamma X') (dualLambda X'))
        (dualFeasibleSet S) X := by rfl
/-- Algebraic dual constraint qualification requiring a dual-feasible `X` with `dualOmega X ≻ 0`. -/
def HasDualCQ : Prop :=
  ∃ X : DualSpace p, (dualOmega X : Matrix (Fin p) (Fin p) ℝ).PosDef ∧ X ∈ dualFeasibleSet S
/-- Strong Slater dual constraint qualification requiring a dual-feasible `X` with `dualOmega X ≻ 0`
and finite conjugate values `glConjugate` and `hubGroupConjugate`. -/
def HasDualSlaterCQ : Prop :=
  ∃ X : DualSpace p, (dualOmega X : Matrix (Fin p) (Fin p) ℝ).PosDef ∧ X ∈ dualFeasibleSet S ∧
    glConjugate lam₁ (dualGamma X) < ⊤ ∧ hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ (dualLambda X) < ⊤
@[simp, grind =] theorem hasDualCQ_iff : HasDualCQ S ↔
    ∃ X : DualSpace p, (dualOmega X : Matrix (Fin p) (Fin p) ℝ).PosDef ∧
      X ∈ dualFeasibleSet S := by rfl
@[simp, grind =] theorem hasDualSlaterCQ_iff :
    HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅ ↔ ∃ X : DualSpace p,
      (dualOmega X : Matrix (Fin p) (Fin p) ℝ).PosDef ∧ X ∈ dualFeasibleSet S ∧
      glConjugate lam₁ (dualGamma X) < ⊤ ∧
      hubGroupConjugate D lam₂ lam₃ lam₄ lam₅ (dualLambda X) < ⊤ := by rfl
/-- Karush–Kuhn–Tucker optimality system for primal `(Θ, Z, V)` and dual `(Y, Ω)`. -/
def IsDhglKKT (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) (Y Ω : SymMatrix p) : Prop :=
  Z + symSumCLM p V = Θ ∧ S - Ω + Y = 0 ∧
    (Θ : Matrix (Fin p) (Fin p) ℝ) * (Ω : Matrix (Fin p) (Fin p) ℝ) = 1 ∧
    Y ∈ TauCeti.subdifferential (innerₗ (SymMatrix p))
      (fun Z' ↦ (glPenalty lam₁ Z' : EReal)) Z ∧
    symSumAdjCLM p Y ∈ TauCeti.subdifferential (innerₗ (Matrix (Fin p) (Fin p) ℝ))
      (fun V' ↦ (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V' : EReal)) V ∧
    (Θ : Matrix (Fin p) (Fin p) ℝ).PosSemidef ∧ (Ω : Matrix (Fin p) (Fin p) ℝ).PosSemidef
@[simp, grind =] theorem isDhglKKT_iff (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ)
    (Y Ω : SymMatrix p) : IsDhglKKT S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω ↔
      Z + symSumCLM p V = Θ ∧ S - Ω + Y = 0 ∧
        (Θ : Matrix (Fin p) (Fin p) ℝ) * (Ω : Matrix (Fin p) (Fin p) ℝ) = 1 ∧
        Y ∈ TauCeti.subdifferential (innerₗ (SymMatrix p))
          (fun Z' ↦ (glPenalty lam₁ Z' : EReal)) Z ∧
        symSumAdjCLM p Y ∈ TauCeti.subdifferential (innerₗ (Matrix (Fin p) (Fin p) ℝ))
          (fun V' ↦ (hubGroupPenalty D lam₂ lam₃ lam₄ lam₅ V' : EReal)) V ∧
        (Θ : Matrix (Fin p) (Fin p) ℝ).PosSemidef ∧
        (Ω : Matrix (Fin p) (Fin p) ℝ).PosSemidef := by rfl
/-- Lagrangian associated with the minimization form of the dual problem. -/
def dualLagrangian (Y Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ)
    (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) : EReal :=
  dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ -
    ((⟪Θ, S - Ω + Y⟫_ℝ + ⟪Z, Γ - Y⟫_ℝ + ⟪V, Λ - symSumAdjCLM p Y⟫_ℝ : ℝ) : EReal)
/-- Augmented Lagrangian associated with the minimization form of the dual problem. -/
def dualAugLagrangian (σ : ℝ) (Y Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ)
    (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) : EReal :=
  dualLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ Y Ω Γ Λ Θ Z V +
    (((σ / 2) * ‖S - Ω + Y‖ ^ 2 + (σ / 2) * ‖Γ - Y‖ ^ 2 +
        (σ / 2) * ‖Λ - symSumAdjCLM p Y‖ ^ 2 : ℝ) : EReal)
theorem dualLagrangian_def (Y Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ)
    (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) :
    dualLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ Y Ω Γ Λ Θ Z V =
      dualMinObj D lam₁ lam₂ lam₃ lam₄ lam₅ Ω Γ Λ -
        ((⟪Θ, S - Ω + Y⟫_ℝ + ⟪Z, Γ - Y⟫_ℝ + ⟪V, Λ - symSumAdjCLM p Y⟫_ℝ : ℝ) : EReal) := by rfl
theorem dualAugLagrangian_def (σ : ℝ) (Y Ω Γ : SymMatrix p) (Λ : Matrix (Fin p) (Fin p) ℝ)
    (Θ Z : SymMatrix p) (V : Matrix (Fin p) (Fin p) ℝ) :
    dualAugLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ σ Y Ω Γ Λ Θ Z V =
      dualLagrangian S D lam₁ lam₂ lam₃ lam₄ lam₅ Y Ω Γ Λ Θ Z V +
        (((σ / 2) * ‖S - Ω + Y‖ ^ 2 + (σ / 2) * ‖Γ - Y‖ ^ 2 +
            (σ / 2) * ‖Λ - symSumAdjCLM p Y‖ ^ 2 : ℝ) : EReal) := by rfl
end
section
variable {p : ℕ} {S : SymMatrix p} {D : Finset (Fin p)} {lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ}
theorem dualGamma_eq_of_mem_dualFeasibleSet {X : DualSpace p} (hX : X ∈ dualFeasibleSet S) :
    dualGamma X = dualY X := sub_eq_zero.mp hX.2.1
theorem dualOmega_eq_of_mem_dualFeasibleSet {X : DualSpace p} (hX : X ∈ dualFeasibleSet S) :
    dualOmega X = S + dualY X := by
  calc dualOmega X = dualOmega X + (S - dualOmega X + dualY X) := by rw [hX.1, add_zero]
    _ = S + dualY X := by abel
theorem dualLambda_eq_of_mem_dualFeasibleSet {X : DualSpace p} (hX : X ∈ dualFeasibleSet S) :
    dualLambda X = (2 : ℝ) • (dualY X : Matrix (Fin p) (Fin p) ℝ) := by
  rw [sub_eq_zero.mp hX.2.2.1, symSumAdjCLM_apply]
theorem isSymm_dualLambda_of_mem_dualFeasibleSet {X : DualSpace p} (hX : X ∈ dualFeasibleSet S) :
    (dualLambda X).IsSymm := by
  rw [sub_eq_zero.mp hX.2.2.1]; exact isSymm_symSumAdjCLM (dualY X)
theorem isDualOptimal_iff_isMaxOn_dualMaxObj (S : SymMatrix p) (D : Finset (Fin p))
    (lam₁ lam₂ lam₃ lam₄ lam₅ : ℝ) (X : DualSpace p) :
    IsDualOptimal S D lam₁ lam₂ lam₃ lam₄ lam₅ X ↔ X ∈ dualFeasibleSet S ∧
      IsMaxOn (fun X' : DualSpace p ↦
        dualMaxObj D lam₁ lam₂ lam₃ lam₄ lam₅ (dualY X') (dualOmega X') (dualLambda X'))
        (dualFeasibleSet S) X := by
  rw [isDualOptimal_iff]
  refine and_congr_right fun hX ↦ forall₂_congr fun X' hX' ↦ ?_
  simp only [Set.mem_ofPred_eq, dualGamma_eq_of_mem_dualFeasibleSet hX,
    dualGamma_eq_of_mem_dualFeasibleSet hX', dualMaxObj_eq_neg_dualMinObj]
  exact EReal.neg_le_neg_iff.symm
theorem HasDualSlaterCQ.hasDualCQ (h : HasDualSlaterCQ S D lam₁ lam₂ lam₃ lam₄ lam₅) :
    HasDualCQ S := let ⟨X, hΩ, hX, _, _⟩ := h; ⟨X, hΩ, hX⟩

theorem IsDhglKKT.posDef_theta {Θ Z : SymMatrix p} {V : Matrix (Fin p) (Fin p) ℝ}
    {Y Ω : SymMatrix p} (h : IsDhglKKT S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω) :
    (Θ : Matrix (Fin p) (Fin p) ℝ).PosDef :=
  h.2.2.2.2.2.1.posDef_iff_det_ne_zero.mpr fun hdet ↦ (zero_ne_one : (0 : ℝ) ≠ 1) <| by
    simpa [Matrix.det_mul, Matrix.det_one, hdet] using congrArg Matrix.det h.2.2.1
theorem IsDhglKKT.posDef_omega {Θ Z : SymMatrix p} {V : Matrix (Fin p) (Fin p) ℝ}
    {Y Ω : SymMatrix p} (h : IsDhglKKT S D lam₁ lam₂ lam₃ lam₄ lam₅ Θ Z V Y Ω) :
    (Ω : Matrix (Fin p) (Fin p) ℝ).PosDef :=
  h.2.2.2.2.2.2.posDef_iff_det_ne_zero.mpr fun hdet ↦ (zero_ne_one : (0 : ℝ) ≠ 1) <| by
    simpa [Matrix.det_mul, Matrix.det_one, hdet] using congrArg Matrix.det h.2.2.1
end

end Papers.arxiv_2308_08852
