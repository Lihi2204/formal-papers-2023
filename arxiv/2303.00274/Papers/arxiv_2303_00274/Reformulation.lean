module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Wang, "Locally Optimal Eigenvectors of
   Regular Simplex Tensors", arXiv:2303.00274, https://arxiv.org/abs/2303.00274v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00274.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Problem Reformulation, KKT System, and Block Stationary Carriers

This module formalizes the separable coordinate reformulation, KKT stationarity equivalence,
local optimality equivalences, and block stationary-point carriers of Lei Wang, *"Locally Optimal
Eigenvectors of Regular Simplex Tensors"* (`arXiv:2303.00274v1`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2303_00274.simplexCoordMap`, `Papers.arxiv_2303_00274.simplexCoordInv`,
  `Papers.arxiv_2303_00274.simplexCoordHomeomorph`: coordinate transformation and feasible-set
  homeomorphism between `CubicTensor.l2UnitSphere (n - 1)` and `reformulatedFeasibleSet n`.
- `Papers.arxiv_2303_00274.IsReformulatedKKT`,
  `Papers.arxiv_2303_00274.isZEigenpair_regularSimplexTensor_iff`: first-order KKT system and
  equivalence with real E-eigenpairs of `regularSimplexTensor m W`.
- `Papers.arxiv_2303_00274.isLocalMaxOn_regularSimplexTensor_iff`,
  `Papers.arxiv_2303_00274.isStrictLocalMaxOn_regularSimplexTensor_iff`,
  `Papers.arxiv_2303_00274.isSaddlePointOn_regularSimplexTensor_iff`: local optimality
  equivalences across the coordinate transformation.
- `Papers.arxiv_2303_00274.twoBlockVec`, `Papers.arxiv_2303_00274.threeBlockVec`,
  `Papers.arxiv_2303_00274.evenSignPoly`: canonical stationary-point and sign-polynomial
  carriers (used with `Equiv.Perm.permMatrix`).

## Source correspondence

Compiled source in `HOS_tri.tex` (`arXiv:2303.00274v1`):
- `HOS_tri.tex:432-676`: `simplexCoordMap`, `simplexCoordInv`,
  `simplexScaleFactor`, `reformulatedObj`, `reformulatedFeasibleSet`, `dotProduct_simplexCoordMap`,
  `simplexCoordMap_dotProduct_onesVec`, `simplexCoordHomeomorph`,
  `homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj`,
  `vecContract_regularSimplexTensor_eq_scale_smul_simplexCoordInv`,
  `isLocalMaxOn_regularSimplexTensor_iff`, `isLocalMinOn_regularSimplexTensor_iff`,
  `isStrictLocalMaxOn_regularSimplexTensor_iff`, `isStrictLocalMinOn_regularSimplexTensor_iff`,
  `isSaddlePointOn_regularSimplexTensor_iff`
- `HOS_tri.tex:897-949`: `reformulatedLagrangian`, `IsReformulatedKKT`,
  `IsReformulatedStationary`, `isZEigenpair_regularSimplexTensor_iff`
- `HOS_tri.tex:1047-1102`: `Equiv.Perm.permMatrix`, `twoValPos`, `twoValNeg`, `twoBlockVec`,
  `threeBlockVec`
- `HOS_tri.tex:1621-1653`, `1718-1773`, `2205-2209`: `reformulatedHessian`, `constraintMatrixA`,
  `orthProjComplA`, `reformulatedProjHessian`, `evenSignPoly`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_00274

open Filter Topology
open scoped Matrix

/-! ### Coordinate bijection and homeomorphism of feasible sets -/

/-- Forward coordinate transformation `u = √((n - 1) / n) • (Wᵀ *ᵥ v)`. -/
noncomputable def simplexCoordMap {n : ℕ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (v : Fin (n - 1) → ℝ) : Fin n → ℝ :=
  Real.sqrt (((n : ℝ) - 1) / n) • (Wᵀ *ᵥ v)

theorem simplexCoordMap_def {n : ℕ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ) (v : Fin (n - 1) → ℝ) :
    simplexCoordMap W v = Real.sqrt (((n : ℝ) - 1) / n) • (Wᵀ *ᵥ v) := by rfl

@[simp]
theorem simplexCoordMap_apply {n : ℕ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (v : Fin (n - 1) → ℝ) (j : Fin n) :
    simplexCoordMap W v j = Real.sqrt (((n : ℝ) - 1) / n) * (Wᵀ *ᵥ v) j := by rfl

theorem continuous_simplexCoordMap {n : ℕ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ) :
    Continuous (simplexCoordMap W) := by
  refine continuous_pi fun j ↦ ?_
  simp only [simplexCoordMap_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  fun_prop

/-- Inverse coordinate transformation `v = √((n - 1) / n) • (W *ᵥ u)`. -/
noncomputable def simplexCoordInv {n : ℕ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (u : Fin n → ℝ) : Fin (n - 1) → ℝ :=
  Real.sqrt (((n : ℝ) - 1) / n) • (W *ᵥ u)

theorem simplexCoordInv_def {n : ℕ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ) (u : Fin n → ℝ) :
    simplexCoordInv W u = Real.sqrt (((n : ℝ) - 1) / n) • (W *ᵥ u) := by rfl

@[simp]
theorem simplexCoordInv_apply {n : ℕ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ)
    (u : Fin n → ℝ) (i : Fin (n - 1)) :
    simplexCoordInv W u i = Real.sqrt (((n : ℝ) - 1) / n) * (W *ᵥ u) i := by rfl

theorem continuous_simplexCoordInv {n : ℕ} (W : Matrix (Fin (n - 1)) (Fin n) ℝ) :
    Continuous (simplexCoordInv W) := by
  refine continuous_pi fun i ↦ ?_
  simp only [simplexCoordInv_apply, Matrix.mulVec, dotProduct]
  fun_prop

/-- Scaling factor `(√(n / (n - 1)))^m` relating `(regularSimplexTensor m W).homogForm v` and
`∑ i, u_i^m`. -/
noncomputable def simplexScaleFactor (m n : ℕ) : ℝ :=
  (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))) ^ m

theorem simplexScaleFactor_def (m n : ℕ) :
    simplexScaleFactor m n = (Real.sqrt ((n : ℝ) / ((n : ℝ) - 1))) ^ m := by rfl

theorem simplexScaleFactor_pos (m : ℕ) {n : ℕ} (hn : 2 ≤ n) : 0 < simplexScaleFactor m n := by
  rw [simplexScaleFactor_def]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact pow_pos (Real.sqrt_pos.mpr (div_pos hn_pos hn1_pos)) m

/-- Separable objective function `f(u) = ∑_{i=1}^n u_i^m` of the reformulated optimization
problem. -/
def reformulatedObj (m : ℕ) {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i ^ m

theorem reformulatedObj_def (m : ℕ) {n : ℕ} (u : Fin n → ℝ) :
    reformulatedObj m u = ∑ i : Fin n, u i ^ m := by rfl

@[simp]
theorem reformulatedObj_apply (m : ℕ) {n : ℕ} (u : Fin n → ℝ) :
    reformulatedObj m u = ∑ i : Fin n, u i ^ m := by rfl

/-- Feasible set `F_n = {u ∈ ℝ^n | u ⬝ᵥ u = 1 ∧ u ⬝ᵥ onesVec n = 0}` of the reformulated
optimization problem. -/
def reformulatedFeasibleSet (n : ℕ) : Set (Fin n → ℝ) :=
  {u : Fin n → ℝ | u ⬝ᵥ u = 1 ∧ u ⬝ᵥ onesVec n = 0}

theorem reformulatedFeasibleSet_def (n : ℕ) :
    reformulatedFeasibleSet n = {u : Fin n → ℝ | u ⬝ᵥ u = 1 ∧ u ⬝ᵥ onesVec n = 0} := by rfl

@[simp]
theorem mem_reformulatedFeasibleSet_iff {n : ℕ} {u : Fin n → ℝ} :
    u ∈ reformulatedFeasibleSet n ↔ u ⬝ᵥ u = 1 ∧ u ⬝ᵥ onesVec n = 0 := by rfl

theorem simplexCoordInv_simplexCoordMap {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    (v : Fin (n - 1) → ℝ) :
    simplexCoordInv W (simplexCoordMap W v) = v := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [simplexCoordInv_def, simplexCoordMap_def, Matrix.mulVec_smul, smul_smul, ← sq,
    Real.sq_sqrt (div_nonneg hn1_pos.le hn_pos.le), Matrix.mulVec_mulVec,
    mul_transpose_regularSimplexFrame hW, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  have h1 : ((n : ℝ) - 1) / n * (n / ((n : ℝ) - 1)) = 1 := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  rw [h1, one_smul]

theorem simplexCoordMap_simplexCoordInv {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    {u : Fin n → ℝ} (hu : u ⬝ᵥ onesVec n = 0) :
    simplexCoordMap W (simplexCoordInv W u) = u := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [simplexCoordMap_def, simplexCoordInv_def, Matrix.mulVec_smul, smul_smul, ← sq,
    Real.sq_sqrt (div_nonneg hn1_pos.le hn_pos.le), Matrix.mulVec_mulVec,
    gram_eq_regularSimplexFrame hn hW, Matrix.smul_mulVec, smul_smul]
  have h1 : ((n : ℝ) - 1) / n * (n / ((n : ℝ) - 1)) = 1 := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  rw [h1, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have hall : Matrix.allOnesMatrix (Fin n) (Fin n) *ᵥ u = 0 := by
    ext i
    have hsum : ∑ j : Fin n, u j = 0 := by simpa [dotProduct] using hu
    simpa [Matrix.mulVec, dotProduct] using hsum
  rw [hall, smul_zero, sub_zero]

/-- For a regular simplex frame `W` (`n ≥ 2`), `simplexCoordMap W` preserves Euclidean dot
products. -/
theorem dotProduct_simplexCoordMap {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    (v₁ v₂ : Fin (n - 1) → ℝ) :
    simplexCoordMap W v₁ ⬝ᵥ simplexCoordMap W v₂ = v₁ ⬝ᵥ v₂ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hvt : (Wᵀ *ᵥ v₁) ᵥ* Wᵀ = W *ᵥ (Wᵀ *ᵥ v₁) := by
    ext i
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  calc simplexCoordMap W v₁ ⬝ᵥ simplexCoordMap W v₂
    _ = (((n : ℝ) - 1) / n) * ((Wᵀ *ᵥ v₁) ⬝ᵥ (Wᵀ *ᵥ v₂)) := by
      rw [simplexCoordMap_def, simplexCoordMap_def, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, Real.sq_sqrt (div_nonneg hn1_pos.le hn_pos.le)]
    _ = (((n : ℝ) - 1) / n) * (((W * Wᵀ) *ᵥ v₁) ⬝ᵥ v₂) := by
      rw [Matrix.dotProduct_mulVec, hvt, Matrix.mulVec_mulVec]
    _ = v₁ ⬝ᵥ v₂ := by
      rw [mul_transpose_regularSimplexFrame hW, Matrix.smul_mulVec, Matrix.one_mulVec,
        smul_dotProduct, smul_eq_mul, ← mul_assoc]
      have h1 : ((n : ℝ) - 1) / n * (n / ((n : ℝ) - 1)) = 1 := by
        field_simp [hn_pos.ne', hn1_pos.ne']
      rw [h1, one_mul]

/-- Every image vector `simplexCoordMap W v` of a regular simplex frame `W` (`n ≥ 2`) is
orthogonal to `onesVec n`. -/
theorem simplexCoordMap_dotProduct_onesVec {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    (v : Fin (n - 1) → ℝ) :
    simplexCoordMap W v ⬝ᵥ onesVec n = 0 := by
  have hdot : (Wᵀ *ᵥ v) ⬝ᵥ onesVec n = v ⬝ᵥ (W *ᵥ onesVec n) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [simplexCoordMap_def, smul_dotProduct, hdot, mulVec_onesVec_eq_zero hn hW, dotProduct_zero,
    smul_zero]

theorem simplexCoordMap_mem_reformulatedFeasibleSet {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    {v : Fin (n - 1) → ℝ} (hv : v ∈ CubicTensor.l2UnitSphere (n - 1)) :
    simplexCoordMap W v ∈ reformulatedFeasibleSet n :=
  ⟨(dotProduct_simplexCoordMap hn hW v v).trans (CubicTensor.mem_l2UnitSphere_iff.mp hv),
    simplexCoordMap_dotProduct_onesVec hn hW v⟩

theorem simplexCoordInv_mem_l2UnitSphere {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    {u : Fin n → ℝ} (hu : u ∈ reformulatedFeasibleSet n) :
    simplexCoordInv W u ∈ CubicTensor.l2UnitSphere (n - 1) := by
  rw [CubicTensor.mem_l2UnitSphere_iff, ← dotProduct_simplexCoordMap hn hW,
    simplexCoordMap_simplexCoordInv hn hW hu.2]
  exact hu.1

/-- For a regular simplex frame `W` (`n ≥ 2`), `simplexCoordMap W` and `simplexCoordInv W`
restrict to a homeomorphism between `CubicTensor.l2UnitSphere (n - 1)` and
`reformulatedFeasibleSet n`. -/
noncomputable def simplexCoordHomeomorph {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W) :
    CubicTensor.l2UnitSphere (n - 1) ≃ₜ reformulatedFeasibleSet n where
  toFun v := ⟨simplexCoordMap W v.1, simplexCoordMap_mem_reformulatedFeasibleSet hn hW v.2⟩
  invFun u := ⟨simplexCoordInv W u.1, simplexCoordInv_mem_l2UnitSphere hn hW u.2⟩
  left_inv v := Subtype.ext (simplexCoordInv_simplexCoordMap hn hW v.1)
  right_inv u := Subtype.ext (simplexCoordMap_simplexCoordInv hn hW u.2.2)
  continuous_toFun :=
    ((continuous_simplexCoordMap W).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_simplexCoordInv W).comp continuous_subtype_val).subtype_mk _

@[simp]
theorem coe_simplexCoordHomeomorph {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    (v : CubicTensor.l2UnitSphere (n - 1)) :
    (simplexCoordHomeomorph hn hW v : Fin n → ℝ) = simplexCoordMap W v.1 := by rfl

@[simp]
theorem coe_simplexCoordHomeomorph_symm {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    (u : reformulatedFeasibleSet n) :
    ((simplexCoordHomeomorph hn hW).symm u : Fin (n - 1) → ℝ) = simplexCoordInv W u.1 := by rfl

/-- Exact objective scaling `(regularSimplexTensor m W).homogForm v =
simplexScaleFactor m n * reformulatedObj m (simplexCoordMap W v)`. -/
theorem homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj (m : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (W : Matrix (Fin (n - 1)) (Fin n) ℝ) (v : Fin (n - 1) → ℝ) :
    (regularSimplexTensor m W).homogForm v =
      simplexScaleFactor m n * reformulatedObj m (simplexCoordMap W v) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmul : Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) * Real.sqrt (((n : ℝ) - 1) / n) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hn_pos.le hn1_pos.le)]
    have h1 : (n : ℝ) / ((n : ℝ) - 1) * (((n : ℝ) - 1) / n) = 1 := by
      field_simp [hn_pos.ne', hn1_pos.ne']
    rw [h1, Real.sqrt_one]
  rw [homogForm_regularSimplexTensor, simplexScaleFactor_def, reformulatedObj_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_pow, simplexCoordMap_apply, ← mul_assoc, hmul, one_mul]

/-- Contraction transport under `simplexCoordMap`:
`S v^{m-1} = simplexScaleFactor m n • simplexCoordInv W (u^{m-1})`. -/
theorem vecContract_regularSimplexTensor_eq_scale_smul_simplexCoordInv {m n : ℕ} (hm : 0 < m)
    (hn : 2 ≤ n) (W : Matrix (Fin (n - 1)) (Fin n) ℝ) (v : Fin (n - 1) → ℝ) :
    (regularSimplexTensor m W).vecContract v =
      simplexScaleFactor m n • simplexCoordInv W (fun j ↦ (simplexCoordMap W v j) ^ (m - 1)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmul : Real.sqrt ((n : ℝ) / ((n : ℝ) - 1)) * Real.sqrt (((n : ℝ) - 1) / n) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hn_pos.le hn1_pos.le)]
    have h1 : (n : ℝ) / ((n : ℝ) - 1) * (((n : ℝ) - 1) / n) = 1 := by
      field_simp [hn_pos.ne', hn1_pos.ne']
    rw [h1, Real.sqrt_one]
  rw [vecContract_regularSimplexTensor hm, simplexScaleFactor_def, simplexCoordInv_def, smul_smul,
    pow_succ, mul_assoc, hmul, mul_one, ← Matrix.mulVec_smul]
  congr 1
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel, ← mul_pow, simplexCoordMap_apply,
    ← mul_assoc, hmul, one_mul]

/-! ### Reformulated KKT system, projected Hessian, and optimality equivalences -/

/-- Reformulated Lagrangian
`L(u, α, β) = (1 / m) * reformulatedObj m u + (α / 2) * (1 - u ⬝ᵥ u) - β * (u ⬝ᵥ onesVec n)`. -/
noncomputable def reformulatedLagrangian (m : ℕ) {n : ℕ} (u : Fin n → ℝ) (α β : ℝ) : ℝ :=
  (1 / (m : ℝ)) * reformulatedObj m u + (α / 2) * (1 - u ⬝ᵥ u) - β * (u ⬝ᵥ onesVec n)

theorem reformulatedLagrangian_def (m : ℕ) {n : ℕ} (u : Fin n → ℝ) (α β : ℝ) :
    reformulatedLagrangian m u α β =
      (1 / (m : ℝ)) * reformulatedObj m u + (α / 2) * (1 - u ⬝ᵥ u) - β * (u ⬝ᵥ onesVec n) := by
  rfl

/-- First-order Karush-Kuhn-Tucker system of the reformulated problem:
`u ∈ reformulatedFeasibleSet n` and `u i ^ (m - 1) - α * u i - β = 0` for every `i : Fin n`. -/
def IsReformulatedKKT (m : ℕ) {n : ℕ} (u : Fin n → ℝ) (α β : ℝ) : Prop :=
  u ∈ reformulatedFeasibleSet n ∧ ∀ i : Fin n, u i ^ (m - 1) - α * u i - β = 0

theorem isReformulatedKKT_def (m : ℕ) {n : ℕ} (u : Fin n → ℝ) (α β : ℝ) :
    IsReformulatedKKT m u α β =
      (u ∈ reformulatedFeasibleSet n ∧ ∀ i : Fin n, u i ^ (m - 1) - α * u i - β = 0) := by rfl

@[simp]
theorem isReformulatedKKT_iff (m : ℕ) {n : ℕ} (u : Fin n → ℝ) (α β : ℝ) :
    IsReformulatedKKT m u α β ↔
      u ∈ reformulatedFeasibleSet n ∧ ∀ i : Fin n, u i ^ (m - 1) - α * u i - β = 0 := by rfl

/-- Stationary point predicate for the reformulated problem: `∃ α β, IsReformulatedKKT m u α β`. -/
def IsReformulatedStationary (m : ℕ) {n : ℕ} (u : Fin n → ℝ) : Prop :=
  ∃ α β : ℝ, IsReformulatedKKT m u α β

theorem isReformulatedStationary_def (m : ℕ) {n : ℕ} (u : Fin n → ℝ) :
    IsReformulatedStationary m u = ∃ α β : ℝ, IsReformulatedKKT m u α β := by rfl

@[simp]
theorem isReformulatedStationary_iff (m : ℕ) {n : ℕ} (u : Fin n → ℝ) :
    IsReformulatedStationary m u ↔ ∃ α β : ℝ, IsReformulatedKKT m u α β := by rfl

/-- Exact correspondence between real E-eigenpairs `(lam, v)` of `regularSimplexTensor m W` and
KKT triples `(simplexCoordMap W v, lam / simplexScaleFactor m n, β)` of the reformulated
problem. -/
theorem isZEigenpair_regularSimplexTensor_iff {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    (lam : ℝ) (v : Fin (n - 1) → ℝ) :
    (regularSimplexTensor m W).IsZEigenpair lam v ↔
      ∃ β : ℝ, IsReformulatedKKT m (simplexCoordMap W v) (lam / simplexScaleFactor m n) β := by
  have hc_pos : 0 < simplexScaleFactor m n := simplexScaleFactor_pos m hn
  rw [CubicTensor.isZEigenpair_iff]
  constructor
  · rintro ⟨hv1, hvec⟩
    have huF : simplexCoordMap W v ∈ reformulatedFeasibleSet n :=
      simplexCoordMap_mem_reformulatedFeasibleSet hn hW (CubicTensor.mem_l2UnitSphere_iff.mpr hv1)
    rw [vecContract_regularSimplexTensor_eq_scale_smul_simplexCoordInv hm hn W v] at hvec
    have hv_inv : v = simplexCoordInv W (simplexCoordMap W v) :=
      (simplexCoordInv_simplexCoordMap hn hW v).symm
    have hdiff : simplexCoordInv W (fun j ↦ (simplexCoordMap W v j) ^ (m - 1) -
        (lam / simplexScaleFactor m n) * simplexCoordMap W v j) = 0 := by
      have hlin : simplexCoordInv W (fun j ↦ (simplexCoordMap W v j) ^ (m - 1) -
          (lam / simplexScaleFactor m n) * simplexCoordMap W v j) =
          simplexCoordInv W (fun j ↦ (simplexCoordMap W v j) ^ (m - 1)) -
            (lam / simplexScaleFactor m n) • simplexCoordInv W (simplexCoordMap W v) := by
        ext i
        simp [simplexCoordInv_apply, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib,
          mul_sub, Finset.mul_sum, mul_left_comm]
      rw [hlin, ← hv_inv]
      ext i
      have hi := congrFun hvec i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      field_simp [hc_pos.ne']
      linarith
    have hW_zero : W *ᵥ (fun j ↦ (simplexCoordMap W v j) ^ (m - 1) -
        (lam / simplexScaleFactor m n) * simplexCoordMap W v j) = 0 := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hsqrt_ne : Real.sqrt (((n : ℝ) - 1) / n) ≠ 0 :=
        (Real.sqrt_pos.mpr (div_pos hn1_pos hn_pos)).ne'
      rw [simplexCoordInv_def] at hdiff
      exact (smul_eq_zero.mp hdiff).resolve_left hsqrt_ne
    obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp
      ((mulVec_eq_zero_iff_mem_span_onesVec hn hW _).mp hW_zero)
    refine ⟨β, huF, fun j ↦ ?_⟩
    have hj := congrFun hβ j
    simp only [Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one] at hj
    linarith
  · rintro ⟨β, ⟨hu1, _⟩, hkkt⟩
    have hv1 : v ⬝ᵥ v = 1 := (dotProduct_simplexCoordMap hn hW v v).symm.trans hu1
    refine ⟨hv1, ?_⟩
    rw [vecContract_regularSimplexTensor_eq_scale_smul_simplexCoordInv hm hn W v]
    have hfn : (fun j ↦ (simplexCoordMap W v j) ^ (m - 1)) =
        (lam / simplexScaleFactor m n) • simplexCoordMap W v + β • onesVec n := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
      linarith [hkkt j]
    have hinv_lin : simplexCoordInv W
        ((lam / simplexScaleFactor m n) • simplexCoordMap W v + β • onesVec n) =
        (lam / simplexScaleFactor m n) • simplexCoordInv W (simplexCoordMap W v) := by
      rw [simplexCoordInv_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        mulVec_onesVec_eq_zero hn hW, smul_zero, add_zero, smul_comm, ← simplexCoordInv_def]
    rw [hfn, hinv_lin, simplexCoordInv_simplexCoordMap hn hW v, smul_smul,
      mul_div_cancel₀ lam hc_pos.ne']

/-- Hessian of `reformulatedLagrangian` with respect to `u`:
`H(u) = (m - 1) diag(u^{m-2}) - α I_n`. -/
def reformulatedHessian (m : ℕ) {n : ℕ} (α : ℝ) (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((m : ℝ) - 1) • Matrix.diagonal (fun i ↦ u i ^ (m - 2)) - α • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem reformulatedHessian_def (m : ℕ) {n : ℕ} (α : ℝ) (u : Fin n → ℝ) :
    reformulatedHessian m α u =
      ((m : ℝ) - 1) • Matrix.diagonal (fun i ↦ u i ^ (m - 2)) -
        α • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Constraint gradient matrix `A = [u, 1_n] ∈ ℝ^{n × 2}` of `reformulatedFeasibleSet n`. -/
def constraintMatrixA {n : ℕ} (u : Fin n → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then u i else 1

theorem constraintMatrixA_def {n : ℕ} (u : Fin n → ℝ) :
    constraintMatrixA u = Matrix.of fun i j ↦ if j = 0 then u i else 1 := by rfl

@[simp]
theorem constraintMatrixA_apply_zero {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    constraintMatrixA u i 0 = u i := by
  simp [constraintMatrixA_def]

@[simp]
theorem constraintMatrixA_apply_one {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    constraintMatrixA u i 1 = 1 := by
  simp [constraintMatrixA_def]

/-- Orthogonal complement projector `P_A^⊥ = I_n - u uᵀ - (1 / n) J_n` onto
`{w ∈ ℝ^n | u ⬝ᵥ w = 0 ∧ onesVec n ⬝ᵥ w = 0}`. -/
noncomputable def orthProjComplA {n : ℕ} (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.vecMulVec u u - (1 / (n : ℝ)) • Matrix.allOnesMatrix (Fin n) (Fin n)

theorem orthProjComplA_def {n : ℕ} (u : Fin n → ℝ) :
    orthProjComplA u =
      1 - Matrix.vecMulVec u u - (1 / (n : ℝ)) • Matrix.allOnesMatrix (Fin n) (Fin n) := by rfl

/-- Projected Hessian `M = P_A^⊥ H(u) P_A^⊥` of the reformulated problem. -/
noncomputable def reformulatedProjHessian (m : ℕ) {n : ℕ} (α : ℝ) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  orthProjComplA u * reformulatedHessian m α u * orthProjComplA u

theorem reformulatedProjHessian_def (m : ℕ) {n : ℕ} (α : ℝ) (u : Fin n → ℝ) :
    reformulatedProjHessian m α u =
      orthProjComplA u * reformulatedHessian m α u * orthProjComplA u := by rfl

theorem isLocalMaxOn_regularSimplexTensor_iff (m : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    (v : Fin (n - 1) → ℝ) :
    IsLocalMaxOn (regularSimplexTensor m W).homogForm (CubicTensor.l2UnitSphere (n - 1)) v ↔
      IsLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) (simplexCoordMap W v) := by
  have hc : 0 < simplexScaleFactor m n := simplexScaleFactor_pos m hn
  rw [IsLocalMaxOn, IsLocalMaxOn, IsMaxFilter, IsMaxFilter, eventually_nhdsWithin_iff,
    eventually_nhdsWithin_iff]
  constructor
  · intro h
    have h' : ∀ᶠ x in 𝓝 (simplexCoordInv W (simplexCoordMap W v)),
        x ∈ CubicTensor.l2UnitSphere (n - 1) →
        (regularSimplexTensor m W).homogForm x ≤ (regularSimplexTensor m W).homogForm v := by
      rwa [simplexCoordInv_simplexCoordMap hn hW v]
    have hnhds := (continuous_simplexCoordInv W).continuousAt.preimage_mem_nhds h'
    filter_upwards [hnhds] with y hy hyF
    have hle := hy (simplexCoordInv_mem_l2UnitSphere hn hW hyF)
    rw [homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W,
      homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W,
      simplexCoordMap_simplexCoordInv hn hW hyF.2] at hle
    exact (mul_le_mul_iff_right₀ hc).mp hle
  · intro h
    have hnhds := (continuous_simplexCoordMap W).continuousAt.preimage_mem_nhds h
    filter_upwards [hnhds] with x hx hxS
    have hle := hx (simplexCoordMap_mem_reformulatedFeasibleSet hn hW hxS)
    rw [homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W,
      homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W]
    exact (mul_le_mul_iff_right₀ hc).mpr hle

theorem isLocalMinOn_regularSimplexTensor_iff (m : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    (v : Fin (n - 1) → ℝ) :
    IsLocalMinOn (regularSimplexTensor m W).homogForm (CubicTensor.l2UnitSphere (n - 1)) v ↔
      IsLocalMinOn (reformulatedObj m) (reformulatedFeasibleSet n) (simplexCoordMap W v) := by
  have hc : 0 < simplexScaleFactor m n := simplexScaleFactor_pos m hn
  rw [IsLocalMinOn, IsLocalMinOn, IsMinFilter, IsMinFilter, eventually_nhdsWithin_iff,
    eventually_nhdsWithin_iff]
  constructor
  · intro h
    have h' : ∀ᶠ x in 𝓝 (simplexCoordInv W (simplexCoordMap W v)),
        x ∈ CubicTensor.l2UnitSphere (n - 1) →
        (regularSimplexTensor m W).homogForm v ≤ (regularSimplexTensor m W).homogForm x := by
      rwa [simplexCoordInv_simplexCoordMap hn hW v]
    have hnhds := (continuous_simplexCoordInv W).continuousAt.preimage_mem_nhds h'
    filter_upwards [hnhds] with y hy hyF
    have hle := hy (simplexCoordInv_mem_l2UnitSphere hn hW hyF)
    rw [homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W,
      homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W,
      simplexCoordMap_simplexCoordInv hn hW hyF.2] at hle
    exact (mul_le_mul_iff_right₀ hc).mp hle
  · intro h
    have hnhds := (continuous_simplexCoordMap W).continuousAt.preimage_mem_nhds h
    filter_upwards [hnhds] with x hx hxS
    have hle := hx (simplexCoordMap_mem_reformulatedFeasibleSet hn hW hxS)
    rw [homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W,
      homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W]
    exact (mul_le_mul_iff_right₀ hc).mpr hle

theorem isStrictLocalMaxOn_regularSimplexTensor_iff (m : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    {v : Fin (n - 1) → ℝ} (hv : v ∈ CubicTensor.l2UnitSphere (n - 1)) :
    IsStrictLocalMaxOn (regularSimplexTensor m W).homogForm (CubicTensor.l2UnitSphere (n - 1)) v ↔
      IsStrictLocalMaxOn (reformulatedObj m) (reformulatedFeasibleSet n) (simplexCoordMap W v) := by
  have hc : 0 < simplexScaleFactor m n := simplexScaleFactor_pos m hn
  have hu : simplexCoordMap W v ∈ reformulatedFeasibleSet n :=
    simplexCoordMap_mem_reformulatedFeasibleSet hn hW hv
  rw [isStrictLocalMaxOn_iff, isStrictLocalMaxOn_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hu, ?_⟩, fun ⟨_, h⟩ ↦ ⟨hv, ?_⟩⟩
  · have h' : ∀ᶠ x in 𝓝 (simplexCoordInv W (simplexCoordMap W v)),
        x ∈ CubicTensor.l2UnitSphere (n - 1) → x ≠ v →
        (regularSimplexTensor m W).homogForm x < (regularSimplexTensor m W).homogForm v := by
      rwa [simplexCoordInv_simplexCoordMap hn hW v]
    have hnhds := (continuous_simplexCoordInv W).continuousAt.preimage_mem_nhds h'
    filter_upwards [hnhds] with y hy hyF hyne
    have hy_inv_ne : simplexCoordInv W y ≠ v := by
      intro heq
      apply hyne
      rw [← simplexCoordMap_simplexCoordInv hn hW hyF.2, heq]
    have hlt := hy (simplexCoordInv_mem_l2UnitSphere hn hW hyF) hy_inv_ne
    rw [homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W,
      homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W,
      simplexCoordMap_simplexCoordInv hn hW hyF.2] at hlt
    exact (mul_lt_mul_iff_right₀ hc).mp hlt
  · have hnhds := (continuous_simplexCoordMap W).continuousAt.preimage_mem_nhds h
    filter_upwards [hnhds] with x hx hxS hxne
    have hx_map_ne : simplexCoordMap W x ≠ simplexCoordMap W v := by
      intro heq
      apply hxne
      rw [← simplexCoordInv_simplexCoordMap hn hW x, heq, simplexCoordInv_simplexCoordMap hn hW v]
    have hlt := hx (simplexCoordMap_mem_reformulatedFeasibleSet hn hW hxS) hx_map_ne
    rw [homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W,
      homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W]
    exact (mul_lt_mul_iff_right₀ hc).mpr hlt

theorem isStrictLocalMinOn_regularSimplexTensor_iff (m : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    {v : Fin (n - 1) → ℝ} (hv : v ∈ CubicTensor.l2UnitSphere (n - 1)) :
    Optimization.IsStrictLocalMinOn (regularSimplexTensor m W).homogForm
        (CubicTensor.l2UnitSphere (n - 1)) v ↔
      Optimization.IsStrictLocalMinOn (reformulatedObj m) (reformulatedFeasibleSet n)
        (simplexCoordMap W v) := by
  have hc : 0 < simplexScaleFactor m n := simplexScaleFactor_pos m hn
  have hu : simplexCoordMap W v ∈ reformulatedFeasibleSet n :=
    simplexCoordMap_mem_reformulatedFeasibleSet hn hW hv
  rw [Optimization.isStrictLocalMinOn_iff, Optimization.isStrictLocalMinOn_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hu, ?_⟩, fun ⟨_, h⟩ ↦ ⟨hv, ?_⟩⟩
  · have h' : ∀ᶠ x in 𝓝 (simplexCoordInv W (simplexCoordMap W v)),
        x ∈ CubicTensor.l2UnitSphere (n - 1) → x ≠ v →
        (regularSimplexTensor m W).homogForm v < (regularSimplexTensor m W).homogForm x := by
      rwa [simplexCoordInv_simplexCoordMap hn hW v]
    have hnhds := (continuous_simplexCoordInv W).continuousAt.preimage_mem_nhds h'
    filter_upwards [hnhds] with y hy hyF hyne
    have hy_inv_ne : simplexCoordInv W y ≠ v := by
      intro heq
      apply hyne
      rw [← simplexCoordMap_simplexCoordInv hn hW hyF.2, heq]
    have hlt := hy (simplexCoordInv_mem_l2UnitSphere hn hW hyF) hy_inv_ne
    rw [homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W,
      homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W,
      simplexCoordMap_simplexCoordInv hn hW hyF.2] at hlt
    exact (mul_lt_mul_iff_right₀ hc).mp hlt
  · have hnhds := (continuous_simplexCoordMap W).continuousAt.preimage_mem_nhds h
    filter_upwards [hnhds] with x hx hxS hxne
    have hx_map_ne : simplexCoordMap W x ≠ simplexCoordMap W v := by
      intro heq
      apply hxne
      rw [← simplexCoordInv_simplexCoordMap hn hW x, heq, simplexCoordInv_simplexCoordMap hn hW v]
    have hlt := hx (simplexCoordMap_mem_reformulatedFeasibleSet hn hW hxS) hx_map_ne
    rw [homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W,
      homogForm_regularSimplexTensor_eq_scale_mul_reformulatedObj m hn W]
    exact (mul_lt_mul_iff_right₀ hc).mpr hlt

theorem isSaddlePointOn_regularSimplexTensor_iff (m : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {W : Matrix (Fin (n - 1)) (Fin n) ℝ} (hW : IsRegularSimplexFrame n W)
    {v : Fin (n - 1) → ℝ} (hv : v ∈ CubicTensor.l2UnitSphere (n - 1)) :
    IsSaddlePointOn (regularSimplexTensor m W).homogForm (CubicTensor.l2UnitSphere (n - 1)) v ↔
      IsSaddlePointOn (reformulatedObj m) (reformulatedFeasibleSet n) (simplexCoordMap W v) := by
  rw [isSaddlePointOn_iff, isSaddlePointOn_iff,
    isLocalMaxOn_regularSimplexTensor_iff m hn hW v,
    isLocalMinOn_regularSimplexTensor_iff m hn hW v]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨simplexCoordMap_mem_reformulatedFeasibleSet hn hW hv, h1, h2⟩,
    fun ⟨_, h1, h2⟩ ↦ ⟨hv, h1, h2⟩⟩

/-! ### Section 3.3: Canonical 2-valued and 3-valued block carriers -/

/-- Positive block entry `a_k = √((n - k) / (k * n))` of a two-valued feasible vector. -/
noncomputable def twoValPos (n k : ℕ) : ℝ :=
  Real.sqrt (((n : ℝ) - k) / ((k : ℝ) * n))

theorem twoValPos_def (n k : ℕ) :
    twoValPos n k = Real.sqrt (((n : ℝ) - k) / ((k : ℝ) * n)) := by rfl

/-- Negative block entry `b_k = -√(k / ((n - k) * n))` of a two-valued feasible vector. -/
noncomputable def twoValNeg (n k : ℕ) : ℝ :=
  -Real.sqrt ((k : ℝ) / (((n : ℝ) - k) * n))

theorem twoValNeg_def (n k : ℕ) :
    twoValNeg n k = -Real.sqrt ((k : ℝ) / (((n : ℝ) - k) * n)) := by rfl

/-- Canonical 2-block vector `[a 1_kᵀ, b 1_{n-k}ᵀ]ᵀ ∈ ℝ^n`. -/
def twoBlockVec (n k : ℕ) (a b : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.1 < k then a else b

theorem twoBlockVec_def (n k : ℕ) (a b : ℝ) :
    twoBlockVec n k a b = fun i ↦ if i.1 < k then a else b := by rfl

@[simp]
theorem twoBlockVec_apply (n k : ℕ) (a b : ℝ) (i : Fin n) :
    twoBlockVec n k a b i = if i.1 < k then a else b := by rfl

/-- Canonical 3-block vector `[c 1_pᵀ, d 1_qᵀ, e 1_sᵀ]ᵀ ∈ ℝ^n` (`p + q + s = n`). -/
def threeBlockVec (n p q : ℕ) (c d e : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.1 < p then c else if i.1 < p + q then d else e

theorem threeBlockVec_def (n p q : ℕ) (c d e : ℝ) :
    threeBlockVec n p q c d e =
      fun i ↦ if i.1 < p then c else if i.1 < p + q then d else e := by rfl

@[simp]
theorem threeBlockVec_apply (n p q : ℕ) (c d e : ℝ) (i : Fin n) :
    threeBlockVec n p q c d e i =
      if i.1 < p then c else if i.1 < p + q then d else e := by rfl

/-- Sign-determining polynomial `l(m, n, k) = (m - 1) n k^{m-2} - (n - k)^{m-1} - k^{m-1}` for
the negative-block Hessian eigenvalue at even order `m`. -/
def evenSignPoly (m n k : ℕ) : ℝ :=
  ((m : ℝ) - 1) * n * (k : ℝ) ^ (m - 2) - ((n : ℝ) - k) ^ (m - 1) - (k : ℝ) ^ (m - 1)

theorem evenSignPoly_def (m n k : ℕ) :
    evenSignPoly m n k =
      ((m : ℝ) - 1) * n * (k : ℝ) ^ (m - 2) - ((n : ℝ) - k) ^ (m - 1) - (k : ℝ) ^ (m - 1) := by rfl

@[simp]
theorem evenSignPoly_apply (m n k : ℕ) :
    evenSignPoly m n k =
      ((m : ℝ) - 1) * n * (k : ℝ) ^ (m - 2) - ((n : ℝ) - k) ^ (m - 1) - (k : ℝ) ^ (m - 1) := by rfl

end Papers.arxiv_2303_00274
