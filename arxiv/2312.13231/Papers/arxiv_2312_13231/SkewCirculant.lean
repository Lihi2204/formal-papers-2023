module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Gluth, Thomas Guhr, Alfred Hucht,
   "Random Matrices and the Free Energy of Ising-Like Models with Disorder", arXiv:2312.13231
   (v1), https://arxiv.org/abs/2312.13231, DOI: https://doi.org/10.21468/SciPostPhys.17.4.122.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# 2D Ising Cylinder Model and Real Skew-Circulant Matrices

Formalization of Sections 2.1 and 2.3 (Equations (1)–(8) and (14)–(24)) of Gluth, Guhr, and
Hucht, *Random Matrices and the Free Energy of Ising-Like Models with Disorder*
(`arXiv:2312.13231v1`).

## Main Definitions and Results

- **2D Ising cylinder model (Section 2.1)**:
  - `IsIsingSpinConfig`, `isingCylinderHamiltonian`, `isingPartitionFunction` (Eqs. (1)–(3))
  - `isingCouplingZ`, `isingCouplingT`, `IsCriticalCoupling` (Eq. (2))
  - `isingDimerPartition`, `isingSurfaceDisorder`, `isingFreeEnergy`, `isingBulkFreeEnergy`,
    `isingDisorderFreeEnergy`, `isingDisorderAvgLogDet` (Eqs. (4), (6)–(8))
  - `isingCriticalQ` and `isingCriticalQGen` (Eq. (5)), proved to be a real skew-circulant
    orthogonal matrix with all complex eigenvalues lying on the unit circle.
- **Real skew-circulant matrices (Section 2.3)**:
  - `skewCirculant`, `skewShift`, `skewShift_pow_dim`, `skewCirculant_eq_sum_pow` (Eqs. (14)–(15))
  - `skewFourierG`, `skewShiftEig`, `skewCirculantEig`, unitarity of `skewFourierG`, and exact
    spectral decompositions `G * diag(λ) * Gᴴ = Sᵀ` and `(Gᵀ)ᴴ * diag(λ) * Gᵀ = S` (Eqs. (16)–(17))
  - Even-dimension (`M = 2 * k`) conjugate eigenvalue pairing, non-negative determinant product
    formula, trace norm-squared identity, and the orthogonal-similarity Jacobian determinant
    `|(halfSpectrumRealMatrix k).det| = ((2 * k) / 2) ^ ((2 * k) / 2)` (Eqs. (18)–(24)).

All results are proved under standard Lean axioms without `sorry`.
-/

@[expose] public section

namespace Papers.arxiv_2312_13231

open scoped Matrix ComplexConjugate

private lemma fin_val_sub_of_le {M : ℕ} {i j : Fin M} (hij : j.val ≤ i.val) :
    (i - j).val = i.val - j.val := by
  have hi : i.val < M := i.isLt
  rw [Fin.val_sub, show M - j.val + i.val = (i.val - j.val) + M by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_val_sub_of_gt {M : ℕ} {i j : Fin M} (hij : i.val < j.val) :
    (i - j).val = M + i.val - j.val := by
  have hj : j.val < M := j.isLt
  rw [Fin.val_sub, show M - j.val + i.val = M + i.val - j.val by omega]
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_sub_left_bijective {M : ℕ} (c : Fin M) :
    Function.Bijective (fun j : Fin M => j - c) := by
  cases M with
  | zero => exact Fin.elim0 c
  | succ n =>
    exact ⟨fun a b h => by simpa using congr_arg (· + c) h,
      fun b => ⟨b + c, add_sub_cancel_right b c⟩⟩

private lemma fin_sub_right_bijective {M : ℕ} (i : Fin M) :
    Function.Bijective (fun j : Fin M => i - j) := by
  cases M with
  | zero => exact Fin.elim0 i
  | succ n => exact Function.Involutive.bijective (sub_sub_self i)

private lemma matrix_ofReal_mul {m n k : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    ((A * B).map Complex.ofReal) = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma ofReal_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    ((A.det : ℝ) : ℂ) = (A.map Complex.ofReal).det := by
  change Complex.ofRealHom A.det = (Complex.ofRealHom.mapMatrix A).det
  exact RingHom.map_det Complex.ofRealHom A

/-! ### Section 2.1: Two-Dimensional Ising Model on a Cylinder -/

/-- A spin configuration on an `L × M` lattice is valid if every spin takes values in `{1, -1}`. -/
def IsIsingSpinConfig {L M : ℕ} (σ : Fin L → Fin M → ℤ) : Prop :=
  ∀ l m, σ l m = 1 ∨ σ l m = -1

@[simp]
theorem isIsingSpinConfig_iff {L M : ℕ} (σ : Fin L → Fin M → ℤ) :
    IsIsingSpinConfig σ ↔ ∀ l m, σ l m = 1 ∨ σ l m = -1 :=
  Iff.rfl

theorem isIsingSpinConfig_sq_eq_one {L M : ℕ} {σ : Fin L → Fin M → ℤ}
    (hσ : IsIsingSpinConfig σ) (l : Fin L) (m : Fin M) :
    (σ l m : ℝ) ^ 2 = 1 := by
  rcases hσ l m with h | h <;> simp [h]

/-- Anisotropic 2D Ising Hamiltonian on a cylinder of length `L` (open boundary conditions) and
circumference `M` (periodic boundary conditions), Equation (1). -/
def isingCylinderHamiltonian {L M : ℕ} (J_horiz J_vert : ℝ) (σ : Fin L → Fin M → ℤ) : ℝ :=
  -J_horiz * ∑ l : Fin (L - 1), ∑ m : Fin M,
      (σ ⟨l.val, by omega⟩ m : ℝ) * (σ ⟨l.val + 1, by omega⟩ m : ℝ) -
    J_vert * ∑ l : Fin L, ∑ m : Fin M,
      (σ l m : ℝ) * (σ l (m + ⟨1 % M, Nat.mod_lt 1 (Nat.zero_lt_of_lt m.isLt)⟩) : ℝ)

theorem isingCylinderHamiltonian_def {L M : ℕ} (J_horiz J_vert : ℝ) (σ : Fin L → Fin M → ℤ) :
    isingCylinderHamiltonian J_horiz J_vert σ =
      -J_horiz * ∑ l : Fin (L - 1), ∑ m : Fin M,
          (σ ⟨l.val, by omega⟩ m : ℝ) * (σ ⟨l.val + 1, by omega⟩ m : ℝ) -
        J_vert * ∑ l : Fin L, ∑ m : Fin M,
          (σ l m : ℝ) * (σ l (m + ⟨1 % M, Nat.mod_lt 1 (Nat.zero_lt_of_lt m.isLt)⟩) : ℝ) :=
  rfl

/-- Global `ℤ₂` spin-flip invariance of the 2D Ising cylinder Hamiltonian. -/
theorem isingCylinderHamiltonian_neg {L M : ℕ} (J_horiz J_vert : ℝ) (σ : Fin L → Fin M → ℤ) :
    isingCylinderHamiltonian J_horiz J_vert (-σ) = isingCylinderHamiltonian J_horiz J_vert σ := by
  simp only [isingCylinderHamiltonian_def, Pi.neg_apply, Int.cast_neg, neg_mul_neg]

/-- Canonical partition function `Z = ∑_{σ} exp(-β H(σ))`, Equation (3). -/
noncomputable def isingPartitionFunction (L M : ℕ) (β J_horiz J_vert : ℝ)
    [Fintype {σ : Fin L → Fin M → ℤ // IsIsingSpinConfig σ}] : ℝ :=
  ∑ σ : {σ : Fin L → Fin M → ℤ // IsIsingSpinConfig σ},
    Real.exp (-β * isingCylinderHamiltonian J_horiz J_vert σ.1)

theorem isingPartitionFunction_pos (L M : ℕ) (β J_horiz J_vert : ℝ)
    [Fintype {σ : Fin L → Fin M → ℤ // IsIsingSpinConfig σ}] :
    0 < isingPartitionFunction L M β J_horiz J_vert := by
  have : Nonempty {σ : Fin L → Fin M → ℤ // IsIsingSpinConfig σ} :=
    ⟨⟨fun _ _ => 1, fun _ _ => Or.inl rfl⟩⟩
  exact Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Horizontal coupling parameter `z = tanh(β J^↔)`. -/
noncomputable def isingCouplingZ (β J_horiz : ℝ) : ℝ :=
  Real.tanh (β * J_horiz)

/-- Vertical dual coupling parameter `t = exp(-2 β J^↕)`. -/
noncomputable def isingCouplingT (β J_vert : ℝ) : ℝ :=
  Real.exp (-2 * β * J_vert)

/-- Criticality condition `t = z` for the anisotropic 2D Ising model, Equation (2). -/
def IsCriticalCoupling (β J_horiz J_vert : ℝ) : Prop :=
  isingCouplingT β J_vert = isingCouplingZ β J_horiz

theorem isCriticalCoupling_iff (β J_horiz J_vert : ℝ) :
    IsCriticalCoupling β J_horiz J_vert ↔
      Real.exp (-2 * β * J_vert) = Real.tanh (β * J_horiz) :=
  Iff.rfl

theorem isingCouplingT_pos (β J_vert : ℝ) : 0 < isingCouplingT β J_vert :=
  Real.exp_pos _

theorem abs_isingCouplingZ_lt_one (β J_horiz : ℝ) : |isingCouplingZ β J_horiz| < 1 := by
  rw [isingCouplingZ, abs_lt, Real.tanh_eq_sinh_div_cosh]
  have hcosh : 0 < Real.cosh (β * J_horiz) := Real.cosh_pos _
  have h1 : Real.sinh (β * J_horiz) < Real.cosh (β * J_horiz) :=
    Real.sinh_lt_cosh (β * J_horiz)
  have h2 : -Real.cosh (β * J_horiz) < Real.sinh (β * J_horiz) := by
    have hpos : 0 < Real.cosh (β * J_horiz) + Real.sinh (β * J_horiz) := by
      rw [Real.cosh_add_sinh]; exact Real.exp_pos _
    linarith
  exact ⟨(lt_div_iff₀ hcosh).mpr (by linarith), (div_lt_iff₀ hcosh).mpr (by linarith)⟩

theorem isCriticalCoupling_couplingZ_mem_Ioo {β J_horiz J_vert : ℝ}
    (hcrit : IsCriticalCoupling β J_horiz J_vert) :
    isingCouplingZ β J_horiz ∈ Set.Ioo 0 1 := by
  refine ⟨?_, (abs_lt.mp (abs_isingCouplingZ_lt_one β J_horiz)).2⟩
  rw [← hcrit]
  exact isingCouplingT_pos β J_vert

/-- Dimer / transfer-matrix factorization `Z = Z₁ √det(Q + κ)` with open and disordered
boundaries, Equation (4). -/
noncomputable def isingDimerPartition {M : ℕ} (Z₁ : ℝ) (Q κ : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  Z₁ * Real.sqrt (Matrix.det (Q + κ))

/-- Quenched surface disorder diagonal matrix
`κ = diag(ε_M ε_1, ε_1 ε_2, ..., ε_{M-1} ε_M)`, Equation (6). -/
def isingSurfaceDisorder {M : ℕ} (ε : Fin M → ℤ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun m : Fin M =>
    ((ε (m - ⟨1 % M, Nat.mod_lt 1 (Nat.zero_lt_of_lt m.isLt)⟩) * ε m : ℤ) : ℝ)

@[simp]
theorem isingSurfaceDisorder_apply {M : ℕ} (ε : Fin M → ℤ) (i j : Fin M) :
    isingSurfaceDisorder ε i j =
      if i = j then
        ((ε (i - ⟨1 % M, Nat.mod_lt 1 (Nat.zero_lt_of_lt i.isLt)⟩) * ε i : ℤ) : ℝ)
      else 0 := by
  rw [isingSurfaceDisorder, Matrix.diagonal_apply]

/-- Every quenched `±1` surface spin configuration produces a unit-determinant disorder matrix
`det κ = 1`. -/
theorem det_isingSurfaceDisorder_eq_one {M : ℕ} {ε : Fin M → ℤ}
    (hε : ∀ m, ε m = 1 ∨ ε m = -1) :
    Matrix.det (isingSurfaceDisorder ε) = 1 := by
  rw [isingSurfaceDisorder, Matrix.det_diagonal]
  cases M with
  | zero => simp
  | succ n =>
    have hprod :
        (∏ m : Fin (n + 1),
          (ε (m - ⟨1 % (n + 1), Nat.mod_lt 1 (Nat.succ_pos n)⟩) * ε m : ℤ)) = 1 := by
      rw [Finset.prod_mul_distrib]
      have hshift :
          (∏ m : Fin (n + 1), ε (m - ⟨1 % (n + 1), Nat.mod_lt 1 (Nat.succ_pos n)⟩)) =
            ∏ m : Fin (n + 1), ε m :=
        Fintype.prod_bijective _ (fin_sub_left_bijective _) _ _ (fun _ => rfl)
      rw [hshift, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun m _ => ?_
      rcases hε m with h | h <;> simp [h]
    exact_mod_cast hprod

/-- Total dimensionless free energy `F = -ln Z`, Equation (7). -/
noncomputable def isingFreeEnergy (Z : ℝ) : ℝ := -Real.log Z

/-- Bulk disorder-independent free energy `F₁ = -ln Z₁`, Equation (7). -/
noncomputable def isingBulkFreeEnergy (Z₁ : ℝ) : ℝ := -Real.log Z₁

/-- Surface-disorder contribution to the free energy `F₂(κ) = -(1/2) ln det(Q + κ)`,
Equation (7). -/
noncomputable def isingDisorderFreeEnergy {M : ℕ} (Q κ : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (Matrix.det (Q + κ))

/-- Additive decomposition `F = F₁ + F₂(κ)` of the free energy, Equation (7). -/
theorem isingFreeEnergy_dimerPartition {M : ℕ} {Z₁ : ℝ} {Q κ : Matrix (Fin M) (Fin M) ℝ}
    (hZ₁ : 0 < Z₁) (hdet : 0 < Matrix.det (Q + κ)) :
    isingFreeEnergy (isingDimerPartition Z₁ Q κ) =
      isingBulkFreeEnergy Z₁ + isingDisorderFreeEnergy Q κ := by
  rw [isingFreeEnergy, isingDimerPartition, Real.log_mul hZ₁.ne' (Real.sqrt_pos.mpr hdet).ne',
    Real.log_sqrt hdet.le, isingBulkFreeEnergy, isingDisorderFreeEnergy]
  ring

/-- Configuration sum `∑_{ε} ln det(Q + κ)` entering the disorder average of `F₂(κ)`,
Equation (8). -/
noncomputable def isingDisorderAvgLogDet {M : ℕ} (Q : Matrix (Fin M) (Fin M) ℝ)
    [Fintype {ε : Fin M → ℤ // ∀ m, ε m = 1 ∨ ε m = -1}] : ℝ :=
  ∑ ε : {ε : Fin M → ℤ // ∀ m, ε m = 1 ∨ ε m = -1},
    Real.log (Matrix.det (Q + isingSurfaceDisorder ε.1))

/-! ### Section 2.3: Real Skew-Circulant Matrices and Shift Expansion -/

/-- A real `M × M` skew-circulant matrix generated by `v : Fin M → ℝ`:
`S_{i,j} = v_{i - j}` for `j ≤ i` and `-v_{i - j (mod M)}` for `i < j`. -/
def skewCirculant {M : ℕ} (v : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j : Fin M => if j.val ≤ i.val then v (i - j) else -v (i - j)

@[simp]
theorem skewCirculant_apply {M : ℕ} (v : Fin M → ℝ) (i j : Fin M) :
    skewCirculant v i j = if j.val ≤ i.val then v (i - j) else -v (i - j) :=
  rfl

theorem skewCirculant_apply_of_le {M : ℕ} (v : Fin M → ℝ) {i j : Fin M} (hij : j.val ≤ i.val) :
    skewCirculant v i j = v (i - j) :=
  ite_eq_left_iff.mpr fun h => absurd hij h

theorem skewCirculant_apply_of_gt {M : ℕ} (v : Fin M → ℝ) {i j : Fin M} (hij : i.val < j.val) :
    skewCirculant v i j = -v (i - j) :=
  ite_eq_right_iff.mpr fun h => absurd hij (Nat.not_lt.mpr h)

theorem skewCirculant_col_zero {M : ℕ} (v : Fin M → ℝ) (i : Fin M) :
    skewCirculant v i ⟨0, Nat.zero_lt_of_lt i.isLt⟩ = v i := by
  have hsub : i - (⟨0, Nat.zero_lt_of_lt i.isLt⟩ : Fin M) = i := by
    ext; simp [fin_val_sub_of_le]
  simp [skewCirculant_apply, hsub]

theorem skewCirculant_injective {M : ℕ} : Function.Injective (@skewCirculant M) := by
  intro v w hvw; ext i
  have h := congr_fun (congr_fun hvw i) ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  rw [skewCirculant_col_zero, skewCirculant_col_zero] at h; exact h

@[simp]
theorem skewCirculant_inj {M : ℕ} {v w : Fin M → ℝ} :
    skewCirculant v = skewCirculant w ↔ v = w :=
  skewCirculant_injective.eq_iff

@[simp]
theorem skewCirculant_zero (M : ℕ) : skewCirculant (0 : Fin M → ℝ) = 0 := by
  ext i j; simp [skewCirculant_apply]

@[simp]
theorem skewCirculant_add {M : ℕ} (v w : Fin M → ℝ) :
    skewCirculant (v + w) = skewCirculant v + skewCirculant w := by
  ext i j; simp only [skewCirculant_apply, Pi.add_apply, Matrix.add_apply]; split_ifs <;> ring

@[simp]
theorem skewCirculant_neg {M : ℕ} (v : Fin M → ℝ) :
    skewCirculant (-v) = -skewCirculant v := by
  ext i j; simp only [skewCirculant_apply, Pi.neg_apply, Matrix.neg_apply]; split_ifs <;> ring

@[simp]
theorem skewCirculant_sub {M : ℕ} (v w : Fin M → ℝ) :
    skewCirculant (v - w) = skewCirculant v - skewCirculant w := by
  ext i j; simp only [skewCirculant_apply, Pi.sub_apply, Matrix.sub_apply]; split_ifs <;> ring

@[simp]
theorem skewCirculant_smul {M : ℕ} (c : ℝ) (v : Fin M → ℝ) :
    skewCirculant (c • v) = c • skewCirculant v := by
  ext i j
  simp only [skewCirculant_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  split_ifs <;> ring

/-- `skewCirculant` as an `ℝ`-linear map `(Fin M → ℝ) →ₗ[ℝ] Matrix (Fin M) (Fin M) ℝ`. -/
def skewCirculantLinearMap (M : ℕ) : (Fin M → ℝ) →ₗ[ℝ] Matrix (Fin M) (Fin M) ℝ where
  toFun := skewCirculant
  map_add' := skewCirculant_add
  map_smul' := skewCirculant_smul

/-- Explicit `4 × 4` skew-circulant matrix entry structure, Equation (15). -/
theorem skewCirculant_four_eq (v : Fin 4 → ℝ) :
    skewCirculant v =
      !![v 0, -v 3, -v 2, -v 1;
         v 1,  v 0, -v 3, -v 2;
         v 2,  v 1,  v 0, -v 3;
         v 3,  v 2,  v 1,  v 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Fundamental skew-circulant shift matrix `h_{i,j} = δ_{i-1,j} - δ_{i,0} δ_{j,M-1}`,
Equation (14). -/
def skewShift (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j : Fin M =>
    (if i.val = j.val + 1 then (1 : ℝ) else 0) -
      (if i.val = 0 ∧ j.val + 1 = M then 1 else 0)

@[simp]
theorem skewShift_apply (M : ℕ) (i j : Fin M) :
    skewShift M i j =
      (if i.val = j.val + 1 then (1 : ℝ) else 0) -
        (if i.val = 0 ∧ j.val + 1 = M then 1 else 0) :=
  rfl

/-- For `M ≥ 2`, `skewShift M` is the skew-circulant matrix generated by `e₁`. -/
theorem skewShift_eq_skewCirculant {M : ℕ} (hM : 2 ≤ M) :
    skewShift M = skewCirculant (fun i : Fin M => if i.val = 1 then (1 : ℝ) else 0) := by
  ext i j
  have hi : i.val < M := i.isLt
  have hj : j.val < M := j.isLt
  simp only [skewShift_apply, skewCirculant_apply]
  by_cases hij : j.val ≤ i.val
  · have hno_wrap : ¬ (i.val = 0 ∧ j.val + 1 = M) := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hij h), fin_val_sub_of_le hij,
      ite_eq_right_iff.mpr (fun h => absurd h hno_wrap), sub_zero]
    by_cases hstep : i.val = j.val + 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hstep h), ite_eq_left_iff.mpr (fun h => by omega)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hstep), ite_eq_right_iff.mpr (fun h => by omega)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hij), fin_val_sub_of_gt (Nat.not_le.mp hij),
      ite_eq_right_iff.mpr (fun h => absurd h (by omega)), zero_sub]
    by_cases hwrap : i.val = 0 ∧ j.val + 1 = M
    · rw [ite_eq_left_iff.mpr (fun h => absurd hwrap h), ite_eq_left_iff.mpr (fun h => by omega)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hwrap),
        ite_eq_right_iff.mpr (fun h => by omega), neg_zero]

private lemma skewShift_mul_step {M : ℕ} (hM : 2 ≤ M) (A : Matrix (Fin M) (Fin M) ℝ)
    (i j : Fin M) :
    (A * skewShift M) i j =
      A i (j + ⟨1, by omega⟩) * (if j.val + 1 < M then (1 : ℝ) else -1) := by
  rw [Matrix.mul_apply]
  have hsum :
      (∑ r : Fin M, A i r * skewShift M r j) =
        A i (j + ⟨1, by omega⟩) * skewShift M (j + ⟨1, by omega⟩) j := by
    refine Finset.sum_eq_single (f := fun r : Fin M => A i r * skewShift M r j)
      (j + ⟨1, by omega⟩) ?_ (fun hmem => False.elim (hmem (Finset.mem_univ _)))
    intro r _ hr
    have hzero : skewShift M r j = 0 := by
      simp only [skewShift_apply]
      have hval : (j + (⟨1, by omega⟩ : Fin M)).val = (j.val + 1) % M := Fin.val_add _ _
      by_cases hwrap : j.val + 1 = M
      · have hr0 : r.val ≠ 0 := fun hr0 => hr (Fin.ext (by rw [hr0, hval, hwrap, Nat.mod_self]))
        rw [ite_eq_right_iff.mpr (fun h => by omega),
          ite_eq_right_iff.mpr (fun h => absurd h.1 hr0), sub_self]
      · have hlt : j.val + 1 < M := by omega
        have hrne : r.val ≠ j.val + 1 :=
          fun hreq => hr (Fin.ext (by rw [hreq, hval, Nat.mod_eq_of_lt hlt]))
        rw [ite_eq_right_iff.mpr (fun h => absurd h hrne),
          ite_eq_right_iff.mpr (fun h => absurd h.2 hwrap), sub_self]
    rw [hzero, mul_zero]
  rw [hsum]; congr 1
  simp only [skewShift_apply, Fin.val_add]
  by_cases hwrap : j.val + 1 = M
  · have hmod0 : (j.val + 1) % M = 0 := by rw [hwrap, Nat.mod_self]
    rw [ite_eq_right_iff.mpr (fun h => by omega),
      ite_eq_left_iff.mpr (fun hn => absurd ⟨hmod0, hwrap⟩ hn),
      ite_eq_right_iff.mpr (fun h => by omega)]
    norm_num
  · have hlt : j.val + 1 < M := by omega
    have hmod : (j.val + 1) % M = j.val + 1 := Nat.mod_eq_of_lt hlt
    rw [ite_eq_left_iff.mpr (fun hn => absurd hmod hn),
      ite_eq_right_iff.mpr (fun h => absurd h.2 hwrap),
      ite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
    norm_num

/-- Explicit entries of `skewShift M ^ m` for `0 ≤ m < M`. -/
theorem skewShift_pow_apply {M m : ℕ} (hm : m < M) (i j : Fin M) :
    (skewShift M ^ m) i j =
      if i = j + ⟨m, hm⟩ then (if j.val + m < M then (1 : ℝ) else -1) else 0 := by
  induction m generalizing i j with
  | zero =>
    have h0 : j + ⟨0, hm⟩ = j := Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt j.isLt])
    simp only [pow_zero, Matrix.one_apply, h0, Nat.add_zero, j.isLt, ↓reduceIte]
  | succ m ih =>
    have hm' : m < M := Nat.lt_of_succ_lt hm
    rw [pow_succ, skewShift_mul_step (by omega), ih hm']
    have hidx : j + ⟨1, by omega⟩ + ⟨m, hm'⟩ = j + ⟨m + 1, hm⟩ := by
      rw [add_assoc,
        show (⟨1, by omega⟩ + ⟨m, hm'⟩ : Fin M) = ⟨m + 1, hm⟩ from
          Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hm, add_comm])]
    rw [hidx]
    by_cases hi : i = j + ⟨m + 1, hm⟩
    · rw [ite_eq_left_iff.mpr (fun h => absurd hi h), ite_eq_left_iff.mpr (fun h => absurd hi h)]
      have hval1 : (j + (⟨1, by omega⟩ : Fin M)).val = (j.val + 1) % M := Fin.val_add _ _
      by_cases h1 : j.val + 1 < M
      · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), mul_one, hval1, Nat.mod_eq_of_lt h1]
        have hlt_iff : j.val + 1 + m < M ↔ j.val + (m + 1) < M := by omega
        simp only [hlt_iff]
      · have hwrap : j.val + 1 = M := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1), hval1, hwrap, Nat.mod_self, zero_add,
          ite_eq_left_iff.mpr (fun h => absurd hm' h), ite_eq_right_iff.mpr (fun h => by omega)]
        norm_num
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hi),
        ite_eq_right_iff.mpr (fun h => absurd h hi), zero_mul]

/-- The `M`-th power of the `M × M` skew-shift matrix equals `-1`, Equation (14). -/
theorem skewShift_pow_dim {M : ℕ} (hM : 0 < M) : skewShift M ^ M = -1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  by_cases hm0 : m = 0
  · subst hm0; ext i j; fin_cases i; fin_cases j; simp [skewShift_apply]
  · rw [pow_succ]; ext i j
    have hj := j.isLt
    rw [skewShift_mul_step (by omega), skewShift_pow_apply (Nat.lt_succ_self m),
      Matrix.neg_apply, Matrix.one_apply]
    have hidx : j + ⟨1, by omega⟩ + ⟨m, Nat.lt_succ_self m⟩ = j := by
      rw [add_assoc,
        show (⟨1, by omega⟩ + ⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = 0 from
          Fin.ext (by simp [Fin.val_add, add_comm]),
        add_zero]
    rw [hidx]
    by_cases hij : i = j
    · rw [ite_eq_left_iff.mpr (fun h => absurd hij h), ite_eq_left_iff.mpr (fun h => absurd hij h)]
      have hval1 : (j + (⟨1, by omega⟩ : Fin (m + 1))).val = (j.val + 1) % (m + 1) :=
        Fin.val_add _ _
      by_cases h1 : j.val + 1 < m + 1
      · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), mul_one, hval1, Nat.mod_eq_of_lt h1,
          ite_eq_right_iff.mpr (fun h => by omega)]
      · have hwrap : j.val + 1 = m + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1), hval1, hwrap, Nat.mod_self, zero_add,
          ite_eq_left_iff.mpr (fun h => absurd (Nat.lt_succ_self m) h)]
        norm_num
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hij),
        ite_eq_right_iff.mpr (fun h => absurd h hij), zero_mul, neg_zero]

/-- Power-series expansion `S = ∑_{m=0}^{M-1} S_m h^m` of a real skew-circulant matrix in powers
of the shift matrix `h = skewShift M`, Equation (14). -/
theorem skewCirculant_eq_sum_pow {M : ℕ} (v : Fin M → ℝ) :
    skewCirculant v = ∑ m : Fin M, v m • skewShift M ^ m.val := by
  cases M with
  | zero => ext i; exact Fin.elim0 i
  | succ n =>
    ext i j; rw [skewCirculant_apply, Matrix.sum_apply]
    have htarget :
        (∑ m : Fin (n + 1), (v m • skewShift (n + 1) ^ m.val) i j) =
          (v (i - j) • skewShift (n + 1) ^ (i - j).val) i j := by
      refine Finset.sum_eq_single (i - j) ?_ (fun hmem => False.elim (hmem (Finset.mem_univ _)))
      intro m _ hm
      simp only [Matrix.smul_apply, skewShift_pow_apply m.isLt, smul_eq_mul]
      have hne : i ≠ j + m := fun heq => hm (by rw [heq, add_sub_cancel_left])
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    rw [htarget, Matrix.smul_apply, skewShift_pow_apply (i - j).isLt, smul_eq_mul,
      ite_eq_left_iff.mpr (fun h => absurd (add_sub_cancel j i).symm h)]
    by_cases hij : j.val ≤ i.val
    · rw [ite_eq_left_iff.mpr (fun h => absurd hij h), fin_val_sub_of_le hij,
        ite_eq_left_iff.mpr (fun h => by omega), mul_one]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hij),
        fin_val_sub_of_gt (Nat.not_le.mp hij), ite_eq_right_iff.mpr (fun h => by omega),
        mul_neg_one]

/-! ### Section 2.3: Fourier Diagonalization of Skew-Circulant Matrices -/

/-- Unitary Fourier matrix `G_{i,j} = M^{-1/2} exp(2π i · i (j + 1/2) / M)` diagonalizing all
`M × M` skew-circulant matrices, Equation (16). -/
noncomputable def skewFourierG (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j : Fin M =>
    ((M : ℂ) ^ (-(1 / 2 : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * ((j.val : ℂ) + 1 / 2) / (M : ℂ))

/-- Eigenvalues `λ_{h, i} = exp(2π i (i + 1/2) / M)` of the fundamental skew-shift matrix `h`,
Equation (16). -/
noncomputable def skewShiftEig (M : ℕ) (i : Fin M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((i.val : ℂ) + 1 / 2) / (M : ℂ))

/-- Eigenvalues `λ_{S, i} = ∑_{m=0}^{M-1} v_m λ_{h, i}^m` of `skewCirculant v`,
Equation (17). -/
noncomputable def skewCirculantEig {M : ℕ} (v : Fin M → ℝ) (i : Fin M) : ℂ :=
  ∑ m : Fin M, (v m : ℂ) * skewShiftEig M i ^ m.val

private lemma nat_rpow_neg_half_eq_ofReal {M : ℕ} (hM : 0 < M) :
    (M : ℂ) ^ (-(1 / 2 : ℂ)) = (((M : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hM.ne'),
    Real.rpow_def_of_pos hMpos, ← Complex.ofReal_natCast M, ← Complex.ofReal_log hMpos.le,
    Complex.ofReal_exp]
  congr 1; push_cast; ring

private lemma nat_rpow_neg_half_mul_self {M : ℕ} (hM : 0 < M) :
    ((M : ℂ) ^ (-(1 / 2 : ℂ))) * ((M : ℂ) ^ (-(1 / 2 : ℂ))) = (M : ℂ)⁻¹ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [nat_rpow_neg_half_eq_ofReal hM, ← Complex.ofReal_mul, ← Real.rpow_add hMpos]
  norm_num [Real.rpow_neg_one]

private lemma skewFourierG_entry_conj {M : ℕ} (hM : 0 < M) (i j : Fin M) :
    star (skewFourierG M i j) =
      ((M : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp
          (-(2 * Real.pi * Complex.I * (i.val : ℂ) * ((j.val : ℂ) + 1 / 2) / (M : ℂ))) := by
  simp only [skewFourierG, Matrix.of_apply, star_mul']
  have h1 : star ((M : ℂ) ^ (-(1 / 2 : ℂ))) = (M : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [nat_rpow_neg_half_eq_ofReal hM, Complex.star_def, Complex.conj_ofReal]
  have h2 :
      star
        (Complex.exp
          (2 * Real.pi * Complex.I * (i.val : ℂ) * ((j.val : ℂ) + 1 / 2) / (M : ℂ))) =
        Complex.exp
          (-(2 * Real.pi * Complex.I * (i.val : ℂ) * ((j.val : ℂ) + 1 / 2) / (M : ℂ))) := by
    rw [show star (Complex.exp _) = Complex.exp (starRingEnd ℂ _) from (Complex.exp_conj _).symm]
    congr 1; simp [Complex.conj_ofReal, map_ofNat]; ring
  rw [h1, h2]

private lemma sum_exp_two_pi_I_div_nat_mul_int {M : ℕ} (hM : 0 < M) (d : ℤ) :
    (∑ r : Fin M, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (r.val : ℂ) / (M : ℂ))) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ))
  have hterm : ∀ r : Fin M,
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (r.val : ℂ) / (M : ℂ)) = ζ ^ r.val := by
    intro r; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]; rw [Fin.sum_univ_eq_sum_range]
  by_cases hd : (M : ℤ) ∣ d
  · rw [ite_eq_left_iff.mpr (fun h => absurd hd h)]
    rcases hd with ⟨q, rfl⟩
    have hζ1 : ζ = 1 := by
      have harg : 2 * Real.pi * Complex.I * (((M : ℤ) * q : ℤ) : ℂ) / (M : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hMc]
      rw [show ζ = Complex.exp (2 * Real.pi * Complex.I * (((M : ℤ) * q : ℤ) : ℂ) / (M : ℂ))
        from rfl, harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hd)]
    have hζne1 : ζ ≠ 1 := by
      intro hζ1; rw [Complex.exp_eq_one_iff] at hζ1; rcases hζ1 with ⟨q, hq⟩
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (d : ℂ) = (q : ℂ) * (M : ℂ) := mul_left_cancel₀ hpi (by
        calc (2 * Real.pi * Complex.I) * (d : ℂ)
              = (2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ)) * (M : ℂ) := by field_simp [hMc]
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) := by rw [hq]
          _ = (2 * Real.pi * Complex.I) * ((q : ℂ) * (M : ℂ)) := by ring)
      have hzq : d = q * (M : ℤ) := by exact_mod_cast hmul
      exact hd ⟨q, by linarith⟩
    have hζpow : ζ ^ M = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (M : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hMc]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ζ M; rw [hζpow, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hζne1)

/-- `Gᴴ * G = 1`: columns of `skewFourierG M` form an orthonormal basis of `ℂ^M` for `0 < M`. -/
theorem skewFourierG_conjTranspose_mul_self {M : ℕ} (hM : 0 < M) :
    (skewFourierG M)ᴴ * skewFourierG M = 1 := by
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ i : Fin M, (skewFourierG M)ᴴ j i * skewFourierG M i k =
      (M : ℂ)⁻¹ * Complex.exp
        (2 * Real.pi * Complex.I * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (i.val : ℂ) /
          (M : ℂ)) := by
    intro i; rw [Matrix.conjTranspose_apply, skewFourierG_entry_conj hM]
    simp only [skewFourierG, Matrix.of_apply]
    rw [mul_mul_mul_comm, nat_rpow_neg_half_mul_self hM, ← Complex.exp_add]
    congr 2; push_cast; field_simp [hMc]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_exp_two_pi_I_div_nat_mul_int hM]
  by_cases hjk : j = k
  · subst hjk; simp [hMc]
  · have hndvd : ¬ ((M : ℤ) ∣ (k.val : ℤ) - (j.val : ℤ)) := by
      intro hdvd; have hjlt : (j.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr j.isLt
      have hklt : (k.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr k.isLt
      rcases hdvd with ⟨q, hq⟩
      have : -1 < q := by nlinarith
      have : q < 1 := by nlinarith
      have hq0 : q = 0 := by omega
      subst hq0; exact hjk (Fin.ext (by omega))
    rw [ite_eq_right_iff.mpr (fun h => absurd h hjk),
      ite_eq_right_iff.mpr (fun h => absurd h hndvd), mul_zero]

/-- `G * Gᴴ = 1`: `skewFourierG M` is unitary for `0 < M`. -/
theorem skewFourierG_mul_conjTranspose {M : ℕ} (hM : 0 < M) :
    skewFourierG M * (skewFourierG M)ᴴ = 1 :=
  mul_eq_one_comm.mp (skewFourierG_conjTranspose_mul_self hM)

private lemma skewFourierG_transpose_mul_conjTranspose {M : ℕ} (hM : 0 < M) :
    (skewFourierG M)ᵀ * ((skewFourierG M)ᵀ)ᴴ = 1 := by
  ext i j
  have h := congr_fun (congr_fun (skewFourierG_conjTranspose_mul_self hM) j) i
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.one_apply, eq_comm, mul_comm] using h

private lemma skewFourierG_conjTranspose_transpose_mul_self {M : ℕ} (hM : 0 < M) :
    ((skewFourierG M)ᵀ)ᴴ * (skewFourierG M)ᵀ = 1 :=
  mul_eq_one_comm.mp (skewFourierG_transpose_mul_conjTranspose hM)

private lemma sum_skewShift_kernel {M : ℕ} (hM : 0 < M) (a b : Fin M) :
    (∑ r : Fin M,
      (M : ℂ)⁻¹ * Complex.exp
        (2 * Real.pi * Complex.I * (((b.val : ℤ) - (a.val : ℤ) + 1 : ℤ) : ℂ) *
          ((r.val : ℂ) + 1 / 2) / (M : ℂ))) = ((skewShift M a b : ℝ) : ℂ) := by
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  set d : ℤ := (b.val : ℤ) - (a.val : ℤ) + 1
  have hterm : ∀ r : Fin M,
      (M : ℂ)⁻¹ * Complex.exp
        (2 * Real.pi * Complex.I * (d : ℂ) * ((r.val : ℂ) + 1 / 2) / (M : ℂ)) =
        (M : ℂ)⁻¹ * Complex.exp (Real.pi * Complex.I * (d : ℂ) / (M : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (r.val : ℂ) / (M : ℂ)) := by
    intro r
    have harg : 2 * Real.pi * Complex.I * (d : ℂ) * ((r.val : ℂ) + 1 / 2) / (M : ℂ) =
        Real.pi * Complex.I * (d : ℂ) / (M : ℂ) +
          2 * Real.pi * Complex.I * (d : ℂ) * (r.val : ℂ) / (M : ℂ) := by
      field_simp [hMc]; ring
    rw [harg, Complex.exp_add, ← mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_exp_two_pi_I_div_nat_mul_int hM d, skewShift_apply]
  have halt : (a.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr a.isLt
  have hblt : (b.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr b.isLt
  by_cases hstep : a.val = b.val + 1
  · have hd0 : d = 0 := by dsimp [d]; omega
    have hno_wrap : ¬ (a.val = 0 ∧ b.val + 1 = M) := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd hstep h),
      ite_eq_right_iff.mpr (fun h => absurd h hno_wrap), hd0]; simp [hMc]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hstep)]
    by_cases hwrap : a.val = 0 ∧ b.val + 1 = M
    · have hdM : d = (M : ℤ) := by dsimp [d]; omega
      rw [ite_eq_left_iff.mpr (fun h => absurd hwrap h), hdM,
        ite_eq_left_iff.mpr (fun h => absurd (dvd_refl _) h)]
      have hexp : Complex.exp (Real.pi * Complex.I * (((M : ℤ) : ℂ)) / (M : ℂ)) = -1 := by
        rw [show Real.pi * Complex.I * (((M : ℤ) : ℂ)) / (M : ℂ) = Real.pi * Complex.I by
          push_cast; field_simp [hMc], Complex.exp_pi_mul_I]
      rw [hexp]; push_cast; field_simp [hMc]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hwrap)]
      have hndvd : ¬ ((M : ℤ) ∣ d) := by
        intro hdvd; rcases hdvd with ⟨q, hq⟩
        have : -(M : ℤ) < (M : ℤ) * q := by dsimp [d] at hq; omega
        have : (M : ℤ) * q ≤ (M : ℤ) * 1 := by dsimp [d] at hq; omega
        have : -1 < q := by nlinarith
        have : q ≤ 1 := by nlinarith
        have hq0 : q = 0 ∨ q = 1 := by omega
        rcases hq0 with rfl | rfl <;> dsimp [d] at hq <;> omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hndvd)]; simp

/-- With `G_{i,j} = M^{-1/2} exp(2π i · i (j + 1/2) / M)`, the product
`G * diag(λ_h) * Gᴴ` equals `hᵀ`, clarifying Equation (16). -/
theorem skewFourierG_mul_diagonal_mul_conjTranspose_shift {M : ℕ} (hM : 0 < M) :
    skewFourierG M * Matrix.diagonal (skewShiftEig M) * (skewFourierG M)ᴴ =
      ((skewShift M)ᵀ).map Complex.ofReal := by
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext i j
  rw [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, ← sum_skewShift_kernel hM j i]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single r (fun s _ hs => by simp [hs])
    (fun hmem => False.elim (hmem (Finset.mem_univ _))), Matrix.conjTranspose_apply,
    skewFourierG_entry_conj hM]
  simp only [skewFourierG, skewShiftEig, Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte]
  rw [mul_assoc ((M : ℂ) ^ (-(1 / 2 : ℂ))), mul_mul_mul_comm, nat_rpow_neg_half_mul_self hM,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2; push_cast; field_simp [hMc]; ring

/-- Taking the transpose of `G` yields the unitary matrix `U = (skewFourierG M)ᵀ` with entries
`M^{-1/2} exp(2π i (i + 1/2) j / M)` satisfying `Uᴴ * diag(λ_h) * U = h`, Equation (16). -/
theorem skewFourierG_transpose_conjTranspose_mul_diagonal_mul_self_shift {M : ℕ} (hM : 0 < M) :
    ((skewFourierG M)ᵀ)ᴴ * Matrix.diagonal (skewShiftEig M) * (skewFourierG M)ᵀ =
      (skewShift M).map Complex.ofReal := by
  ext i j
  have h := congr_fun (congr_fun (skewFourierG_mul_diagonal_mul_conjTranspose_shift hM) j) i
  rw [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply] at h
  rw [Matrix.mul_apply, Matrix.map_apply, ← h]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hL : (((skewFourierG M)ᵀ)ᴴ * Matrix.diagonal (skewShiftEig M)) i r =
      ((skewFourierG M)ᵀ)ᴴ i r * skewShiftEig M r := by
    rw [Matrix.mul_apply, Finset.sum_eq_single r (fun s _ hs => by simp [hs])
      (fun hmem => False.elim (hmem (Finset.mem_univ _)))]
    simp
  have hR : (skewFourierG M * Matrix.diagonal (skewShiftEig M)) j r =
      skewFourierG M j r * skewShiftEig M r := by
    rw [Matrix.mul_apply, Finset.sum_eq_single r (fun s _ hs => by simp [hs])
      (fun hmem => False.elim (hmem (Finset.mem_univ _)))]
    simp
  rw [hL, hR]; simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]; ring

/-- Exact spectral decomposition `(Gᵀ)ᴴ * diag(λ_S) * Gᵀ = S` of an arbitrary real skew-circulant
matrix `S = skewCirculant v`, Equation (17). -/
theorem skewFourierG_transpose_conjTranspose_mul_diagonal_mul_self {M : ℕ} (hM : 0 < M)
    (v : Fin M → ℝ) :
    ((skewFourierG M)ᵀ)ᴴ * Matrix.diagonal (skewCirculantEig v) * (skewFourierG M)ᵀ =
      (skewCirculant v).map Complex.ofReal := by
  have hpow : ∀ m : ℕ,
      ((skewFourierG M)ᵀ)ᴴ * Matrix.diagonal (fun r : Fin M => skewShiftEig M r ^ m) *
        (skewFourierG M)ᵀ = ((skewShift M ^ m).map Complex.ofReal) := by
    intro m; induction m with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one]
      rw [skewFourierG_conjTranspose_transpose_mul_self hM]
      ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
    | succ m ih =>
      have hdiag : Matrix.diagonal (fun r : Fin M => skewShiftEig M r ^ (m + 1)) =
          Matrix.diagonal (fun r : Fin M => skewShiftEig M r ^ m) *
            Matrix.diagonal (skewShiftEig M) := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1
      calc ((skewFourierG M)ᵀ)ᴴ * Matrix.diagonal (fun r : Fin M => skewShiftEig M r ^ (m + 1)) *
              (skewFourierG M)ᵀ
            = (((skewFourierG M)ᵀ)ᴴ * Matrix.diagonal (fun r : Fin M => skewShiftEig M r ^ m) *
                  (skewFourierG M)ᵀ) *
                (((skewFourierG M)ᵀ)ᴴ * Matrix.diagonal (skewShiftEig M) * (skewFourierG M)ᵀ) := by
              rw [hdiag]; simp only [Matrix.mul_assoc]
              have hmid : (skewFourierG M)ᵀ * (((skewFourierG M)ᵀ)ᴴ *
                  (Matrix.diagonal (skewShiftEig M) * (skewFourierG M)ᵀ)) =
                  Matrix.diagonal (skewShiftEig M) * (skewFourierG M)ᵀ := by
                rw [← Matrix.mul_assoc (skewFourierG M)ᵀ,
                  skewFourierG_transpose_mul_conjTranspose hM, Matrix.one_mul]
              rw [hmid]
        _ = ((skewShift M ^ m).map Complex.ofReal) * ((skewShift M).map Complex.ofReal) := by
            rw [ih, skewFourierG_transpose_conjTranspose_mul_diagonal_mul_self_shift hM]
        _ = ((skewShift M ^ (m + 1)).map Complex.ofReal) := by rw [pow_succ, ← matrix_ofReal_mul]
  have hdiag : Matrix.diagonal (skewCirculantEig v) =
      ∑ m : Fin M, (v m : ℂ) • Matrix.diagonal (fun r : Fin M => skewShiftEig M r ^ m.val) := by
    ext i j; simp only [skewCirculantEig, Matrix.diagonal_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, hpow]
  rw [skewCirculant_eq_sum_pow]; ext i j; simp [Matrix.sum_apply, Complex.ofReal_sum]

/-- Orthogonality `(skewShift M)ᵀ * skewShift M = 1` of the fundamental skew-shift matrix. -/
theorem skewShift_transpose_mul_self {M : ℕ} (hM : 0 < M) :
    (skewShift M)ᵀ * skewShift M = 1 := by
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hG : (skewFourierG M * Matrix.diagonal (skewShiftEig M) * (skewFourierG M)ᴴ) *
      (skewFourierG M * Matrix.diagonal (skewShiftEig M) * (skewFourierG M)ᴴ)ᴴ = 1 := by
    have hdiag : Matrix.diagonal (skewShiftEig M) * (Matrix.diagonal (skewShiftEig M))ᴴ = 1 := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]; ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, skewShiftEig, Pi.star_apply]
        rw [show star (Complex.exp _) = Complex.exp (starRingEnd ℂ _) from
          (Complex.exp_conj _).symm, ← Complex.exp_add]
        have harg : 2 * Real.pi * Complex.I * ((i.val : ℂ) + 1 / 2) / (M : ℂ) +
            starRingEnd ℂ (2 * Real.pi * Complex.I * ((i.val : ℂ) + 1 / 2) / (M : ℂ)) = 0 := by
          simp [Complex.conj_ofReal, map_ofNat]; ring
        rw [harg, Complex.exp_zero]
      · simp [hij]
    calc (skewFourierG M * Matrix.diagonal (skewShiftEig M) * (skewFourierG M)ᴴ) *
            (skewFourierG M * Matrix.diagonal (skewShiftEig M) * (skewFourierG M)ᴴ)ᴴ
          = skewFourierG M * Matrix.diagonal (skewShiftEig M) *
              ((skewFourierG M)ᴴ * skewFourierG M) *
              (Matrix.diagonal (skewShiftEig M))ᴴ * (skewFourierG M)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = skewFourierG M *
            (Matrix.diagonal (skewShiftEig M) * (Matrix.diagonal (skewShiftEig M))ᴴ) *
            (skewFourierG M)ᴴ := by
          rw [skewFourierG_conjTranspose_mul_self hM]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, skewFourierG_mul_conjTranspose hM]
  rw [skewFourierG_mul_diagonal_mul_conjTranspose_shift hM] at hG
  have hconj : (((skewShift M)ᵀ).map Complex.ofReal)ᴴ = (skewShift M).map Complex.ofReal := by
    ext i j; simp
  rw [hconj, ← matrix_ofReal_mul] at hG
  ext i j; have hij := congr_fun (congr_fun hG i) j; apply Complex.ofReal_injective
  simp only [Matrix.map_apply, Matrix.one_apply] at hij ⊢; split_ifs at hij ⊢ <;> simp_all

/-- Equivalently, `G * diag(λ_h) * Gᴴ = h⁻¹`. -/
theorem skewFourierG_mul_diagonal_mul_conjTranspose_shift_eq_inv {M : ℕ} (hM : 0 < M) :
    skewFourierG M * Matrix.diagonal (skewShiftEig M) * (skewFourierG M)ᴴ =
      ((skewShift M)⁻¹).map Complex.ofReal := by
  rw [skewFourierG_mul_diagonal_mul_conjTranspose_shift hM]; congr 1
  exact (Matrix.inv_eq_left_inv (skewShift_transpose_mul_self hM)).symm

/-- Concrete `M = 2` counterexample showing `G * diag(λ_h) * Gᴴ ≠ h` (in Equation (16), the
ordering of `G` and `G†` is swapped). -/
theorem skewFourierG_two_mul_diagonal_ne_shift :
    skewFourierG 2 * Matrix.diagonal (skewShiftEig 2) * (skewFourierG 2)ᴴ ≠
      (skewShift 2).map Complex.ofReal := by
  intro heq; rw [skewFourierG_mul_diagonal_mul_conjTranspose_shift (by omega)] at heq
  have h10 := congr_fun (congr_fun heq 1) 0
  simp only [Matrix.map_apply, Matrix.transpose_apply, skewShift_apply, Fin.val_zero, Fin.val_one]
    at h10
  norm_num at h10

/-! ### Section 2.3: Even-Dimension Spectral Pairing, Determinant, Trace, and Jacobian -/

/-- Conjugate pairing `λ_{h, 2k - 1 - i} = conj(λ_{h, i})` of skew-shift eigenvalues in even
dimension `M = 2 * k`, Equations (18)–(21). -/
theorem skewShiftEig_conj_pair (k : ℕ) (i : Fin (2 * k)) :
    skewShiftEig (2 * k) ⟨2 * k - 1 - i.val, by omega⟩ =
      starRingEnd ℂ (skewShiftEig (2 * k) i) := by
  by_cases hk : k = 0
  · subst hk; exact Fin.elim0 i
  · have hMc : ((2 * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [skewShiftEig, ← Complex.exp_conj]
    have hsplit : 2 * Real.pi * Complex.I * (((2 * k - 1 - i.val : ℕ) : ℂ) + 1 / 2) /
        ((2 * k : ℕ) : ℂ) = 2 * Real.pi * Complex.I +
          starRingEnd ℂ (2 * Real.pi * Complex.I * ((i.val : ℂ) + 1 / 2) / ((2 * k : ℕ) : ℂ)) := by
      have hcast : ((2 * k - 1 - i.val : ℕ) : ℂ) = ((2 * k : ℕ) : ℂ) - 1 - (i.val : ℂ) := by
        have hle : i.val + 1 ≤ 2 * k := i.isLt
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]; simp [Complex.conj_ofReal, map_ofNat]; field_simp [hMc]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

/-- Conjugate pairing `λ_{S, 2k - 1 - i} = conj(λ_{S, i})` of skew-circulant eigenvalues in
even dimension `M = 2 * k`, Equations (18)–(21). -/
theorem skewCirculantEig_conj_pair {k : ℕ} (v : Fin (2 * k) → ℝ) (i : Fin (2 * k)) :
    skewCirculantEig v ⟨2 * k - 1 - i.val, by omega⟩ =
      starRingEnd ℂ (skewCirculantEig v i) := by
  simp only [skewCirculantEig, map_sum, map_mul, map_pow, Complex.conj_ofReal,
    skewShiftEig_conj_pair]

private lemma prod_fin_two_mul {α : Type*} [CommMonoid α] (k : ℕ) (f : Fin (2 * k) → α) :
    (∏ i : Fin (2 * k), f i) =
      (∏ j : Fin k, f ⟨j.val, by omega⟩) * (∏ j : Fin k, f ⟨2 * k - 1 - j.val, by omega⟩) := by
  let g : ℕ → α := fun i => if hi : i < 2 * k then f ⟨i, hi⟩ else 1
  have h1 : (∏ i : Fin (2 * k), f i) = ∏ i ∈ Finset.range (2 * k), g i := by
    rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun i _ => by simp [g, i.isLt]
  have h2 : (∏ j : Fin k, f ⟨j.val, by omega⟩) = ∏ j ∈ Finset.range k, g j := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun j _ => by simp [g, show j.val < 2 * k by omega]
  have h3 : (∏ j : Fin k, f ⟨2 * k - 1 - j.val, by omega⟩) =
      ∏ j ∈ Finset.range k, g (2 * k - 1 - j) := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun j _ => by simp [g, show 2 * k - 1 - j.val < 2 * k by omega]
  rw [h1, h2, h3, show 2 * k = k + k from Nat.two_mul k, Finset.prod_range_add]
  congr 1; rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_; rw [Finset.mem_range] at hj; congr 1; omega

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (k : ℕ) (f : Fin (2 * k) → α) :
    (∑ i : Fin (2 * k), f i) =
      (∑ j : Fin k, f ⟨j.val, by omega⟩) + (∑ j : Fin k, f ⟨2 * k - 1 - j.val, by omega⟩) := by
  let g : ℕ → α := fun i => if hi : i < 2 * k then f ⟨i, hi⟩ else 0
  have h1 : (∑ i : Fin (2 * k), f i) = ∑ i ∈ Finset.range (2 * k), g i := by
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => by simp [g, i.isLt]
  have h2 : (∑ j : Fin k, f ⟨j.val, by omega⟩) = ∑ j ∈ Finset.range k, g j := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [g, show j.val < 2 * k by omega]
  have h3 : (∑ j : Fin k, f ⟨2 * k - 1 - j.val, by omega⟩) =
      ∑ j ∈ Finset.range k, g (2 * k - 1 - j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [g, show 2 * k - 1 - j.val < 2 * k by omega]
  rw [h1, h2, h3, show 2 * k = k + k from Nat.two_mul k, Finset.sum_range_add]
  congr 1; rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_; rw [Finset.mem_range] at hj; congr 1; omega

/-- Determinant product formula `det S = ∏_{j=0}^{k-1} |λ_{S, j}|²` in even dimension
`M = 2 * k`, Equation (22). -/
theorem det_skewCirculant_eq_prod_normSq {k : ℕ} (v : Fin (2 * k) → ℝ) :
    Matrix.det (skewCirculant v) =
      ∏ j : Fin k, Complex.normSq (skewCirculantEig v ⟨j.val, by omega⟩) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hM : 0 < 2 * k := by omega
    apply Complex.ofReal_injective
    rw [ofReal_det, ← skewFourierG_transpose_conjTranspose_mul_diagonal_mul_self hM v,
      Matrix.det_mul, Matrix.det_mul, mul_right_comm (Matrix.det ((skewFourierG (2 * k))ᵀ)ᴴ),
      ← Matrix.det_mul, skewFourierG_conjTranspose_transpose_mul_self hM, Matrix.det_one, one_mul,
      Matrix.det_diagonal, prod_fin_two_mul, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [skewCirculantEig_conj_pair v ⟨j.val, by omega⟩, Complex.mul_conj]

/-- Non-negativity `det S ≥ 0` of any real skew-circulant matrix in even dimension,
Equation (22). -/
theorem det_skewCirculant_nonneg {k : ℕ} (v : Fin (2 * k) → ℝ) :
    0 ≤ Matrix.det (skewCirculant v) := by
  rw [det_skewCirculant_eq_prod_normSq]
  exact Finset.prod_nonneg fun j _ => Complex.normSq_nonneg _

/-- Trace norm-squared identity `tr(S Sᴴ) = M ∑_{m=0}^{M-1} v_m²`, Equation (23). -/
theorem trace_skewCirculant_mul_conjTranspose_eq_sum_sq {M : ℕ} (v : Fin M → ℝ) :
    Matrix.trace (skewCirculant v * (skewCirculant v)ᴴ) = (M : ℝ) * ∑ m : Fin M, v m ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial, skewCirculant_apply]
  have hrow : ∀ i : Fin M, (∑ j : Fin M,
      (if j.val ≤ i.val then v (i - j) else -v (i - j)) *
        (if j.val ≤ i.val then v (i - j) else -v (i - j))) = ∑ m : Fin M, v m ^ 2 := by
    intro i
    have hsq : ∀ j : Fin M,
        (if j.val ≤ i.val then v (i - j) else -v (i - j)) *
          (if j.val ≤ i.val then v (i - j) else -v (i - j)) = v (i - j) ^ 2 := by
      intro j; split_ifs <;> ring
    simp_rw [hsq]
    exact Fintype.sum_bijective (fun j : Fin M => i - j) (fin_sub_right_bijective i) _ _
      (fun _ => rfl)
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Spectral trace identity `tr(S Sᴴ) = 2 ∑_{j=0}^{k-1} |λ_{S, j}|²` in even dimension
`M = 2 * k`, Equation (23). -/
theorem trace_skewCirculant_mul_conjTranspose_eq_two_sum_normSq {k : ℕ} (v : Fin (2 * k) → ℝ) :
    Matrix.trace (skewCirculant v * (skewCirculant v)ᴴ) =
      2 * ∑ j : Fin k, Complex.normSq (skewCirculantEig v ⟨j.val, by omega⟩) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hM : 0 < 2 * k := by omega
    apply Complex.ofReal_injective
    have htr : (((Matrix.trace (skewCirculant v * (skewCirculant v)ᴴ) : ℝ)) : ℂ) =
        Matrix.trace (((skewCirculant v).map Complex.ofReal) *
          (((skewCirculant v).map Complex.ofReal))ᴴ) := by
      have hconj : (((skewCirculant v).map Complex.ofReal))ᴴ =
          ((skewCirculant v)ᴴ).map Complex.ofReal := by ext i j; simp
      rw [hconj, ← matrix_ofReal_mul]; simp [Matrix.trace, Complex.ofReal_sum]
    rw [htr, ← skewFourierG_transpose_conjTranspose_mul_diagonal_mul_self hM v]
    have hunit : (((skewFourierG (2 * k))ᵀ)ᴴ * Matrix.diagonal (skewCirculantEig v) *
          (skewFourierG (2 * k))ᵀ) * (((skewFourierG (2 * k))ᵀ)ᴴ *
          Matrix.diagonal (skewCirculantEig v) * (skewFourierG (2 * k))ᵀ)ᴴ =
        ((skewFourierG (2 * k))ᵀ)ᴴ *
          (Matrix.diagonal (skewCirculantEig v) * (Matrix.diagonal (skewCirculantEig v))ᴴ) *
          (skewFourierG (2 * k))ᵀ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have hmid : (skewFourierG (2 * k))ᵀ * (((skewFourierG (2 * k))ᵀ)ᴴ *
          ((Matrix.diagonal (skewCirculantEig v))ᴴ * (skewFourierG (2 * k))ᵀ)) =
          (Matrix.diagonal (skewCirculantEig v))ᴴ * (skewFourierG (2 * k))ᵀ := by
        rw [← Matrix.mul_assoc (skewFourierG (2 * k))ᵀ,
          skewFourierG_transpose_mul_conjTranspose hM, Matrix.one_mul]
      rw [hmid]
    rw [hunit, Matrix.trace_mul_cycle, skewFourierG_transpose_mul_conjTranspose hM,
      Matrix.one_mul, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ↓reduceIte, Pi.star_apply]
    have hnorm : ∀ i : Fin (2 * k), skewCirculantEig v i * star (skewCirculantEig v i) =
        ((Complex.normSq (skewCirculantEig v i) : ℝ) : ℂ) :=
      fun i => Complex.mul_conj (skewCirculantEig v i)
    simp_rw [hnorm]; rw [← Complex.ofReal_sum, sum_fin_two_mul]
    have hpair : (∑ j : Fin k, Complex.normSq (skewCirculantEig v ⟨2 * k - 1 - j.val, by omega⟩)) =
        ∑ j : Fin k, Complex.normSq (skewCirculantEig v ⟨j.val, by omega⟩) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [skewCirculantEig_conj_pair v ⟨j.val, by omega⟩, Complex.normSq_conj]
    rw [hpair, ← two_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem trace_skewCirculant_mul_conjTranspose_nonneg {M : ℕ} (v : Fin M → ℝ) :
    0 ≤ Matrix.trace (skewCirculant v * (skewCirculant v)ᴴ) := by
  rw [trace_skewCirculant_mul_conjTranspose_eq_sum_sq]
  exact mul_nonneg (Nat.cast_nonneg M) (Finset.sum_nonneg fun m _ => sq_nonneg _)

/-- The `ℝ`-linear half-spectrum map `(v : Fin (2 * k) → ℝ) ↦ (fun j : Fin k => λ_{S(v), j})`. -/
noncomputable def halfSpectrumLinearMap (k : ℕ) : (Fin (2 * k) → ℝ) →ₗ[ℝ] (Fin k → ℂ) where
  toFun v j := skewCirculantEig v ⟨j.val, by omega⟩
  map_add' v w := by ext j; simp [skewCirculantEig, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by ext j; simp [skewCirculantEig, mul_assoc, Finset.mul_sum]

/-- Real `(2 * k) × (2 * k)` Jacobian matrix of the half-spectrum map
`v ↦ (Re λ_{S, j}, Im λ_{S, j})`, with row `2 * j` storing `Re λ_{S, j}` and row `2 * j + 1`
storing `Im λ_{S, j}`. -/
noncomputable def halfSpectrumRealMatrix (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.of fun r m : Fin (2 * k) =>
    let j : Fin k := ⟨r.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    let lam := skewShiftEig (2 * k) ⟨j.val, by omega⟩ ^ m.val
    if Even r.val then lam.re else lam.im

theorem halfSpectrumRealMatrix_mulVec_even {k : ℕ} (v : Fin (2 * k) → ℝ) (j : Fin k) :
    (halfSpectrumRealMatrix k).mulVec v ⟨2 * j.val, by omega⟩ =
      (halfSpectrumLinearMap k v j).re := by
  simp only [Matrix.mulVec, dotProduct, halfSpectrumRealMatrix, Matrix.of_apply,
    halfSpectrumLinearMap, LinearMap.coe_mk, AddHom.coe_mk, skewCirculantEig, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  have heven : Even (2 * j.val) := even_two_mul j.val
  have hdiv : (2 * j.val) / 2 = j.val := Nat.mul_div_right j.val (by omega)
  simp only [heven, ↓reduceIte, hdiv]; ring

theorem halfSpectrumRealMatrix_mulVec_odd {k : ℕ} (v : Fin (2 * k) → ℝ) (j : Fin k) :
    (halfSpectrumRealMatrix k).mulVec v ⟨2 * j.val + 1, by omega⟩ =
      (halfSpectrumLinearMap k v j).im := by
  simp only [Matrix.mulVec, dotProduct, halfSpectrumRealMatrix, Matrix.of_apply,
    halfSpectrumLinearMap, LinearMap.coe_mk, AddHom.coe_mk, skewCirculantEig, Complex.im_sum,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hodd : ¬ Even (2 * j.val + 1) := by
    rw [Nat.even_add_one]; exact not_not.mpr (even_two_mul j.val)
  have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
  simp only [hodd, ↓reduceIte, hdiv]; ring

private lemma sum_range_two_mul_even_odd (n : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range (2 * n), f r) =
      ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, ← add_assoc]

private lemma halfSpectrumRealMatrix_dotProduct_self {k : ℕ} (v : Fin (2 * k) → ℝ) :
    ((halfSpectrumRealMatrix k).mulVec v) ⬝ᵥ ((halfSpectrumRealMatrix k).mulVec v) =
      (k : ℝ) * (v ⬝ᵥ v) := by
  have hsum : ((halfSpectrumRealMatrix k).mulVec v) ⬝ᵥ ((halfSpectrumRealMatrix k).mulVec v) =
      ∑ j : Fin k, Complex.normSq (skewCirculantEig v ⟨j.val, by omega⟩) := by
    let f : ℕ → ℝ := fun r => if hr : r < 2 * k then
      ((halfSpectrumRealMatrix k).mulVec v ⟨r, hr⟩) *
        ((halfSpectrumRealMatrix k).mulVec v ⟨r, hr⟩) else 0
    have hleft : ((halfSpectrumRealMatrix k).mulVec v) ⬝ᵥ ((halfSpectrumRealMatrix k).mulVec v) =
        ∑ r ∈ Finset.range (2 * k), f r := by
      simp only [dotProduct]; rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun r _ => by simp [f, r.isLt]
    have hright : (∑ j : Fin k, Complex.normSq (skewCirculantEig v ⟨j.val, by omega⟩)) =
        ∑ j ∈ Finset.range k, (f (2 * j) + f (2 * j + 1)) := by
      let g : ℕ → ℝ := fun j =>
        if hj : j < k then Complex.normSq (skewCirculantEig v ⟨j, by omega⟩) else 0
      have hg : (∑ j : Fin k, Complex.normSq (skewCirculantEig v ⟨j.val, by omega⟩)) =
          ∑ j ∈ Finset.range k, g j := by
        rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ => by simp [g, j.isLt]
      rw [hg]; refine Finset.sum_congr rfl fun j hj => ?_; rw [Finset.mem_range] at hj
      simp only [g, f, hj, show 2 * j < 2 * k by omega, show 2 * j + 1 < 2 * k by omega,
        ↓reduceDIte]
      rw [halfSpectrumRealMatrix_mulVec_even v ⟨j, hj⟩,
        halfSpectrumRealMatrix_mulVec_odd v ⟨j, hj⟩]
      simp [halfSpectrumLinearMap, Complex.normSq_apply]
    rw [hleft, sum_range_two_mul_even_odd, hright]
  have htr1 := trace_skewCirculant_mul_conjTranspose_eq_sum_sq v
  have htr2 := trace_skewCirculant_mul_conjTranspose_eq_two_sum_normSq v
  rw [hsum]; have hdot : (v ⬝ᵥ v) = ∑ m : Fin (2 * k), v m ^ 2 := by simp only [dotProduct, sq]
  rw [hdot]; push_cast at htr1; linarith

/-- Orthogonal-similarity relation `Tᵀ * T = k • I_{2k}` for the real half-spectrum Jacobian
matrix `T = halfSpectrumRealMatrix k`. -/
theorem halfSpectrumRealMatrix_transpose_mul_self (k : ℕ) :
    (halfSpectrumRealMatrix k)ᵀ * halfSpectrumRealMatrix k = (k : ℝ) • 1 := by
  have hpol : ∀ u w : Fin (2 * k) → ℝ,
      ((halfSpectrumRealMatrix k).mulVec u) ⬝ᵥ ((halfSpectrumRealMatrix k).mulVec w) =
        (k : ℝ) * (u ⬝ᵥ w) := by
    intro u w
    have hadd := halfSpectrumRealMatrix_dotProduct_self (u + w)
    have hu := halfSpectrumRealMatrix_dotProduct_self u
    have hw := halfSpectrumRealMatrix_dotProduct_self w
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_add, add_dotProduct, add_dotProduct, mul_add, mul_add, mul_add] at hadd
    have hc1 : (halfSpectrumRealMatrix k).mulVec w ⬝ᵥ (halfSpectrumRealMatrix k).mulVec u =
        (halfSpectrumRealMatrix k).mulVec u ⬝ᵥ (halfSpectrumRealMatrix k).mulVec w :=
      dotProduct_comm _ _
    have hc2 : w ⬝ᵥ u = u ⬝ᵥ w := dotProduct_comm _ _
    rw [hc1, hc2] at hadd; linarith
  ext m₁ m₂; have h12 := hpol (Pi.single m₁ 1) (Pi.single m₂ 1)
  simp only [Matrix.mulVec_single, dotProduct_single, mul_one] at h12
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    dotProduct, Matrix.col_apply, Pi.single_apply, eq_comm] using h12

/-- Jacobian determinant `|det T| = (M / 2)^{M / 2}` for the real-to-complex half-spectrum map
in even dimension `M = 2 * k`, Equation (24). -/
theorem abs_det_halfSpectrumRealMatrix (k : ℕ) :
    |(halfSpectrumRealMatrix k).det| = ((2 * k : ℕ) / 2 : ℝ) ^ ((2 * k) / 2) := by
  have hsq : (halfSpectrumRealMatrix k).det ^ 2 = ((k : ℝ) ^ k) ^ 2 := by
    calc (halfSpectrumRealMatrix k).det ^ 2
          = ((halfSpectrumRealMatrix k)ᵀ * halfSpectrumRealMatrix k).det := by
            rw [Matrix.det_mul, Matrix.det_transpose, sq]
      _ = ((k : ℝ) • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)).det := by
          rw [halfSpectrumRealMatrix_transpose_mul_self]
      _ = (k : ℝ) ^ (2 * k) := by rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      _ = ((k : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm k 2]
  have habs : |(halfSpectrumRealMatrix k).det| = (k : ℝ) ^ k := by
    have hnn : 0 ≤ (k : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg k) k
    have habs_nn : 0 ≤ |(halfSpectrumRealMatrix k).det| := abs_nonneg _
    have hsq' : |(halfSpectrumRealMatrix k).det| ^ 2 = ((k : ℝ) ^ k) ^ 2 := by rw [sq_abs, hsq]
    nlinarith
  rw [habs]; have hdiv1 : ((2 * k : ℕ) / 2 : ℝ) = (k : ℝ) := by push_cast; ring
  have hdiv2 : (2 * k) / 2 = k := Nat.mul_div_right k (by omega)
  rw [hdiv1, hdiv2]

/-! ### Section 2.1: Critical Hamiltonian-Limit Matrix `Q` -/

/-- Critical Hamiltonian-limit matrix `Q_{m,n} = (M sin((π/M)(m - n + 1/2)))⁻¹`, Equation (5). -/
noncomputable def isingCriticalQ (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun m n : Fin M =>
    ((M : ℝ) * Real.sin (Real.pi / (M : ℝ) * ((m.val : ℝ) - (n.val : ℝ) + 1 / 2)))⁻¹

/-- First column of `isingCriticalQ M`, generating `isingCriticalQ M` as a skew-circulant
matrix. -/
noncomputable def isingCriticalQGen (M : ℕ) (m : Fin M) : ℝ :=
  ((M : ℝ) * Real.sin (Real.pi / (M : ℝ) * ((m.val : ℝ) + 1 / 2)))⁻¹

/-- `isingCriticalQ M` is a real skew-circulant matrix for every `M > 0`, Equation (5). -/
theorem isingCriticalQ_eq_skewCirculant {M : ℕ} (hM : 0 < M) :
    isingCriticalQ M = skewCirculant (isingCriticalQGen M) := by
  have hMc : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext i j; simp only [isingCriticalQ, skewCirculant_apply, isingCriticalQGen, Matrix.of_apply]
  by_cases hij : j.val ≤ i.val
  · rw [ite_eq_left_iff.mpr (fun h => absurd hij h), fin_val_sub_of_le hij, Nat.cast_sub hij]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
    have hval : (i - j).val = M + i.val - j.val := fin_val_sub_of_gt (Nat.not_le.mp hij)
    have hcast : ((i - j).val : ℝ) = (M : ℝ) + (i.val : ℝ) - (j.val : ℝ) := by
      rw [hval, Nat.cast_sub (by omega), Nat.cast_add]
    rw [hcast]
    have harg : Real.pi / (M : ℝ) * ((M : ℝ) + (i.val : ℝ) - (j.val : ℝ) + 1 / 2) =
        Real.pi / (M : ℝ) * ((i.val : ℝ) - (j.val : ℝ) + 1 / 2) + Real.pi := by
      field_simp [hMc]; ring
    rw [harg, Real.sin_add_pi, mul_neg, neg_inv, neg_neg]

/-- Exact eigenvalues `λ_{Q, j} = i exp(-i (π / M) (j + 1/2))` of `isingCriticalQ M` for
`0 < M`, Equation (5). -/
theorem skewCirculantEig_isingCriticalQGen {M : ℕ} (hM : 0 < M) (j : Fin M) :
    skewCirculantEig (isingCriticalQGen M) j =
      Complex.I * Complex.exp (-Complex.I * (Real.pi / (M : ℝ)) * ((j.val : ℝ) + 1 / 2)) := by
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hterm : ∀ m : Fin M, ((isingCriticalQGen M m : ℝ) : ℂ) * skewShiftEig M j ^ m.val =
      Complex.I * (M : ℂ)⁻¹ * Complex.exp (-Complex.I * Real.pi / (2 * (M : ℂ))) *
        ∑ r : Fin M, Complex.exp (-Complex.I * Real.pi * (r.val : ℂ) / (M : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((j.val : ℤ) - (r.val : ℤ) : ℤ) : ℂ) *
            (m.val : ℂ) / (M : ℂ)) := by
    intro m
    set α : ℝ := Real.pi / (M : ℝ) * ((m.val : ℝ) + 1 / 2)
    set ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((m.val : ℂ) + 1 / 2) / (M : ℂ))
    have hζM : ζ ^ M = -1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (-2 * Real.pi * Complex.I * ((m.val : ℂ) + 1 / 2) / (M : ℂ)) =
          (-1 : ℤ) * (Real.pi * Complex.I) + (-(m.val : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hMc]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      norm_num [Complex.exp_neg_pi_mul_I]
    have hζne1 : ζ ≠ 1 := fun hζ1 => by
      have h1 : ζ ^ M = 1 := by rw [hζ1, one_pow]
      rw [hζM] at h1; norm_num at h1
    have hgeom : (∑ r : Fin M, ζ ^ r.val) * (1 - ζ) = 2 := by
      rw [Fin.sum_univ_eq_sum_range]; have hg := geom_sum_mul ζ M; rw [hζM] at hg
      linear_combination -hg
    have h1mζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζne1.symm
    have hsinC : Complex.sin (α : ℂ) =
        Complex.exp ((α : ℂ) * Complex.I) * (1 - ζ) * Complex.I / (-2) := by
      change (Complex.exp (-(α : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)) *
          Complex.I / 2 = _
      have hexpζ : Complex.exp (-(α : ℂ) * Complex.I) = Complex.exp ((α : ℂ) * Complex.I) * ζ := by
        rw [← Complex.exp_add]; congr 1; dsimp [α, ζ]; push_cast; field_simp [hMc]; ring
      rw [hexpζ]; ring
    have hexpα_ne : Complex.exp ((α : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hsin_inv : (Complex.sin (α : ℂ))⁻¹ =
        Complex.I * Complex.exp (-(α : ℂ) * Complex.I) * ∑ r : Fin M, ζ ^ r.val := by
      rw [hsinC, eq_div_of_mul_eq h1mζ hgeom,
        show Complex.exp (-(α : ℂ) * Complex.I) = (Complex.exp ((α : ℂ) * Complex.I))⁻¹ by
          rw [← Complex.exp_neg]; congr 1; ring]
      field_simp [hexpα_ne, h1mζ, Complex.I_ne_zero]; rw [Complex.I_sq]
    have hqcast : ((isingCriticalQGen M m : ℝ) : ℂ) = (M : ℂ)⁻¹ * (Complex.sin (α : ℂ))⁻¹ := by
      simp only [isingCriticalQGen, mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_sin, α]
    have hfactor : (M : ℂ)⁻¹ * (Complex.I * Complex.exp (-(α : ℂ) * Complex.I) *
          ∑ r : Fin M, ζ ^ r.val) * skewShiftEig M j ^ m.val =
        ((M : ℂ)⁻¹ * (Complex.I * Complex.exp (-(α : ℂ) * Complex.I)) *
          skewShiftEig M j ^ m.val) * ∑ r : Fin M, ζ ^ r.val := by ring
    rw [hqcast, hsin_inv, hfactor, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show ζ ^ r.val = Complex.exp (-2 * Real.pi * Complex.I * ((m.val : ℂ) + 1 / 2) *
          (r.val : ℂ) / (M : ℂ)) by rw [← Complex.exp_nat_mul]; congr 1; ring,
      show skewShiftEig M j ^ m.val = Complex.exp (2 * Real.pi * Complex.I *
          ((j.val : ℂ) + 1 / 2) * (m.val : ℂ) / (M : ℂ)) by
        rw [skewShiftEig, ← Complex.exp_nat_mul]; congr 1; ring]
    calc (M : ℂ)⁻¹ * (Complex.I * Complex.exp (-(α : ℂ) * Complex.I)) *
            Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) + 1 / 2) * (m.val : ℂ) / (M : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((m.val : ℂ) + 1 / 2) * (r.val : ℂ) / (M : ℂ))
        = Complex.I * (M : ℂ)⁻¹ * (Complex.exp (-(α : ℂ) * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℂ) + 1 / 2) * (m.val : ℂ) / (M : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((m.val : ℂ) + 1 / 2) * (r.val : ℂ) /
              (M : ℂ))) := by ring
      _ = Complex.I * (M : ℂ)⁻¹ * Complex.exp (-Complex.I * Real.pi / (2 * (M : ℂ))) *
            (Complex.exp (-Complex.I * Real.pi * (r.val : ℂ) / (M : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (((j.val : ℤ) - (r.val : ℤ) : ℤ) : ℂ) *
                (m.val : ℂ) / (M : ℂ))) := by
          rw [mul_assoc (Complex.I * (M : ℂ)⁻¹), ← Complex.exp_add, ← Complex.exp_add,
            ← Complex.exp_add, ← Complex.exp_add]
          congr 2; dsimp [α]; push_cast; field_simp [hMc]; ring
  simp only [skewCirculantEig]; simp_rw [hterm, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_exp_two_pi_I_div_nat_mul_int hM]
  have hsingle : (∑ r : Fin M, Complex.exp (-Complex.I * Real.pi * (r.val : ℂ) / (M : ℂ)) *
        if (M : ℤ) ∣ (j.val : ℤ) - (r.val : ℤ) then (M : ℂ) else 0) =
      Complex.exp (-Complex.I * Real.pi * (j.val : ℂ) / (M : ℂ)) * (M : ℂ) := by
    have h1 := Finset.sum_eq_single
      (f := fun r : Fin M => Complex.exp (-Complex.I * Real.pi * (r.val : ℂ) / (M : ℂ)) *
        if (M : ℤ) ∣ (j.val : ℤ) - (r.val : ℤ) then (M : ℂ) else 0) j
      (fun r _ hr => by
        have hndvd : ¬ ((M : ℤ) ∣ (j.val : ℤ) - (r.val : ℤ)) := by
          intro hdvd; have hjlt : (j.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr j.isLt
          have hrlt : (r.val : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr r.isLt
          rcases hdvd with ⟨q, hq⟩
          have : -1 < q := by nlinarith
          have : q < 1 := by nlinarith
          have hq0 : q = 0 := by omega
          subst hq0; exact hr (Fin.ext (by omega))
        rw [ite_eq_right_iff.mpr (fun h => absurd h hndvd), mul_zero])
      (fun hmem => False.elim (hmem (Finset.mem_univ _)))
    simpa only [sub_self, dvd_zero, ↓reduceIte] using h1
  rw [hsingle]
  calc Complex.I * (M : ℂ)⁻¹ * Complex.exp (-Complex.I * Real.pi / (2 * (M : ℂ))) *
          (Complex.exp (-Complex.I * Real.pi * (j.val : ℂ) / (M : ℂ)) * (M : ℂ))
        = Complex.I * (Complex.exp (-Complex.I * Real.pi / (2 * (M : ℂ))) *
            Complex.exp (-Complex.I * Real.pi * (j.val : ℂ) / (M : ℂ))) := by field_simp [hMc]
    _ = Complex.I * Complex.exp (-Complex.I * (Real.pi / (M : ℝ)) * ((j.val : ℝ) + 1 / 2)) := by
        rw [← Complex.exp_add]; congr 2; push_cast; field_simp [hMc]; ring

/-- Every skew-circulant eigenvalue of `isingCriticalQ M` lies on the complex unit circle
`‖λ_{Q, j}‖ = 1`, Equation (5). -/
theorem norm_skewCirculantEig_isingCriticalQGen {M : ℕ} (hM : 0 < M) (j : Fin M) :
    ‖skewCirculantEig (isingCriticalQGen M) j‖ = 1 := by
  rw [skewCirculantEig_isingCriticalQGen hM j, norm_mul, Complex.norm_I, one_mul,
    show -Complex.I * (Real.pi / (M : ℝ)) * ((j.val : ℝ) + 1 / 2) =
      ((-(Real.pi / (M : ℝ) * ((j.val : ℝ) + 1 / 2)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Orthogonality `Qᵀ * Q = 1` of the critical Hamiltonian-limit matrix `Q = isingCriticalQ M`
for every `M > 0`. -/
theorem isingCriticalQ_orthogonal {M : ℕ} (hM : 0 < M) :
    (isingCriticalQ M)ᵀ * isingCriticalQ M = 1 := by
  have hG : (((skewFourierG M)ᵀ)ᴴ * Matrix.diagonal (skewCirculantEig (isingCriticalQGen M)) *
        (skewFourierG M)ᵀ)ᴴ * (((skewFourierG M)ᵀ)ᴴ *
        Matrix.diagonal (skewCirculantEig (isingCriticalQGen M)) * (skewFourierG M)ᵀ) = 1 := by
    have hdiag : (Matrix.diagonal (skewCirculantEig (isingCriticalQGen M)))ᴴ *
        Matrix.diagonal (skewCirculantEig (isingCriticalQGen M)) = 1 := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]; ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Pi.star_apply]
        have hnsq : Complex.normSq (skewCirculantEig (isingCriticalQGen M) i) = 1 := by
          rw [Complex.normSq_eq_norm_sq, norm_skewCirculantEig_isingCriticalQGen hM i, one_pow]
        have hmc : star (skewCirculantEig (isingCriticalQGen M) i) *
            skewCirculantEig (isingCriticalQGen M) i =
            ((Complex.normSq (skewCirculantEig (isingCriticalQGen M) i) : ℝ) : ℂ) := by
          rw [mul_comm]; exact Complex.mul_conj _
        rw [hmc, hnsq, Complex.ofReal_one]
      · simp [hij]
    calc (((skewFourierG M)ᵀ)ᴴ * Matrix.diagonal (skewCirculantEig (isingCriticalQGen M)) *
              (skewFourierG M)ᵀ)ᴴ * (((skewFourierG M)ᵀ)ᴴ *
              Matrix.diagonal (skewCirculantEig (isingCriticalQGen M)) * (skewFourierG M)ᵀ)
          = ((skewFourierG M)ᵀ)ᴴ * (Matrix.diagonal (skewCirculantEig (isingCriticalQGen M)))ᴴ *
              ((skewFourierG M)ᵀ * ((skewFourierG M)ᵀ)ᴴ) *
              Matrix.diagonal (skewCirculantEig (isingCriticalQGen M)) * (skewFourierG M)ᵀ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = ((skewFourierG M)ᵀ)ᴴ *
            ((Matrix.diagonal (skewCirculantEig (isingCriticalQGen M)))ᴴ *
              Matrix.diagonal (skewCirculantEig (isingCriticalQGen M))) * (skewFourierG M)ᵀ := by
          rw [skewFourierG_transpose_mul_conjTranspose hM]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [hdiag, Matrix.mul_one, skewFourierG_conjTranspose_transpose_mul_self hM]
  rw [skewFourierG_transpose_conjTranspose_mul_diagonal_mul_self hM,
    ← isingCriticalQ_eq_skewCirculant hM] at hG
  have hconj : ((isingCriticalQ M).map Complex.ofReal)ᴴ =
      ((isingCriticalQ M)ᵀ).map Complex.ofReal := by
    ext i j; simp
  rw [hconj, ← matrix_ofReal_mul] at hG; ext i j
  have hij := congr_fun (congr_fun hG i) j; apply Complex.ofReal_injective
  simp only [Matrix.map_apply, Matrix.one_apply] at hij ⊢; split_ifs at hij ⊢ <;> simp_all

theorem isingCriticalQ_mul_transpose {M : ℕ} (hM : 0 < M) :
    isingCriticalQ M * (isingCriticalQ M)ᵀ = 1 :=
  mul_eq_one_comm.mp (isingCriticalQ_orthogonal hM)

theorem isingCriticalQ_even_orthogonal {k : ℕ} (hk : 0 < k) :
    (isingCriticalQ (2 * k))ᵀ * isingCriticalQ (2 * k) = 1 :=
  isingCriticalQ_orthogonal (by omega)

/-- Every complex eigenvalue `μ : ℂ` of `isingCriticalQ M` (for `0 < M`) lies on the unit
circle `‖μ‖ = 1`, Equation (5). -/
theorem norm_eq_one_of_hasEigenvalue_isingCriticalQ {M : ℕ} (hM : 0 < M) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' ((isingCriticalQ M).map Complex.ofReal)) μ) :
    ‖μ‖ = 1 := by
  obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
  set QC : Matrix (Fin M) (Fin M) ℂ := (isingCriticalQ M).map Complex.ofReal
  have hv_mul : QC.mulVec v = μ • v := by simpa [QC, Matrix.toLin'_apply] using hv_eig
  have hQC_orth : QCᴴ * QC = 1 := by
    have hconj : QCᴴ = ((isingCriticalQ M)ᵀ).map Complex.ofReal := by ext i j; simp [QC]
    rw [hconj, ← matrix_ofReal_mul, isingCriticalQ_orthogonal hM]
    ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hinner1 : star v ⬝ᵥ (QCᴴ * QC).mulVec v = star v ⬝ᵥ v := by
    rw [hQC_orth, Matrix.one_mulVec]
  have hinner2 : star v ⬝ᵥ (QCᴴ * QC).mulVec v = (star μ * μ) * (star v ⬝ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, hv_mul, Matrix.mulVec_smul, dotProduct_smul,
      Matrix.dotProduct_mulVec]
    have hstar : star v ᵥ* QCᴴ = star (QC.mulVec v) := by
      ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hstar, hv_mul]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hvv_ne : star v ⬝ᵥ v ≠ 0 := by
    intro hzero; have hsum_zero : ∑ i : Fin M, Complex.normSq (v i) = 0 := by
      apply Complex.ofReal_injective; rw [Complex.ofReal_sum, Complex.ofReal_zero, ← hzero]
      simp only [dotProduct, Pi.star_apply]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]; exact (Complex.mul_conj (v i)).symm
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (v i))] at hsum_zero
    apply hv_ne; ext i; exact Complex.normSq_eq_zero.mp (hsum_zero i (Finset.mem_univ i))
  have hmu_sq : star μ * μ = 1 :=
    mul_right_cancel₀ hvv_ne (by rw [← hinner2, hinner1, one_mul])
  have hmc : μ * star μ = ((Complex.normSq μ : ℝ) : ℂ) := Complex.mul_conj μ
  have hnsq : Complex.normSq μ = 1 := by
    apply Complex.ofReal_injective; rw [Complex.ofReal_one, ← hmc, mul_comm, hmu_sq]
  rw [Complex.normSq_eq_norm_sq] at hnsq; nlinarith [norm_nonneg μ]

/-- Concrete check at `M = 2`: `isingCriticalQ 2` has positive diagonal entry `(2 sin(π/4))⁻¹ > 0`
and is therefore orthogonal (`Qᵀ * Q = 1`) with eigenvalues on the unit circle, rather than
skew-symmetric (`Qᵀ ≠ -Q`). -/
theorem isingCriticalQ_two_not_skewSymm :
    (isingCriticalQ 2)ᵀ ≠ -isingCriticalQ 2 := by
  intro hskew; have h00 := congr_fun (congr_fun hskew 0) 0
  simp only [Matrix.transpose_apply, Matrix.neg_apply, isingCriticalQ, Matrix.of_apply,
    Fin.val_zero, Nat.cast_ofNat] at h00
  have hpos : 0 < (((2 : ℝ) * Real.sin (Real.pi / (2 : ℝ) * ((0 : ℝ) - (0 : ℝ) + 1 / 2)))⁻¹) := by
    have hsin : 0 < Real.sin (Real.pi / (2 : ℝ) * ((0 : ℝ) - (0 : ℝ) + 1 / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    positivity
  linarith

end Papers.arxiv_2312_13231
