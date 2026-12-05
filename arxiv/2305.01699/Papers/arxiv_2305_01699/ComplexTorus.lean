module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Len Bos, "On the Growth of Lebesgue
   Constants for Degree One Fekete Points in terms of the Dimension", arXiv:2305.01699,
   https://arxiv.org/abs/2305.01699. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01699.Basic
public import PaperLib.Analysis.EquiangularTightFrame.Fourier
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Degree-One Interpolation on the Complex Torus (`K` the Complex Torus)

This module formalizes Section 4 (*"$K$ the Complex Torus"*, `Degree1.tex:540-602`) of Len Bos,
*"On the Growth of Lebesgue Constants for Degree One Fekete Points in terms of the Dimension"*
(`arXiv:2305.01699`).

## Main declarations

* `complexTorus`: the `d`-dimensional complex torus `𝕋^d = {z ∈ ℂ^d : ∀ j, ‖z j‖ = 1}`.
* `fourierRoot` and `fourierMatrix`: the primitive `n`-th root of unity `ω_n = exp(2πi / n)` and
  the `n × n` discrete Fourier matrix `F_n = [ω_n^{jk}]_{0 ≤ j, k < n}`.
* `fourierMatrix_eq_reindex_cyclicFourierMatrix`, `fourierMatrix_transpose`,
  `fourierMatrix_mul_conjTranspose`, `fourierMatrix_conjTranspose_mul`: symmetry and scaled
  unitarity `F_n * F_nᴴ = n I_n` of `F_n`.
* `fourierTorusPoints`: the `d + 1` points in `𝕋^d` obtained by deleting column `0` of `F_{d+1}`,
  whose degree-one Vandermonde matrix satisfies `vdmMatrix (fourierTorusPoints d) = F_{d+1}`.
* `sum_sq_norm_lagrangePoly_fourierTorusPoints`: `∑ i, ‖ℓ_i(z)‖ ^ 2 = (1 + ‖z‖ ^ 2) / (d + 1)`,
  which equals `1` on `𝕋^d`.
* `isFejerSet_complexTorus`, `isFeketeSet_complexTorus`, `lebesgueConstant_complexTorus_le_sqrt`:
  `fourierTorusPoints d` is a Fejér set and hence a Fekete set for `𝕋^d` with
  `Λ_1(X_d; 𝕋^d) ≤ √(d + 1)`.
* `lebesgueConstant_complexTorus_sq_eq_sqrt`: for `1 ≤ m` and `d = m ^ 2 - 1`,
  `Λ_1(X_d; 𝕋^d) = √(d + 1)`.
* `fourierMatrix_four_ne_kronecker`: explicit witness `F_4 ≠ F_2 ⊗ F_2` at entry `(1, 1)`.

## Source correspondence

`Degree1.tex`:
* Section 4 (`Degree1.tex:540-602`): `complexTorus`, `fourierRoot`, `fourierMatrix`,
  `fourierTorusPoints`, `sum_sq_norm_lagrangePoly_fourierTorusPoints`, `isFejerSet_complexTorus`,
  `isFeketeSet_complexTorus`, `lebesgueConstant_complexTorus_le_sqrt`, and
  `lebesgueConstant_complexTorus_sq_eq_sqrt`. (See `README.md#formalization-notes` for notes on
  the Kronecker remark at `Degree1.tex:593` and 0-based indexing in `Degree1.tex:547`.)
-/

@[expose] public section

namespace Papers.arxiv_2305_01699

open Finset Matrix
open scoped BigOperators InnerProductSpace Kronecker

section ComplexTorusDef

/-- The `d`-dimensional complex torus `𝕋^d = {z ∈ ℂ^d : ∀ j, ‖z j‖ = 1}`
(`Degree1.tex:543`). -/
def complexTorus (d : ℕ) : Set (EuclideanSpace ℂ (Fin d)) :=
  {z | ∀ j : Fin d, ‖z j‖ = 1}

/-- Definitional unfolding of `complexTorus`. -/
theorem complexTorus_def (d : ℕ) :
    complexTorus d = {z | ∀ j : Fin d, ‖z j‖ = 1} := rfl

/-- Membership characterization of `complexTorus`. -/
@[simp]
theorem mem_complexTorus_iff {d : ℕ} {z : EuclideanSpace ℂ (Fin d)} :
    z ∈ complexTorus d ↔ ∀ j : Fin d, ‖z j‖ = 1 := Iff.rfl

/-- The `d`-dimensional complex torus is nonempty for every `d : ℕ`. -/
theorem complexTorus_nonempty (d : ℕ) : (complexTorus d).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℂ)), fun _ ↦ norm_one⟩

/-- Every point `z ∈ 𝕋^d` has squared Euclidean norm `‖z‖ ^ 2 = d` (`Degree1.tex:582`). -/
theorem norm_sq_eq_of_mem_complexTorus {d : ℕ} {z : EuclideanSpace ℂ (Fin d)}
    (hz : z ∈ complexTorus d) : ‖z‖ ^ 2 = (d : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ i : Fin d, ‖z.ofLp i‖ ^ 2 = 1 := fun i ↦ by
    have hi : ‖z.ofLp i‖ = 1 := hz i
    rw [hi]
    norm_num
  simp [hterm]

end ComplexTorusDef

section FourierMatrix

/-- The standard `n`-th root of unity `ω_n = exp(2πi / n)` (`Degree1.tex:547`). -/
noncomputable def fourierRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- Definitional unfolding of `fourierRoot`. -/
theorem fourierRoot_def (n : ℕ) :
    fourierRoot n = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := rfl

/-- Every `fourierRoot n` has complex modulus `1`. -/
theorem norm_fourierRoot (n : ℕ) : ‖fourierRoot n‖ = 1 := by
  rw [fourierRoot_def]
  have harg : (2 * Real.pi * Complex.I / (n : ℂ)) =
      (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Every `fourierRoot n` is nonzero. -/
theorem fourierRoot_ne_zero (n : ℕ) : fourierRoot n ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_fourierRoot]; exact one_ne_zero)

/-- The star (complex conjugate) of `fourierRoot n` equals its multiplicative inverse. -/
theorem star_fourierRoot (n : ℕ) : star (fourierRoot n) = (fourierRoot n)⁻¹ := by
  have hmul : fourierRoot n * star (fourierRoot n) = 1 := by
    rw [RCLike.star_def, RCLike.mul_conj, norm_fourierRoot]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

/-- Raising `fourierRoot n` to the `n`-th power yields `1` for `0 < n`. -/
theorem fourierRoot_pow_self {n : ℕ} (hn : 0 < n) : fourierRoot n ^ n = 1 := by
  rw [fourierRoot_def, ← Complex.exp_nat_mul]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hexp : (n : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hn_ne]
  rw [hexp]
  exact Complex.exp_two_pi_mul_I

/-- For `0 < n`, `fourierRoot n` is a primitive `n`-th root of unity. -/
theorem isPrimitiveRoot_fourierRoot {n : ℕ} (hn : 0 < n) :
    IsPrimitiveRoot (fourierRoot n) n := by
  rw [fourierRoot_def]
  exact Complex.isPrimitiveRoot_exp n (ne_of_gt hn)

/-- For `1 ≤ m`, `fourierRoot (m ^ 2) ^ m = fourierRoot m`. -/
theorem fourierRoot_sq_pow {m : ℕ} (hm : 1 ≤ m) :
    fourierRoot (m ^ 2) ^ m = fourierRoot m := by
  rw [fourierRoot_def, fourierRoot_def, ← Complex.exp_nat_mul]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1
  push_cast
  field_simp [hm_ne]

/-- The `n × n` discrete Fourier matrix `F_n = [ω_n^{jk}]_{0 ≤ j, k < n}`
(`Degree1.tex:546-548`). -/
noncomputable def fourierMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ fourierRoot n ^ (j.val * k.val)

/-- Definitional unfolding of `fourierMatrix`. -/
theorem fourierMatrix_def (n : ℕ) :
    fourierMatrix n = Matrix.of fun j k ↦ fourierRoot n ^ (j.val * k.val) := rfl

/-- Entry evaluation of `fourierMatrix`. -/
@[simp]
theorem fourierMatrix_apply (n : ℕ) (j k : Fin n) :
    fourierMatrix n j k = fourierRoot n ^ (j.val * k.val) := rfl

/-- For `[NeZero n]`, `fourierMatrix n` is the reindexing of
`Matrix.cyclicFourierMatrix n (fourierRoot n)` along `(ZMod.finEquiv n).toEquiv.symm`. -/
theorem fourierMatrix_eq_reindex_cyclicFourierMatrix {n : ℕ} [NeZero n] :
    fourierMatrix n =
      Matrix.reindex (ZMod.finEquiv n).toEquiv.symm (ZMod.finEquiv n).toEquiv.symm
        (Matrix.cyclicFourierMatrix n (fourierRoot n)) := by
  have hval : ∀ x : Fin n, ((ZMod.finEquiv n) x).val = x.val := by
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m => intro x; rfl
  ext j k
  simp [Matrix.reindex_apply, Matrix.cyclicFourierMatrix_apply, hval]

/-- The discrete Fourier matrix is symmetric: `F_nᵀ = F_n` (`Degree1.tex:565`). -/
theorem fourierMatrix_transpose (n : ℕ) :
    (fourierMatrix n)ᵀ = fourierMatrix n := by
  ext j k
  simp [Nat.mul_comm]

/-- Scaled row orthogonality `F_n * F_nᴴ = n • 1` for `0 < n` (`Degree1.tex:552`). -/
theorem fourierMatrix_mul_conjTranspose {n : ℕ} (hn : 0 < n) :
    fourierMatrix n * (fourierMatrix n)ᴴ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have : NeZero n := ⟨ne_of_gt hn⟩
  have habel := Matrix.isAbelianFourierMatrix_cyclicFourierMatrix (isPrimitiveRoot_fourierRoot hn)
  rw [fourierMatrix_eq_reindex_cyclicFourierMatrix]
  ext j k
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  have hsum :
      (∑ x : Fin n,
        Matrix.cyclicFourierMatrix n (fourierRoot n) (e j) (e x) *
          star (Matrix.cyclicFourierMatrix n (fourierRoot n) (e k) (e x))) =
      (Matrix.cyclicFourierMatrix n (fourierRoot n) *
        (Matrix.cyclicFourierMatrix n (fourierRoot n))ᴴ) (e j) (e k) := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    simp [Matrix.conjTranspose_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  change (∑ x : Fin n,
      Matrix.cyclicFourierMatrix n (fourierRoot n) (e j) (e x) *
        star (Matrix.cyclicFourierMatrix n (fourierRoot n) (e k) (e x))) =
    ((n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) j k
  rw [hsum, habel.mul_conjTranspose]
  simp [e, Matrix.smul_apply, Matrix.one_apply]

/-- Scaled column orthogonality `F_nᴴ * F_n = n • 1` for `0 < n` (`Degree1.tex:552`). -/
theorem fourierMatrix_conjTranspose_mul {n : ℕ} (hn : 0 < n) :
    (fourierMatrix n)ᴴ * fourierMatrix n = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have : NeZero n := ⟨ne_of_gt hn⟩
  have habel := Matrix.isAbelianFourierMatrix_cyclicFourierMatrix (isPrimitiveRoot_fourierRoot hn)
  rw [fourierMatrix_eq_reindex_cyclicFourierMatrix]
  ext j k
  let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  have hsum :
      (∑ x : Fin n,
        star (Matrix.cyclicFourierMatrix n (fourierRoot n) (e x) (e j)) *
          Matrix.cyclicFourierMatrix n (fourierRoot n) (e x) (e k)) =
      ((Matrix.cyclicFourierMatrix n (fourierRoot n))ᴴ *
        Matrix.cyclicFourierMatrix n (fourierRoot n)) (e j) (e k) := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    simp [Matrix.conjTranspose_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  change (∑ x : Fin n,
      star (Matrix.cyclicFourierMatrix n (fourierRoot n) (e x) (e j)) *
        Matrix.cyclicFourierMatrix n (fourierRoot n) (e x) (e k)) =
    ((n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) j k
  rw [hsum, habel.conjTranspose_mul]
  simp [e, Matrix.smul_apply, Matrix.one_apply]

/-- For `m = 2`, `F_4` does not equal the Kronecker product `F_2 ⊗ F_2` (reindexed along
`finProdFinEquiv`): at entry `(1, 1)`, `(F_4)_{1,1} = i` while `(F_2 ⊗ F_2)_{1,1} = -1`
(`Degree1.tex:593`). -/
theorem fourierMatrix_four_ne_kronecker :
    fourierMatrix 4 ≠
      Matrix.reindex finProdFinEquiv finProdFinEquiv (fourierMatrix 2 ⊗ₖ fourierMatrix 2) := by
  intro heq
  have h11 := congrFun (congrFun heq (1 : Fin 4)) (1 : Fin 4)
  have hlhs : fourierMatrix 4 1 1 = Complex.I := by
    rw [fourierMatrix_apply, fourierRoot_def]
    simp only [Fin.val_one, mul_one, pow_one, Nat.cast_ofNat]
    have harg : (2 * Real.pi * Complex.I / 4 : ℂ) = Real.pi / 2 * Complex.I := by ring
    rw [harg]
    exact Complex.exp_pi_div_two_mul_I
  have hrhs :
      Matrix.reindex finProdFinEquiv finProdFinEquiv (fourierMatrix 2 ⊗ₖ fourierMatrix 2) 1 1 =
        (-1 : ℂ) := by
    have hsymm : finProdFinEquiv.symm (1 : Fin 4) = ((0 : Fin 2), (1 : Fin 2)) := by decide
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hsymm, Matrix.kroneckerMap_apply,
      fourierMatrix_apply, Fin.val_zero, zero_mul, pow_zero, Fin.val_one, mul_one, pow_one,
      one_mul]
    rw [fourierRoot_def]
    simp only [Nat.cast_ofNat]
    have harg : (2 * Real.pi * Complex.I / 2 : ℂ) = Real.pi * Complex.I := by ring
    rw [harg]
    exact Complex.exp_pi_mul_I
  rw [hlhs, hrhs] at h11
  have him := congrArg Complex.im h11
  simp at him

end FourierMatrix

section FourierTorusPoints

/-- The `d + 1` points in `ℂ^d` obtained by deleting column `0` of `F_{d+1}`
(`Degree1.tex:555-557`). -/
noncomputable def fourierTorusPoints (d : ℕ) : Fin (d + 1) → EuclideanSpace ℂ (Fin d) :=
  fun j ↦ WithLp.toLp 2 fun k : Fin d ↦ fourierMatrix (d + 1) j k.succ

/-- Definitional unfolding of `fourierTorusPoints`. -/
theorem fourierTorusPoints_def (d : ℕ) :
    fourierTorusPoints d =
      fun j ↦ WithLp.toLp 2 fun k : Fin d ↦ fourierMatrix (d + 1) j k.succ := rfl

/-- Coordinate evaluation of `fourierTorusPoints`. -/
@[simp]
theorem fourierTorusPoints_apply (d : ℕ) (j : Fin (d + 1)) (k : Fin d) :
    fourierTorusPoints d j k = fourierMatrix (d + 1) j k.succ := rfl

/-- All `d + 1` Fourier torus points lie on `𝕋^d` (`Degree1.tex:556`). -/
theorem fourierTorusPoints_mem_complexTorus (d : ℕ) (j : Fin (d + 1)) :
    fourierTorusPoints d j ∈ complexTorus d := by
  intro k
  rw [fourierTorusPoints_apply, fourierMatrix_apply, norm_pow, norm_fourierRoot, one_pow]

/-- The degree-one Vandermonde matrix of `fourierTorusPoints d` equals `F_{d+1}`
(`Degree1.tex:556`). -/
theorem vdmMatrix_fourierTorusPoints (d : ℕ) :
    vdmMatrix (fourierTorusPoints d) = fourierMatrix (d + 1) := by
  ext j k
  refine Fin.cases ?_ (fun r ↦ ?_) k
  · simp [vdmMatrix_apply, augVec_zero, fourierMatrix_apply]
  · simp [vdmMatrix_apply, augVec_succ, fourierTorusPoints_apply]

/-- Unitarity identity `V(X_d) * V(X_d)ᴴ = (d + 1) • 1` for `fourierTorusPoints d`. -/
theorem vdmMatrix_fourierTorusPoints_mul_conjTranspose (d : ℕ) :
    vdmMatrix (fourierTorusPoints d) * (vdmMatrix (fourierTorusPoints d))ᴴ =
      ((d + 1 : ℕ) : ℂ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) := by
  rw [vdmMatrix_fourierTorusPoints]
  exact fourierMatrix_mul_conjTranspose (Nat.succ_pos d)

/-- The degree-one Vandermonde determinant of `fourierTorusPoints d` is nonzero. -/
theorem vdmDet_fourierTorusPoints_ne_zero (d : ℕ) :
    vdmDet (fourierTorusPoints d) ≠ 0 := by
  intro hdet
  have hmul := congrArg Matrix.det (vdmMatrix_fourierTorusPoints_mul_conjTranspose d)
  rw [Matrix.det_mul, ← vdmDet_def, hdet, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin] at hmul
  have hne : ((d + 1 : ℕ) : ℂ) ^ (d + 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))
  exact hne hmul.symm

/-- Explicit formula `ℓ_i(z) = (d + 1)⁻¹ ∑ k, augVec z k * star (F_{d+1} i k)`
(`Degree1.tex:560-567`). -/
theorem lagrangePoly_fourierTorusPoints (d : ℕ) (i : Fin (d + 1))
    (z : EuclideanSpace ℂ (Fin d)) :
    lagrangePoly (fourierTorusPoints d) i z =
      (((d + 1 : ℕ) : ℂ)⁻¹) * ∑ k : Fin (d + 1), augVec z k * star (fourierMatrix (d + 1) i k) := by
  rw [lagrangePoly_of_mul_conjTranspose (vdmMatrix_fourierTorusPoints_mul_conjTranspose d),
    vdmMatrix_fourierTorusPoints]

/-- Exact sum-of-squares identity `∑ i, ‖ℓ_i(z)‖ ^ 2 = (1 + ‖z‖ ^ 2) / (d + 1)`
(`Degree1.tex:569-583`). -/
theorem sum_sq_norm_lagrangePoly_fourierTorusPoints (d : ℕ)
    (z : EuclideanSpace ℂ (Fin d)) :
    ∑ i : Fin (d + 1), ‖lagrangePoly (fourierTorusPoints d) i z‖ ^ 2 =
      (1 + ‖z‖ ^ 2) / ((d + 1 : ℕ) : ℝ) :=
  sum_sq_norm_lagrangePoly_of_mul_conjTranspose
    (vdmMatrix_fourierTorusPoints_mul_conjTranspose d) z

/-- On the complex torus `𝕋^d`, `∑ i, ‖ℓ_i(z)‖ ^ 2 = 1` (`Degree1.tex:582-584`). -/
theorem sum_sq_norm_lagrangePoly_fourierTorusPoints_eq_one {d : ℕ}
    {z : EuclideanSpace ℂ (Fin d)} (hz : z ∈ complexTorus d) :
    ∑ i : Fin (d + 1), ‖lagrangePoly (fourierTorusPoints d) i z‖ ^ 2 = 1 := by
  rw [sum_sq_norm_lagrangePoly_fourierTorusPoints, norm_sq_eq_of_mem_complexTorus hz]
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
  rw [add_comm (1 : ℝ) (d : ℝ), ← Nat.cast_succ]
  exact div_self (ne_of_gt hd_pos)

/-- The Fourier torus points form a degree-one Fejér set for `𝕋^d` (`Degree1.tex:586`). -/
theorem isFejerSet_complexTorus (d : ℕ) :
    IsFejerSet (complexTorus d) (fourierTorusPoints d) :=
  isFejerSet_iff_forall_sum_sq_le_one.mpr
    ⟨fourierTorusPoints_mem_complexTorus d, vdmDet_fourierTorusPoints_ne_zero d,
      fun _ hz ↦ (sum_sq_norm_lagrangePoly_fourierTorusPoints_eq_one hz).le⟩

/-- The Fourier torus points form a degree-one Fekete set for `𝕋^d` (`Degree1.tex:586`). -/
theorem isFeketeSet_complexTorus (d : ℕ) :
    IsFeketeSet (complexTorus d) (fourierTorusPoints d) :=
  (isFejerSet_complexTorus d).isFeketeSet

/-- Upper bound `Λ_1(X_d; 𝕋^d) ≤ √(d + 1)` (`Degree1.tex:591-592`). -/
theorem lebesgueConstant_complexTorus_le_sqrt (d : ℕ) :
    lebesgueConstant (complexTorus d) (fourierTorusPoints d) ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) :=
  (isFejerSet_complexTorus d).lebesgueConstant_le_sqrt

end FourierTorusPoints

section SquareDimensionLowerBound

private noncomputable def twiddleSign (m : ℕ) (k : Fin (m ^ 2)) : ℂ :=
  fourierRoot m ^ (-(((k.val / m) * (k.val % m) : ℕ) : ℤ))

private theorem norm_twiddleSign (m : ℕ) (k : Fin (m ^ 2)) :
    ‖twiddleSign m k‖ = 1 := by
  rw [twiddleSign, norm_zpow, norm_fourierRoot, _root_.one_zpow]

private theorem fourierMatrix_sq_mulVec_twiddleSign {m : ℕ} (hm : 1 ≤ m) (j : Fin (m ^ 2)) :
    (fourierMatrix (m ^ 2) *ᵥ twiddleSign m) j =
      (m : ℂ) * fourierRoot (m ^ 2) ^ (j.val * (j.val % m)) := by
  have hm_pos : 0 < m := by omega
  have hprim : IsPrimitiveRoot (fourierRoot m) m := isPrimitiveRoot_fourierRoot hm_pos
  have hroot_ne : fourierRoot m ≠ 0 := fourierRoot_ne_zero m
  have hroot_sq : fourierRoot (m ^ 2) ^ m = fourierRoot m := fourierRoot_sq_pow hm
  have hsq : m ^ 2 = m * m := sq m
  let e : Fin m × Fin m ≃ Fin (m ^ 2) := finProdFinEquiv.trans (finCongr hsq.symm)
  have hterm : ∀ qr : Fin m × Fin m,
      fourierMatrix (m ^ 2) j (e qr) * twiddleSign m (e qr) =
        fourierRoot (m ^ 2) ^ (j.val * qr.2.val) *
          (fourierRoot m ^ ((j.val : ℤ) - (qr.2.val : ℤ))) ^ qr.1.val := by
    rintro ⟨q, r⟩
    have he_val : (e (q, r)).val = m * q.val + r.val := by
      have h0 : (finProdFinEquiv (q, r)).val = r.val + m * q.val := rfl
      have h1 : (e (q, r)).val = (finProdFinEquiv (q, r)).val := rfl
      omega
    have hdiv : (e (q, r)).val / m = q.val := by
      rw [he_val, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (e (q, r)).val % m = r.val := by
      rw [he_val, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    rw [fourierMatrix_apply, twiddleSign, hdiv, hmod, he_val]
    have hpow_split :
        fourierRoot (m ^ 2) ^ (j.val * (m * q.val + r.val)) =
          fourierRoot (m ^ 2) ^ (j.val * r.val) * fourierRoot m ^ (j.val * q.val) := by
      have harith : j.val * (m * q.val + r.val) = j.val * r.val + m * (j.val * q.val) := by ring
      rw [harith, pow_add]
      congr 1
      rw [pow_mul, hroot_sq]
    rw [hpow_split, mul_assoc]
    congr 1
    rw [← zpow_natCast, ← zpow_add₀ hroot_ne, ← zpow_natCast, ← _root_.zpow_mul]
    congr 1
    push_cast
    ring
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type_right]
  have hinner : ∀ r : Fin m,
      (∑ q : Fin m,
        fourierRoot (m ^ 2) ^ (j.val * r.val) *
          (fourierRoot m ^ ((j.val : ℤ) - (r.val : ℤ))) ^ q.val) =
      if r.val = j.val % m then (m : ℂ) * fourierRoot (m ^ 2) ^ (j.val * (j.val % m)) else 0 := by
    intro r
    rw [← Finset.mul_sum]
    split_ifs with hr
    · have hdvd : (m : ℤ) ∣ ((j.val : ℤ) - (r.val : ℤ)) := by
        refine ⟨(j.val / m : ℕ), ?_⟩
        have hdm : m * (j.val / m) + j.val % m = j.val := Nat.div_add_mod j.val m
        omega
      have hzeta1 : fourierRoot m ^ ((j.val : ℤ) - (r.val : ℤ)) = 1 :=
        (hprim.zpow_eq_one_iff_dvd _).mpr hdvd
      rw [hzeta1, hr]
      simp [mul_comm]
    · have hndvd : ¬ (m : ℤ) ∣ ((j.val : ℤ) - (r.val : ℤ)) := by
        rintro ⟨t, ht⟩
        have ht_nonneg : 0 ≤ t := by nlinarith [r.isLt]
        have hmul_eq : ((m * t.toNat : ℕ) : ℤ) = (m : ℤ) * t := by
          push_cast
          rw [Int.toNat_of_nonneg ht_nonneg]
        have hj_eq : j.val = m * t.toNat + r.val := by omega
        have hmod_eq : j.val % m = r.val := by
          rw [hj_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        exact hr hmod_eq.symm
      have hzeta_ne : fourierRoot m ^ ((j.val : ℤ) - (r.val : ℤ)) ≠ 1 :=
        mt (hprim.zpow_eq_one_iff_dvd _).mp hndvd
      have hzeta_pow : (fourierRoot m ^ ((j.val : ℤ) - (r.val : ℤ))) ^ m = 1 := by
        rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
          hprim.pow_eq_one, _root_.one_zpow]
      have hgeom :
          ∑ q : Fin m, (fourierRoot m ^ ((j.val : ℤ) - (r.val : ℤ))) ^ q.val = 0 := by
        have hmul0 := geom_sum_mul (fourierRoot m ^ ((j.val : ℤ) - (r.val : ℤ))) m
        rw [hzeta_pow, sub_self, ← Fin.sum_univ_eq_sum_range] at hmul0
        exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hzeta_ne)
      rw [hgeom, mul_zero]
  simp_rw [hinner]
  let r0 : Fin m := ⟨j.val % m, Nat.mod_lt j.val hm_pos⟩
  have hr0_eq : ∀ r : Fin m, (r.val = j.val % m) ↔ r = r0 := fun r ↦ by
    simp [r0, Fin.ext_iff]
  simp_rw [hr0_eq]
  simp

private noncomputable def witnessTorusPoint (m d : ℕ) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦ fourierRoot (d + 1) ^ (k.succ.val * (k.succ.val % m))

private theorem witnessTorusPoint_mem_complexTorus (m d : ℕ) :
    witnessTorusPoint m d ∈ complexTorus d := by
  intro k
  simp [witnessTorusPoint, norm_fourierRoot]

private theorem augVec_witnessTorusPoint (m d : ℕ) (j : Fin (d + 1)) :
    augVec (witnessTorusPoint m d) j =
      fourierRoot (d + 1) ^ (j.val * (j.val % m)) := by
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [augVec_zero]
  · simp [augVec_succ, witnessTorusPoint]

/-- When `d = m ^ 2 - 1` with `1 ≤ m`, the degree-one Lebesgue constant of `fourierTorusPoints d`
on the complex torus `𝕋^d` attains the sharp bound `Λ_1(X_d; 𝕋^d) = √(d + 1)`
(`Degree1.tex:588-601`). -/
theorem lebesgueConstant_complexTorus_sq_eq_sqrt {m d : ℕ} (hm : 1 ≤ m) (hd : d = m ^ 2 - 1) :
    lebesgueConstant (complexTorus d) (fourierTorusPoints d) = Real.sqrt ((d + 1 : ℕ) : ℝ) := by
  refine le_antisymm (lebesgueConstant_complexTorus_le_sqrt d) ?_
  have hd_eq : d + 1 = m ^ 2 := by
    have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
    omega
  have hsqrt_eq : Real.sqrt ((d + 1 : ℕ) : ℝ) = (m : ℝ) := by
    rw [hd_eq]
    push_cast
    exact Real.sqrt_sq (Nat.cast_nonneg m)
  rw [hsqrt_eq]
  let z : EuclideanSpace ℂ (Fin d) := witnessTorusPoint m d
  have hz_mem : z ∈ complexTorus d := witnessTorusPoint_mem_complexTorus m d
  let ε : Fin (d + 1) → ℂ := fun j ↦ twiddleSign m (j.cast hd_eq)
  have hε_norm : ∀ j : Fin (d + 1), ‖ε j‖ = 1 := fun j ↦ norm_twiddleSign m (j.cast hd_eq)
  have hF_mul : ∀ k : Fin (d + 1),
      ∑ j : Fin (d + 1), fourierMatrix (d + 1) j k * ε j =
        (m : ℂ) * augVec z k := by
    intro k
    have hsymm : ∀ j : Fin (d + 1), fourierMatrix (d + 1) j k = fourierMatrix (d + 1) k j :=
      fun j ↦ by simp [fourierMatrix_apply, Nat.mul_comm]
    simp_rw [hsymm]
    have hreidx :
        (∑ j : Fin (d + 1), fourierMatrix (d + 1) k j * ε j) =
          (fourierMatrix (m ^ 2) *ᵥ twiddleSign m) (k.cast hd_eq) := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_bij (fun j _ ↦ j.cast hd_eq) (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ ↦ ⟨b.cast hd_eq.symm, Finset.mem_univ _, by ext; simp⟩)
        (fun j _ ↦ ?_)
      simp only [ε, fourierMatrix_apply, Fin.val_cast, hd_eq]
    rw [hreidx, fourierMatrix_sq_mulVec_twiddleSign hm (k.cast hd_eq), augVec_witnessTorusPoint]
    simp only [Fin.val_cast, hd_eq]
  have hpair :
      ∑ j : Fin (d + 1), star (lagrangePoly (fourierTorusPoints d) j z) * ε j = (m : ℂ) := by
    have hconj : ∀ j : Fin (d + 1),
        star (lagrangePoly (fourierTorusPoints d) j z) =
          (((d + 1 : ℕ) : ℂ)⁻¹) *
            ∑ k : Fin (d + 1), star (augVec z k) * fourierMatrix (d + 1) j k := by
      intro j
      rw [lagrangePoly_fourierTorusPoints, RCLike.star_def, map_mul, map_inv₀, map_natCast,
        map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, ← RCLike.star_def, star_star]
    simp_rw [hconj]
    calc
      ∑ j : Fin (d + 1),
          ((((d + 1 : ℕ) : ℂ)⁻¹) *
            ∑ k : Fin (d + 1), star (augVec z k) * fourierMatrix (d + 1) j k) * ε j
          = ∑ j : Fin (d + 1), ∑ k : Fin (d + 1),
              (((d + 1 : ℕ) : ℂ)⁻¹) *
                (star (augVec z k) * (fourierMatrix (d + 1) j k * ε j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = (((d + 1 : ℕ) : ℂ)⁻¹) *
            ∑ k : Fin (d + 1), star (augVec z k) *
              ∑ j : Fin (d + 1), fourierMatrix (d + 1) j k * ε j := by
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
      _ = (((d + 1 : ℕ) : ℂ)⁻¹) *
            ∑ k : Fin (d + 1), star (augVec z k) * ((m : ℂ) * augVec z k) := by
            simp_rw [hF_mul]
      _ = (((d + 1 : ℕ) : ℂ)⁻¹) * ∑ _k : Fin (d + 1), (m : ℂ) := by
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have haug_norm : ‖augVec z k‖ = 1 := by
              rw [augVec_witnessTorusPoint, norm_pow, norm_fourierRoot, one_pow]
            have hstar_mul : star (augVec z k) * augVec z k = 1 := by
              rw [mul_comm, RCLike.star_def, RCLike.mul_conj, haug_norm]
              norm_num
            calc
              star (augVec z k) * ((m : ℂ) * augVec z k)
                  = (m : ℂ) * (star (augVec z k) * augVec z k) := by ring
              _ = (m : ℂ) := by rw [hstar_mul, mul_one]
      _ = (m : ℂ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hd_ne : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
            field_simp [hd_ne]
  have hle_leb : (m : ℝ) ≤ lebesgueFunction (fourierTorusPoints d) z := by
    have hm_norm : (m : ℝ) = ‖(m : ℂ)‖ := (Complex.norm_natCast m).symm
    rw [hm_norm, ← hpair, lebesgueFunction_def]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, norm_star, hε_norm j, mul_one]
  have hbdd : BddAbove (lebesgueFunction (fourierTorusPoints d) '' complexTorus d) := by
    refine ⟨Real.sqrt ((d + 1 : ℕ) : ℝ), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d + 1)))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖lagrangePoly (fourierTorusPoints d) i w‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsq : (lebesgueFunction (fourierTorusPoints d) w) ^ 2 ≤ ((d + 1 : ℕ) : ℝ) := by
      rw [lebesgueFunction_def]
      calc
        (∑ i : Fin (d + 1), ‖lagrangePoly (fourierTorusPoints d) i w‖) ^ 2
            ≤ ((d + 1 : ℕ) : ℝ) *
                ∑ i : Fin (d + 1), ‖lagrangePoly (fourierTorusPoints d) i w‖ ^ 2 := hcs
        _ = ((d + 1 : ℕ) : ℝ) := by
              rw [sum_sq_norm_lagrangePoly_fourierTorusPoints_eq_one hw, mul_one]
    exact Real.le_sqrt_of_sq_le hsq
  exact hle_leb.trans (le_lebesgueConstant_of_mem hbdd hz_mem)

end SquareDimensionLowerBound

end Papers.arxiv_2305_01699
