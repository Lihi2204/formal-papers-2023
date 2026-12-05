module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Rui Yan, Ziyan Luo, Hong Yan,
   Gaohang Yu, "Variable T-Product and Zero-Padding Tensor Completion with Applications",
   arXiv:2305.07837, https://arxiv.org/abs/2305.07837. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2305_07837.ZDFT

/-!
# VTCTF-TV Optimization Model and PAM Subproblems

Formalization of Section 3.4 (discrete TV operators, VTCTF-TV and V-TCTF models, block
convexity, and PAM subproblem existence and uniqueness) of Qi, Yan, Luo, Yan, and Yu
(`arXiv:2305.07837`) in Lean with standard axioms.

## Main declarations

1. **Discrete TV operators (§3.4)**: `tvDiffMatrix`, `tvDiffMatrix_transpose_mul_self`,
   `diffTensorLeft`, `diffTensorRight`, `frontalSlice_varTProd_diffTensorLeft`,
   `frontalSlice_varTProd_diffTensorRight`, and ZDFT commutation theorems.
2. **VTCTF-TV and V-TCTF models (§3.4)**: `obsIndicator`, `vtctfTVSmooth`, `vtctfTVObj`,
   `vtctfObj`, `isMin_vtctfTVObj_iff`, `vtctfObj_eq_vtctfTVSmooth_zero`,
   `convexOn_vtctfTVSmooth_X`, `convexOn_vtctfTVSmooth_Y`, `convexOn_vtctfTVSmooth_C`,
   `not_convexOn_vtctfTVSmooth`.
3. **PAM subproblems (§3.4)**: `pamXSubObj`, `pamYSubObj`, `pamCSubObj`,
   `existsUnique_isMin_pamXSubObj`, `existsUnique_isMin_pamYSubObj`,
   `existsUnique_isMin_pamCSubObj`. (Closed-form updates `(3)`–`(4)` live in `PAMClosedForm.lean`;
   ADMM subproblems `(5)`–`(17)`, Algorithm 1, and §4 indicators live in
   `ADMMAndIndicators.lean`.)

## Formalization Notes

None (see `PAMClosedForm.lean` and `ADMMAndIndicators.lean` for `(3)`–`(4)` and `(17)`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2305_07837

/-! ### Section 3.4a: Discrete TV Difference Matrices and Tensors -/

section DiscreteTV

/-- `m × m` backward difference matrix `L_m` with zero first row and `(-1, 1)` on `(i, i - 1)`
and `(i, i)` for `0 < i`. -/
def tvDiffMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then 0 else if j.1 = i.1 then 1 else if j.1 + 1 = i.1 then -1 else 0

/-- Definitional formula for `tvDiffMatrix`. -/
theorem tvDiffMatrix_def (m : ℕ) :
    tvDiffMatrix m = Matrix.of fun i j ↦
      if i.1 = 0 then 0 else if j.1 = i.1 then 1 else if j.1 + 1 = i.1 then -1 else 0 := rfl

/-- Pointwise entry evaluation of `tvDiffMatrix`. -/
@[simp, grind =] theorem tvDiffMatrix_apply (m : ℕ) (i j : Fin m) :
    tvDiffMatrix m i j =
      if i.1 = 0 then 0 else if j.1 = i.1 then 1 else if j.1 + 1 = i.1 then -1 else 0 := rfl

/-- Action of `tvDiffMatrix m` on `x : Fin m → ℝ`. -/
theorem tvDiffMatrix_mulVec (m : ℕ) (x : Fin m → ℝ) (i : Fin m) :
    (tvDiffMatrix m *ᵥ x) i =
      if _ : i.1 = 0 then 0 else x i - x ⟨i.1 - 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, tvDiffMatrix_apply]
  split_ifs with hi
  · exact Finset.sum_eq_zero fun j _ ↦ by simp
  · have hpt (j : Fin m) :
        (if j.1 = i.1 then (1 : ℝ) else if j.1 + 1 = i.1 then -1 else 0) * x j =
          (if j = i then x j else 0) - (if j = ⟨i.1 - 1, by omega⟩ then x j else 0) := by
      split_ifs <;> try (exfalso; simp only [Fin.ext_iff] at *; omega)
      all_goals ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Gram identity `L_mᵀ * L_m = neumannLaplacian1D m`. -/
theorem tvDiffMatrix_transpose_mul_self (m : ℕ) :
    (tvDiffMatrix m)ᵀ * tvDiffMatrix m = Matrix.neumannLaplacian1D m := by
  rw [Matrix.neumannLaplacian1D_eq_diff_transpose_mul_diff]
  cases m with
  | zero => ext i; exact i.elim0
  | succ n =>
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, tvDiffMatrix_apply,
      Fin.val_zero, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have he (s : Fin (n + 1)) :
        (if (r.succ : Fin (n + 1)).1 = 0 then (0 : ℝ)
          else if s.1 = r.succ.1 then 1 else if s.1 + 1 = r.succ.1 then -1 else 0) =
          Matrix.neumannDiffMatrix (n + 1) r s := by
      simp only [Matrix.neumannDiffMatrix_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]; split_ifs <;> first | rfl | omega
    rw [he j, he k]

/-- Left TV difference tensor `D₁` with slice `0` equal to `tvDiffMatrix m` and zero elsewhere. -/
def diffTensorLeft (m p : ℕ) : RealTensor3 m m p :=
  fun i j k ↦ if k.1 = 0 then tvDiffMatrix m i j else 0

/-- Definitional formula for `diffTensorLeft`. -/
theorem diffTensorLeft_def (m p : ℕ) :
    diffTensorLeft m p = fun i j k ↦ if k.1 = 0 then tvDiffMatrix m i j else 0 := rfl

/-- Pointwise entry evaluation of `diffTensorLeft`. -/
@[simp, grind =] theorem diffTensorLeft_apply (m p : ℕ) (i j : Fin m) (k : Fin p) :
    diffTensorLeft m p i j k = if k.1 = 0 then tvDiffMatrix m i j else 0 := rfl

/-- Right TV difference tensor `D₂` with slice `0` equal to `(tvDiffMatrix n)ᵀ`
and zero elsewhere. -/
def diffTensorRight (n p : ℕ) : RealTensor3 n n p :=
  fun i j k ↦ if k.1 = 0 then (tvDiffMatrix n)ᵀ i j else 0

/-- Definitional formula for `diffTensorRight`. -/
theorem diffTensorRight_def (n p : ℕ) :
    diffTensorRight n p = fun i j k ↦ if k.1 = 0 then (tvDiffMatrix n)ᵀ i j else 0 := rfl

/-- Pointwise entry evaluation of `diffTensorRight`. -/
@[simp, grind =] theorem diffTensorRight_apply (n p : ℕ) (i j : Fin n) (k : Fin p) :
    diffTensorRight n p i j k = if k.1 = 0 then (tvDiffMatrix n)ᵀ i j else 0 := rfl

/-- Tubal scalar of `diffTensorLeft m p` at `(i, j)` for `0 < p`. -/
theorem tubalScalar_diffTensorLeft {m p : ℕ} [NeZero p] (i j : Fin m) :
    tubalScalar (diffTensorLeft m p) i j = tvDiffMatrix m i j • tubalId p := by
  ext k; rw [tubalScalar_apply, diffTensorLeft_apply, Pi.smul_apply, tubalId_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Tubal scalar of `diffTensorRight n p` at `(i, j)` for `0 < p`. -/
theorem tubalScalar_diffTensorRight {n p : ℕ} [NeZero p] (i j : Fin n) :
    tubalScalar (diffTensorRight n p) i j = (tvDiffMatrix n)ᵀ i j • tubalId p := by
  ext k; rw [tubalScalar_apply, diffTensorRight_apply, Pi.smul_apply, tubalId_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Slicewise formula for `varTProd v (diffTensorLeft m p) C` when `p ≤ v`. -/
theorem frontalSlice_varTProd_diffTensorLeft {v m n p : ℕ} (hpv : p ≤ v)
    (C : RealTensor3 m n p) (k : Fin p) :
    frontalSlice (varTProd v (diffTensorLeft m p) C) k = tvDiffMatrix m * frontalSlice C k := by
  have hne : NeZero p := ⟨(Nat.zero_lt_of_lt k.isLt).ne'⟩
  ext i j; rw [frontalSlice_apply, varTProd_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [tubalScalar_diffTensorLeft, varVecProd_smul_left, tubalId_varVecProd hpv, Pi.smul_apply,
    smul_eq_mul, tubalScalar_apply, frontalSlice_apply]

/-- Slicewise formula for `varTProd v C (diffTensorRight n p)` when `p ≤ v`. -/
theorem frontalSlice_varTProd_diffTensorRight {v m n p : ℕ} (hpv : p ≤ v)
    (C : RealTensor3 m n p) (k : Fin p) :
    frontalSlice (varTProd v C (diffTensorRight n p)) k =
      frontalSlice C k * (tvDiffMatrix n)ᵀ := by
  have hne : NeZero p := ⟨(Nat.zero_lt_of_lt k.isLt).ne'⟩
  ext i j; rw [frontalSlice_apply, varTProd_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [tubalScalar_diffTensorRight, varVecProd_smul_right, varVecProd_tubalId hpv, Pi.smul_apply,
    smul_eq_mul, tubalScalar_apply, frontalSlice_apply, mul_comm]

/-- Mode-3 ZDFT commutes with slicewise left spatial matrix multiplication. -/
theorem frontalSlice_zdftAlongMode3_mul_left {v m' m n p : ℕ}
    (M : Matrix (Fin m') (Fin m) ℝ) (C : RealTensor3 m n p) (l : Fin v) :
    frontalSlice (zdftAlongMode3 v (fun i j k ↦ (M * frontalSlice C k) i j)) l =
      M.map Complex.ofReal * frontalSlice (zdftAlongMode3 v C) l := by
  ext i j; rw [frontalSlice_apply, zdftAlongMode3_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, frontalSlice_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    zdftAlongMode3_apply, Finset.mul_sum, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_left_comm]

/-- Mode-3 ZDFT commutes with slicewise right spatial matrix multiplication. -/
theorem frontalSlice_zdftAlongMode3_mul_right {v m n n' p : ℕ}
    (C : RealTensor3 m n p) (M : Matrix (Fin n) (Fin n') ℝ) (l : Fin v) :
    frontalSlice (zdftAlongMode3 v (fun i j k ↦ (frontalSlice C k * M) i j)) l =
      frontalSlice (zdftAlongMode3 v C) l * M.map Complex.ofReal := by
  ext i j; rw [frontalSlice_apply, zdftAlongMode3_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, frontalSlice_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    zdftAlongMode3_apply, Finset.mul_sum, Finset.sum_mul, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; rw [← mul_assoc]

/-- Frontal slice of `zdftAlongMode3 v (diffTensorLeft m p)` for `0 < p`. -/
theorem frontalSlice_zdftAlongMode3_diffTensorLeft {v m p : ℕ} (hp : 0 < p) (l : Fin v) :
    frontalSlice (zdftAlongMode3 v (diffTensorLeft m p)) l =
      (tvDiffMatrix m).map Complex.ofReal := by
  ext i j; rw [frontalSlice_apply, zdftAlongMode3_apply, Matrix.map_apply,
    Finset.sum_eq_single ⟨0, hp⟩]
  · simp [diffTensorLeft_apply]
  · intro k _ hk; have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h); simp [diffTensorLeft_apply, hk0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Frontal slice of `zdftAlongMode3 v (diffTensorRight n p)` for `0 < p`. -/
theorem frontalSlice_zdftAlongMode3_diffTensorRight {v n p : ℕ} (hp : 0 < p) (l : Fin v) :
    frontalSlice (zdftAlongMode3 v (diffTensorRight n p)) l =
      ((tvDiffMatrix n)ᵀ).map Complex.ofReal := by
  ext i j; rw [frontalSlice_apply, zdftAlongMode3_apply, Matrix.map_apply,
    Finset.sum_eq_single ⟨0, hp⟩]
  · simp [diffTensorRight_apply]
  · intro k _ hk; have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h); simp [diffTensorRight_apply, hk0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Mode-3 ZDFT commutes with left multiplication by `diffTensorLeft m p` when `p ≤ v`. -/
theorem zdftAlongMode3_varTProd_diffTensorLeft {v m n p : ℕ} (hpv : p ≤ v)
    (C : RealTensor3 m n p) :
    zdftAlongMode3 v (varTProd v (diffTensorLeft m p) C) =
      hProd (zdftAlongMode3 v (diffTensorLeft m p)) (zdftAlongMode3 v C) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · ext i j l; simp [zdftAlongMode3_apply, hProd_apply]
  · ext i j l
    change frontalSlice (zdftAlongMode3 v (varTProd v (diffTensorLeft m p) C)) l i j =
      frontalSlice (hProd (zdftAlongMode3 v (diffTensorLeft m p)) (zdftAlongMode3 v C)) l i j
    rw [frontalSlice_hProd, frontalSlice_zdftAlongMode3_diffTensorLeft hp]
    have hs : varTProd v (diffTensorLeft m p) C =
        fun a b c ↦ (tvDiffMatrix m * frontalSlice C c) a b := by
      ext a b c; change frontalSlice (varTProd v (diffTensorLeft m p) C) c a b = _
      rw [frontalSlice_varTProd_diffTensorLeft hpv]
    rw [hs, frontalSlice_zdftAlongMode3_mul_left]

/-- Mode-3 ZDFT commutes with right multiplication by `diffTensorRight n p` when `p ≤ v`. -/
theorem zdftAlongMode3_varTProd_diffTensorRight {v m n p : ℕ} (hpv : p ≤ v)
    (C : RealTensor3 m n p) :
    zdftAlongMode3 v (varTProd v C (diffTensorRight n p)) =
      hProd (zdftAlongMode3 v C) (zdftAlongMode3 v (diffTensorRight n p)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · ext i j l; simp [zdftAlongMode3_apply, hProd_apply]
  · ext i j l
    change frontalSlice (zdftAlongMode3 v (varTProd v C (diffTensorRight n p))) l i j =
      frontalSlice (hProd (zdftAlongMode3 v C) (zdftAlongMode3 v (diffTensorRight n p))) l i j
    rw [frontalSlice_hProd, frontalSlice_zdftAlongMode3_diffTensorRight hp]
    have hs : varTProd v C (diffTensorRight n p) =
        fun a b c ↦ (frontalSlice C c * (tvDiffMatrix n)ᵀ) a b := by
      ext a b c; change frontalSlice (varTProd v C (diffTensorRight n p)) c a b = _
      rw [frontalSlice_varTProd_diffTensorRight hpv]
    rw [hs, frontalSlice_zdftAlongMode3_mul_right]

end DiscreteTV

/-! ### Section 3.4b: VTCTF-TV and V-TCTF Optimization Models -/

section OptimizationModels

/-- Extended-real indicator `Φ(C)` equal to `0` when `C` matches `G` on `Ω` and `⊤` otherwise. -/
noncomputable def obsIndicator {m n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G C : RealTensor3 m n p) : EReal := by
  classical exact if IsTCTFFeasible Ω G C then (0 : EReal) else ⊤

/-- Definitional formula for `obsIndicator`. -/
theorem obsIndicator_def {m n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G C : RealTensor3 m n p) [Decidable (IsTCTFFeasible Ω G C)] :
    obsIndicator Ω G C = if IsTCTFFeasible Ω G C then (0 : EReal) else ⊤ := by
  rw [obsIndicator]; split_ifs <;> rfl

/-- `obsIndicator` vanishes on feasible tensors. -/
theorem obsIndicator_eq_zero_of_isTCTFFeasible {m n p : ℕ}
    {Ω : Set (Fin m × Fin n × Fin p)} {G C : RealTensor3 m n p}
    (h : IsTCTFFeasible Ω G C) : obsIndicator Ω G C = 0 := by
  classical rw [obsIndicator_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- `obsIndicator` equals `⊤` on infeasible tensors. -/
theorem obsIndicator_eq_top_of_not_isTCTFFeasible {m n p : ℕ}
    {Ω : Set (Fin m × Fin n × Fin p)} {G C : RealTensor3 m n p}
    (h : ¬ IsTCTFFeasible Ω G C) : obsIndicator Ω G C = ⊤ := by
  classical rw [obsIndicator_def]; exact ite_eq_right_iff.mpr fun hm ↦ absurd hm h

/-- Nonnegativity of `obsIndicator`. -/
theorem obsIndicator_nonneg {m n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G C : RealTensor3 m n p) : 0 ≤ obsIndicator Ω G C := by
  classical by_cases h : IsTCTFFeasible Ω G C
  · rw [obsIndicator_eq_zero_of_isTCTFFeasible h]
  · rw [obsIndicator_eq_top_of_not_isTCTFFeasible h]; exact le_top

/-- Smooth part of the VTCTF-TV objective. -/
noncomputable def vtctfTVSmooth {m q n p : ℕ} (v : ℕ) (α₁ α₂ : ℝ) (X : RealTensor3 m q p)
    (Y : RealTensor3 q n p) (C : RealTensor3 m n p) : ℝ :=
  (1 / 2 : ℝ) * tensor3FrobSq (varTProd v X Y - C) +
    α₁ * tensor3L1Norm (varTProd v (diffTensorLeft m p) C) +
    α₂ * tensor3L1Norm (varTProd v C (diffTensorRight n p))

/-- Definitional formula for `vtctfTVSmooth`. -/
theorem vtctfTVSmooth_def {m q n p : ℕ} (v : ℕ) (α₁ α₂ : ℝ) (X : RealTensor3 m q p)
    (Y : RealTensor3 q n p) (C : RealTensor3 m n p) :
    vtctfTVSmooth v α₁ α₂ X Y C = (1 / 2 : ℝ) * tensor3FrobSq (varTProd v X Y - C) +
      α₁ * tensor3L1Norm (varTProd v (diffTensorLeft m p) C) +
      α₂ * tensor3L1Norm (varTProd v C (diffTensorRight n p)) := rfl

/-- Nonnegativity of `vtctfTVSmooth` when `0 ≤ α₁` and `0 ≤ α₂`. -/
theorem vtctfTVSmooth_nonneg {m q n p : ℕ} (v : ℕ) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁)
    (hα₂ : 0 ≤ α₂) (X : RealTensor3 m q p) (Y : RealTensor3 q n p)
    (C : RealTensor3 m n p) : 0 ≤ vtctfTVSmooth v α₁ α₂ X Y C := by
  rw [vtctfTVSmooth_def]
  nlinarith [tensor3FrobSq_nonneg (varTProd v X Y - C),
    tensor3L1Norm_nonneg (varTProd v (diffTensorLeft m p) C),
    tensor3L1Norm_nonneg (varTProd v C (diffTensorRight n p))]

/-- Extended-real unconstrained VTCTF-TV objective `f(X, Y, C) = vtctfTVSmooth + Φ(C)`. -/
noncomputable def vtctfTVObj {m q n p : ℕ} (v : ℕ) (α₁ α₂ : ℝ)
    (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p) (X : RealTensor3 m q p)
    (Y : RealTensor3 q n p) (C : RealTensor3 m n p) : EReal :=
  (vtctfTVSmooth v α₁ α₂ X Y C : EReal) + obsIndicator Ω G C

/-- Definitional formula for `vtctfTVObj`. -/
theorem vtctfTVObj_def {m q n p : ℕ} (v : ℕ) (α₁ α₂ : ℝ)
    (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p) (X : RealTensor3 m q p)
    (Y : RealTensor3 q n p) (C : RealTensor3 m n p) :
    vtctfTVObj v α₁ α₂ Ω G X Y C =
      (vtctfTVSmooth v α₁ α₂ X Y C : EReal) + obsIndicator Ω G C := rfl

/-- V-TCTF objective `(1/2) ‖X *_v Y - C‖_F^2` obtained by setting `α₁ = α₂ = 0`. -/
noncomputable def vtctfObj {m q n p : ℕ} (v : ℕ) (X : RealTensor3 m q p) (Y : RealTensor3 q n p)
    (C : RealTensor3 m n p) : ℝ :=
  (1 / 2 : ℝ) * tensor3FrobSq (varTProd v X Y - C)

/-- Definitional formula for `vtctfObj`. -/
theorem vtctfObj_def {m q n p : ℕ} (v : ℕ) (X : RealTensor3 m q p) (Y : RealTensor3 q n p)
    (C : RealTensor3 m n p) :
    vtctfObj v X Y C = (1 / 2 : ℝ) * tensor3FrobSq (varTProd v X Y - C) := rfl

/-- Specialization of `vtctfTVSmooth` at `α₁ = α₂ = 0` yields `vtctfObj`. -/
theorem vtctfObj_eq_vtctfTVSmooth_zero {m q n p : ℕ} (v : ℕ) (X : RealTensor3 m q p)
    (Y : RealTensor3 q n p) (C : RealTensor3 m n p) :
    vtctfObj v X Y C = vtctfTVSmooth v 0 0 X Y C := by simp [vtctfObj_def, vtctfTVSmooth_def]

/-- On feasible tensors `C`, `vtctfTVObj` coerces from `vtctfTVSmooth`. -/
theorem vtctfTVObj_eq_coe_of_isTCTFFeasible {m q n p : ℕ} (v : ℕ) (α₁ α₂ : ℝ)
    {Ω : Set (Fin m × Fin n × Fin p)} {G C : RealTensor3 m n p}
    (h : IsTCTFFeasible Ω G C) (X : RealTensor3 m q p) (Y : RealTensor3 q n p) :
    vtctfTVObj v α₁ α₂ Ω G X Y C = (vtctfTVSmooth v α₁ α₂ X Y C : EReal) := by
  rw [vtctfTVObj_def, obsIndicator_eq_zero_of_isTCTFFeasible h, add_zero]

/-- On infeasible tensors `C`, `vtctfTVObj` equals `⊤`. -/
theorem vtctfTVObj_eq_top_of_not_isTCTFFeasible {m q n p : ℕ} (v : ℕ) (α₁ α₂ : ℝ)
    {Ω : Set (Fin m × Fin n × Fin p)} {G C : RealTensor3 m n p}
    (h : ¬ IsTCTFFeasible Ω G C) (X : RealTensor3 m q p) (Y : RealTensor3 q n p) :
    vtctfTVObj v α₁ α₂ Ω G X Y C = ⊤ := by
  rw [vtctfTVObj_def, obsIndicator_eq_top_of_not_isTCTFFeasible h, EReal.coe_add_top]

/-- Equivalence between the constrained VTCTF-TV problem and `vtctfTVObj`. -/
theorem isMin_vtctfTVObj_iff {m q n p : ℕ} (v : ℕ) (α₁ α₂ : ℝ)
    (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p) (X₀ : RealTensor3 m q p)
    (Y₀ : RealTensor3 q n p) (C₀ : RealTensor3 m n p) :
    (∀ (X : RealTensor3 m q p) (Y : RealTensor3 q n p) (C : RealTensor3 m n p),
        vtctfTVObj v α₁ α₂ Ω G X₀ Y₀ C₀ ≤ vtctfTVObj v α₁ α₂ Ω G X Y C) ↔
      IsTCTFFeasible Ω G C₀ ∧
        ∀ (X : RealTensor3 m q p) (Y : RealTensor3 q n p) (C : RealTensor3 m n p),
          IsTCTFFeasible Ω G C →
            vtctfTVSmooth v α₁ α₂ X₀ Y₀ C₀ ≤ vtctfTVSmooth v α₁ α₂ X Y C := by
  constructor
  · intro hmin
    have hG := hmin 0 0 G
    rw [vtctfTVObj_eq_coe_of_isTCTFFeasible v α₁ α₂ (isTCTFFeasible_self Ω G)] at hG
    have hfeas : IsTCTFFeasible Ω G C₀ := by
      by_contra hn; rw [vtctfTVObj_eq_top_of_not_isTCTFFeasible v α₁ α₂ hn] at hG
      exact not_le_of_gt (EReal.coe_lt_top _) hG
    refine ⟨hfeas, fun X Y C hC ↦ ?_⟩
    have hle := hmin X Y C
    rw [vtctfTVObj_eq_coe_of_isTCTFFeasible v α₁ α₂ hfeas,
      vtctfTVObj_eq_coe_of_isTCTFFeasible v α₁ α₂ hC, EReal.coe_le_coe_iff] at hle; exact hle
  · rintro ⟨hfeas, hmin⟩ X Y C
    by_cases hC : IsTCTFFeasible Ω G C
    · rw [vtctfTVObj_eq_coe_of_isTCTFFeasible v α₁ α₂ hfeas,
        vtctfTVObj_eq_coe_of_isTCTFFeasible v α₁ α₂ hC, EReal.coe_le_coe_iff]; exact hmin X Y C hC
    · rw [vtctfTVObj_eq_top_of_not_isTCTFFeasible v α₁ α₂ hC]; exact le_top

private lemma tensor3FrobSq_convex_comb {m n p : ℕ} {a b : ℝ} (hab : a + b = 1)
    (U V : RealTensor3 m n p) :
    tensor3FrobSq (a • U + b • V) =
      a * tensor3FrobSq U + b * tensor3FrobSq V - a * b * tensor3FrobSq (U - V) := by
  simp only [tensor3FrobSq_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  calc (a * U i j k + b * V i j k) ^ 2
      = a * (a + b) * U i j k ^ 2 + b * (a + b) * V i j k ^ 2 -
          a * b * (U i j k - V i j k) ^ 2 := by ring
    _ = _ := by rw [hab, mul_one, mul_one]

/-- Convexity of `tensor3FrobSq`. -/
theorem tensor3FrobSq_convex_le {m n p : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (U V : RealTensor3 m n p) :
    tensor3FrobSq (a • U + b • V) ≤ a * tensor3FrobSq U + b * tensor3FrobSq V := by
  rw [tensor3FrobSq_convex_comb hab]
  linarith [mul_nonneg (mul_nonneg ha hb) (tensor3FrobSq_nonneg (U - V))]

private lemma tensor3L1Norm_convex_le {m n p : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (U V : RealTensor3 m n p) :
    tensor3L1Norm (a • U + b • V) ≤ a * tensor3L1Norm U + b * tensor3L1Norm V := by
  simp only [tensor3L1Norm_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  calc |a * U i j k + b * V i j k| ≤ |a * U i j k| + |b * V i j k| := abs_add_le _ _
    _ = a * |U i j k| + b * |V i j k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma affine_sub_tensor {α : Type*} [AddCommGroup α] [Module ℝ α] {a b : ℝ}
    (hab : a + b = 1) (U V W : α) : (a • U + b • V) - W = a • (U - W) + b • (V - W) := by
  calc (a • U + b • V) - W = (a • U + b • V) - (a + b) • W := by rw [hab, one_smul]
    _ = a • (U - W) + b • (V - W) := by rw [add_smul, smul_sub, smul_sub]; abel

private lemma convexOn_linear_frob_const {a b c m n p : ℕ}
    (f : RealTensor3 a b c → RealTensor3 m n p) (hf_add : ∀ U V, f (U + V) = f U + f V)
    (hf_smul : ∀ (s : ℝ) U, f (s • U) = s • f U) (C : RealTensor3 m n p) (k : ℝ) :
    ConvexOn ℝ Set.univ (fun Z ↦ (1 / 2 : ℝ) * tensor3FrobSq (f Z - C) + k) := by
  refine ⟨convex_univ, fun Z₁ _ Z₂ _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, hf_add, hf_smul]; rw [affine_sub_tensor huv]
  have hf := tensor3FrobSq_convex_le hu hv huv (f Z₁ - C) (f Z₂ - C)
  have hk : u * k + v * k = k := by rw [← add_mul, huv, one_mul]
  linarith

/-- Block convexity of `vtctfTVSmooth` in `X`. -/
theorem convexOn_vtctfTVSmooth_X {m q n p : ℕ} (v : ℕ) (α₁ α₂ : ℝ)
    (Y : RealTensor3 q n p) (C : RealTensor3 m n p) :
    ConvexOn ℝ Set.univ (fun X ↦ vtctfTVSmooth v α₁ α₂ X Y C) := by
  simpa only [vtctfTVSmooth_def, add_assoc] using convexOn_linear_frob_const
    (fun X ↦ varTProd v X Y) (fun X₁ X₂ ↦ varTProd_add_left v X₁ X₂ Y)
    (fun s X ↦ varTProd_smul_left v s X Y) C
    (α₁ * tensor3L1Norm (varTProd v (diffTensorLeft m p) C) +
      α₂ * tensor3L1Norm (varTProd v C (diffTensorRight n p)))

/-- Block convexity of `vtctfTVSmooth` in `Y`. -/
theorem convexOn_vtctfTVSmooth_Y {m q n p : ℕ} (v : ℕ) (α₁ α₂ : ℝ)
    (X : RealTensor3 m q p) (C : RealTensor3 m n p) :
    ConvexOn ℝ Set.univ (fun Y ↦ vtctfTVSmooth v α₁ α₂ X Y C) := by
  simpa only [vtctfTVSmooth_def, add_assoc] using convexOn_linear_frob_const
    (fun Y ↦ varTProd v X Y) (fun Y₁ Y₂ ↦ varTProd_add_right v X Y₁ Y₂)
    (fun s Y ↦ varTProd_smul_right v s X Y) C
    (α₁ * tensor3L1Norm (varTProd v (diffTensorLeft m p) C) +
      α₂ * tensor3L1Norm (varTProd v C (diffTensorRight n p)))

/-- Block convexity of `vtctfTVSmooth` in `C` when `0 ≤ α₁` and `0 ≤ α₂`. -/
theorem convexOn_vtctfTVSmooth_C {m q n p : ℕ} (v : ℕ) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁)
    (hα₂ : 0 ≤ α₂) (X : RealTensor3 m q p) (Y : RealTensor3 q n p) :
    ConvexOn ℝ Set.univ (fun C ↦ vtctfTVSmooth v α₁ α₂ X Y C) := by
  refine ⟨convex_univ, fun C₁ _ C₂ _ a b ha hb hab ↦ ?_⟩
  simp only [vtctfTVSmooth_def, smul_eq_mul]
  have hsub : varTProd v X Y - (a • C₁ + b • C₂) =
      a • (varTProd v X Y - C₁) + b • (varTProd v X Y - C₂) := by
    calc varTProd v X Y - (a • C₁ + b • C₂)
        = (a + b) • varTProd v X Y - (a • C₁ + b • C₂) := by rw [hab, one_smul]
      _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub, varTProd_add_right, varTProd_smul_right, varTProd_smul_right,
    varTProd_add_left, varTProd_smul_left, varTProd_smul_left]
  nlinarith [tensor3FrobSq_convex_le ha hb hab (varTProd v X Y - C₁) (varTProd v X Y - C₂),
    tensor3L1Norm_convex_le ha hb (varTProd v (diffTensorLeft m p) C₁)
      (varTProd v (diffTensorLeft m p) C₂),
    tensor3L1Norm_convex_le ha hb (varTProd v C₁ (diffTensorRight n p))
      (varTProd v C₂ (diffTensorRight n p))]

/-- Failure of joint convexity of `vtctfTVSmooth` on `1 × 1 × 1` tensors for every `1 ≤ v`. -/
theorem not_convexOn_vtctfTVSmooth {v : ℕ} (hv : 1 ≤ v) (α₁ α₂ : ℝ) :
    ¬ ConvexOn ℝ Set.univ
      (fun Z : RealTensor3 1 1 1 × RealTensor3 1 1 1 × RealTensor3 1 1 1 ↦
        vtctfTVSmooth v α₁ α₂ Z.1 Z.2.1 Z.2.2) := by
  intro hconv
  let oneT : RealTensor3 1 1 1 := fun _ _ _ ↦ 1
  let negOneT : RealTensor3 1 1 1 := fun _ _ _ ↦ -1
  let Z₁ := (oneT, oneT, oneT); let Z₂ := (negOneT, negOneT, oneT)
  have hineq := hconv.2 (Set.mem_univ Z₁) (Set.mem_univ Z₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hprod (a b : ℝ) : varTProd v (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 1) ↦ a)
      (fun (_ : Fin 1) (_ : Fin 1) (_ : Fin 1) ↦ b) = fun _ _ _ ↦ a * b := by
    ext i j k; rw [varTProd_apply, Fin.sum_univ_one, varVecProd_apply_of_le hv hv,
      Fin.sum_univ_one, Fin.sum_univ_one]; simp [Nat.mod_eq_of_lt hv]
  have hL (C : RealTensor3 1 1 1) : varTProd v (diffTensorLeft 1 1) C = 0 := by
    ext i j k; simp [varTProd_apply, tvDiffMatrix_apply]
  have hR (C : RealTensor3 1 1 1) : varTProd v C (diffTensorRight 1 1) = 0 := by
    ext i j k; simp [varTProd_apply, tvDiffMatrix_apply]
  have hz1 : ((1 / 2 : ℝ) • Z₁ + (1 / 2 : ℝ) • Z₂).1 = 0 := by
    ext i j k; simp [Z₁, Z₂, oneT, negOneT]
  have hz2 : ((1 / 2 : ℝ) • Z₁ + (1 / 2 : ℝ) • Z₂).2.1 = 0 := by
    ext i j k; simp [Z₁, Z₂, oneT, negOneT]
  have hz3 : ((1 / 2 : ℝ) • Z₁ + (1 / 2 : ℝ) • Z₂).2.2 = oneT := by
    ext i j k; simp [Z₁, Z₂, oneT]; ring
  dsimp only at hineq; rw [hz1, hz2, hz3] at hineq
  simp only [vtctfTVSmooth_def, hL, hR, Z₁, Z₂, smul_eq_mul] at hineq
  rw [hprod 1 1, hprod (-1) (-1), varTProd_zero_left] at hineq
  simp [oneT, tensor3FrobSq_def, tensor3L1Norm_def] at hineq; norm_num at hineq

end OptimizationModels

/-! ### Section 3.4c: PAM Subproblems, Strong Convexity, Existence, and Uniqueness -/

section PAMSubproblems

/-- `X`-subproblem objective in the PAM algorithm. -/
noncomputable def pamXSubObj {m q n p : ℕ} (v : ℕ) (α₁ α₂ ρ₁ : ℝ) (Xk : RealTensor3 m q p)
    (Yk : RealTensor3 q n p) (Ck : RealTensor3 m n p) (X : RealTensor3 m q p) : ℝ :=
  vtctfTVSmooth v α₁ α₂ X Yk Ck + (ρ₁ / 2 : ℝ) * tensor3FrobSq (X - Xk)

/-- Definitional formula for `pamXSubObj`. -/
theorem pamXSubObj_def {m q n p : ℕ} (v : ℕ) (α₁ α₂ ρ₁ : ℝ) (Xk : RealTensor3 m q p)
    (Yk : RealTensor3 q n p) (Ck : RealTensor3 m n p) (X : RealTensor3 m q p) :
    pamXSubObj v α₁ α₂ ρ₁ Xk Yk Ck X =
      vtctfTVSmooth v α₁ α₂ X Yk Ck + (ρ₁ / 2 : ℝ) * tensor3FrobSq (X - Xk) := rfl

/-- `Y`-subproblem objective in the PAM algorithm. -/
noncomputable def pamYSubObj {m q n p : ℕ} (v : ℕ) (α₁ α₂ ρ₂ : ℝ) (Xk1 : RealTensor3 m q p)
    (Yk : RealTensor3 q n p) (Ck : RealTensor3 m n p) (Y : RealTensor3 q n p) : ℝ :=
  vtctfTVSmooth v α₁ α₂ Xk1 Y Ck + (ρ₂ / 2 : ℝ) * tensor3FrobSq (Y - Yk)

/-- Definitional formula for `pamYSubObj`. -/
theorem pamYSubObj_def {m q n p : ℕ} (v : ℕ) (α₁ α₂ ρ₂ : ℝ) (Xk1 : RealTensor3 m q p)
    (Yk : RealTensor3 q n p) (Ck : RealTensor3 m n p) (Y : RealTensor3 q n p) :
    pamYSubObj v α₁ α₂ ρ₂ Xk1 Yk Ck Y =
      vtctfTVSmooth v α₁ α₂ Xk1 Y Ck + (ρ₂ / 2 : ℝ) * tensor3FrobSq (Y - Yk) := rfl

/-- `C`-subproblem objective in the PAM algorithm. -/
noncomputable def pamCSubObj {m q n p : ℕ} (v : ℕ) (α₁ α₂ ρ₃ : ℝ)
    (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p) (Xk1 : RealTensor3 m q p)
    (Yk1 : RealTensor3 q n p) (Ck C : RealTensor3 m n p) : EReal :=
  vtctfTVObj v α₁ α₂ Ω G Xk1 Yk1 C + (((ρ₃ / 2 : ℝ) * tensor3FrobSq (C - Ck)) : EReal)

/-- Definitional formula for `pamCSubObj`. -/
theorem pamCSubObj_def {m q n p : ℕ} (v : ℕ) (α₁ α₂ ρ₃ : ℝ)
    (Ω : Set (Fin m × Fin n × Fin p)) (G : RealTensor3 m n p) (Xk1 : RealTensor3 m q p)
    (Yk1 : RealTensor3 q n p) (Ck C : RealTensor3 m n p) :
    pamCSubObj v α₁ α₂ ρ₃ Ω G Xk1 Yk1 Ck C =
      vtctfTVObj v α₁ α₂ Ω G Xk1 Yk1 C + (((ρ₃ / 2 : ℝ) * tensor3FrobSq (C - Ck)) : EReal) := rfl

private lemma continuous_entry {a b c : ℕ} (i : Fin a) (j : Fin b) (k : Fin c) :
    Continuous (fun Z : RealTensor3 a b c ↦ Z i j k) :=
  (continuous_apply k).comp ((continuous_apply j).comp (continuous_apply i))

private lemma continuous_sum {α : Type*} [TopologicalSpace α] {ι : Type*} (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `tensor3FrobSq`. -/
theorem continuous_tensor3FrobSq {a b c : ℕ} :
    Continuous (fun Z : RealTensor3 a b c ↦ tensor3FrobSq Z) := by
  simp only [tensor3FrobSq_def]
  exact continuous_sum _ _ fun i _ ↦ continuous_sum _ _ fun j _ ↦
    continuous_sum _ _ fun k _ ↦ (continuous_entry i j k).pow 2

private lemma continuous_tensor3L1Norm {a b c : ℕ} :
    Continuous (fun Z : RealTensor3 a b c ↦ tensor3L1Norm Z) := by
  simp only [tensor3L1Norm_def]
  exact continuous_sum _ _ fun i _ ↦ continuous_sum _ _ fun j _ ↦
    continuous_sum _ _ fun k _ ↦ (continuous_entry i j k).abs

/-- Continuity of left variable T-product. -/
theorem continuous_varTProd_left {v m q n p : ℕ} (Y : RealTensor3 q n p) :
    Continuous (fun X : RealTensor3 m q p ↦ varTProd v X Y) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  simp only [varTProd_apply, varVecProd_apply]
  refine continuous_sum _ _ fun l _ ↦ continuous_sum _ _ fun s _ ↦
    continuous_sum _ _ fun t _ ↦ ?_
  split_ifs; exacts [(continuous_entry i l s).mul continuous_const, continuous_const]

/-- Continuity of right variable T-product. -/
theorem continuous_varTProd_right {v m q n p : ℕ} (X : RealTensor3 m q p) :
    Continuous (fun Y : RealTensor3 q n p ↦ varTProd v X Y) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  simp only [varTProd_apply, varVecProd_apply]
  refine continuous_sum _ _ fun l _ ↦ continuous_sum _ _ fun s _ ↦
    continuous_sum _ _ fun t _ ↦ ?_
  split_ifs; exacts [continuous_const.mul (continuous_entry l j t), continuous_const]

private lemma isCompact_frobBall {a b c : ℕ} (Z₀ : RealTensor3 a b c) (R : ℝ) :
    IsCompact {Z : RealTensor3 a b c | tensor3FrobSq (Z - Z₀) ≤ R} := by
  let r := Real.sqrt R
  let B' : Set (RealTensor3 a b c) := Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦
    Set.pi Set.univ fun k ↦ Set.Icc (Z₀ i j k - r) (Z₀ i j k + r)
  have hB : IsCompact B' :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hB.of_isClosed_subset
    (isClosed_le (continuous_tensor3FrobSq.comp (continuous_id.sub continuous_const))
      continuous_const) fun Z hZ i _ j _ k _ ↦ ?_
  simp only [Set.mem_ofPred_eq, tensor3FrobSq_def, Pi.sub_apply] at hZ
  have hsq : (Z i j k - Z₀ i j k) ^ 2 ≤ R :=
    (Finset.single_le_sum (f := fun t : Fin c ↦ (Z i j t - Z₀ i j t) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
    ((Finset.single_le_sum (f := fun s : Fin b ↦ ∑ t : Fin c, (Z i s t - Z₀ i s t) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    ((Finset.single_le_sum
      (f := fun a' : Fin a ↦ ∑ s : Fin b, ∑ t : Fin c, (Z a' s t - Z₀ a' s t) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)).trans hZ))
  have habs := abs_le.mp (Real.abs_le_sqrt hsq)
  exact ⟨by linarith, by linarith⟩

private lemma isClosed_isTCTFFeasible {m n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) : IsClosed {C : RealTensor3 m n p | IsTCTFFeasible Ω G C} := by
  have heq : {C : RealTensor3 m n p | IsTCTFFeasible Ω G C} =
      ⋂ (idx : Fin m × Fin n × Fin p) (_ : idx ∈ Ω),
        {C : RealTensor3 m n p | C idx.1 idx.2.1 idx.2.2 = G idx.1 idx.2.1 idx.2.2} := by
    ext C; simp [isTCTFFeasible_iff]
  rw [heq]; exact isClosed_iInter fun idx ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_entry idx.1 idx.2.1 idx.2.2) continuous_const

private lemma convex_isTCTFFeasible {m n p : ℕ} (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) : Convex ℝ {C : RealTensor3 m n p | IsTCTFFeasible Ω G C} := by
  intro C₁ h₁ C₂ h₂ a b _ _ hab i j k hk
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h₁ i j k hk, h₂ i j k hk]; calc a * G i j k + b * G i j k = (a + b) * G i j k := by ring
    _ = G i j k := by rw [hab, one_mul]

/-- Midpoint identity for squared Frobenius distance. -/
theorem frobSq_sub_midpoint {a b c : ℕ} (U V Z₀ : RealTensor3 a b c) :
    tensor3FrobSq (((1 / 2 : ℝ) • U + (1 / 2 : ℝ) • V) - Z₀) =
      (1 / 2 : ℝ) * tensor3FrobSq (U - Z₀) + (1 / 2 : ℝ) * tensor3FrobSq (V - Z₀) -
        (1 / 4 : ℝ) * tensor3FrobSq (U - V) := by
  rw [affine_sub_tensor (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1),
    tensor3FrobSq_convex_comb (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)]
  have hsub : (U - Z₀) - (V - Z₀) = U - V := by abel
  rw [hsub]; ring

private lemma existsUnique_isMin_of_strongConvex_compact {a b c : ℕ}
    (f : RealTensor3 a b c → ℝ) (S : Set (RealTensor3 a b c)) (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (Z_init Z₀ : RealTensor3 a b c) (hZ_init : Z_init ∈ S)
    (hcont : Continuous f) {ρ : ℝ} (m₀ : ℝ) (hρ : 0 < ρ)
    (hcoercive : ∀ Z, m₀ + (ρ / 2 : ℝ) * tensor3FrobSq (Z - Z₀) ≤ f Z)
    (hstrong : ∀ U ∈ S, ∀ V ∈ S, f ((1 / 2 : ℝ) • U + (1 / 2 : ℝ) • V) ≤
      (1 / 2 : ℝ) * f U + (1 / 2 : ℝ) * f V - (ρ / 8 : ℝ) * tensor3FrobSq (U - V)) :
    ∃! Zstar, Zstar ∈ S ∧ ∀ Z ∈ S, f Zstar ≤ f Z := by
  let R : ℝ := (2 / ρ) * (f Z_init - m₀)
  let K : Set (RealTensor3 a b c) := {Z | tensor3FrobSq (Z - Z₀) ≤ R} ∩ S
  have hZinit_K : Z_init ∈ K := ⟨by
    have h0 := hcoercive Z_init; dsimp [R]
    calc tensor3FrobSq (Z_init - Z₀)
        = (2 / ρ) * ((ρ / 2) * tensor3FrobSq (Z_init - Z₀)) := by field_simp [hρ.ne']
      _ ≤ (2 / ρ) * (f Z_init - m₀) := mul_le_mul_of_nonneg_left (by linarith) (by positivity),
    hZ_init⟩
  rcases ((isCompact_frobBall Z₀ R).inter_right hS_closed).exists_isMinOn ⟨Z_init, hZinit_K⟩
    hcont.continuousOn with ⟨Zstar, hZstar_K, hmin⟩
  have hle_Zstar (Z : RealTensor3 a b c) (hZS : Z ∈ S) : f Zstar ≤ f Z := by
    by_cases hZK : Z ∈ K
    · exact hmin hZK
    · have hgt : R < tensor3FrobSq (Z - Z₀) := by
        by_contra hle; push Not at hle; exact hZK ⟨hle, hZS⟩
      have hc := hcoercive Z
      have hmul : f Z_init - m₀ < (ρ / 2) * tensor3FrobSq (Z - Z₀) := by
        calc f Z_init - m₀ = (ρ / 2) * R := by dsimp [R]; field_simp [hρ.ne']
          _ < (ρ / 2) * tensor3FrobSq (Z - Z₀) := by nlinarith
      exact (hmin hZinit_K).trans (by linarith)
  refine ⟨Zstar, ⟨hZstar_K.2, hle_Zstar⟩, fun Z' ⟨hZ'S, hZ'min⟩ ↦ ?_⟩
  have hle1 := hle_Zstar ((1 / 2 : ℝ) • Zstar + (1 / 2 : ℝ) • Z')
    (hS_conv hZstar_K.2 hZ'S (by norm_num) (by norm_num) (by norm_num))
  have heq : f Z' = f Zstar := le_antisymm (hZ'min Zstar hZstar_K.2) (hle_Zstar Z' hZ'S)
  have hs := hstrong Zstar hZstar_K.2 Z' hZ'S
  have hsq : tensor3FrobSq (Zstar - Z') = 0 :=
    le_antisymm (by nlinarith) (tensor3FrobSq_nonneg _)
  exact (sub_eq_zero.mp ((tensor3FrobSq_eq_zero_iff (Zstar - Z')).mp hsq)).symm

private lemma existsUnique_isMin_univ {a b c : ℕ}
    (g : RealTensor3 a b c → ℝ) (Z₀ : RealTensor3 a b c) (hg_cont : Continuous g)
    {ρ : ℝ} (m₀ : ℝ) (hρ : 0 < ρ) (hg_lb : ∀ Z, m₀ ≤ g Z)
    (hg_conv : ConvexOn ℝ Set.univ g) :
    ∃! Zstar : RealTensor3 a b c, ∀ Z : RealTensor3 a b c,
      g Zstar + (ρ / 2 : ℝ) * tensor3FrobSq (Zstar - Z₀) ≤
        g Z + (ρ / 2 : ℝ) * tensor3FrobSq (Z - Z₀) := by
  let f : RealTensor3 a b c → ℝ := fun Z ↦ g Z + (ρ / 2 : ℝ) * tensor3FrobSq (Z - Z₀)
  rcases existsUnique_isMin_of_strongConvex_compact f Set.univ isClosed_univ convex_univ Z₀ Z₀
    (Set.mem_univ Z₀) (hg_cont.add (continuous_const.mul
      (continuous_tensor3FrobSq.comp (continuous_id.sub continuous_const)))) m₀ hρ
    (fun Z ↦ by dsimp [f]; linarith [hg_lb Z])
    (fun U _ V _ ↦ by
      have hc := hg_conv.2 (Set.mem_univ U) (Set.mem_univ V) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simp only [smul_eq_mul] at hc; dsimp [f]; rw [frobSq_sub_midpoint]; linarith) with
    ⟨Zstar, ⟨_, hmin⟩, huniq⟩
  exact ⟨Zstar, fun Z ↦ hmin Z (Set.mem_univ Z),
    fun Z hZ ↦ huniq Z ⟨Set.mem_univ Z, fun W _ ↦ hZ W⟩⟩

/-- Unique minimizer for strongly convex coercive extended-real feasible objectives. -/
theorem existsUnique_isMin_ereal_feasible {m n p : ℕ}
    (Ω : Set (Fin m × Fin n × Fin p)) (G Z₀ : RealTensor3 m n p)
    (f : RealTensor3 m n p → ℝ) (F : RealTensor3 m n p → EReal)
    (hF_eq : ∀ C, F C = (f C : EReal) + obsIndicator Ω G C)
    (hcont : Continuous f) {ρ : ℝ} (hρ : 0 < ρ)
    (hcoercive : ∀ C, 0 + (ρ / 2 : ℝ) * tensor3FrobSq (C - Z₀) ≤ f C)
    (hstrong : ∀ U V : RealTensor3 m n p, f ((1 / 2 : ℝ) • U + (1 / 2 : ℝ) • V) ≤
      (1 / 2 : ℝ) * f U + (1 / 2 : ℝ) * f V - (ρ / 8 : ℝ) * tensor3FrobSq (U - V)) :
    ∃! Cstar : RealTensor3 m n p, ∀ C : RealTensor3 m n p, F Cstar ≤ F C := by
  let S : Set (RealTensor3 m n p) := {C | IsTCTFFeasible Ω G C}
  rcases existsUnique_isMin_of_strongConvex_compact f S (isClosed_isTCTFFeasible Ω G)
    (convex_isTCTFFeasible Ω G) G Z₀ (isTCTFFeasible_self Ω G) hcont 0 hρ
    hcoercive (fun U _ V _ ↦ hstrong U V) with ⟨Cstar, ⟨hCstar_S, hmin⟩, huniq⟩
  have hcoe (C : RealTensor3 m n p) (hC : IsTCTFFeasible Ω G C) : F C = (f C : EReal) := by
    rw [hF_eq C, obsIndicator_eq_zero_of_isTCTFFeasible hC, add_zero]
  have htop (C : RealTensor3 m n p) (hC : ¬ IsTCTFFeasible Ω G C) : F C = ⊤ := by
    rw [hF_eq C, obsIndicator_eq_top_of_not_isTCTFFeasible hC, EReal.coe_add_top]
  refine ⟨Cstar, fun C ↦ ?_, fun C hCmin ↦ ?_⟩
  · by_cases hC : IsTCTFFeasible Ω G C
    · rw [hcoe Cstar hCstar_S, hcoe C hC, EReal.coe_le_coe_iff]; exact hmin C hC
    · rw [htop C hC]; exact le_top
  · have hG := hCmin G; rw [hcoe G (isTCTFFeasible_self Ω G)] at hG
    have hCS : IsTCTFFeasible Ω G C := by
      by_contra hn; rw [htop C hn] at hG; exact not_le_of_gt (EReal.coe_lt_top _) hG
    refine huniq C ⟨hCS, fun Z hZS ↦ ?_⟩
    have hle := hCmin Z; rw [hcoe C hCS, hcoe Z hZS, EReal.coe_le_coe_iff] at hle; exact hle

/-- Existence and uniqueness of the global minimizer of `pamXSubObj` for any `0 < ρ₁`. -/
theorem existsUnique_isMin_pamXSubObj {m q n p : ℕ} (v : ℕ) (α₁ α₂ : ℝ) {ρ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (Xk : RealTensor3 m q p) (Yk : RealTensor3 q n p)
    (Ck : RealTensor3 m n p) :
    ∃! Xstar : RealTensor3 m q p, ∀ X : RealTensor3 m q p,
      pamXSubObj v α₁ α₂ ρ₁ Xk Yk Ck Xstar ≤ pamXSubObj v α₁ α₂ ρ₁ Xk Yk Ck X := by
  let m₀ : ℝ := α₁ * tensor3L1Norm (varTProd v (diffTensorLeft m p) Ck) +
    α₂ * tensor3L1Norm (varTProd v Ck (diffTensorRight n p))
  refine existsUnique_isMin_univ (fun X ↦ vtctfTVSmooth v α₁ α₂ X Yk Ck) Xk ?_ m₀ hρ₁
    (fun X ↦ by
      simp only [vtctfTVSmooth_def]
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
        (tensor3FrobSq_nonneg (varTProd v X Yk - Ck))])
    (convexOn_vtctfTVSmooth_X v α₁ α₂ Yk Ck)
  simp only [vtctfTVSmooth_def]
  exact ((continuous_const.mul (continuous_tensor3FrobSq.comp
    ((continuous_varTProd_left Yk).sub continuous_const))).add continuous_const).add
    continuous_const

/-- Existence and uniqueness of the global minimizer of `pamYSubObj` for any `0 < ρ₂`. -/
theorem existsUnique_isMin_pamYSubObj {m q n p : ℕ} (v : ℕ) (α₁ α₂ : ℝ) {ρ₂ : ℝ}
    (hρ₂ : 0 < ρ₂) (Xk1 : RealTensor3 m q p) (Yk : RealTensor3 q n p)
    (Ck : RealTensor3 m n p) :
    ∃! Ystar : RealTensor3 q n p, ∀ Y : RealTensor3 q n p,
      pamYSubObj v α₁ α₂ ρ₂ Xk1 Yk Ck Ystar ≤ pamYSubObj v α₁ α₂ ρ₂ Xk1 Yk Ck Y := by
  let m₀ : ℝ := α₁ * tensor3L1Norm (varTProd v (diffTensorLeft m p) Ck) +
    α₂ * tensor3L1Norm (varTProd v Ck (diffTensorRight n p))
  refine existsUnique_isMin_univ (fun Y ↦ vtctfTVSmooth v α₁ α₂ Xk1 Y Ck) Yk ?_ m₀ hρ₂
    (fun Y ↦ by
      simp only [vtctfTVSmooth_def]
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
        (tensor3FrobSq_nonneg (varTProd v Xk1 Y - Ck))])
    (convexOn_vtctfTVSmooth_Y v α₁ α₂ Xk1 Ck)
  simp only [vtctfTVSmooth_def]
  exact ((continuous_const.mul (continuous_tensor3FrobSq.comp
    ((continuous_varTProd_right Xk1).sub continuous_const))).add continuous_const).add
    continuous_const

/-- Existence and uniqueness of the global minimizer of `pamCSubObj` for `0 ≤ α₁`, `0 ≤ α₂`,
and `0 < ρ₃`. -/
theorem existsUnique_isMin_pamCSubObj {m q n p : ℕ} (v : ℕ) {α₁ α₂ ρ₃ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hρ₃ : 0 < ρ₃) (Ω : Set (Fin m × Fin n × Fin p))
    (G : RealTensor3 m n p) (Xk1 : RealTensor3 m q p) (Yk1 : RealTensor3 q n p)
    (Ck : RealTensor3 m n p) :
    ∃! Cstar : RealTensor3 m n p,
      ∀ C : RealTensor3 m n p, pamCSubObj v α₁ α₂ ρ₃ Ω G Xk1 Yk1 Ck Cstar ≤
        pamCSubObj v α₁ α₂ ρ₃ Ω G Xk1 Yk1 Ck C := by
  let f : RealTensor3 m n p → ℝ := fun C ↦
    vtctfTVSmooth v α₁ α₂ Xk1 Yk1 C + (ρ₃ / 2 : ℝ) * tensor3FrobSq (C - Ck)
  refine existsUnique_isMin_ereal_feasible Ω G Ck f (pamCSubObj v α₁ α₂ ρ₃ Ω G Xk1 Yk1 Ck)
    (fun C ↦ by
      rw [pamCSubObj_def, vtctfTVObj_def, ← EReal.coe_mul, add_assoc,
        add_comm (obsIndicator Ω G C), ← add_assoc, ← EReal.coe_add]) ?_ hρ₃ ?_ ?_
  · simp only [f, vtctfTVSmooth_def]
    refine (((continuous_const.mul (continuous_tensor3FrobSq.comp
      (continuous_const.sub continuous_id))).add
      (continuous_const.mul (continuous_tensor3L1Norm.comp
        (continuous_varTProd_right (diffTensorLeft m p))))).add
      (continuous_const.mul (continuous_tensor3L1Norm.comp
        (continuous_varTProd_left (diffTensorRight n p))))).add
      (continuous_const.mul (continuous_tensor3FrobSq.comp (continuous_id.sub continuous_const)))
  · intro C; have hnn := vtctfTVSmooth_nonneg v hα₁ hα₂ Xk1 Yk1 C; dsimp [f]; linarith
  · intro U V
    have hconv := (convexOn_vtctfTVSmooth_C v hα₁ hα₂ Xk1 Yk1).2 (Set.mem_univ U) (Set.mem_univ V)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    dsimp [f] at hconv ⊢; rw [frobSq_sub_midpoint]; linarith

end PAMSubproblems


end Papers.arxiv_2305_07837
