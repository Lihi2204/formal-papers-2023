module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Hamadi, K. Jbilou, A. Ratnani, "A
   model reduction method for large-scale linear multidimensional dynamical systems",
   arXiv:2305.09361, https://arxiv.org/abs/2305.09361. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09361/README.md.
-/

public import Papers.arxiv_2305_09361.GlobalKrylov

/-!
# Extended Tensor Global Arnoldi Process

This module formalizes Section 2.1.2 (`\label{tenextkrysub}`, Algorithm 2 `\label{tenextgloalgo}`,
and Proposition 2.5 `\label{Tm_ext}`) of Hamadi, Jbilou, and Ratnani, *A model reduction method for
large-scale linear multidimensional dynamical systems* (`arXiv:2305.09361`), inside
`namespace Papers.arxiv_2305_09361`:

1. **Extended Tensor Krylov Subspace**: `tensorExtKrylovSubspace`,
   spanning set characterization `tensorExtKrylovSubspace_eq_span`, and dimension upper bound
   `finrank_tensorExtKrylovSubspace_le`.
2. **2-Block Global QR and TEGA Recursion** (Algorithm 2 `\label{tenextgloalgo}`): constructive
   2-block global QR (`globalQR2Q`, `globalQR2R`), MGS block sweep (`tegaMGSRes`, `tegaMGSCoeff`),
   paired basis blocks `tegaPair`, `tegaOmega`, `tegaHBlock`, `tegaHSubBlock`, `tegaBasis`,
   Hessenberg matrix `tegaHBar`, and projected matrices `tegaTBar`, `tegaT`, `tegaTSubBlock`.
3. **Orthonormality and Extended Arnoldi Decomposition** (`orthcond`, `tega_decomp`, repairing the
   stray `E_m^T` on line 583): `tegaPair_diamond`, `tegaBasis_diamond_self`, and `tega_decomp`.
4. **Proposition 2.5 & Concrete Witness**: exact formulas for the odd/even
   columns of `T̄_m` from `H̄_m` and `ω` (`tegaTBar_even_col`, `tegaTBar_first_odd_col`,
   `tegaTBar_odd_col_succ`) without extra `A`-products, plus a 6-dimensional coupled witness
   `tega_witness`.

## Source correspondence

Corresponds to `ML_MOR_arxiv_ver.tex`, Section 2.1.2:
* Equation (`tenextkrysub`): `tensorExtKrylovSubspace`, `tensorExtKrylovSubspace_eq_span`.
* Algorithm 2 & Equation (`orthcond`): `globalQR2Q`, `globalQR2R`,
  `tegaPair`, `tegaOmega`, `tegaHBlock`, `tegaHSubBlock`, `tegaBasis`, `tegaHBar`,
  `tegaPair_diamond`, `tegaBasis_diamond_self`.
* Equations (581–587): `tegaTBar`, `tegaT`, `tegaTSubBlock`, `tegaE`, `tega_decomp`.
* Proposition 2.5: `tegaTBar_even_col`, `tegaTBar_first_odd_col`,
  `tegaTBar_odd_col_succ`.

## Formalization Notes

* Line 583 prints `𝒜 * 𝒱̃_{2m} = 𝒱̃_{2(m+1)} * (T̄_m E_m^T ⊛ ℐ_K)` with a stray `E_m^T` factor
  (dimensionally incompatible with `T̄_m ∈ ℝ^{2(m+1) × 2m}`); the true decomposition is
  `𝒜 * 𝒱̃_{2m} = 𝒱̃_{2(m+1)} * (T̄_m ⊛ ℐ_K)` (`tega_decomp`).
* Proposition 2.5 (lines 591–598) prints `h_{:,m}` and `t_{:,m}` for `h_{:,2m}` and `t_{:,2m}`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09361

open scoped Matrix Matrix.Norms.Frobenius

private lemma tensor4Inner_add_left {J₁ J₂ K₁ K₂ : ℕ}
    (X Y Z : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tensor4Inner (X + Y) Z = tensor4Inner X Z + tensor4Inner Y Z := by
  rw [← inner_tensor4EuclideanEquiv, map_add, inner_add_left,
    inner_tensor4EuclideanEquiv, inner_tensor4EuclideanEquiv]

private lemma tensor4Inner_add_right {J₁ J₂ K₁ K₂ : ℕ}
    (X Y Z : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tensor4Inner X (Y + Z) = tensor4Inner X Y + tensor4Inner X Z := by
  rw [← inner_tensor4EuclideanEquiv, map_add, inner_add_right,
    inner_tensor4EuclideanEquiv, inner_tensor4EuclideanEquiv]

private lemma tensor4Inner_sub_right {J₁ J₂ K₁ K₂ : ℕ}
    (X Y Z : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tensor4Inner X (Y - Z) = tensor4Inner X Y - tensor4Inner X Z := by
  rw [← inner_tensor4EuclideanEquiv, map_sub, inner_sub_right,
    inner_tensor4EuclideanEquiv, inner_tensor4EuclideanEquiv]

private lemma tensor4Inner_smul_left {J₁ J₂ K₁ K₂ : ℕ}
    (c : ℝ) (X Y : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tensor4Inner (c • X) Y = c * tensor4Inner X Y := by
  rw [← inner_tensor4EuclideanEquiv, map_smul, inner_smul_left, conj_trivial,
    inner_tensor4EuclideanEquiv]

private lemma tensor4Inner_smul_right {J₁ J₂ K₁ K₂ : ℕ}
    (c : ℝ) (X Y : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tensor4Inner X (c • Y) = c * tensor4Inner X Y := by
  rw [← inner_tensor4EuclideanEquiv, map_smul, inner_smul_right, inner_tensor4EuclideanEquiv]

private lemma tensor4Inner_sum_right {ι : Type*} (s : Finset ι) {J₁ J₂ K₁ K₂ : ℕ}
    (X : Tensor4 J₁ J₂ K₁ K₂ ℝ) (f : ι → Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tensor4Inner X (∑ i ∈ s, f i) = ∑ i ∈ s, tensor4Inner X (f i) := by
  rw [← inner_tensor4EuclideanEquiv, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_tensor4EuclideanEquiv]

/-- The $m$-th extended tensor Krylov subspace `𝒦_m^e(𝒜, 𝒱) = 𝒦_m(𝒜, 𝒱) + 𝒦_m(𝒜⁻¹, 𝒜⁻¹ * 𝒱)`. -/
noncomputable def tensorExtKrylovSubspace {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (V : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Submodule ℝ (Tensor4 J₁ J₂ K₁ K₂ ℝ) :=
  tensorKrylovSubspace A V m ⊔ tensorKrylovSubspace A⁻¹ (A⁻¹ * V) m

theorem tensorExtKrylovSubspace_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (V : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    tensorExtKrylovSubspace A V m =
      tensorKrylovSubspace A V m ⊔ tensorKrylovSubspace A⁻¹ (A⁻¹ * V) m := rfl

theorem tensorExtKrylovSubspace_eq_span {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (V : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    tensorExtKrylovSubspace A V m = Submodule.span ℝ
      (((fun r : ℕ ↦ A ^ r * V) '' Set.Iio m) ∪
        ((fun r : ℕ ↦ A⁻¹ ^ (r + 1) * V) '' Set.Iio m)) := by
  rw [tensorExtKrylovSubspace_def, tensorKrylovSubspace_def, tensorKrylovSubspace_def,
    ← Submodule.span_union]
  congr 2
  ext x
  simp only [Set.mem_image, Set.mem_Iio]
  constructor
  · rintro ⟨r, hr, hrx⟩
    refine ⟨r, hr, ?_⟩
    rwa [pow_succ, Matrix.mul_assoc]
  · rintro ⟨r, hr, hrx⟩
    refine ⟨r, hr, ?_⟩
    rwa [← Matrix.mul_assoc, ← pow_succ]

theorem finrank_tensorExtKrylovSubspace_le {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (V : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Module.finrank ℝ (tensorExtKrylovSubspace A V m) ≤ 2 * m := by
  have h1 : Module.finrank ℝ (tensorKrylovSubspace A V m) ≤ m := by
    rw [tensorKrylovSubspace_def]
    have hset : ((fun r : ℕ ↦ A ^ r * V) '' Set.Iio m) =
        Set.range (fun r : Fin m ↦ A ^ (r : ℕ) * V) := by
      ext x; simp [Fin.exists_iff]
    rw [hset]
    exact (finrank_range_le_card _).trans_eq (Fintype.card_fin m)
  have h2 : Module.finrank ℝ (tensorKrylovSubspace A⁻¹ (A⁻¹ * V) m) ≤ m := by
    rw [tensorKrylovSubspace_def]
    have hset : ((fun r : ℕ ↦ A⁻¹ ^ r * (A⁻¹ * V)) '' Set.Iio m) =
        Set.range (fun r : Fin m ↦ A⁻¹ ^ (r : ℕ) * (A⁻¹ * V)) := by
      ext x; simp [Fin.exists_iff]
    rw [hset]
    exact (finrank_range_le_card _).trans_eq (Fintype.card_fin m)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (tensorKrylovSubspace A V m) (tensorKrylovSubspace A⁻¹ (A⁻¹ * V) m)
  rw [tensorExtKrylovSubspace_def]
  omega

/-- Constructive 2-block global QR orthonormal factor `Q ∈ ℝ^{J₁ × J₂ × K₁ × 2 K₂}`
for `W = |W₀, W₁|₂`. -/
noncomputable def globalQR2Q {J₁ J₂ K₁ K₂ : ℕ} (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ :=
  let w0 := rowBlockSlice W 0
  let w1 := rowBlockSlice W 1
  let r00 := ‖w0‖
  let q0 := r00⁻¹ • w0
  let r01 := tensor4Inner q0 w1
  let res := w1 - r01 • q0
  let r11 := ‖res‖
  let q1 := r11⁻¹ • res
  rowBlock2 q0 q1

theorem globalQR2Q_def {J₁ J₂ K₁ K₂ : ℕ} (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    globalQR2Q W =
      let w0 := rowBlockSlice W 0
      let w1 := rowBlockSlice W 1
      let q0 := ‖w0‖⁻¹ • w0
      let res := w1 - tensor4Inner q0 w1 • q0
      rowBlock2 q0 (‖res‖⁻¹ • res) := rfl

/-- Constructive 2-block global QR upper-triangular factor `R ∈ ℝ^{2 × 2}`
for `W = |W₀, W₁|₂`. -/
noncomputable def globalQR2R {J₁ J₂ K₁ K₂ : ℕ} (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let w0 := rowBlockSlice W 0
  let w1 := rowBlockSlice W 1
  let r00 := ‖w0‖
  let q0 := r00⁻¹ • w0
  let r01 := tensor4Inner q0 w1
  let res := w1 - r01 • q0
  let r11 := ‖res‖
  ![![r00, r01], ![0, r11]]

theorem globalQR2R_def {J₁ J₂ K₁ K₂ : ℕ} (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    globalQR2R W =
      let w0 := rowBlockSlice W 0
      let w1 := rowBlockSlice W 1
      let q0 := ‖w0‖⁻¹ • w0
      let r01 := tensor4Inner q0 w1
      ![![‖w0‖, r01], ![0, ‖w1 - r01 • q0‖]] := rfl

theorem globalQR2R_one_zero {J₁ J₂ K₁ K₂ : ℕ} (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    globalQR2R W 1 0 = 0 := rfl

theorem globalQR2R_diag_nonneg {J₁ J₂ K₁ K₂ : ℕ} (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    0 ≤ globalQR2R W 0 0 ∧ 0 ≤ globalQR2R W 1 1 :=
  ⟨norm_nonneg _, norm_nonneg _⟩

theorem globalQR2R_diag_pos_of_linearIndependent {J₁ J₂ K₁ K₂ : ℕ}
    {W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ} (hli : LinearIndependent ℝ (rowBlockSlice W)) :
    0 < globalQR2R W 0 0 ∧ 0 < globalQR2R W 1 1 := by
  have hw0 : rowBlockSlice W 0 ≠ 0 := hli.ne_zero 0
  have hr00 : 0 < globalQR2R W 0 0 := norm_pos_iff.mpr hw0
  refine ⟨hr00, ?_⟩
  change 0 < ‖rowBlockSlice W 1 -
    tensor4Inner (‖rowBlockSlice W 0‖⁻¹ • rowBlockSlice W 0) (rowBlockSlice W 1) •
      (‖rowBlockSlice W 0‖⁻¹ • rowBlockSlice W 0)‖
  rw [norm_pos_iff]
  intro hzero
  have hsub : rowBlockSlice W 1 =
      tensor4Inner (‖rowBlockSlice W 0‖⁻¹ • rowBlockSlice W 0) (rowBlockSlice W 1) •
        (‖rowBlockSlice W 0‖⁻¹ • rowBlockSlice W 0) := sub_eq_zero.mp hzero
  have hdep := Fintype.linearIndependent_iff.mp hli
    ![-(tensor4Inner (‖rowBlockSlice W 0‖⁻¹ • rowBlockSlice W 0) (rowBlockSlice W 1) *
      ‖rowBlockSlice W 0‖⁻¹), 1]
  have hsum : ∑ i : Fin 2,
      ![-(tensor4Inner (‖rowBlockSlice W 0‖⁻¹ • rowBlockSlice W 0) (rowBlockSlice W 1) *
        ‖rowBlockSlice W 0‖⁻¹), 1] i • rowBlockSlice W i = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    conv_lhs => rhs; rw [hsub]
    rw [smul_smul, neg_smul, neg_add_cancel]
  have h1 := hdep hsum 1
  simp at h1

theorem globalQR2_diamond_self {J₁ J₂ K₁ K₂ : ℕ} {W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ}
    (hr0 : 0 < globalQR2R W 0 0) (hr1 : 0 < globalQR2R W 1 1) :
    diamondProd (globalQR2Q W) (globalQR2Q W) = 1 := by
  let w0 := rowBlockSlice W 0
  let w1 := rowBlockSlice W 1
  let r00 := ‖w0‖
  let q0 := r00⁻¹ • w0
  let r01 := tensor4Inner q0 w1
  let res := w1 - r01 • q0
  let r11 := ‖res‖
  let q1 := r11⁻¹ • res
  have hr00_ne : r00 ≠ 0 := hr0.ne'
  have hr11_ne : r11 ≠ 0 := hr1.ne'
  have hq00 : tensor4Inner q0 q0 = 1 := by
    change tensor4Inner (r00⁻¹ • w0) (r00⁻¹ • w0) = 1
    rw [tensor4Inner_smul_left, tensor4Inner_smul_right, tensor4Inner_self_eq_norm_sq]
    change r00⁻¹ * (r00⁻¹ * r00 ^ 2) = 1
    field_simp [hr00_ne]
  have hq0res : tensor4Inner q0 res = 0 := by
    change tensor4Inner q0 (w1 - r01 • q0) = 0
    rw [tensor4Inner_sub_right, tensor4Inner_smul_right, hq00, mul_one, sub_self]
  have hq01 : tensor4Inner q0 q1 = 0 := by
    change tensor4Inner q0 (r11⁻¹ • res) = 0
    rw [tensor4Inner_smul_right, hq0res, mul_zero]
  have hq10 : tensor4Inner q1 q0 = 0 := by
    rw [tensor4Inner_symm, hq01]
  have hq11 : tensor4Inner q1 q1 = 1 := by
    change tensor4Inner (r11⁻¹ • res) (r11⁻¹ • res) = 1
    rw [tensor4Inner_smul_left, tensor4Inner_smul_right, tensor4Inner_self_eq_norm_sq]
    change r11⁻¹ * (r11⁻¹ * r11 ^ 2) = 1
    field_simp [hr11_ne]
  ext i j
  rw [diamondProd_apply]
  change tensor4Inner (rowBlockSlice (rowBlock2 q0 q1) i) (rowBlockSlice (rowBlock2 q0 q1) j) =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    simp [rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one, hq00, hq01, hq10, hq11]

theorem globalQR2_mul {J₁ J₂ K₁ K₂ : ℕ} {W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ}
    (hr0 : 0 < globalQR2R W 0 0) (hr1 : 0 < globalQR2R W 1 1) :
    W = globalQR2Q W * circledast (globalQR2R W) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by
  let w0 := rowBlockSlice W 0
  let w1 := rowBlockSlice W 1
  let r00 := ‖w0‖
  let q0 := r00⁻¹ • w0
  let r01 := tensor4Inner q0 w1
  let res := w1 - r01 • q0
  let r11 := ‖res‖
  let q1 := r11⁻¹ • res
  have hr00_ne : r00 ≠ 0 := hr0.ne'
  have hr11_ne : r11 ≠ 0 := hr1.ne'
  have hw0 : r00 • q0 = w0 := smul_inv_smul₀ hr00_ne w0
  have hw1 : r01 • q0 + r11 • q1 = w1 := by
    have hres : r11 • q1 = res := smul_inv_smul₀ hr11_ne res
    rw [hres]
    change r01 • q0 + (w1 - r01 • q0) = w1
    abel
  let R : Matrix (Fin 2) (Fin 2) ℝ := ![![r00, r01], ![0, r11]]
  change W = rowBlockSeq ![q0, q1] * circledast R 1
  rw [rowBlockSeq_mul_circledast_one]
  conv_lhs => rw [← rowBlockSeq_rowBlockSlice W]
  congr 1
  ext s j k
  fin_cases s
  · have h0 := congr_fun (congr_fun hw0 j) k
    have hw0' : rowBlockSlice W 0 j k = W j (k.1, finProdFinEquiv (0, k.2)) := rfl
    rw [Matrix.sum_apply, Fin.sum_univ_two]
    change W j (k.1, finProdFinEquiv (0, k.2)) = r00 * q0 j k + 0 * q1 j k
    rw [zero_mul, add_zero]
    exact hw0'.symm.trans h0.symm
  · have h1 := congr_fun (congr_fun hw1 j) k
    have hw1' : rowBlockSlice W 1 j k = W j (k.1, finProdFinEquiv (1, k.2)) := rfl
    rw [Matrix.sum_apply, Fin.sum_univ_two]
    change W j (k.1, finProdFinEquiv (1, k.2)) = r01 * q0 j k + r11 * q1 j k
    exact hw1'.symm.trans h1.symm

/-- Sequential 2-block Modified Gram–Schmidt sweep of `W ∈ ℝ^{J₁ × J₂ × K₁ × 2 K₂}` against a
family of 2-block tensors `V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ`. -/
noncomputable def tegaMGSRes {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    Fin (j + 1) → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ :=
  Fin.induction W fun i R ↦ R - V i * circledast (diamondProd (V i) R) 1

/-- The `2 × 2` MGS projection coefficient `H_{i, j} = 𝒱_iᵀ ⋄ R_i` at step `i` of the
2-block sweep. -/
noncomputable def tegaMGSCoeff {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ)
    (i : Fin j) : Matrix (Fin 2) (Fin 2) ℝ :=
  diamondProd (V i) (tegaMGSRes V W i.castSucc)

theorem tegaMGSCoeff_def {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ)
    (i : Fin j) :
    tegaMGSCoeff V W i = diamondProd (V i) (tegaMGSRes V W i.castSucc) := rfl

/-- Final orthogonalized 2-block residual after sweeping `W` against `V 0, …, V (j - 1)`. -/
noncomputable def tegaMGSFinalRes {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ :=
  tegaMGSRes V W (Fin.last j)

theorem tegaMGSFinalRes_def {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    tegaMGSFinalRes V W = tegaMGSRes V W (Fin.last j) := rfl

theorem tegaMGSRes_zero {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    tegaMGSRes V W 0 = W := Fin.induction_zero _ _

theorem tegaMGSRes_succ {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (i : Fin j) :
    tegaMGSRes V W i.succ =
      tegaMGSRes V W i.castSucc - V i * circledast (tegaMGSCoeff V W i) 1 :=
  Fin.induction_succ _ _ i

private lemma tegaMGSRes_comp_castSucc {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin (j + 1) → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ)
    (k : Fin (j + 1)) :
    tegaMGSRes (V ∘ Fin.castSucc) W k = tegaMGSRes V W k.castSucc := by
  induction k using Fin.induction with
  | zero => simp [tegaMGSRes_zero]
  | succ i ih =>
    rw [tegaMGSRes_succ, tegaMGSCoeff, ih, ← Fin.succ_castSucc, tegaMGSRes_succ, tegaMGSCoeff]
    rfl

private lemma tegaMGSCoeff_castSucc {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin (j + 1) → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ)
    (i : Fin j) :
    tegaMGSCoeff V W i.castSucc = tegaMGSCoeff (V ∘ Fin.castSucc) W i := by
  rw [tegaMGSCoeff, ← tegaMGSRes_comp_castSucc, tegaMGSCoeff]
  rfl

private lemma tegaMGSFinalRes_succ {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin (j + 1) → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    tegaMGSFinalRes V W =
      tegaMGSFinalRes (V ∘ Fin.castSucc) W -
        V (Fin.last j) * circledast (tegaMGSCoeff V W (Fin.last j)) 1 := by
  rw [tegaMGSFinalRes, ← Fin.succ_last, tegaMGSRes_succ, ← tegaMGSRes_comp_castSucc,
    tegaMGSFinalRes]

private lemma eq_sum_tegaMGSCoeff_add_tegaMGSFinalRes {j J₁ J₂ K₁ K₂ : ℕ}
    (V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) :
    W = (∑ i : Fin j, V i * circledast (tegaMGSCoeff V W i) 1) + tegaMGSFinalRes V W := by
  induction j with
  | zero => simp [tegaMGSFinalRes, tegaMGSRes_zero]
  | succ j ih =>
    rw [Fin.sum_univ_castSucc, tegaMGSFinalRes_succ]
    simp only [tegaMGSCoeff_castSucc]
    have hprev := ih (V ∘ Fin.castSucc)
    dsimp only [Function.comp_apply] at hprev
    calc
      W = (∑ i : Fin j, V i.castSucc * circledast (tegaMGSCoeff (V ∘ Fin.castSucc) W i) 1) +
            tegaMGSFinalRes (V ∘ Fin.castSucc) W := hprev
      _ = (∑ i : Fin j, V i.castSucc * circledast (tegaMGSCoeff (V ∘ Fin.castSucc) W i) 1 +
            V (Fin.last j) * circledast (tegaMGSCoeff V W (Fin.last j)) 1) +
            (tegaMGSFinalRes (V ∘ Fin.castSucc) W -
              V (Fin.last j) * circledast (tegaMGSCoeff V W (Fin.last j)) 1) := by abel

private lemma tegaMGSCoeff_eq_diamondProd {j J₁ J₂ K₁ K₂ : ℕ}
    {V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ}
    (hV : Pairwise fun a b ↦ diamondProd (V a) (V b) = 0)
    (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (i : Fin j) :
    tegaMGSCoeff V W i = diamondProd (V i) W := by
  induction j with
  | zero => exact i.elim0
  | succ j ih =>
    have hV' : Pairwise fun a b : Fin j ↦
        diamondProd ((V ∘ Fin.castSucc) a) ((V ∘ Fin.castSucc) b) = 0 :=
      fun _ _ hab ↦ hV ((Fin.castSucc_injective j).ne hab)
    cases i using Fin.lastCases with
    | cast s =>
      rw [tegaMGSCoeff_castSucc, ih hV' s]
      rfl
    | last =>
      rw [tegaMGSCoeff, ← tegaMGSRes_comp_castSucc,
        show Fin.last j = (Fin.last j : Fin (j + 1)) from rfl]
      change diamondProd (V (Fin.last j)) (tegaMGSFinalRes (V ∘ Fin.castSucc) W) =
        diamondProd (V (Fin.last j)) W
      have hres : tegaMGSFinalRes (V ∘ Fin.castSucc) W =
          W - ∑ s : Fin j, V s.castSucc *
            circledast (tegaMGSCoeff (V ∘ Fin.castSucc) W s) 1 := by
        have hsum_eq := eq_sum_tegaMGSCoeff_add_tegaMGSFinalRes (V ∘ Fin.castSucc) W
        dsimp only [Function.comp_apply] at hsum_eq
        rw [eq_sub_iff_add_eq', ← hsum_eq]
      rw [hres, diamondProd_sub_right, diamondProd_sum_right]
      have h0 : ∑ s : Fin j, diamondProd (V (Fin.last j))
          (V s.castSucc * circledast (tegaMGSCoeff (V ∘ Fin.castSucc) W s) 1) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [diamondProd_mul_circledast, hV (Fin.castSucc_lt_last s).ne', Matrix.zero_mul]
      rw [h0, sub_zero]

private lemma diamondProd_tegaMGSFinalRes_eq_zero {j J₁ J₂ K₁ K₂ : ℕ}
    {V : Fin j → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ}
    (hV : ∀ a b : Fin j, diamondProd (V a) (V b) = if a = b then 1 else 0)
    (W : Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ) (i : Fin j) :
    diamondProd (V i) (tegaMGSFinalRes V W) = 0 := by
  have hres : tegaMGSFinalRes V W = W - ∑ s : Fin j, V s * circledast (tegaMGSCoeff V W s) 1 :=
    eq_sub_iff_add_eq'.mpr (eq_sum_tegaMGSCoeff_add_tegaMGSFinalRes V W).symm
  have hpair : Pairwise fun a b ↦ diamondProd (V a) (V b) = 0 := fun a b hab ↦ by
    simp [hV a b, hab]
  rw [hres, diamondProd_sub_right, diamondProd_sum_right]
  have hsum : ∑ s : Fin j, diamondProd (V i) (V s * circledast (tegaMGSCoeff V W s) 1) =
      diamondProd (V i) W := by
    have heach : ∀ s : Fin j, diamondProd (V i) (V s * circledast (tegaMGSCoeff V W s) 1) =
        if s = i then diamondProd (V i) W else 0 := by
      intro s
      rw [diamondProd_mul_circledast, hV i s]
      by_cases his : s = i
      · subst his; simp [tegaMGSCoeff_eq_diamondProd hpair W s]
      · simp [Ne.symm his, his]
    simp [heach]
  rw [hsum, sub_self]

/-- The `j`-th 2-block basis tensor `𝒱_{j+1} ∈ ℝ^{J₁ × J₂ × K₁ × 2 K₂}` from the TEGA
process: `𝒱_1 = gQR(|ℬ, 𝒜⁻¹*ℬ|₂).Q` and `𝒱_{j+1}` orthonormalizes `|𝒜*𝒱_j¹, 𝒜⁻¹*𝒱_j²|₂`
against `𝒱_1, …, 𝒱_j`. -/
noncomputable def tegaPair {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    ℕ → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ
  | 0 => globalQR2Q (rowBlock2 B (A⁻¹ * B))
  | j + 1 =>
    let V : Fin (j + 1) → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ := fun s ↦ tegaPair A B s
    let W := rowBlock2 (A * rowBlockSlice (V (Fin.last j)) 0)
      (A⁻¹ * rowBlockSlice (V (Fin.last j)) 1)
    globalQR2Q (tegaMGSFinalRes V W)
termination_by j => j

/-- Initial `2 × 2` upper-triangular QR factor `ω = gQR(|ℬ, 𝒜⁻¹ * ℬ|₂).R` in TEGA. -/
noncomputable def tegaOmega {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  globalQR2R (rowBlock2 B (A⁻¹ * B))

theorem tegaOmega_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tegaOmega A B = globalQR2R (rowBlock2 B (A⁻¹ * B)) := rfl

/-- Work tensor `𝒲_{j+1} = |𝒜 * 𝒱_{j+1}^1, 𝒜⁻¹ * 𝒱_{j+1}^2|₂` at step `j` of TEGA. -/
noncomputable def tegaWork {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (j : ℕ) :
    Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ :=
  rowBlock2 (A * rowBlockSlice (tegaPair A B j) 0) (A⁻¹ * rowBlockSlice (tegaPair A B j) 1)

theorem tegaWork_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (j : ℕ) :
    tegaWork A B j =
      rowBlock2 (A * rowBlockSlice (tegaPair A B j) 0) (A⁻¹ * rowBlockSlice (tegaPair A B j) 1) :=
  rfl

/-- `2 × 2` Hessenberg block `H_{i, j}` (`i ≤ j`) from the MGS orthogonalization sweep in TEGA. -/
noncomputable def tegaHBlock {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (j : ℕ) (i : Fin (j + 1)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  tegaMGSCoeff (fun s : Fin (j + 1) ↦ tegaPair A B s) (tegaWork A B j) i

/-- Subdiagonal `2 × 2` upper-triangular block `H_{j+1, j}` from the 2-block QR step in TEGA. -/
noncomputable def tegaHSubBlock {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (j : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  globalQR2R (tegaMGSFinalRes (fun s : Fin (j + 1) ↦ tegaPair A B s) (tegaWork A B j))

theorem tegaHSubBlock_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (j : ℕ) :
    tegaHSubBlock A B j =
      globalQR2R (tegaMGSFinalRes (fun s : Fin (j + 1) ↦ tegaPair A B s) (tegaWork A B j)) :=
  rfl

/-- Stacked extended tensor basis `𝒱̃_{2m} = |𝒱_1, …, 𝒱_m|₂ ∈ ℝ^{J₁ × J₂ × K₁ × 2 m K₂}`
produced by the TEGA process. -/
noncomputable def tegaBasis {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Tensor4 J₁ J₂ K₁ (2 * m * K₂) ℝ :=
  rowBlockSeq (fun idx : Fin (2 * m) ↦
    rowBlockSlice (tegaPair A B (idx.1 / 2)) ⟨idx.1 % 2, Nat.mod_lt _ two_pos⟩)

theorem tegaBasis_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    tegaBasis A B m = rowBlockSeq (fun idx : Fin (2 * m) ↦
      rowBlockSlice (tegaPair A B (idx.1 / 2)) ⟨idx.1 % 2, Nat.mod_lt _ two_pos⟩) := rfl

@[simp]
theorem rowBlockSlice_tegaBasis {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) (i : Fin (2 * m)) :
    rowBlockSlice (tegaBasis A B m) i =
      rowBlockSlice (tegaPair A B (i.1 / 2)) ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ := by
  simp [tegaBasis_def]

/-- Rectangular `2(m + 1) × 2m` block upper-Hessenberg matrix `H̄_m` generated by TEGA. -/
noncomputable def tegaHBar {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * m)) ℝ :=
  Matrix.of fun i c ↦
    let p := i.1 / 2
    let a : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩
    let q := c.1 / 2
    let b : Fin 2 := ⟨c.1 % 2, Nat.mod_lt _ two_pos⟩
    if hp : p ≤ q then tegaHBlock A B q ⟨p, Nat.lt_succ_of_le hp⟩ a b
    else if p = q + 1 then tegaHSubBlock A B q a b
    else 0

theorem tegaHBar_apply {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (i : Fin (2 * (m + 1))) (c : Fin (2 * m)) :
    tegaHBar A B m i c =
      let p := i.1 / 2
      let a : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩
      let q := c.1 / 2
      let b : Fin 2 := ⟨c.1 % 2, Nat.mod_lt _ two_pos⟩
      if hp : p ≤ q then tegaHBlock A B q ⟨p, Nat.lt_succ_of_le hp⟩ a b
      else if p = q + 1 then tegaHSubBlock A B q a b
      else 0 := rfl

/-- Extended Hessenberg matrix `T̄_m = 𝒱̃_{2(m+1)}ᵀ ⋄ (𝒜 * 𝒱̃_{2m}) ∈ ℝ^{2(m+1) × 2m}`. -/
noncomputable def tegaTBar {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * m)) ℝ :=
  diamondProd (tegaBasis A B (m + 1)) (A * tegaBasis A B m)

theorem tegaTBar_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    tegaTBar A B m = diamondProd (tegaBasis A B (m + 1)) (A * tegaBasis A B m) := rfl

/-- Square restriction `T_m = 𝒱̃_{2m}ᵀ ⋄ (𝒜 * 𝒱̃_{2m}) ∈ ℝ^{2m × 2m}`. -/
noncomputable def tegaT {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  diamondProd (tegaBasis A B m) (A * tegaBasis A B m)

theorem tegaT_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    tegaT A B m = diamondProd (tegaBasis A B m) (A * tegaBasis A B m) := rfl

/-- Last `2 × 2` subdiagonal block `T_{m+1, m} = 𝒱_{m+1}ᵀ ⋄ (𝒜 * 𝒱_m)` of `T̄_m`. -/
noncomputable def tegaTSubBlock {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  diamondProd (tegaPair A B m) (A * tegaPair A B (m - 1))

theorem tegaTSubBlock_def {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ) :
    tegaTSubBlock A B m = diamondProd (tegaPair A B m) (A * tegaPair A B (m - 1)) := rfl

/-- Last `2m × 2` block column `E_m` of `I_{2m}`. -/
def tegaE (m : ℕ) : Matrix (Fin (2 * m)) (Fin 2) ℝ :=
  Matrix.of fun i c ↦ if i.1 = 2 * (m - 1) + c.1 then 1 else 0

@[simp]
theorem tegaE_apply (m : ℕ) (i : Fin (2 * m)) (c : Fin 2) :
    tegaE m i c = if i.1 = 2 * (m - 1) + c.1 then 1 else 0 := rfl

theorem tegaPair_zero_eq {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tegaPair A B 0 = globalQR2Q (rowBlock2 B (A⁻¹ * B)) := by
  rw [tegaPair]

theorem tegaPair_succ_eq {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (j : ℕ) :
    tegaPair A B (j + 1) =
      globalQR2Q (tegaMGSFinalRes (fun s : Fin (j + 1) ↦ tegaPair A B s) (tegaWork A B j)) := by
  rw [tegaPair]
  rfl

/-- Under non-breakdown of the `2`-block global QR steps, the TEGA basis tensors
`𝒱_1, …, 𝒱_{m+1}` satisfy `𝒱_iᵀ ⋄ 𝒱_j = δ_{ij} I_2`. -/
theorem tegaPair_diamond {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1) :
    ∀ a b : ℕ, a ≤ m → b ≤ m →
      diamondProd (tegaPair A B a) (tegaPair A B b) = if a = b then 1 else 0 := by
  suffices h : ∀ k : ℕ, k ≤ m →
      ∀ a b : ℕ, a ≤ k → b ≤ k →
        diamondProd (tegaPair A B a) (tegaPair A B b) = if a = b then 1 else 0 from
    h m le_rfl
  intro k hk
  induction k with
  | zero =>
    intro a b ha hb
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero ha
    obtain rfl : b = 0 := Nat.eq_zero_of_le_zero hb
    simp only [↓reduceIte, tegaPair_zero_eq]
    exact globalQR2_diamond_self hω.1 hω.2
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    let V : Fin (k + 1) → Tensor4 J₁ J₂ K₁ (2 * K₂) ℝ := fun s ↦ tegaPair A B s
    have hV : ∀ s t : Fin (k + 1), diamondProd (V s) (V t) = if s = t then 1 else 0 := by
      intro s t
      have hst := ih' s t (Nat.lt_succ_iff.mp s.isLt) (Nat.lt_succ_iff.mp t.isLt)
      simpa [V, Fin.ext_iff] using hst
    let W := tegaWork A B k
    have horth_res : ∀ s : Fin (k + 1),
        diamondProd (V s) (tegaMGSFinalRes V W) = 0 :=
      diamondProd_tegaMGSFinalRes_eq_zero hV W
    have hHk := hh k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
    have hRdet : IsUnit (tegaHSubBlock A B k).det := by
      have h10 : tegaHSubBlock A B k 1 0 = 0 := rfl
      have hdet : (tegaHSubBlock A B k).det =
          tegaHSubBlock A B k 0 0 * tegaHSubBlock A B k 1 1 := by
        rw [Matrix.det_fin_two, h10, mul_zero, sub_zero]
      rw [hdet]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hHk.1.ne' hHk.2.ne')
    have hq_res : ∀ s : Fin (k + 1),
        diamondProd (V s) (tegaPair A B (k + 1)) = 0 := by
      intro s
      have hmul := globalQR2_mul hHk.1 hHk.2
      have hpair_eq : globalQR2Q (tegaMGSFinalRes V W) = tegaPair A B (k + 1) := by
        dsimp only [V, W]; exact (tegaPair_succ_eq A B k).symm
      change tegaMGSFinalRes V W =
        globalQR2Q (tegaMGSFinalRes V W) * circledast (tegaHSubBlock A B k) 1 at hmul
      rw [hpair_eq] at hmul
      have h0 : diamondProd (V s) (tegaMGSFinalRes V W) = 0 := horth_res s
      rw [hmul, diamondProd_mul_circledast] at h0
      have hmul_inv := congrArg (· * (tegaHSubBlock A B k)⁻¹) h0
      simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRdet] using hmul_inv
    intro a b ha hb
    rcases Nat.eq_or_lt_of_le ha with rfl | ha' <;> rcases Nat.eq_or_lt_of_le hb with rfl | hb'
    · simp only [↓reduceIte, tegaPair_succ_eq]
      exact globalQR2_diamond_self hHk.1 hHk.2
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.ne_of_gt hb' h)), ← diamondProd_transpose,
        hq_res ⟨b, hb'⟩, Matrix.transpose_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.ne_of_lt ha' h)), hq_res ⟨a, ha'⟩]
    · exact ih' a b (Nat.lt_succ_iff.mp ha') (Nat.lt_succ_iff.mp hb')

/-- Under non-breakdown, `𝒱̃_{2(m+1)}ᵀ ⋄ 𝒱̃_{2(m+1)} = I_{2(m+1)}`. -/
theorem tegaBasis_diamond_self {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1) :
    diamondProd (tegaBasis A B (m + 1)) (tegaBasis A B (m + 1)) = 1 := by
  have hd := tegaPair_diamond A B hω hh
  ext i j
  rw [diamondProd_apply, tegaBasis, rowBlockSlice_rowBlockSeq, rowBlockSlice_rowBlockSeq]
  change diamondProd (tegaPair A B (i.1 / 2)) (tegaPair A B (j.1 / 2))
      ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩ ⟨j.1 % 2, Nat.mod_lt _ two_pos⟩ =
    (1 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ) i j
  rw [hd (i.1 / 2) (j.1 / 2) (by omega) (by omega)]
  by_cases hij : i = j
  · subst hij; simp
  · have hdiv : i.1 / 2 ≠ j.1 / 2 ∨ i.1 % 2 ≠ j.1 % 2 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hij (Fin.ext (by omega))
    rcases hdiv with hne | hmod
    · simp [hne, hij]
    · by_cases hd' : i.1 / 2 = j.1 / 2
      · simp [hd', hmod, hij, Fin.ext_iff]
      · simp [hd', hij]

private lemma tega_pair_sum {α : Type*} [AddCommMonoid α] (k : ℕ) (f : Fin (2 * k) → α) :
    (∑ x : Fin (2 * k), f x) = ∑ i : Fin k, ∑ a : Fin 2, f ⟨2 * i.1 + a.1, by omega⟩ := by
  have heq : (∑ x : Fin (2 * k), f x) = ∑ x : Fin (k * 2), f ⟨x.1, by omega⟩ := by
    rw [← Equiv.sum_comp (finCongr (Nat.mul_comm k 2))]
    refine Finset.sum_congr rfl fun x _ ↦ rfl
  rw [heq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  ext
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private lemma tegaHBar_block_le {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (p q : ℕ) (a b : Fin 2) (hp : 2 * p + a.1 < 2 * (m + 1)) (hq : 2 * q + b.1 < 2 * m)
    (hle : p ≤ q) :
    tegaHBar A B m ⟨2 * p + a.1, hp⟩ ⟨2 * q + b.1, hq⟩ =
      tegaHBlock A B q ⟨p, Nat.lt_succ_of_le hle⟩ a b := by
  have hpdiv : (2 * p + a.1) / 2 = p := by omega
  have hpmod : (2 * p + a.1) % 2 = a.1 := by omega
  have hqdiv : (2 * q + b.1) / 2 = q := by omega
  have hqmod : (2 * q + b.1) % 2 = b.1 := by omega
  dsimp only [tegaHBar, Matrix.of_apply]
  split_ifs with h1 h2
  · have hfn : ∀ (p' q' : ℕ) (hp' : p' ≤ q') (hp'' : p' = p) (hq'' : q' = q)
        (a' b' : Fin 2) (ha' : a' = a) (hb' : b' = b),
        tegaHBlock A B q' ⟨p', Nat.lt_succ_of_le hp'⟩ a' b' =
          tegaHBlock A B q ⟨p, Nat.lt_succ_of_le hle⟩ a b := by
      rintro _ _ _ rfl rfl _ _ rfl rfl; rfl
    exact hfn _ _ h1 hpdiv hqdiv _ _ (Fin.ext hpmod) (Fin.ext hqmod)
  · exact False.elim (h1 (by omega))
  · exact False.elim (h1 (by omega))

private lemma tegaHBar_block_subdiag {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (q : ℕ) (a b : Fin 2) (hp : 2 * (q + 1) + a.1 < 2 * (m + 1)) (hq : 2 * q + b.1 < 2 * m) :
    tegaHBar A B m ⟨2 * (q + 1) + a.1, hp⟩ ⟨2 * q + b.1, hq⟩ =
      tegaHSubBlock A B q a b := by
  have hpdiv : (2 * (q + 1) + a.1) / 2 = q + 1 := by omega
  have hpmod : (2 * (q + 1) + a.1) % 2 = a.1 := by omega
  have hqdiv : (2 * q + b.1) / 2 = q := by omega
  have hqmod : (2 * q + b.1) % 2 = b.1 := by omega
  simp only [tegaHBar, Matrix.of_apply, hpdiv, hpmod, hqdiv, hqmod, Fin.eta]
  split_ifs <;> first | omega | rfl

private lemma tegaHBar_gt {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    {i : Fin (2 * (m + 1))} {c : Fin (2 * m)} (hgt : c.1 / 2 + 1 < i.1 / 2) :
    tegaHBar A B m i c = 0 := by
  simp only [tegaHBar, Matrix.of_apply]
  split_ifs <;> first | omega | rfl

private noncomputable def tegaSlice {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (k : ℕ) :
    Tensor4 J₁ J₂ K₁ K₂ ℝ :=
  rowBlockSlice (tegaPair A B (k / 2)) ⟨k % 2, Nat.mod_lt _ two_pos⟩

private lemma tegaSlice_inner {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1)
    (a b : Fin (2 * (m + 1))) :
    tensor4Inner (tegaSlice A B a.1) (tegaSlice A B b.1) = if a = b then 1 else 0 := by
  have hab := congr_fun (congr_fun (tegaBasis_diamond_self A B hω hh) a) b
  simpa [diamondProd_apply, tegaBasis, Matrix.one_apply, tegaSlice] using hab

private lemma tegaTBar_eq_inner {J₁ J₂ K₁ K₂ : ℕ}
    (A : Tensor4 J₁ J₂ J₁ J₂ ℝ) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) (m : ℕ)
    (i : Fin (2 * (m + 1))) (c : ℕ) (hc : c < 2 * m) :
    tegaTBar A B m i ⟨c, hc⟩ = tensor4Inner (tegaSlice A B i.1) (A * tegaSlice A B c) := by
  simp only [tegaTBar, diamondProd_apply, tegaBasis, rowBlockSlice_rowBlockSeq, mul_rowBlockSeq,
    tegaSlice]

private lemma tega_col_formulas {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1) :
    (∀ r (hr : r < m), A * tegaSlice A B (2 * r) = ∑ s : Fin (2 * (r + 2)),
      tegaHBar A B m ⟨s.1, by omega⟩ ⟨2 * r, by omega⟩ • tegaSlice A B s) ∧
    (0 < m → A * tegaSlice A B 1 = (tegaOmega A B 1 1)⁻¹ •
      (tegaOmega A B 0 0 • tegaSlice A B 0 - tegaOmega A B 0 1 • (A * tegaSlice A B 0))) ∧
    (∀ k (hk : k + 1 < m), A * tegaSlice A B (2 * k + 3) =
      (tegaHSubBlock A B k 1 1)⁻¹ • (tegaSlice A B (2 * k + 1) -
        ∑ s : Fin (2 * k + 3),
          tegaHBar A B m ⟨s.1, by omega⟩ ⟨2 * k + 1, by omega⟩ • (A * tegaSlice A B s))) := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hslice_eq : ∀ r : ℕ, ∀ a : Fin 2,
      rowBlockSlice (tegaPair A B r) a = tegaSlice A B (2 * r + a.1) := by
    intro r a
    have ha : (2 * r + a.1) / 2 = r := by omega
    have hb : (2 * r + a.1) % 2 = a.1 := by omega
    dsimp only [tegaSlice]
    rw [ha]
    congr 2
    exact Fin.ext hb.symm
  have heven : ∀ r (hr : r < m), A * tegaSlice A B (2 * r) = ∑ s : Fin (2 * (r + 2)),
      tegaHBar A B m ⟨s.1, by omega⟩ ⟨2 * r, by omega⟩ • tegaSlice A B s := by
    intro r hr
    have hWork := eq_sum_tegaMGSCoeff_add_tegaMGSFinalRes
      (fun s : Fin (r + 1) ↦ tegaPair A B s) (tegaWork A B r)
    have hqr := globalQR2_mul (hh r hr).1 (hh r hr).2
    have hpair_eq : globalQR2Q (tegaMGSFinalRes (fun s : Fin (r + 1) ↦ tegaPair A B s)
        (tegaWork A B r)) = tegaPair A B (r + 1) := (tegaPair_succ_eq A B r).symm
    change tegaMGSFinalRes (fun s : Fin (r + 1) ↦ tegaPair A B s) (tegaWork A B r) =
      globalQR2Q (tegaMGSFinalRes (fun s : Fin (r + 1) ↦ tegaPair A B s) (tegaWork A B r)) *
        circledast (tegaHSubBlock A B r) 1 at hqr
    rw [hpair_eq] at hqr
    rw [hqr] at hWork
    have hslice0 := congrArg (rowBlockSlice · 0) hWork
    have hlhs : rowBlockSlice (tegaWork A B r) 0 = A * tegaSlice A B (2 * r) := by
      rw [tegaWork, rowBlockSlice_rowBlock2_zero, hslice_eq r 0]
      rfl
    rw [hlhs, rowBlockSlice_add, rowBlockSlice_sum] at hslice0
    rw [hslice0]
    simp_rw [rowBlockSlice_mul_circledast_one, hslice_eq]
    have hrhs_split : (∑ s : Fin (2 * (r + 2)),
        tegaHBar A B m ⟨s.1, by omega⟩ ⟨2 * r, by omega⟩ • tegaSlice A B s) =
        (∑ i : Fin (r + 1), ∑ a : Fin 2,
          tegaHBar A B m ⟨2 * i.1 + a.1, by omega⟩ ⟨2 * r, by omega⟩ •
            tegaSlice A B (2 * i.1 + a.1)) +
        (∑ a : Fin 2, tegaHBar A B m ⟨2 * (r + 1) + a.1, by omega⟩ ⟨2 * r, by omega⟩ •
          tegaSlice A B (2 * (r + 1) + a.1)) := by
      rw [tega_pair_sum (r + 2), Fin.sum_univ_castSucc]
      rfl
    rw [hrhs_split]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      exact congrArg (· • tegaSlice A B _)
        (tegaHBar_block_le A B m i.1 r a 0 (by omega) (by omega)
          (Nat.le_of_lt_succ i.isLt)).symm
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact congrArg (· • tegaSlice A B _)
        (tegaHBar_block_subdiag A B m r a 0 (by omega) (by omega)).symm
  refine ⟨heven, ?_, ?_⟩
  · intro _
    have hqr0 : rowBlock2 B (A⁻¹ * B) =
        tegaPair A B 0 * circledast (tegaOmega A B) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by
      have h := globalQR2_mul hω.1 hω.2
      rwa [← tegaPair_zero_eq A B] at h
    have hB0 := congrArg (rowBlockSlice · 0) hqr0
    have hB1 := congrArg (rowBlockSlice · 1) hqr0
    rw [rowBlockSlice_mul_circledast_one, Fin.sum_univ_two] at hB0 hB1
    have hω10 : tegaOmega A B 1 0 = 0 := rfl
    have hs0 : rowBlockSlice (rowBlock2 B (A⁻¹ * B)) 0 = B := rowBlockSlice_rowBlock2_zero _ _
    have hs1 : rowBlockSlice (rowBlock2 B (A⁻¹ * B)) 1 = A⁻¹ * B :=
      rowBlockSlice_rowBlock2_one _ _
    rw [hs0, hω10, zero_smul, add_zero, hslice_eq 0 0] at hB0
    rw [hs1, hslice_eq 0 0, hslice_eq 0 1] at hB1
    change B = tegaOmega A B 0 0 • tegaSlice A B 0 at hB0
    change A⁻¹ * B =
      tegaOmega A B 0 1 • tegaSlice A B 0 + tegaOmega A B 1 1 • tegaSlice A B 1 at hB1
    have hAB : B = tegaOmega A B 0 1 • (A * tegaSlice A B 0) +
        tegaOmega A B 1 1 • (A * tegaSlice A B 1) := by
      have hmul := congrArg (fun X : Tensor4 J₁ J₂ K₁ K₂ ℝ ↦ A * X) hB1
      rw [← Matrix.mul_assoc, hAAinv, Matrix.one_mul, Matrix.mul_add, Matrix.mul_smul,
        Matrix.mul_smul] at hmul
      exact hmul
    have hω11_ne : tegaOmega A B 1 1 ≠ 0 := hω.2.ne'
    have h1 : tegaOmega A B 1 1 • (A * tegaSlice A B 1) =
        B - tegaOmega A B 0 1 • (A * tegaSlice A B 0) :=
      eq_sub_of_add_eq' hAB.symm
    have hsub : tegaOmega A B 1 1 • (A * tegaSlice A B 1) =
        tegaOmega A B 0 0 • tegaSlice A B 0 -
          tegaOmega A B 0 1 • (A * tegaSlice A B 0) := by
      conv_rhs => lhs; rw [← hB0]
      exact h1
    rw [← hsub, smul_smul, inv_mul_cancel₀ hω11_ne, one_smul]
  · intro k hk
    have hk' : k < m := by omega
    have hWork := eq_sum_tegaMGSCoeff_add_tegaMGSFinalRes
      (fun s : Fin (k + 1) ↦ tegaPair A B s) (tegaWork A B k)
    have hqr := globalQR2_mul (hh k hk').1 (hh k hk').2
    have hpair_eq : globalQR2Q (tegaMGSFinalRes (fun s : Fin (k + 1) ↦ tegaPair A B s)
        (tegaWork A B k)) = tegaPair A B (k + 1) := (tegaPair_succ_eq A B k).symm
    change tegaMGSFinalRes (fun s : Fin (k + 1) ↦ tegaPair A B s) (tegaWork A B k) =
      globalQR2Q (tegaMGSFinalRes (fun s : Fin (k + 1) ↦ tegaPair A B s) (tegaWork A B k)) *
        circledast (tegaHSubBlock A B k) 1 at hqr
    rw [hpair_eq] at hqr
    rw [hqr] at hWork
    have hslice1 := congrArg (rowBlockSlice · 1) hWork
    have hlhs : rowBlockSlice (tegaWork A B k) 1 = A⁻¹ * tegaSlice A B (2 * k + 1) := by
      rw [tegaWork, rowBlockSlice_rowBlock2_one, hslice_eq k 1]
      rfl
    rw [hlhs, rowBlockSlice_add, rowBlockSlice_sum] at hslice1
    simp_rw [rowBlockSlice_mul_circledast_one, hslice_eq] at hslice1
    have hmulA : A * (A⁻¹ * tegaSlice A B (2 * k + 1)) =
        A * ((∑ x : Fin (k + 1), ∑ a : Fin 2,
          tegaMGSCoeff (fun s : Fin (k + 1) ↦ tegaPair A B s) (tegaWork A B k) x a 1 •
            tegaSlice A B (2 * x.1 + a.1)) +
          ∑ a : Fin 2, tegaHSubBlock A B k a 1 • tegaSlice A B (2 * (k + 1) + a.1)) :=
      congrArg (fun X : Tensor4 J₁ J₂ K₁ K₂ ℝ ↦ A * X) hslice1
    rw [← Matrix.mul_assoc, hAAinv, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sum] at hmulA
    simp_rw [Matrix.mul_sum, Matrix.mul_smul, Fin.sum_univ_two] at hmulA
    simp only [Fin.val_zero, Fin.val_one] at hmulA
    have hlast_split :
        tegaHSubBlock A B k 0 1 • (A * tegaSlice A B (2 * (k + 1) + 0)) +
          tegaHSubBlock A B k 1 1 • (A * tegaSlice A B (2 * (k + 1) + 1)) =
        tegaHBar A B m ⟨2 * k + 2, by omega⟩ ⟨2 * k + 1, by omega⟩ •
            (A * tegaSlice A B (2 * k + 2)) +
          tegaHSubBlock A B k 1 1 • (A * tegaSlice A B (2 * k + 3)) := by
      congr 1
      exact congrArg (· • (A * tegaSlice A B (2 * k + 2)))
        (tegaHBar_block_subdiag A B m k 0 1 (by omega) (by omega)).symm
    have hsum_eq :
        (∑ x : Fin (k + 1),
          (tegaHBlock A B k x 0 1 • (A * tegaSlice A B (2 * x.1 + 0)) +
            tegaHBlock A B k x 1 1 • (A * tegaSlice A B (2 * x.1 + 1)))) +
          tegaHBar A B m ⟨2 * k + 2, by omega⟩ ⟨2 * k + 1, by omega⟩ •
            (A * tegaSlice A B (2 * k + 2)) =
        ∑ s : Fin (2 * k + 3),
          tegaHBar A B m ⟨s.1, by omega⟩ ⟨2 * k + 1, by omega⟩ • (A * tegaSlice A B s) := by
      conv_rhs => rw [Fin.sum_univ_castSucc]
      congr 1
      have heq2 : (∑ s : Fin (2 * (k + 1)),
            tegaHBar A B m ⟨s.1, by omega⟩ ⟨2 * k + 1, by omega⟩ • (A * tegaSlice A B s)) =
            ∑ i : Fin (k + 1),
              (tegaHBlock A B k i 0 1 • (A * tegaSlice A B (2 * i.1 + 0)) +
                tegaHBlock A B k i 1 1 • (A * tegaSlice A B (2 * i.1 + 1))) := by
        rw [tega_pair_sum (k + 1)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_two]
        congr 1
        · exact congrArg (· • (A * tegaSlice A B _))
            (tegaHBar_block_le A B m i.1 k 0 1 (by omega) (by omega)
              (Nat.le_of_lt_succ i.isLt))
        · exact congrArg (· • (A * tegaSlice A B _))
            (tegaHBar_block_le A B m i.1 k 1 1 (by omega) (by omega)
              (Nat.le_of_lt_succ i.isLt))
      rw [← heq2, ← Equiv.sum_comp (finCongr (show 2 * (k + 1) = 2 * k + 2 by omega))]
      refine Finset.sum_congr rfl fun s _ ↦ rfl
    rw [hlast_split, ← add_assoc] at hmulA
    change tegaSlice A B (2 * k + 1) =
        ((∑ x : Fin (k + 1),
          (tegaHBlock A B k x 0 1 • (A * tegaSlice A B (2 * x.1 + 0)) +
            tegaHBlock A B k x 1 1 • (A * tegaSlice A B (2 * x.1 + 1)))) +
          tegaHBar A B m ⟨2 * k + 2, by omega⟩ ⟨2 * k + 1, by omega⟩ •
            (A * tegaSlice A B (2 * k + 2))) +
        tegaHSubBlock A B k 1 1 • (A * tegaSlice A B (2 * k + 3)) at hmulA
    rw [hsum_eq] at hmulA
    have hH11_ne : tegaHSubBlock A B k 1 1 ≠ 0 := (hh k hk').2.ne'
    have hsub : tegaHSubBlock A B k 1 1 • (A * tegaSlice A B (2 * k + 3)) =
        tegaSlice A B (2 * k + 1) -
          ∑ s : Fin (2 * k + 3),
            tegaHBar A B m ⟨s.1, by omega⟩ ⟨2 * k + 1, by omega⟩ •
              (A * tegaSlice A B s) :=
      eq_sub_of_add_eq' hmulA.symm
    rw [← hsub, smul_smul, inv_mul_cancel₀ hH11_ne, one_smul]

private lemma tega_A_mul_slice_mem_span {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1) :
    ∀ c, c < 2 * m → A * tegaSlice A B c ∈
      Submodule.span ℝ (Set.range fun i : Fin (2 * (m + 1)) ↦ tegaSlice A B i) := by
  have hcol := tega_col_formulas hA B hω hh
  have heven := hcol.1
  have h1 := hcol.2.1
  have hodd := hcol.2.2
  have hmem : ∀ i : ℕ, i < 2 * (m + 1) →
      tegaSlice A B i ∈
        Submodule.span ℝ (Set.range fun j : Fin (2 * (m + 1)) ↦ tegaSlice A B j) := by
    intro i hi
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hstrong : ∀ c : ℕ, c < 2 * m → A * tegaSlice A B c ∈
      Submodule.span ℝ (Set.range fun i : Fin (2 * (m + 1)) ↦ tegaSlice A B i) := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
      intro hc
      rcases Nat.even_or_odd c with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hr : r < m := by omega
        have heq := heven r hr
        rw [show r + r = 2 * r from by omega, heq]
        refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (hmem s.1 (by omega))
      · rcases r with _ | k
        · have hm0 : 0 < m := by omega
          have heq := h1 hm0
          rw [show 2 * 0 + 1 = 1 from rfl, heq]
          refine Submodule.smul_mem _ _ (Submodule.sub_mem _
            (Submodule.smul_mem _ _ (hmem 0 (by omega)))
            (Submodule.smul_mem _ _ ?_))
          rw [heven 0 hm0]
          refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (hmem s.1 (by omega))
        · have hk : k + 1 < m := by omega
          have heq := hodd k hk
          rw [show 2 * (k + 1) + 1 = 2 * k + 3 from by omega, heq]
          refine Submodule.smul_mem _ _ (Submodule.sub_mem _
            (hmem (2 * k + 1) (by omega))
            (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (ih s.1 (by omega) (by omega))))
  exact hstrong

/-- Extended tensor global Arnoldi decompositions:
for invertible `A` and non-degenerate TEGA steps,
`𝒜 * 𝒱̃_{2m} = 𝒱̃_{2(m+1)} * (T̄_m ⊛ ℐ_K)` and (for `m > 0`)
`𝒜 * 𝒱̃_{2m} = 𝒱̃_{2m} * (T_m ⊛ ℐ_K) + 𝒱_{m+1} * (T_{m+1,m} E_m^T ⊛ ℐ_K)`. -/
theorem tega_decomp {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1) :
    A * tegaBasis A B m =
      tegaBasis A B (m + 1) * circledast (tegaTBar A B m) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) ∧
    (0 < m → A * tegaBasis A B m =
      tegaBasis A B m * circledast (tegaT A B m) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) +
      tegaPair A B m *
        circledast (tegaTSubBlock A B m * (tegaE m)ᵀ) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ)) := by
  have horth := tegaSlice_inner A B hω hh
  have hmem := tega_A_mul_slice_mem_span hA B hω hh
  have hexpand : ∀ c : Fin (2 * m), A * tegaSlice A B c.1 =
      ∑ i : Fin (2 * (m + 1)), tegaTBar A B m i c • tegaSlice A B i.1 := by
    intro c
    have hsp := hmem c.1 c.isLt
    rw [Submodule.mem_span_range_iff_exists_fun] at hsp
    rcases hsp with ⟨α, hα⟩
    have hcoeff : ∀ i : Fin (2 * (m + 1)), α i = tegaTBar A B m i c := by
      intro i
      have hti : tensor4Inner (tegaSlice A B i.1) (A * tegaSlice A B c.1) =
          tensor4Inner (tegaSlice A B i.1)
            (∑ j : Fin (2 * (m + 1)), α j • tegaSlice A B j.1) := by
        rw [hα]
      rw [tensor4Inner_sum_right] at hti
      have hsum : (∑ j : Fin (2 * (m + 1)),
          tensor4Inner (tegaSlice A B i.1) (α j • tegaSlice A B j.1)) = α i := by
        have heach : ∀ j : Fin (2 * (m + 1)),
            tensor4Inner (tegaSlice A B i.1) (α j • tegaSlice A B j.1) =
              if i = j then α j else 0 := by
          intro j
          rw [tensor4Inner_smul_right, horth i j]
          by_cases hij : i = j <;> simp [hij]
        simp [heach]
      rw [hsum] at hti
      rw [← hti, ← tegaTBar_eq_inner A B m i c.1 c.isLt]
    rw [← hα]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcoeff i]
  have hpart1 : A * tegaBasis A B m =
      tegaBasis A B (m + 1) * circledast (tegaTBar A B m) (1 : Tensor4 K₁ K₂ K₁ K₂ ℝ) := by
    unfold tegaBasis
    rw [mul_rowBlockSeq, rowBlockSeq_mul_circledast_one]
    congr 1
    ext c j k
    exact congr_fun (congr_fun (hexpand c) j) k
  refine ⟨hpart1, ?_⟩
  intro hm
  have hmem_col : ∀ c : Fin (2 * m), (c.1 < 2 * (m - 1)) →
      tegaTBar A B m ⟨2 * m + 0, by omega⟩ c = 0 ∧
      tegaTBar A B m ⟨2 * m + 1, by omega⟩ c = 0 := by
    intro c hc
    have hc_mem := tega_col_formulas hA B hω hh
    have hspan_c : A * tegaSlice A B c.1 ∈
        Submodule.span ℝ (Set.range fun i : Fin (2 * m) ↦ tegaSlice A B i.1) := by
      have hstrong : ∀ d : ℕ, d < 2 * (m - 1) → A * tegaSlice A B d ∈
          Submodule.span ℝ (Set.range fun i : Fin (2 * m) ↦ tegaSlice A B i.1) := by
        intro d
        induction d using Nat.strongRecOn with
        | ind d ih =>
          intro hd
          rcases Nat.even_or_odd d with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · have hr : r < m := by omega
            rw [show r + r = 2 * r from by omega, hc_mem.1 r hr]
            refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
              (Submodule.subset_span ⟨⟨s.1, by omega⟩, rfl⟩)
          · rcases r with _ | k
            · rw [show 2 * 0 + 1 = 1 from rfl, hc_mem.2.1 hm]
              refine Submodule.smul_mem _ _ (Submodule.sub_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩))
                (Submodule.smul_mem _ _ ?_))
              rw [hc_mem.1 0 hm]
              refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
                (Submodule.subset_span ⟨⟨s.1, by omega⟩, rfl⟩)
            · have hk : k + 1 < m := by omega
              rw [show 2 * (k + 1) + 1 = 2 * k + 3 from rfl, hc_mem.2.2 k hk]
              refine Submodule.smul_mem _ _ (Submodule.sub_mem _
                (Submodule.subset_span ⟨⟨2 * k + 1, by omega⟩, rfl⟩)
                (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
                  (ih s.1 (by omega) (by omega))))
      exact hstrong c.1 hc
    rw [Submodule.mem_span_range_iff_exists_fun] at hspan_c
    rcases hspan_c with ⟨β, hβ⟩
    have hzero : ∀ a : Fin 2,
        tegaTBar A B m ⟨2 * m + a.1, by omega⟩ c = 0 := by
      intro a
      rw [← Fin.eta c c.isLt, tegaTBar_eq_inner]
      change tensor4Inner (tegaSlice A B (2 * m + a.1)) (A * tegaSlice A B c.1) = 0
      rw [← hβ, tensor4Inner_sum_right]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [tensor4Inner_smul_right, horth ⟨2 * m + a.1, by omega⟩ ⟨i.1, by omega⟩]
      have hi := i.isLt
      have hne : (⟨2 * m + a.1, by omega⟩ : Fin (2 * (m + 1))) ≠ ⟨i.1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      simp [hne]
    exact ⟨hzero 0, hzero 1⟩
  rw [hpart1]
  unfold tegaBasis
  rw [rowBlockSeq_mul_circledast_one, rowBlockSeq_mul_circledast_one,
    ← rowBlockSeq_rowBlockSlice (tegaPair A B m), rowBlockSeq_mul_circledast_one]
  ext j ⟨k₁, kp⟩
  rw [← finProdFinEquiv.apply_symm_apply kp]
  rcases finProdFinEquiv.symm kp with ⟨c, k₂⟩
  simp only [Matrix.add_apply, rowBlockSeq_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [tega_pair_sum (m + 1), Fin.sum_univ_castSucc, tega_pair_sum m]
  have hfirst :
      (∑ i : Fin m, ∑ a : Fin 2,
        tegaTBar A B m ⟨2 * i.castSucc.1 + a.1, by omega⟩ c *
          rowBlockSlice (tegaPair A B ((2 * i.castSucc.1 + a.1) / 2))
            ⟨(2 * i.castSucc.1 + a.1) % 2, Nat.mod_lt _ two_pos⟩ j (k₁, k₂)) =
      ∑ i : Fin m, ∑ a : Fin 2,
        tegaT A B m ⟨2 * i.1 + a.1, by omega⟩ c *
          rowBlockSlice (tegaPair A B ((2 * i.1 + a.1) / 2))
            ⟨(2 * i.1 + a.1) % 2, Nat.mod_lt _ two_pos⟩ j (k₁, k₂) := rfl
  dsimp only [Fin.val_last]
  have hlhs_simp : (∑ i : Fin m, ∑ a : Fin 2,
        tegaTBar A B m ⟨2 * i.castSucc.1 + a.1, by omega⟩ c *
          rowBlockSlice (tegaPair A B ((⟨2 * i.castSucc.1 + a.1, by omega⟩ :
            Fin (2 * (m + 1))).1 / 2))
            ⟨(⟨2 * i.castSucc.1 + a.1, by omega⟩ : Fin (2 * (m + 1))).1 % 2,
              Nat.mod_lt _ two_pos⟩ j (k₁, k₂)) +
      (∑ a : Fin 2,
        tegaTBar A B m ⟨2 * m + a.1, by omega⟩ c *
          rowBlockSlice (tegaPair A B ((⟨2 * m + a.1, by omega⟩ : Fin (2 * (m + 1))).1 / 2))
            ⟨(⟨2 * m + a.1, by omega⟩ : Fin (2 * (m + 1))).1 % 2,
              Nat.mod_lt _ two_pos⟩ j (k₁, k₂)) =
      (∑ i : Fin m, ∑ a : Fin 2,
        tegaTBar A B m ⟨2 * i.castSucc.1 + a.1, by omega⟩ c *
          rowBlockSlice (tegaPair A B ((2 * i.castSucc.1 + a.1) / 2))
            ⟨(2 * i.castSucc.1 + a.1) % 2, Nat.mod_lt _ two_pos⟩ j (k₁, k₂)) +
      ∑ a : Fin 2,
        tegaTBar A B m ⟨2 * m + a.1, by omega⟩ c *
          rowBlockSlice (tegaPair A B ((2 * m + a.1) / 2))
            ⟨(2 * m + a.1) % 2, Nat.mod_lt _ two_pos⟩ j (k₁, k₂) := rfl
  rw [hlhs_simp, hfirst]
  have hlast :
      (∑ a : Fin 2,
        tegaTBar A B m ⟨2 * m + a.1, by omega⟩ c *
          rowBlockSlice (tegaPair A B ((2 * m + a.1) / 2))
            ⟨(2 * m + a.1) % 2, Nat.mod_lt _ two_pos⟩ j (k₁, k₂)) =
      ∑ a : Fin 2,
        (tegaTSubBlock A B m * (tegaE m)ᵀ) a c *
          rowBlockSlice (tegaPair A B m) a j (k₁, k₂) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hdivm : (2 * m + a.1) / 2 = m := by omega
    have hmodm : (2 * m + a.1) % 2 = a.1 := by omega
    have ha1 : (⟨(2 * m + a.1) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = a := Fin.ext hmodm
    have hslice_m : rowBlockSlice (tegaPair A B ((2 * m + a.1) / 2))
        ⟨(2 * m + a.1) % 2, Nat.mod_lt _ two_pos⟩ = rowBlockSlice (tegaPair A B m) a := by
      rw [hdivm, ha1]
    rw [hslice_m]
    congr 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply]
    simp only [tegaE, Matrix.of_apply, Fin.val_zero, Fin.val_one]
    by_cases hcl : c.1 < 2 * (m - 1)
    · have h01 := hmem_col c hcl
      have hn0 : c.1 ≠ 2 * (m - 1) := by omega
      have hn1 : c.1 ≠ 2 * (m - 1) + 1 := by omega
      simp only [add_zero, hn0, hn1, ↓reduceIte, mul_zero]
      fin_cases a
      · exact h01.1
      · exact h01.2
    · have hc_eq : c.1 = 2 * (m - 1) ∨ c.1 = 2 * (m - 1) + 1 := by omega
      rcases hc_eq with h0 | h1
      · have hne : 2 * (m - 1) ≠ 2 * (m - 1) + 1 := by omega
        rw [h0]
        simp only [add_zero, ↓reduceIte, hne, mul_one, mul_zero]
        have hcdiv : c.1 / 2 = m - 1 := by omega
        have hcmod : c.1 % 2 = 0 := by omega
        have ha2 : (⟨c.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 := Fin.ext hcmod
        simp only [tegaTBar, tegaTSubBlock, diamondProd_apply, tegaBasis, rowBlockSlice_rowBlockSeq,
          mul_rowBlockSeq, rowBlockSlice_mul_left, hdivm, hcdiv, ha1, ha2]
      · have hne : 2 * (m - 1) + 1 ≠ 2 * (m - 1) := by omega
        rw [h1]
        simp only [add_zero, ↓reduceIte, hne, mul_zero, mul_one, zero_add]
        have hcdiv : c.1 / 2 = m - 1 := by omega
        have hcmod : c.1 % 2 = 1 := by omega
        have ha2 : (⟨c.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 := Fin.ext hcmod
        simp only [tegaTBar, tegaTSubBlock, diamondProd_apply, tegaBasis, rowBlockSlice_rowBlockSeq,
          mul_rowBlockSeq, rowBlockSlice_mul_left, hdivm, hcdiv, ha1, ha2]
  rw [hlast]

/-- **Even columns of `T̄_m`**: every even-indexed column (`2 * r`, corresponding to odd 1-based
column `2j - 1`) of `T̄_m` coincides with the corresponding column of `H̄_m`:
`(T̄_m)_{i, 2r} = (H̄_m)_{i, 2r}`. -/
theorem tegaTBar_even_col {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1)
    (i : Fin (2 * (m + 1))) (r : ℕ) (hr : r < m) :
    tegaTBar A B m i ⟨2 * r, by omega⟩ = tegaHBar A B m i ⟨2 * r, by omega⟩ := by
  have horth := tegaSlice_inner A B hω hh
  have hev := (tega_col_formulas hA B hω hh).1 r hr
  have hinner : tensor4Inner (tegaSlice A B i.1) (A * tegaSlice A B (2 * r)) =
      tensor4Inner (tegaSlice A B i.1)
        (∑ s : Fin (2 * (r + 2)),
          tegaHBar A B m ⟨s.1, by omega⟩ ⟨2 * r, by omega⟩ • tegaSlice A B s.1) := by
    rw [hev]
  rw [tensor4Inner_sum_right, ← tegaTBar_eq_inner A B m i (2 * r) (by omega)] at hinner
  rw [hinner]
  have heach : ∀ s : Fin (2 * (r + 2)),
      tensor4Inner (tegaSlice A B i.1)
          (tegaHBar A B m ⟨s.1, by omega⟩ ⟨2 * r, by omega⟩ • tegaSlice A B s.1) =
        if s.1 = i.1 then tegaHBar A B m ⟨s.1, by omega⟩ ⟨2 * r, by omega⟩ else 0 := by
    intro s
    rw [tensor4Inner_smul_right, horth i ⟨s.1, by omega⟩]
    by_cases his : s.1 = i.1
    · have hfeq : i = ⟨s.1, by omega⟩ := Fin.ext his.symm
      rw [hfeq]; simp [his]
    · have hfne : i ≠ ⟨s.1, by omega⟩ := fun h ↦ his (congrArg Fin.val h).symm
      simp [hfne, his]
  simp_rw [heach]
  by_cases hi : i.1 < 2 * (r + 2)
  · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp
    · intro s _ hsne
      have hne : s.1 ≠ i.1 := fun h ↦ hsne (Fin.ext h)
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · have hzero : (∑ s : Fin (2 * (r + 2)),
        if s.1 = i.1 then tegaHBar A B m ⟨s.1, by omega⟩ ⟨2 * r, by omega⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hne : s.1 ≠ i.1 := by omega
      simp [hne]
    rw [hzero]
    have hcdiv : (⟨2 * r, by omega⟩ : Fin (2 * m)).1 / 2 = r := by dsimp; omega
    exact (tegaHBar_gt A B m (by rw [hcdiv]; omega)).symm

/-- **First odd column of `T̄_m`** (`t_{:,2}` in 1-based indexing):
`(T̄_m)_{:, 1} = ω₁₁⁻¹ (ω₀₀ e₀ - ω₀₁ (H̄_m)_{:, 0})`. -/
theorem tegaTBar_first_odd_col {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hm : 0 < m)
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1)
    (i : Fin (2 * (m + 1))) :
    tegaTBar A B m i ⟨1, by omega⟩ =
      (tegaOmega A B 1 1)⁻¹ *
        ((if i.1 = 0 then tegaOmega A B 0 0 else 0) -
          tegaOmega A B 0 1 * tegaHBar A B m i ⟨0, by omega⟩) := by
  have horth := tegaSlice_inner A B hω hh
  have h1 := (tega_col_formulas hA B hω hh).2.1 hm
  have ht0 := tegaTBar_eq_inner A B m i 0 (by omega)
  have hev0 := tegaTBar_even_col hA B hω hh i 0 hm
  rw [tegaTBar_eq_inner, h1, tensor4Inner_smul_right, tensor4Inner_sub_right,
    tensor4Inner_smul_right, tensor4Inner_smul_right, ← ht0, hev0, horth i ⟨0, by omega⟩]
  by_cases hi0 : i.1 = 0
  · have hfeq : i = (⟨0, by omega⟩ : Fin (2 * (m + 1))) := Fin.ext hi0
    rw [hfeq]; simp
  · have hfne : i ≠ 0 := fun h ↦ hi0 (by simp [h])
    simp [hfne, hi0]

/-- **Remaining odd columns of `T̄_m`** (`t_{:,2j+2}` in 1-based indexing):
`(T̄_m)_{i, 2k+3} = H_{k+1,k}[1,1]⁻¹ (e_{2k+1}[i] - ∑_{s < 2k+3} (T̄_m)_{i, s} (H̄_m)_{s, 2k+1})`.
-/
theorem tegaTBar_odd_col_succ {J₁ J₂ K₁ K₂ : ℕ}
    {A : Tensor4 J₁ J₂ J₁ J₂ ℝ} (hA : IsUnit A) (B : Tensor4 J₁ J₂ K₁ K₂ ℝ) {m : ℕ}
    (hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1)
    (hh : ∀ r < m, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1)
    (i : Fin (2 * (m + 1))) (k : ℕ) (hk : k + 1 < m) :
    tegaTBar A B m i ⟨2 * k + 3, by omega⟩ =
      (tegaHSubBlock A B k 1 1)⁻¹ *
        ((if i.1 = 2 * k + 1 then 1 else 0) -
          ∑ s : Fin (2 * k + 3),
            tegaTBar A B m i ⟨s.1, by omega⟩ *
              tegaHBar A B m ⟨s.1, by omega⟩ ⟨2 * k + 1, by omega⟩) := by
  have horth := tegaSlice_inner A B hω hh
  have hod := (tega_col_formulas hA B hω hh).2.2 k hk
  rw [tegaTBar_eq_inner, hod, tensor4Inner_smul_right, tensor4Inner_sub_right,
    tensor4Inner_sum_right, horth i ⟨2 * k + 1, by omega⟩]
  congr 1
  congr 1
  · by_cases hi : i.1 = 2 * k + 1
    · have hfeq : i = (⟨2 * k + 1, by omega⟩ : Fin (2 * (m + 1))) := Fin.ext hi
      rw [hfeq]; simp
    · have hfne : i ≠ (⟨2 * k + 1, by omega⟩ : Fin (2 * (m + 1))) :=
        fun h ↦ hi (congrArg Fin.val h)
      simp [hfne, hi]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [tensor4Inner_smul_right, ← tegaTBar_eq_inner A B m i s.1 (by omega), mul_comm]

/-- Concrete 6-dimensional non-breakdown witness (`3 × 2 × 3 × 2` with `1 × 1` input, `m = 2`)
for the TEGA process where the 6 generated basis slices are a permutation of the standard basis,
establishing joint non-vacuity of `tegaBasis_diamond_self`, `tega_decomp`, and the column
recurrences (`tegaTBar_even_col`, `tegaTBar_first_odd_col`, `tegaTBar_odd_col_succ`). -/
theorem tega_witness :
    ∃ (A : Tensor4 3 2 3 2 ℝ) (B : Tensor4 3 2 1 1 ℝ),
      IsUnit A ∧
      0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1 ∧
      (∀ r < 2, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1) ∧
      diamondProd (tegaBasis A B 3) (tegaBasis A B 3) = 1 ∧
      A * tegaBasis A B 2 =
        tegaBasis A B 3 * circledast (tegaTBar A B 2) (1 : Tensor4 1 1 1 1 ℝ) := by
  let σ : Fin 6 → Fin 6 := ![3, 0, 4, 2, 5, 1]
  let Aₘ : Matrix (Fin (3 * 2)) (Fin (3 * 2)) ℝ := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  let Bₘ : Matrix (Fin (3 * 2)) (Fin (1 * 1)) ℝ := Matrix.of fun i _ ↦ if i = 2 then 1 else 0
  let A : Tensor4 3 2 3 2 ℝ := (psiUnfold4 3 2 3 2 ℝ).symm Aₘ
  let B : Tensor4 3 2 1 1 ℝ := (psiUnfold4 3 2 1 1 ℝ).symm Bₘ
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [σ]
  let hσ_inv : Fin 6 → Fin 6 := ![1, 5, 3, 0, 2, 4]
  have hσ_left : ∀ i : Fin 6, hσ_inv (σ i) = i := by
    intro i; fin_cases i <;> decide
  have hσ_right : ∀ i : Fin 6, σ (hσ_inv i) = i := by
    intro i; fin_cases i <;> decide
  let Ainvₘ : Matrix (Fin (3 * 2)) (Fin (3 * 2)) ℝ :=
    Matrix.of fun i j ↦ if i = σ j then 1 else 0
  have hAAinvₘ : Aₘ * Ainvₘ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Aₘ, Ainvₘ, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : σ i ≠ σ j := fun h ↦ hij (hσ_inj h)
        simp [hij, hne]
    · intro k _ hk; simp [Ne.symm hk]
    · intro hk; exact False.elim (hk (Finset.mem_univ _))
  have hAinvAₘ : Ainvₘ * Aₘ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Aₘ, Ainvₘ, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (hσ_inv i)]
    · by_cases hij : i = j
      · subst hij; simp [hσ_right i]
      · simp [hσ_right i, hij]
    · intro k _ hk
      have hne : i ≠ σ k := fun h ↦ hk (by rw [h]; exact (hσ_left k).symm)
      simp [hne]
    · intro hk; exact False.elim (hk (Finset.mem_univ _))
  have hA : IsUnit A := by
    rw [psiUnfold4_isUnit_iff, show psiUnfold4 3 2 3 2 ℝ A = Aₘ from
      (psiUnfold4 3 2 3 2 ℝ).apply_symm_apply Aₘ]
    exact ⟨⟨Aₘ, Ainvₘ, hAAinvₘ, hAinvAₘ⟩, rfl⟩
  have hA_mul_col : ∀ k : Fin 6,
      A * (psiUnfold4 3 2 1 1 ℝ).symm (Matrix.of fun i _ ↦ if i = k then (1 : ℝ) else 0) =
        (psiUnfold4 3 2 1 1 ℝ).symm
          (Matrix.of fun i _ ↦ if i = hσ_inv k then (1 : ℝ) else 0) := by
    intro k
    apply (psiUnfold4 3 2 1 1 ℝ).injective
    rw [psiUnfold4_mul, (psiUnfold4 3 2 3 2 ℝ).apply_symm_apply,
      (psiUnfold4 3 2 1 1 ℝ).apply_symm_apply, (psiUnfold4 3 2 1 1 ℝ).apply_symm_apply]
    ext i j
    simp only [Matrix.mul_apply, Aₘ, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hik : σ i = k
      · have hi : i = hσ_inv k := by rw [← hik]; exact (hσ_left i).symm
        simp [hi, hσ_right k]
      · have hi : i ≠ hσ_inv k := fun h ↦ hik (by rw [h]; exact hσ_right k)
        simp [hik, hi]
    · intro r _ hr; simp [Ne.symm hr]
    · intro hr; exact False.elim (hr (Finset.mem_univ _))
  have hAinv_eq : psiUnfold4 3 2 3 2 ℝ A⁻¹ = Ainvₘ := by
    rw [psiUnfold4_inv, (psiUnfold4 3 2 3 2 ℝ).apply_symm_apply]
    exact Matrix.inv_eq_right_inv hAAinvₘ
  have hAinv_mul_col : ∀ k : Fin 6,
      A⁻¹ * (psiUnfold4 3 2 1 1 ℝ).symm (Matrix.of fun i _ ↦ if i = k then (1 : ℝ) else 0) =
        (psiUnfold4 3 2 1 1 ℝ).symm (Matrix.of fun i _ ↦ if i = σ k then (1 : ℝ) else 0) := by
    intro k
    apply (psiUnfold4 3 2 1 1 ℝ).injective
    rw [psiUnfold4_mul, hAinv_eq, (psiUnfold4 3 2 1 1 ℝ).apply_symm_apply,
      (psiUnfold4 3 2 1 1 ℝ).apply_symm_apply]
    ext i j
    simp only [Matrix.mul_apply, Ainvₘ, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · by_cases hik : i = σ k <;> simp [hik]
    · intro r _ hr; simp [hr]
    · intro hr; exact False.elim (hr (Finset.mem_univ _))
  let eCol : Fin 6 → Tensor4 3 2 1 1 ℝ := fun k ↦
    (psiUnfold4 3 2 1 1 ℝ).symm (Matrix.of fun i _ ↦ if i = k then (1 : ℝ) else 0)
  have heCol_inner : ∀ a b : Fin 6, tensor4Inner (eCol a) (eCol b) = if a = b then 1 else 0 := by
    intro a b
    rw [← psiUnfold4_tensor4Inner]
    simp only [eCol, (psiUnfold4 3 2 1 1 ℝ).apply_symm_apply, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · intro r _ hr; simp [hr]
    · intro hr; exact False.elim (hr (Finset.mem_univ _))
  have heCol_norm : ∀ a : Fin 6, ‖eCol a‖ = 1 := by
    intro a
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← tensor4Inner_self_eq_norm_sq, heCol_inner a a]
    simp
  have hQR_orth : ∀ a b : Fin 6, a ≠ b →
      globalQR2Q (rowBlock2 (eCol a) (eCol b)) = rowBlock2 (eCol a) (eCol b) ∧
      globalQR2R (rowBlock2 (eCol a) (eCol b)) = 1 := by
    intro a b hab
    have hs0 : rowBlockSlice (rowBlock2 (eCol a) (eCol b)) 0 = eCol a :=
      rowBlockSlice_rowBlock2_zero _ _
    have hs1 : rowBlockSlice (rowBlock2 (eCol a) (eCol b)) 1 = eCol b :=
      rowBlockSlice_rowBlock2_one _ _
    have hr01 : tensor4Inner (eCol a) (eCol b) = 0 := by simp [heCol_inner a b, hab]
    constructor
    · rw [globalQR2Q, hs0, hs1, heCol_norm a, inv_one, one_smul, hr01, zero_smul, sub_zero,
        heCol_norm b, inv_one, one_smul]
    · rw [globalQR2R, hs0, hs1, heCol_norm a, inv_one, one_smul, hr01, zero_smul, sub_zero,
        heCol_norm b]
      ext i j; fin_cases i <;> fin_cases j <;> simp
  have hdiam_disj : ∀ a b c d : Fin 6, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      diamondProd (rowBlock2 (eCol a) (eCol b)) (rowBlock2 (eCol c) (eCol d)) = 0 := by
    intro a b c d hac had hbc hbd
    ext i j
    rw [diamondProd_apply]
    fin_cases i <;> fin_cases j <;>
      simp [rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one,
        heCol_inner, hac, had, hbc, hbd]
  have hcirc0 : circledast (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Tensor4 1 1 1 1 ℝ) = 0 := by
    simpa using circledast_smul_left (0 : ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
      (1 : Tensor4 1 1 1 1 ℝ)
  have hpair0 : tegaPair A B 0 = rowBlock2 (eCol 2) (eCol 4) := by
    rw [tegaPair_zero_eq]
    have hB_eq : B = eCol 2 := rfl
    have hAinvB : A⁻¹ * B = eCol 4 := by
      rw [hB_eq, hAinv_mul_col 2]
      rfl
    rw [hB_eq, hAinvB]
    exact (hQR_orth 2 4 (by decide)).1
  have hω_eq : tegaOmega A B = 1 := by
    rw [tegaOmega]
    have hB_eq : B = eCol 2 := rfl
    have hAinvB : A⁻¹ * B = eCol 4 := by
      rw [hB_eq, hAinv_mul_col 2]
      rfl
    rw [hB_eq, hAinvB]
    exact (hQR_orth 2 4 (by decide)).2
  have hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1 := by
    rw [hω_eq]; simp
  have hwork0 : tegaWork A B 0 = rowBlock2 (eCol 3) (eCol 5) := by
    rw [tegaWork, hpair0, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one]
    have h0 : A * eCol 2 = eCol 3 := by
      simpa [eCol, show hσ_inv 2 = 3 from by decide] using hA_mul_col 2
    have h1 : A⁻¹ * eCol 4 = eCol 5 := by
      simpa [eCol, show σ 4 = 5 from by decide] using hAinv_mul_col 4
    rw [h0, h1]
  have hmgs1 :
      tegaMGSFinalRes (fun s : Fin 1 ↦ tegaPair A B s) (tegaWork A B 0) =
        rowBlock2 (eCol 3) (eCol 5) := by
    rw [hwork0, tegaMGSFinalRes, show (Fin.last 1 : Fin 2) = Fin.succ 0 from rfl,
      tegaMGSRes_succ, tegaMGSCoeff]
    simp only [Fin.castSucc_zero, tegaMGSRes_zero]
    change rowBlock2 (eCol 3) (eCol 5) -
      tegaPair A B 0 *
        circledast (diamondProd (tegaPair A B 0) (rowBlock2 (eCol 3) (eCol 5))) 1 = _
    rw [hpair0, hdiam_disj 2 4 3 5 (by decide) (by decide) (by decide) (by decide),
      hcirc0, Matrix.mul_zero, sub_zero]
  have hpair1 : tegaPair A B 1 = rowBlock2 (eCol 3) (eCol 5) := by
    rw [tegaPair_succ_eq]
    change globalQR2Q (tegaMGSFinalRes (fun s : Fin 1 ↦ tegaPair A B s) (tegaWork A B 0)) = _
    rw [hmgs1]
    exact (hQR_orth 3 5 (by decide)).1
  have hsub0 : tegaHSubBlock A B 0 = 1 := by
    rw [tegaHSubBlock]
    change globalQR2R (tegaMGSFinalRes (fun s : Fin 1 ↦ tegaPair A B s) (tegaWork A B 0)) = 1
    rw [hmgs1]
    exact (hQR_orth 3 5 (by decide)).2
  have hwork1 : tegaWork A B 1 = rowBlock2 (eCol 0) (eCol 1) := by
    rw [tegaWork, hpair1, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one]
    have h0 : A * eCol 3 = eCol 0 := by
      simpa [eCol, show hσ_inv 3 = 0 from by decide] using hA_mul_col 3
    have h1 : A⁻¹ * eCol 5 = eCol 1 := by
      simpa [eCol, show σ 5 = 1 from by decide] using hAinv_mul_col 5
    rw [h0, h1]
  have hmgs2 :
      tegaMGSFinalRes (fun s : Fin 2 ↦ tegaPair A B s) (tegaWork A B 1) =
        rowBlock2 (eCol 0) (eCol 1) := by
    rw [hwork1, tegaMGSFinalRes, show (Fin.last 2 : Fin 3) = Fin.succ 1 from rfl,
      tegaMGSRes_succ, tegaMGSCoeff]
    have hres1 :
        tegaMGSRes (fun s : Fin 2 ↦ tegaPair A B s) (rowBlock2 (eCol 0) (eCol 1))
          (Fin.castSucc 1) = rowBlock2 (eCol 0) (eCol 1) := by
      rw [Fin.castSucc_one, show (1 : Fin 3) = Fin.succ 0 from rfl, tegaMGSRes_succ,
        tegaMGSCoeff]
      simp only [Fin.castSucc_zero, tegaMGSRes_zero]
      change rowBlock2 (eCol 0) (eCol 1) -
        tegaPair A B 0 *
          circledast (diamondProd (tegaPair A B 0) (rowBlock2 (eCol 0) (eCol 1))) 1 = _
      rw [hpair0, hdiam_disj 2 4 0 1 (by decide) (by decide) (by decide) (by decide),
        hcirc0, Matrix.mul_zero, sub_zero]
    rw [hres1]
    change rowBlock2 (eCol 0) (eCol 1) -
      tegaPair A B 1 *
        circledast (diamondProd (tegaPair A B 1) (rowBlock2 (eCol 0) (eCol 1))) 1 = _
    rw [hpair1, hdiam_disj 3 5 0 1 (by decide) (by decide) (by decide) (by decide),
      hcirc0, Matrix.mul_zero, sub_zero]
  have hsub1 : tegaHSubBlock A B 1 = 1 := by
    rw [tegaHSubBlock]
    change globalQR2R (tegaMGSFinalRes (fun s : Fin 2 ↦ tegaPair A B s) (tegaWork A B 1)) = 1
    rw [hmgs2]
    exact (hQR_orth 0 1 (by decide)).2
  have hh : ∀ r < 2, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1 := by
    intro r hr
    interval_cases r
    · rw [hsub0]; simp
    · rw [hsub1]; simp
  exact ⟨A, B, hA, hω.1, hω.2, hh, tegaBasis_diamond_self A B hω hh, (tega_decomp hA B hω hh).1⟩

end Papers.arxiv_2305_09361
