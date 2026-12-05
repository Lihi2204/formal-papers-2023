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

public import Papers.arxiv_2305_09361.DiscreteLyapunovGlobalBounds

/-!
# Counterexamples for Section 5.1 Extended Global Krylov Lyapunov Results

This module formalizes exact counterexamples establishing the necessity of dimension hypotheses and
documenting compiled-source discrepancies in Sections 2.1.2 and 5.1 of Hamadi, Jbilou, and Ratnani,
*A model reduction method for large-scale linear multidimensional dynamical systems*
(`arXiv:2305.09361v1`), under standard Lean axioms inside `namespace Papers.arxiv_2305_09361`:

1. **`approcond_multidim_counterexample`** (Equation `\label{approcond}`, line 808):
   When `K₁ * K₂ > 1` (here `J₁ = 4`, `J₂ = 1`, `K₁ = 2`, `K₂ = 1`, `m = 1` with a Schur-stable
   invertible tensor `A = (1/4) • shift4` and orthogonal `3–4–5` input `B`), the low-dimensional
   reduced discrete Lyapunov equation `Y - T_m Y T_mᵀ = B_m B_mᵀ` has a unique symmetric solution
   `Y = ![![25, 0], ![0, 0]]`, yet the `*`-repaired global Galerkin condition
   `𝒱̃_{2m}ᵀ ⋄ (ℛ_m * 𝒱̃_{2m}) = 0` fails with `(1, 1)` entry `-18/25 ≠ 0`. In addition, the
   literal source formula `𝒱̃_{2m}ᵀ ⋄ (ℛ_m ⋄ 𝒱̃_{2m}) = 0` is ill-typed as an outer `⋄` because
   `⋄` returns a scalar matrix rather than a 4th-order tensor.
2. **`theo_tensor_ext_printed_bound_counterexample`** (Theorem 1 `\label{theo_tensor_ext}`,
   line 827): On `J₁ = 4`, `J₂ = 1`, `K₁ = 1`, `K₂ = 1`, `m = 1` with `A = (1/4) • shift4` and
   `B = (1/2) • e₀`, all TEGA and Galerkin hypotheses hold (`Y = ![![1/4, 0], ![0, 0]]`), the
   repaired Theorem 1 bound holds sharply (`‖ℛ₁‖ = 1/64`), and the printed formula
   `r₁_printed = √(2 ‖T₁ Y E₁ T_{2,1}ᵀ‖² + ‖(Y E₁ T_{2,1}ᵀ)ᵀ (Y E₁ T_{2,1}ᵀ)‖²) = 1/256` strictly
   underestimates `‖ℛ₁‖ = 1/64`.
3. **`tega_decomp_stray_Em_counterexample`** (Section 2.1.2, line 583):
   For `m ≥ 2`, `T̄_m ∈ ℝ^{2(m+1) × 2m}` and `E_mᵀ ∈ ℝ^{2 × 2m}` have incompatible inner dimensions
   (`2 * m ≠ 2`), and projecting onto `E_m` via `T̄_m * E_m * E_mᵀ` fails the decomposition on the
   6-dimensional TEGA witness `(A, B)` at `m = 2`.

## Source correspondence

Corresponds to `ML_MOR_arxiv_ver.tex`, Sections 2.1.2 and 5.1:
* Section 2.1.2 (line 583): `tega_decomp_stray_Em_counterexample`.
* Equation (`\label{approcond}`, line 808): `approcond_multidim_counterexample`.
* Theorem 1 (`\label{theo_tensor_ext}`, line 827): `theo_tensor_ext_printed_bound_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09361

open Filter
open scoped Matrix Matrix.Norms.Frobenius

private def shift4 : Tensor4 4 1 4 1 ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 + 1 then (1 : ℝ) else 0

private def shift4Inv : Tensor4 4 1 4 1 ℝ :=
  Matrix.of fun i j ↦ if i.1 + 1 = j.1 then (1 : ℝ) else 0

private lemma shift4_mul {K₁ K₂ : ℕ} (X : Tensor4 4 1 K₁ K₂ ℝ)
    (i : Fin 4) (j : Fin K₁ × Fin K₂) :
    (shift4 * X) (i, (0 : Fin 1)) j = X (i - 1, (0 : Fin 1)) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one]
  rw [Finset.sum_eq_single (i - 1)]
  · simp [shift4]
  · intro x _ hx
    have hne : i ≠ x + 1 := fun h ↦ hx (by subst h; exact (add_sub_cancel_right x 1).symm)
    simp [shift4, hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma shift4Inv_mul {K₁ K₂ : ℕ} (X : Tensor4 4 1 K₁ K₂ ℝ)
    (i : Fin 4) (j : Fin K₁ × Fin K₂) :
    (shift4Inv * X) (i, (0 : Fin 1)) j = X (i + 1, (0 : Fin 1)) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_one]
  rw [Finset.sum_eq_single (i + 1)]
  · simp [shift4Inv]
  · intro x _ hx; simp [shift4Inv, show i + 1 ≠ x from fun h ↦ hx h.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma shift4_mul_inv : shift4 * shift4Inv = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  obtain rfl : i₂ = 0 := Fin.eq_zero i₂
  obtain rfl : j₂ = 0 := Fin.eq_zero j₂
  rw [shift4_mul]
  simp only [shift4Inv, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
  by_cases h : i₁ = j₁
  · subst h; simp [sub_add_cancel]
  · simp [h]

private lemma shift4Inv_mul_shift4 : shift4Inv * shift4 = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  obtain rfl : i₂ = 0 := Fin.eq_zero i₂
  obtain rfl : j₂ = 0 := Fin.eq_zero j₂
  rw [shift4Inv_mul]
  simp only [shift4, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, and_true]
  by_cases h : i₁ = j₁
  · subst h; simp
  · simp [h]

private lemma quarter_shift4_isUnit : IsUnit ((1 / 4 : ℝ) • shift4) :=
  ⟨⟨(1 / 4 : ℝ) • shift4, (4 : ℝ) • shift4Inv, by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num,
        one_smul, shift4_mul_inv], by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num,
        one_smul, shift4Inv_mul_shift4]⟩, rfl⟩

private lemma quarter_shift4_inv : ((1 / 4 : ℝ) • shift4)⁻¹ = (4 : ℝ) • shift4Inv :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num,
      one_smul, shift4_mul_inv])

private lemma quarter_shift4_isSchurStable : ((1 / 4 : ℝ) • shift4).IsSchurStable := by
  let A : Tensor4 4 1 4 1 ℝ := (1 / 4 : ℝ) • shift4
  have hsq : ‖A‖ ^ 2 = 1 / 4 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four, A, Matrix.smul_apply,
      shift4, Matrix.of_apply, smul_eq_mul]
    norm_num
  have hlt : ‖A‖ < 1 := by
    have h1 : ‖A‖ ^ 2 < 1 ^ 2 := by rw [hsq]; norm_num
    nlinarith [norm_nonneg A]
  have hpow : ∀ k : ℕ, ‖A ^ (k + 1)‖ ≤ ‖A‖ ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ A (k + 1), pow_succ ‖A‖ (k + 1)]
      exact (norm_tensor4_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  rw [Matrix.isSchurStable_iff, ← tendsto_add_atTop_iff_nat 1]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hpow ?_)
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).comp (tendsto_add_atTop_nat 1)

private lemma tensor4Inner_smul_right_cx {J₁ J₂ K₁ K₂ : ℕ}
    (c : ℝ) (X Y : Tensor4 J₁ J₂ K₁ K₂ ℝ) :
    tensor4Inner X (c • Y) = c * tensor4Inner X Y := by
  simp only [tensor4Inner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma tensor4Inner_eq_sum {J₁ J₂ K₁ K₂ : ℕ} {R : Type*} [CommSemiring R]
    (X Y : Tensor4 J₁ J₂ K₁ K₂ R) :
    tensor4Inner X Y =
      ∑ j : Fin J₁ × Fin J₂, ∑ k : Fin K₁ × Fin K₂, X j k * Y j k := by
  simp only [tensor4Inner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma norm_sq_tensor4_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (X : Matrix α β ℝ) :
    ‖X‖ ^ 2 = ∑ j : α, ∑ k : β, X j k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

/-- **Multi-dimensional counterexample to Equation `\label{approcond}` (line 808)**:
when `K₁ * K₂ > 1` (here `J₁ = 4`, `J₂ = 1`, `K₁ = 2`, `K₂ = 1`, `m = 1`), all TEGA and Schur
stability hypotheses hold, `Y = ![![25, 0], ![0, 0]]` uniquely solves the symmetric reduced discrete
Lyapunov equation `Y - T₁ Y T₁ᵀ = B₁ B₁ᵀ`, yet the Galerkin orthogonality equation
`𝒱̃₂ᵀ ⋄ (ℛ₁ * 𝒱̃₂) = 0` fails (`(1, 1)` entry equals `-18 / 25 ≠ 0`). This shows that
`extGlobalLyap_galerkin_iff_of_dim_one` requires `K₁ = K₂ = 1`. -/
theorem approcond_multidim_counterexample :
    ∃ (A : Tensor4 4 1 4 1 ℝ) (B : Tensor4 4 1 2 1 ℝ) (Y : Matrix (Fin 2) (Fin 2) ℝ),
      1 < 2 * 1 ∧
      IsUnit A ∧
      A.IsSchurStable ∧
      0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1 ∧
      (∀ r < 1, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1) ∧
      Yᵀ = Y ∧
      (Y - tegaT A B 1 * Y * (tegaT A B 1)ᵀ =
        extGlobalLyapRHS A B 1 * (extGlobalLyapRHS A B 1)ᵀ) ∧
      diamondProd (tegaBasis A B 1) (extGlobalLyapRes A B 1 Y * tegaBasis A B 1) ≠ 0 := by
  let A : Tensor4 4 1 4 1 ℝ := (1 / 4 : ℝ) • shift4
  let B : Tensor4 4 1 2 1 ℝ :=
    Matrix.of fun p q ↦ if p.1 = 0 ∧ q.1 = 0 then (3 : ℝ)
      else if p.1 = 2 ∧ q.1 = 1 then (4 : ℝ) else 0
  have hA : IsUnit A := quarter_shift4_isUnit
  have hSchur : A.IsSchurStable := quarter_shift4_isSchurStable
  let q0 : Tensor4 4 1 2 1 ℝ := (1 / 5 : ℝ) • B
  let q1 : Tensor4 4 1 2 1 ℝ :=
    Matrix.of fun p q ↦ if p.1 = 3 ∧ q.1 = 0 then (3 / 5 : ℝ)
      else if p.1 = 1 ∧ q.1 = 1 then (4 / 5 : ℝ) else 0
  let q2 : Tensor4 4 1 2 1 ℝ :=
    Matrix.of fun p q ↦ if p.1 = 1 ∧ q.1 = 0 then (3 / 5 : ℝ)
      else if p.1 = 3 ∧ q.1 = 1 then (4 / 5 : ℝ) else 0
  let q3 : Tensor4 4 1 2 1 ℝ :=
    Matrix.of fun p q ↦ if p.1 = 2 ∧ q.1 = 0 then (3 / 5 : ℝ)
      else if p.1 = 0 ∧ q.1 = 1 then (4 / 5 : ℝ) else 0
  have hB_norm : ‖B‖ = 5 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5), norm_sq_tensor4_eq_sum]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four, Fin.sum_univ_two, B,
      Matrix.of_apply]
    norm_num
  have hq0_norm : ‖q0‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5), hB_norm]; norm_num
  have hq1_norm : ‖q1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_tensor4_eq_sum]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four, Fin.sum_univ_two, q1,
      Matrix.of_apply]
    norm_num
  have hq2_norm : ‖q2‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_tensor4_eq_sum]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four, Fin.sum_univ_two, q2,
      Matrix.of_apply]
    norm_num
  have hq3_norm : ‖q3‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_tensor4_eq_sum]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four, Fin.sum_univ_two, q3,
      Matrix.of_apply]
    norm_num
  have hAinv_B : A⁻¹ * B = (20 : ℝ) • q1 := by
    rw [quarter_shift4_inv]
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [Matrix.smul_mul]
    simp only [Matrix.smul_apply, smul_eq_mul]
    change (4 : ℝ) * (shift4Inv * B) (i₁, 0) (k₁, 0) = 20 * q1 (i₁, 0) (k₁, 0)
    rw [shift4Inv_mul]
    (fin_cases i₁ <;> fin_cases k₁ <;> simp [B, q1]) <;> norm_num
  have hm1_val : (-1 : Fin 4) = 3 := by decide
  have hAq0 : A * q0 = (1 / 4 : ℝ) • q2 := by
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [show A * q0 = (1 / 4 : ℝ) • (shift4 * q0) from Matrix.smul_mul _ _ _]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [shift4_mul]
    (fin_cases i₁ <;> fin_cases k₁ <;> simp [q0, B, q2, hm1_val]) <;> norm_num
  have hAq1 : A * q1 = (1 / 4 : ℝ) • q0 := by
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [show A * q1 = (1 / 4 : ℝ) • (shift4 * q1) from Matrix.smul_mul _ _ _]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [shift4_mul]
    (fin_cases i₁ <;> fin_cases k₁ <;> simp [q1, q0, B, hm1_val]) <;> norm_num
  have hAinv_q1 : A⁻¹ * q1 = (4 : ℝ) • q3 := by
    rw [quarter_shift4_inv]
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [Matrix.smul_mul]
    simp only [Matrix.smul_apply, smul_eq_mul]
    change (4 : ℝ) * (shift4Inv * q1) (i₁, 0) (k₁, 0) = 4 * q3 (i₁, 0) (k₁, 0)
    rw [shift4Inv_mul]
    fin_cases i₁ <;> fin_cases k₁ <;> simp [q1, q3]
  have hq0_q1 : tensor4Inner q0 q1 = 0 := by
    rw [tensor4Inner_eq_sum]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four, Fin.sum_univ_two, q0, B,
      q1, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    norm_num
  have hq0_q2 : tensor4Inner q0 q2 = 0 := by
    rw [tensor4Inner_eq_sum]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four, Fin.sum_univ_two, q0, B,
      q2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    norm_num
  have hq1_q2 : tensor4Inner q1 q2 = 0 := by
    rw [tensor4Inner_eq_sum]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four, Fin.sum_univ_two, q1, q2,
      Matrix.of_apply]
    norm_num
  have hq0_q3 : tensor4Inner q0 q3 = 0 := by
    rw [tensor4Inner_eq_sum]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four, Fin.sum_univ_two, q0, B,
      q3, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    norm_num
  have hq1_q3 : tensor4Inner q1 q3 = 0 := by
    rw [tensor4Inner_eq_sum]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four, Fin.sum_univ_two, q1, q3,
      Matrix.of_apply]
    norm_num
  have hq2_q3 : tensor4Inner q2 q3 = 0 := by
    rw [tensor4Inner_eq_sum]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four, Fin.sum_univ_two, q2, q3,
      Matrix.of_apply]
    norm_num
  have hq00 : tensor4Inner q0 q0 = 1 := by rw [tensor4Inner_self_eq_norm_sq, hq0_norm, one_pow]
  have hq11 : tensor4Inner q1 q1 = 1 := by rw [tensor4Inner_self_eq_norm_sq, hq1_norm, one_pow]
  have hω_val : tegaOmega A B = ![![5, 0], ![0, 20]] := by
    rw [tegaOmega_def, globalQR2R_def, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one]
    dsimp only
    rw [hB_norm, hAinv_B]
    have hq0_eq : (5 : ℝ)⁻¹ • B = q0 := by dsimp only [q0]; norm_num
    rw [hq0_eq, tensor4Inner_smul_right_cx, hq0_q1, mul_zero, zero_smul, sub_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 20), hq1_norm, mul_one]
  have hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1 := by rw [hω_val]; norm_num
  have hpair0 : tegaPair A B 0 = rowBlock2 q0 q1 := by
    rw [tegaPair_zero_eq, globalQR2Q_def, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one]
    dsimp only
    rw [hB_norm, hAinv_B]
    have hq0_eq : (5 : ℝ)⁻¹ • B = q0 := by dsimp only [q0]; norm_num
    have hn20 : ‖(20 : ℝ) • q1‖ = 20 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 20), hq1_norm, mul_one]
    rw [hq0_eq, tensor4Inner_smul_right_cx, hq0_q1, mul_zero, zero_smul, sub_zero, hn20, smul_smul]
    norm_num
  have hwork0 : tegaWork A B 0 = rowBlock2 ((1 / 4 : ℝ) • q2) ((4 : ℝ) • q3) := by
    rw [tegaWork_def, hpair0, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one, hAq0,
      hAinv_q1]
  have hmgs0 :
      tegaMGSFinalRes (fun s : Fin 1 ↦ tegaPair A B s) (tegaWork A B 0) =
        rowBlock2 ((1 / 4 : ℝ) • q2) ((4 : ℝ) • q3) := by
    rw [tegaMGSFinalRes_def, show (Fin.last 1 : Fin 2) = Fin.succ 0 from rfl, tegaMGSRes_succ,
      tegaMGSCoeff_def]
    simp only [Fin.castSucc_zero, tegaMGSRes_zero]
    rw [hwork0]
    change rowBlock2 ((1 / 4 : ℝ) • q2) ((4 : ℝ) • q3) -
      tegaPair A B 0 *
        circledast (diamondProd (tegaPair A B 0)
          (rowBlock2 ((1 / 4 : ℝ) • q2) ((4 : ℝ) • q3))) 1 = _
    rw [hpair0]
    have hdiam :
        diamondProd (rowBlock2 q0 q1) (rowBlock2 ((1 / 4 : ℝ) • q2) ((4 : ℝ) • q3)) = 0 := by
      ext a b; rw [diamondProd_apply]
      fin_cases a <;> fin_cases b <;>
        simp [rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one,
          tensor4Inner_smul_right_cx, hq0_q2, hq0_q3, hq1_q2, hq1_q3]
    have hcirc0 : circledast (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Tensor4 2 1 2 1 ℝ) = 0 := by
      simpa using circledast_smul_left (0 : ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Tensor4 2 1 2 1 ℝ)
    rw [hdiam, hcirc0, Matrix.mul_zero, sub_zero]
  have hh0_val : tegaHSubBlock A B 0 = ![![1 / 4, 0], ![0, 4]] := by
    rw [tegaHSubBlock_def]
    change globalQR2R (tegaMGSFinalRes (fun s : Fin 1 ↦ tegaPair A B s) (tegaWork A B 0)) = _
    rw [hmgs0, globalQR2R_def, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one]
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), hq2_norm, mul_one,
      smul_smul, show (1 / 4 : ℝ)⁻¹ * (1 / 4) = 1 by norm_num, one_smul,
      tensor4Inner_smul_right_cx, hq2_q3, mul_zero, zero_smul, sub_zero, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), hq3_norm, mul_one]
  have hh : ∀ r < 1, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1 := by
    intro r hr; obtain rfl : r = 0 := by omega
    rw [hh0_val]; norm_num
  have hB0 : rowBlockSlice (tegaBasis A B 1) 0 = q0 := by
    rw [rowBlockSlice_tegaBasis]; change rowBlockSlice (tegaPair A B 0) 0 = _
    rw [hpair0, rowBlockSlice_rowBlock2_zero]
  have hB1 : rowBlockSlice (tegaBasis A B 1) 1 = q1 := by
    rw [rowBlockSlice_tegaBasis]; change rowBlockSlice (tegaPair A B 0) 1 = _
    rw [hpair0, rowBlockSlice_rowBlock2_one]
  have hT₁ : tegaT A B 1 = ![![0, 1 / 4], ![0, 0]] := by
    rw [tegaT_def]; ext a b; rw [diamondProd_apply, rowBlockSlice_mul_left]
    fin_cases a <;> fin_cases b <;> dsimp
    · rw [hB0, hAq0, tensor4Inner_smul_right_cx, hq0_q2]; simp
    · rw [hB0, hB1, hAq1, tensor4Inner_smul_right_cx, hq00]; simp
    · rw [hB1, hB0, hAq0, tensor4Inner_smul_right_cx, hq1_q2]; simp
    · rw [hB1, hAq1, tensor4Inner_smul_right_cx]; rw [tensor4Inner_symm, hq0_q1]; simp
  have hRHS₁ : extGlobalLyapRHS A B 1 = ![![5], ![0]] := by
    rw [(extGlobalLyapRHS_eq A B one_pos hω (fun r hr ↦ by omega)).1, hω_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  let Y : Matrix (Fin 2) (Fin 2) ℝ := ![![25, 0], ![0, 0]]
  have hY_symm : Yᵀ = Y := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hY_eq : Y - tegaT A B 1 * Y * (tegaT A B 1)ᵀ =
      extGlobalLyapRHS A B 1 * (extGlobalLyapRHS A B 1)ᵀ := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.sum_univ_one]
    rw [hT₁, hRHS₁]
    (fin_cases i <;> fin_cases j <;> simp [Y]); norm_num
  have hgal_ne :
      diamondProd (tegaBasis A B 1) (extGlobalLyapRes A B 1 Y * tegaBasis A B 1) ≠ 0 := by
    have hX1 : extGlobalLyapApprox A B 1 Y = B * Bᵀ := by
      rw [extGlobalLyapApprox_def, rowBlockSeq_mul_circledast_mul_transpose, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two, hB0, hB1]
      simp only [Y, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
      rw [show q0 = (1 / 5 : ℝ) • B from rfl, Matrix.transpose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, smul_smul]
      norm_num
    have hR1 : extGlobalLyapRes A B 1 Y = -(A * (B * Bᵀ) * Aᵀ) := by
      rw [extGlobalLyapRes_def, hX1]
      abel
    intro h0
    have h11 := congr_fun (congr_fun h0 1) 1
    rw [diamondProd_apply, rowBlockSlice_mul_left, hB1, hR1, Matrix.zero_apply] at h11
    have hBBt : (A * (B * Bᵀ) * Aᵀ) =
        Matrix.of fun i j : Fin 4 × Fin 1 ↦
          if i.1 = 1 ∧ j.1 = 1 then (9 / 16 : ℝ)
          else if i.1 = 3 ∧ j.1 = 3 then (1 : ℝ) else 0 := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      obtain rfl : i₂ = 0 := Fin.eq_zero i₂; obtain rfl : j₂ = 0 := Fin.eq_zero j₂
      rw [Matrix.mul_apply]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four]
      have hm1_val : (-1 : Fin 4) = 3 := by decide
      have hAB : ∀ x y : Fin 4,
          (A * (B * Bᵀ)) (x, 0) (y, 0) =
            if x = 1 ∧ y = 0 then 9 / 4 else if x = 3 ∧ y = 2 then 4 else 0 := by
        intro x y
        rw [show A * (B * Bᵀ) = (1 / 4 : ℝ) • (shift4 * (B * Bᵀ)) from Matrix.smul_mul _ _ _]
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [shift4_mul]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_one, Fin.sum_univ_two, B, Matrix.of_apply]
        (fin_cases x <;> fin_cases y <;> simp [hm1_val]); norm_num
      have hA_ent : ∀ z : Fin 4,
          Aᵀ (z, 0) (j₁, 0) = if j₁ = z + 1 then (1 / 4 : ℝ) else 0 := fun z ↦ by
        simp [A, shift4]
      simp_rw [hAB, hA_ent]
      fin_cases i₁ <;> fin_cases j₁ <;> norm_num
    have hval : tensor4Inner q1 (-(A * (B * Bᵀ) * Aᵀ) * q1) = -(18 / 25 : ℝ) := by
      rw [Matrix.neg_mul, hBBt, tensor4Inner_eq_sum]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.neg_apply, Matrix.mul_apply, q1, Matrix.of_apply]
      norm_num
    rw [hval] at h11
    norm_num at h11
  exact ⟨A, B, Y, by decide, hA, hSchur, hω.1, hω.2, hh, hY_symm, hY_eq, hgal_ne⟩

/-- **Counterexample to the printed Theorem 1 bound (`\label{theo_tensor_ext}`, line 827)**:
on `J₁ = 4`, `J₂ = 1`, `K₁ = 1`, `K₂ = 1`, `m = 1`, with `A = (1/4) • shift4` and
`B = (1/2) • e₀`, all TEGA and Galerkin hypotheses hold (`Y = ![![1/4, 0], ![0, 0]]`), the
repaired bound is attained sharply with `‖ℛ₁‖ = 1/64`, whereas the printed formula
`r₁_printed = √(2 ‖T₁ Y E₁ T_{2,1}ᵀ‖² + ‖(Y E₁ T_{2,1}ᵀ)ᵀ (Y E₁ T_{2,1}ᵀ)‖²) = 1/256` strictly
underestimates `‖ℛ₁‖`. -/
theorem theo_tensor_ext_printed_bound_counterexample :
    ∃ (A : Tensor4 4 1 4 1 ℝ) (B : Tensor4 4 1 1 1 ℝ) (Y : Matrix (Fin 2) (Fin 2) ℝ),
      IsUnit A ∧
      A.IsSchurStable ∧
      0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1 ∧
      (∀ r < 1, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1) ∧
      Yᵀ = Y ∧
      (Y - tegaT A B 1 * Y * (tegaT A B 1)ᵀ =
        extGlobalLyapRHS A B 1 * (extGlobalLyapRHS A B 1)ᵀ) ∧
      diamondProd (tegaBasis A B 1) (extGlobalLyapRes A B 1 Y * tegaBasis A B 1) = 0 ∧
      let r1_repaired :=
        Real.sqrt (2 * ‖tegaT A B 1 * Y * tegaE 1 * (tegaTSubBlock A B 1)ᵀ‖ ^ 2 +
          ‖tegaTSubBlock A B 1 * (tegaE 1)ᵀ * Y * tegaE 1 * (tegaTSubBlock A B 1)ᵀ‖ ^ 2)
      let r1_printed :=
        Real.sqrt (2 * ‖tegaT A B 1 * Y * tegaE 1 * (tegaTSubBlock A B 1)ᵀ‖ ^ 2 +
          ‖(Y * tegaE 1 * (tegaTSubBlock A B 1)ᵀ)ᵀ *
            (Y * tegaE 1 * (tegaTSubBlock A B 1)ᵀ)‖ ^ 2)
      ‖extGlobalLyapRes A B 1 Y‖ ≤ r1_repaired ∧
      r1_printed < ‖extGlobalLyapRes A B 1 Y‖ := by
  let A : Tensor4 4 1 4 1 ℝ := (1 / 4 : ℝ) • shift4
  have hA : IsUnit A := quarter_shift4_isUnit
  have hSchur : A.IsSchurStable := quarter_shift4_isSchurStable
  let eCol : Fin 4 → Tensor4 4 1 1 1 ℝ := fun k ↦ Matrix.of fun i _ ↦ if i.1 = k then 1 else 0
  let B : Tensor4 4 1 1 1 ℝ := (1 / 2 : ℝ) • eCol 0
  have heCol_inner : ∀ a b : Fin 4, tensor4Inner (eCol a) (eCol b) = if a = b then 1 else 0 := by
    intro a b
    simp only [tensor4Inner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_one, eCol, Matrix.of_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    · intro x _ hx; simp [hx]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have heCol_norm : ∀ a : Fin 4, ‖eCol a‖ = 1 := fun a ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← tensor4Inner_self_eq_norm_sq, heCol_inner a a]
    simp
  have hm1 : (-1 : Fin 4) = 3 := by decide
  have hAe0 : A * eCol 0 = (1 / 4 : ℝ) • eCol 1 := by
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂
    obtain rfl : k₁ = 0 := Fin.eq_zero k₁; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [show A * eCol 0 = (1 / 4 : ℝ) • (shift4 * eCol 0) from Matrix.smul_mul _ _ _]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [shift4_mul]; fin_cases i₁ <;> simp [eCol, hm1]
  have hAe3 : A * eCol 3 = (1 / 4 : ℝ) • eCol 0 := by
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂
    obtain rfl : k₁ = 0 := Fin.eq_zero k₁; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [show A * eCol 3 = (1 / 4 : ℝ) • (shift4 * eCol 3) from Matrix.smul_mul _ _ _]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [shift4_mul]; fin_cases i₁ <;> simp [eCol, hm1]
  have hAinv_e0 : A⁻¹ * eCol 0 = (4 : ℝ) • eCol 3 := by
    rw [quarter_shift4_inv]
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂
    obtain rfl : k₁ = 0 := Fin.eq_zero k₁; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [Matrix.smul_mul]; simp only [Matrix.smul_apply, smul_eq_mul]
    change (4 : ℝ) * (shift4Inv * eCol 0) (i₁, 0) (0, 0) = _
    rw [shift4Inv_mul]; fin_cases i₁ <;> simp [eCol]
  have hAinv_e3 : A⁻¹ * eCol 3 = (4 : ℝ) • eCol 2 := by
    rw [quarter_shift4_inv]
    ext ⟨i₁, i₂⟩ ⟨k₁, k₂⟩
    obtain rfl : i₂ = 0 := Fin.eq_zero i₂
    obtain rfl : k₁ = 0 := Fin.eq_zero k₁; obtain rfl : k₂ = 0 := Fin.eq_zero k₂
    rw [Matrix.smul_mul]; simp only [Matrix.smul_apply, smul_eq_mul]
    change (4 : ℝ) * (shift4Inv * eCol 3) (i₁, 0) (0, 0) = _
    rw [shift4Inv_mul]; fin_cases i₁ <;> simp [eCol]
  have hB_norm : ‖B‖ = 1 / 2 := by
    dsimp only [B]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      heCol_norm 0, mul_one]
  have hAinv_B : A⁻¹ * B = (2 : ℝ) • eCol 3 := by
    dsimp only [B]; rw [Matrix.mul_smul, hAinv_e0, smul_smul]; norm_num
  have hω_val : tegaOmega A B = ![![1 / 2, 0], ![0, 2]] := by
    rw [tegaOmega_def, globalQR2R_def, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one]
    dsimp only
    rw [hB_norm, hAinv_B]
    have hq0 : (1 / 2 : ℝ)⁻¹ • B = eCol 0 := by dsimp only [B]; rw [smul_smul]; norm_num
    rw [hq0, tensor4Inner_smul_right_cx, heCol_inner 0 3]
    simp only [Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte, mul_zero, zero_smul,
      sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), heCol_norm 3, mul_one]
    rfl
  have hω : 0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1 := by rw [hω_val]; norm_num
  have hpair0 : tegaPair A B 0 = rowBlock2 (eCol 0) (eCol 3) := by
    rw [tegaPair_zero_eq, globalQR2Q_def, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one]
    dsimp only
    rw [hB_norm, hAinv_B]
    have hq0 : (1 / 2 : ℝ)⁻¹ • B = eCol 0 := by dsimp only [B]; rw [smul_smul]; norm_num
    have hn2 : ‖(2 : ℝ) • eCol 3‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), heCol_norm 3, mul_one]
    rw [hq0, tensor4Inner_smul_right_cx, heCol_inner 0 3]
    simp only [Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte, mul_zero, zero_smul,
      sub_zero, hn2, smul_smul]
    norm_num
  have hwork0 : tegaWork A B 0 = rowBlock2 ((1 / 4 : ℝ) • eCol 1) ((4 : ℝ) • eCol 2) := by
    rw [tegaWork_def, hpair0, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one, hAe0,
      hAinv_e3]
  have hmgs0 :
      tegaMGSFinalRes (fun s : Fin 1 ↦ tegaPair A B s) (tegaWork A B 0) =
        rowBlock2 ((1 / 4 : ℝ) • eCol 1) ((4 : ℝ) • eCol 2) := by
    rw [tegaMGSFinalRes_def, show (Fin.last 1 : Fin 2) = Fin.succ 0 from rfl, tegaMGSRes_succ,
      tegaMGSCoeff_def]
    simp only [Fin.castSucc_zero, tegaMGSRes_zero]
    rw [hwork0]
    change rowBlock2 ((1 / 4 : ℝ) • eCol 1) ((4 : ℝ) • eCol 2) -
      tegaPair A B 0 *
        circledast (diamondProd (tegaPair A B 0)
          (rowBlock2 ((1 / 4 : ℝ) • eCol 1) ((4 : ℝ) • eCol 2))) 1 = _
    rw [hpair0]
    have hdiam : diamondProd (rowBlock2 (eCol 0) (eCol 3))
        (rowBlock2 ((1 / 4 : ℝ) • eCol 1) ((4 : ℝ) • eCol 2)) = 0 := by
      ext a b; rw [diamondProd_apply]
      fin_cases a <;> fin_cases b <;>
        simp [rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one,
          tensor4Inner_smul_right_cx, heCol_inner]
    have hcirc0 : circledast (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Tensor4 1 1 1 1 ℝ) = 0 := by
      simpa using circledast_smul_left (0 : ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Tensor4 1 1 1 1 ℝ)
    rw [hdiam, hcirc0, Matrix.mul_zero, sub_zero]
  have hpair1 : tegaPair A B 1 = rowBlock2 (eCol 1) (eCol 2) := by
    rw [tegaPair_succ_eq]
    change globalQR2Q (tegaMGSFinalRes (fun s : Fin 1 ↦ tegaPair A B s) (tegaWork A B 0)) = _
    rw [hmgs0, globalQR2Q_def, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one]
    dsimp only
    have hn1 : ‖(1 / 4 : ℝ) • eCol 1‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), heCol_norm 1, mul_one]
    have hn2 : ‖(4 : ℝ) • eCol 2‖ = 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), heCol_norm 2, mul_one]
    have hq1_sc : (1 / 4 : ℝ)⁻¹ • ((1 / 4 : ℝ) • eCol 1) = eCol 1 := by
      rw [smul_smul]; norm_num
    rw [hn1, hq1_sc, tensor4Inner_smul_right_cx, heCol_inner 1 2]
    simp only [Fin.isValue, show (1 : Fin 4) ≠ 2 by decide, ↓reduceIte, mul_zero, zero_smul,
      sub_zero, hn2, smul_smul]
    norm_num
  have hh0_val : tegaHSubBlock A B 0 = ![![1 / 4, 0], ![0, 4]] := by
    rw [tegaHSubBlock_def]
    change globalQR2R (tegaMGSFinalRes (fun s : Fin 1 ↦ tegaPair A B s) (tegaWork A B 0)) = _
    rw [hmgs0, globalQR2R_def, rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one]
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), heCol_norm 1, mul_one,
      smul_smul, show (1 / 4 : ℝ)⁻¹ * (1 / 4) = 1 by norm_num, one_smul,
      tensor4Inner_smul_right_cx, heCol_inner 1 2]
    simp only [Fin.isValue, show (1 : Fin 4) ≠ 2 by decide, ↓reduceIte, mul_zero, zero_smul,
      sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), heCol_norm 2, mul_one]
    rfl
  have hh : ∀ r < 1, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1 := by
    intro r hr; obtain rfl : r = 0 := by omega
    rw [hh0_val]; norm_num
  have hB0 : rowBlockSlice (tegaBasis A B 1) 0 = eCol 0 := by
    rw [rowBlockSlice_tegaBasis]; change rowBlockSlice (tegaPair A B 0) 0 = _
    rw [hpair0, rowBlockSlice_rowBlock2_zero]
  have hB1 : rowBlockSlice (tegaBasis A B 1) 1 = eCol 3 := by
    rw [rowBlockSlice_tegaBasis]; change rowBlockSlice (tegaPair A B 0) 1 = _
    rw [hpair0, rowBlockSlice_rowBlock2_one]
  have hT₁ : tegaT A B 1 = ![![0, 1 / 4], ![0, 0]] := by
    rw [tegaT_def]; ext a b; rw [diamondProd_apply, rowBlockSlice_mul_left]
    fin_cases a <;> fin_cases b <;> dsimp
    · rw [hB0, hAe0, tensor4Inner_smul_right_cx, heCol_inner 0 1]; simp
    · rw [hB0, hB1, hAe3, tensor4Inner_smul_right_cx, heCol_inner 0 0]; simp
    · rw [hB1, hB0, hAe0, tensor4Inner_smul_right_cx, heCol_inner 3 1]; simp
    · rw [hB1, hAe3, tensor4Inner_smul_right_cx, heCol_inner 3 0]; simp
  have hTSub₁ : tegaTSubBlock A B 1 = ![![1 / 4, 0], ![0, 0]] := by
    rw [tegaTSubBlock_def]
    ext a b
    rw [diamondProd_apply, rowBlockSlice_mul_left, hpair1, hpair0]
    fin_cases a <;> fin_cases b <;> dsimp <;>
      simp only [rowBlockSlice_rowBlock2_zero, rowBlockSlice_rowBlock2_one]
    · rw [hAe0, tensor4Inner_smul_right_cx, heCol_inner 1 1]; simp
    · rw [hAe3, tensor4Inner_smul_right_cx, heCol_inner 1 0]; simp
    · rw [hAe0, tensor4Inner_smul_right_cx, heCol_inner 2 1]; simp
    · rw [hAe3, tensor4Inner_smul_right_cx, heCol_inner 2 0]; simp
  have hRHS₁ : extGlobalLyapRHS A B 1 = ![![1 / 2], ![0]] := by
    rw [(extGlobalLyapRHS_eq A B one_pos hω (fun r hr ↦ by omega)).1, hω_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  let Y : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 4, 0], ![0, 0]]
  have hY_symm : Yᵀ = Y := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hY_eq : Y - tegaT A B 1 * Y * (tegaT A B 1)ᵀ =
      extGlobalLyapRHS A B 1 * (extGlobalLyapRHS A B 1)ᵀ := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.sum_univ_one]
    rw [hT₁, hRHS₁]
    (fin_cases i <;> fin_cases j <;> simp [Y]); norm_num
  have hgal := (extGlobalLyap_galerkin_iff_of_dim_one hA B one_pos hω hh Y).mpr hY_eq
  have hbound := extGlobalLyap_res_norm_le_symm hA B one_pos hω hh hY_symm hY_eq
  have hE1 : tegaE 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hM01 : tegaT A B 1 * Y * tegaE 1 * (tegaTSubBlock A B 1)ᵀ = 0 := by
    ext i j
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.zero_apply]
    rw [hT₁, hE1, hTSub₁]
    fin_cases i <;> fin_cases j <;> simp [Y]
  let P0 : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 256, 0], ![0, 0]]
  have hYE : Y * tegaE 1 * (tegaTSubBlock A B 1)ᵀ = Matrix.of ![![1 / 16, 0], ![0, 0]] := by
    ext i j
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply]
    rw [hE1, hTSub₁]
    (fin_cases i <;> fin_cases j <;> simp [Y]); norm_num
  have hP_mat : (Y * tegaE 1 * (tegaTSubBlock A B 1)ᵀ)ᵀ *
      (Y * tegaE 1 * (tegaTSubBlock A B 1)ᵀ) = P0 := by
    rw [hYE]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply]
    (fin_cases i <;> fin_cases j <;> simp [P0]); norm_num
  have hprinted :
      Real.sqrt (2 * ‖tegaT A B 1 * Y * tegaE 1 * (tegaTSubBlock A B 1)ᵀ‖ ^ 2 +
        ‖(Y * tegaE 1 * (tegaTSubBlock A B 1)ᵀ)ᵀ *
          (Y * tegaE 1 * (tegaTSubBlock A B 1)ᵀ)‖ ^ 2) = 1 / 256 := by
    rw [hM01, hP_mat, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add]
    have hnorm : ‖P0‖ = 1 / 256 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 256),
        norm_sq_tensor4_eq_sum]
      simp only [Fin.sum_univ_two, P0, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hnorm, Real.sqrt_sq (by norm_num)]
  have hres_norm : ‖extGlobalLyapRes A B 1 Y‖ = 1 / 64 := by
    have hX1 : extGlobalLyapApprox A B 1 Y = B * Bᵀ := by
      rw [extGlobalLyapApprox_def, rowBlockSeq_mul_circledast_mul_transpose, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two, hB0, hB1]
      simp only [Y, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
      dsimp only [B]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      norm_num
    have hR1 : extGlobalLyapRes A B 1 Y = -((1 / 64 : ℝ) • (eCol 1 * (eCol 1)ᵀ)) := by
      rw [extGlobalLyapRes_def, hX1]
      have hBBt : B * Bᵀ = (1 / 4 : ℝ) • (eCol 0 * (eCol 0)ᵀ) := by
        dsimp only [B]
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        norm_num
      have hABBtA : A * (B * Bᵀ) * Aᵀ = (1 / 64 : ℝ) • (eCol 1 * (eCol 1)ᵀ) := by
        have hassoc : A * (eCol 0 * (eCol 0)ᵀ) * Aᵀ = (A * eCol 0) * (A * eCol 0)ᵀ := by
          simp only [Matrix.mul_assoc, Matrix.transpose_mul]
        rw [hBBt, Matrix.mul_smul, Matrix.smul_mul, hassoc, hAe0, Matrix.transpose_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
        norm_num
      rw [← hABBtA]
      abel
    have he1_norm : ‖eCol 1 * (eCol 1)ᵀ‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_tensor4_eq_sum]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four, eCol,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      norm_num
    rw [hR1, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64), he1_norm,
      mul_one]
  refine ⟨A, B, Y, hA, hSchur, hω.1, hω.2, hh, hY_symm, hY_eq, hgal, hbound, ?_⟩
  rw [hprinted, hres_norm]
  norm_num

/-- **Counterexample to the extraneous `E_mᵀ` factor on line 583 (`arXiv:2305.09361v1`)**:
for every `m ≥ 2`, the column index count of `T̄_m ∈ ℝ^{2(m+1) × 2m}` disagrees with the row index
count of `E_mᵀ ∈ ℝ^{2 × 2m}` (`2 * m ≠ 2`), and even if `T̄_m` is projected onto `E_m` via the
well-typed product `T̄_m * E_m * E_mᵀ ∈ ℝ^{2(m+1) × 2m}`, the resulting decomposition fails on a
6-dimensional TEGA witness `(A, B)` at `m = 2` satisfying all non-breakdown hypotheses. -/
theorem tega_decomp_stray_Em_counterexample :
    (∀ m : ℕ, 2 ≤ m → Fintype.card (Fin (2 * m)) ≠ Fintype.card (Fin 2)) ∧
    ∃ (A : Tensor4 3 2 3 2 ℝ) (B : Tensor4 3 2 1 1 ℝ),
      IsUnit A ∧
      0 < tegaOmega A B 0 0 ∧ 0 < tegaOmega A B 1 1 ∧
      (∀ r < 2, 0 < tegaHSubBlock A B r 0 0 ∧ 0 < tegaHSubBlock A B r 1 1) ∧
      A * tegaBasis A B 2 ≠
        tegaBasis A B 3 *
          circledast (tegaTBar A B 2 * tegaE 2 * (tegaE 2)ᵀ) (1 : Tensor4 1 1 1 1 ℝ) := by
  refine ⟨fun m hm ↦ by simp; omega, ?_⟩
  obtain ⟨A, B, hA, hω0, hω1, hh, hdiam, hdecomp⟩ := tega_witness
  refine ⟨A, B, hA, hω0, hω1, hh, fun hbad ↦ ?_⟩
  have hmat : tegaTBar A B 2 = tegaTBar A B 2 * tegaE 2 * (tegaE 2)ᵀ := by
    have heq := congrArg (diamondProd (tegaBasis A B 3)) (hdecomp.symm.trans hbad)
    simpa only [diamondProd_mul_circledast, hdiam, Matrix.one_mul] using heq
  have hcol0 : ∀ i : Fin 6, tegaTBar A B 2 i 0 = 0 := fun i ↦ by
    have hi := congr_fun (congr_fun hmat i) 0
    have hE0 : ∀ c : Fin 2, (tegaE 2)ᵀ c 0 = 0 := fun c ↦ by
      fin_cases c <;> simp [tegaE_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_two, hE0 0, hE0 1, mul_zero, mul_zero, add_zero] at hi
    exact hi
  have hsl0 : rowBlockSlice (A * tegaBasis A B 2) 0 = 0 := by
    rw [hdecomp, rowBlockSlice_mul_circledast_one]
    simp only [hcol0, zero_smul, Finset.sum_const_zero]
  have hAsl0 : A * rowBlockSlice (tegaBasis A B 2) 0 = 0 := by
    rwa [rowBlockSlice_mul_left] at hsl0
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hv0 : rowBlockSlice (tegaBasis A B 2) 0 = 0 := by
    have hm := congrArg (fun x : Tensor4 3 2 1 1 ℝ ↦ A⁻¹ * x) hAsl0
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.mul_zero] at hm
  have hd00 := congr_fun (congr_fun
    (tegaBasis_diamond_self A B ⟨hω0, hω1⟩ (fun r (hr : r < 1) ↦ hh r (by omega))) 0) 0
  rw [diamondProd_apply, hv0, tensor4Inner_def, Matrix.transpose_zero, Matrix.zero_mul,
    Matrix.trace_zero, Matrix.one_apply_eq] at hd00
  exact zero_ne_one hd00

end Papers.arxiv_2305_09361
