/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Zichao Di, "A Stochastic ADMM
   Algorithm for Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic
   Total Variation", arXiv:2301.02386 (v1), https://arxiv.org/abs/2301.02386, DOI:
   https://doi.org/10.1088/1361-6420/ad2cfa. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D

/-!
# Discrete Complex Operators, Gradient Norms, 2D Periodic Differences, and Unitary DFT

Core Euclidean-space operators and discrete transforms used by the AITV-regularized blind
ptychography formulation (`arXiv:2301.02386v1`, `main.tex`,
Section 2):

1. Complex set-valued and parameterized single-valued sign maps `signSet` and `sgnWith`, Hadamard
   product `vecMul`, and conjugation `vecConj`, plus `ℓ¹`, `ℓ^∞`, and Hilbert inner-product
   identities.
2. Pixelwise gradient-pair space `ℂ^{n²} × ℂ^{n²}`, isometric reordering `gradSplitEquiv`,
   anisotropic `ℓ¹`, isotropic `ℓ_{2,1}`, sup norms, and the weighted AITV penalty `aitvReg`.
3. Flattened 2D periodic discrete backward finite-difference operators `grad2DX` and `grad2DY`,
   gradient `grad2D`, transpose divergence `grad2DTranspose`, negative-semidefinite Laplacian
   `laplacian2D`, and the normalized unitary 2D DFT `dftEquiv`.

## Main declarations

- `signSet`, `sgnWith`, `vecMul`, `vecConj`, `inner_real_eq_sum`, `norm_sq_eq_sum_norm_sq`,
  `l1Norm`, `linfNorm`, `linfNorm_le_norm`, `complete_square_real`.
- `gradEntry`, `gradSplitEquiv`, `inner_real_gradPair_eq`, `l1NormGradPair`, `l21NormGradPair`,
  `linfNormGradPair`, `aitvReg`, `aitvReg_nonneg`, `continuous_aitvReg`.
- `torusEquiv`, `realMatrixCLM`, `inner_realMatrixCLM`, `grad2DXMatrix`, `grad2DYMatrix`,
  `laplacian2DMatrix`, `grad2DX`, `grad2DY`, `grad2D`, `grad2DTranspose`, `laplacian2D`,
  `laplacian2D_eq_neg_gradTranspose_comp_grad2D`, `inner_grad2D_eq_grad2DTranspose`,
  `norm_grad2D_le`, `norm_grad2DTranspose_le`, `norm_laplacian2D_le`, `grad2DX_apply_formula`,
  `grad2DY_apply_formula`, `dftEquiv`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.02386v1`):
- Complex sign (`lines 184–190`): `signSet`, `sgnWith`.
- Vector and gradient norms (`lines 191–197`): `l1Norm`, `linfNorm`, `gradEntry`,
  `l1NormGradPair`, `l21NormGradPair`, `linfNormGradPair`, `aitvReg`.
- Discrete 2D periodic gradient and Laplacian (`lines 198–219, 401`): `grad2DX`, `grad2DY`,
  `grad2D`, `grad2DTranspose`, `laplacian2D`, `laplacian2D_eq_neg_gradTranspose_comp_grad2D`,
  `grad2DX_apply_formula`, `grad2DY_apply_formula`.
- Unitary 2D DFT (`lines 226–229`): `dftEquiv`.
-/

@[expose] public section

open Filter Set Matrix
open scoped BigOperators InnerProductSpace Real Topology NNReal

namespace Papers.arxiv_2301_02386

/-! ### Complex Sign, Elementwise Operations, and Norms -/

section BasicComplexOps

/-- Set-valued complex sign multifunction `sgn(z)`: `{z / ‖z‖}` for `z ≠ 0` and the closed unit
disk `Metric.closedBall 0 1` for `z = 0`. -/
noncomputable def signSet (z : ℂ) : Set ℂ :=
  if z = 0 then Metric.closedBall 0 1 else {z / (‖z‖ : ℂ)}

theorem signSet_def (z : ℂ) :
    signSet z = if z = 0 then Metric.closedBall 0 1 else {z / (‖z‖ : ℂ)} := rfl

@[simp, grind =]
theorem mem_signSet_iff {z c : ℂ} :
    c ∈ signSet z ↔ (z = 0 ∧ ‖c‖ ≤ 1) ∨ (z ≠ 0 ∧ c = z / (‖z‖ : ℂ)) := by
  rw [signSet_def]
  by_cases hz : z = 0
  · simp [hz, Metric.mem_closedBall, dist_zero_right]
  · simp [hz]

theorem norm_le_one_of_mem_signSet {z c : ℂ} (hc : c ∈ signSet z) : ‖c‖ ≤ 1 := by
  rcases mem_signSet_iff.1 hc with ⟨_, hnorm⟩ | ⟨hz, rfl⟩
  · exact hnorm
  · have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']

theorem zero_mem_signSet_zero : (0 : ℂ) ∈ signSet 0 := by
  simp [mem_signSet_iff]

theorem div_norm_mem_signSet {z : ℂ} (hz : z ≠ 0) : z / (‖z‖ : ℂ) ∈ signSet z := by
  simp [mem_signSet_iff, hz]

/-- Single-valued complex sign `sgn(z)` parameterized by the chosen value `c₀ : ℂ` at `z = 0`. -/
noncomputable def sgnWith (c₀ z : ℂ) : ℂ :=
  if z = 0 then c₀ else z / (‖z‖ : ℂ)

theorem sgnWith_def (c₀ z : ℂ) :
    sgnWith c₀ z = if z = 0 then c₀ else z / (‖z‖ : ℂ) := rfl

@[simp, grind =]
theorem sgnWith_zero (c₀ : ℂ) : sgnWith c₀ 0 = c₀ := by
  simp [sgnWith_def]

@[simp, grind =]
theorem sgnWith_of_ne_zero (c₀ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    sgnWith c₀ z = z / (‖z‖ : ℂ) := by
  simp [sgnWith_def, hz]

theorem norm_sgnWith_of_ne_zero (c₀ : ℂ) {z : ℂ} (hz : z ≠ 0) : ‖sgnWith c₀ z‖ = 1 := by
  rw [sgnWith_of_ne_zero c₀ hz, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  exact div_self (norm_ne_zero_iff.2 hz)

theorem norm_sgnWith_le_one {c₀ : ℂ} (hc₀ : ‖c₀‖ ≤ 1) (z : ℂ) : ‖sgnWith c₀ z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simpa [hz] using hc₀
  · exact (norm_sgnWith_of_ne_zero c₀ hz).le

theorem sgnWith_mem_signSet {c₀ : ℂ} (hc₀ : ‖c₀‖ ≤ 1) (z : ℂ) : sgnWith c₀ z ∈ signSet z := by
  by_cases hz : z = 0
  · simp [hz, hc₀]
  · simp [hz]

theorem sgnWith_mul_norm (c₀ z : ℂ) : sgnWith c₀ z * (‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
    rw [sgnWith_of_ne_zero c₀ hz, div_mul_cancel₀ _ hne]

theorem norm_mul_sgnWith (c₀ z : ℂ) : (‖z‖ : ℂ) * sgnWith c₀ z = z := by
  rw [mul_comm, sgnWith_mul_norm]

/-- Elementwise (Hadamard) product `x ∘ y` on `EuclideanSpace ℂ (Fin d)`. -/
def vecMul {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ x i * y i)

theorem vecMul_def {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) :
    vecMul x y = WithLp.toLp 2 (fun i ↦ x i * y i) := rfl

@[simp, grind =]
theorem vecMul_apply {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    vecMul x y i = x i * y i := rfl

theorem vecMul_comm {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) : vecMul x y = vecMul y x := by
  ext i; simp [mul_comm]

theorem vecMul_assoc {d : ℕ} (x y z : EuclideanSpace ℂ (Fin d)) :
    vecMul (vecMul x y) z = vecMul x (vecMul y z) := by
  ext i; simp [mul_assoc]

@[simp]
theorem vecMul_zero {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) : vecMul x 0 = 0 := by
  ext i; simp

@[simp]
theorem zero_vecMul {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) : vecMul 0 x = 0 := by
  ext i; simp

theorem vecMul_add {d : ℕ} (x y z : EuclideanSpace ℂ (Fin d)) :
    vecMul x (y + z) = vecMul x y + vecMul x z := by
  ext i; simp [mul_add]

theorem add_vecMul {d : ℕ} (x y z : EuclideanSpace ℂ (Fin d)) :
    vecMul (x + y) z = vecMul x z + vecMul y z := by
  ext i; simp [add_mul]

theorem vecMul_sub {d : ℕ} (x y z : EuclideanSpace ℂ (Fin d)) :
    vecMul x (y - z) = vecMul x y - vecMul x z := by
  ext i; simp [mul_sub]

theorem sub_vecMul {d : ℕ} (x y z : EuclideanSpace ℂ (Fin d)) :
    vecMul (x - y) z = vecMul x z - vecMul y z := by
  ext i; simp [sub_mul]

theorem smul_vecMul_real {d : ℕ} (c : ℝ) (x y : EuclideanSpace ℂ (Fin d)) :
    c • vecMul x y = vecMul (c • x) y := by
  ext i; simp [mul_assoc]

theorem vecMul_smul_real {d : ℕ} (c : ℝ) (x y : EuclideanSpace ℂ (Fin d)) :
    c • vecMul x y = vecMul x (c • y) := by
  ext i; simp; ring

/-- Elementwise complex conjugate `x^*` on `EuclideanSpace ℂ (Fin d)`. -/
def vecConj {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ star (x i))

theorem vecConj_def {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    vecConj x = WithLp.toLp 2 (fun i ↦ star (x i)) := rfl

@[simp, grind =]
theorem vecConj_apply {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    vecConj x i = star (x i) := rfl

@[simp]
theorem vecConj_zero {d : ℕ} : vecConj (0 : EuclideanSpace ℂ (Fin d)) = 0 := by
  ext i; simp

@[simp]
theorem vecConj_vecConj {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    vecConj (vecConj x) = x := by
  ext i; simp

theorem inner_real_eq_sum {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) :
    ⟪x, y⟫_ℝ = ∑ i : Fin d, (star (x i) * y i).re := by
  simp only [PiLp.inner_apply, Complex.inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.star_def, neg_mul,
    sub_neg_eq_add]
  ring

theorem norm_sq_eq_sum_norm_sq {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, ‖x i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]

theorem inner_vecMul_left_real {d : ℕ} (a u v : EuclideanSpace ℂ (Fin d)) :
    ⟪vecMul a u, v⟫_ℝ = ⟪u, vecMul (vecConj a) v⟫_ℝ := by
  rw [inner_real_eq_sum, inner_real_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [vecMul_apply, vecConj_apply, star_mul']
  congr 1; ring

theorem inner_vecMul_right_real {d : ℕ} (u a v : EuclideanSpace ℂ (Fin d)) :
    ⟪u, vecMul a v⟫_ℝ = ⟪vecMul (vecConj a) u, v⟫_ℝ := by
  rw [real_inner_comm, inner_vecMul_left_real, real_inner_comm]

/-- Completing the square `⟪a, b⟫_ℝ + β / 2 * ‖b‖² = β / 2 * ‖b + β⁻¹ • a‖² - 1 / (2 * β) * ‖a‖²`
in any real inner product space for `β ≠ 0`. -/
theorem complete_square_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} (hβ : β ≠ 0) (a b : H) :
    ⟪a, b⟫_ℝ + β / 2 * ‖b‖ ^ 2 =
      β / 2 * ‖b + β⁻¹ • a‖ ^ 2 - 1 / (2 * β) * ‖a‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm b a, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp [hβ]
  ring

/-- Complex `ℓ¹` norm `‖x‖₁ = ∑ i, ‖x i‖` on `EuclideanSpace ℂ (Fin d)`. -/
noncomputable def l1Norm {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) : ℝ :=
  ∑ i : Fin d, ‖x i‖

theorem l1Norm_def {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    l1Norm x = ∑ i : Fin d, ‖x i‖ := rfl

theorem l1Norm_nonneg {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp]
theorem l1Norm_zero {d : ℕ} : l1Norm (0 : EuclideanSpace ℂ (Fin d)) = 0 := by
  simp [l1Norm_def]

theorem norm_le_l1Norm {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) : ‖x‖ ≤ l1Norm x := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (l1Norm_nonneg x) ?_
  have hsum_sq : (l1Norm x) ^ 2 =
      ∑ i : Fin d, ‖x i‖ ^ 2 +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, ‖x i‖ * ‖x j‖ := by
    rw [l1Norm_def, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖x i‖ * ‖x j‖) (Finset.mem_univ i), sq]
  rw [norm_sq_eq_sum_norm_sq, hsum_sq]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Complex `ℓ^∞` norm `‖x‖_∞ = max_i ‖x i‖` on `EuclideanSpace ℂ (Fin d)` (`0` when `d = 0`). -/
noncomputable def linfNorm {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) : ℝ :=
  ((Finset.univ.sup (fun i : Fin d ↦ ‖x i‖₊) : ℝ≥0) : ℝ)

theorem linfNorm_def {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    linfNorm x = ((Finset.univ.sup (fun i : Fin d ↦ ‖x i‖₊) : ℝ≥0) : ℝ) := rfl

theorem linfNorm_nonneg {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) : 0 ≤ linfNorm x :=
  NNReal.coe_nonneg _

@[simp]
theorem linfNorm_zero {d : ℕ} : linfNorm (0 : EuclideanSpace ℂ (Fin d)) = 0 := by
  simp [linfNorm_def]

theorem norm_apply_le_linfNorm {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    ‖x i‖ ≤ linfNorm x := by
  change ((‖x i‖₊ : ℝ≥0) : ℝ) ≤ _
  rw [linfNorm_def]
  exact_mod_cast Finset.le_sup (f := fun j : Fin d ↦ ‖x j‖₊) (Finset.mem_univ i)

theorem linfNorm_le_iff {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) {c : ℝ} (hc : 0 ≤ c) :
    linfNorm x ≤ c ↔ ∀ i : Fin d, ‖x i‖ ≤ c := by
  constructor
  · intro h i
    exact (norm_apply_le_linfNorm x i).trans h
  · intro h
    rw [linfNorm_def, ← Real.coe_toNNReal c hc, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    exact_mod_cast (h i).trans_eq (Real.coe_toNNReal c hc).symm

theorem linfNorm_le_norm {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) : linfNorm x ≤ ‖x‖ := by
  rw [linfNorm_le_iff _ (norm_nonneg x)]
  intro i
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
  rw [norm_sq_eq_sum_norm_sq]
  exact Finset.single_le_sum (f := fun j : Fin d ↦ ‖x j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

theorem exists_norm_eq_linfNorm {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℂ (Fin d)) :
    ∃ i : Fin d, ‖x i‖ = linfNorm x ∧ ∀ j : Fin d, ‖x j‖ ≤ ‖x i‖ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin d ↦ ‖x j‖₊)
  have hsup : (Finset.univ.sup fun j : Fin d ↦ ‖x j‖₊) = ‖x i‖₊ := by
    rw [← Finset.sup'_eq_sup Finset.univ_nonempty, hi]
  refine ⟨i, ?_, fun j ↦ ?_⟩
  · change ((‖x i‖₊ : ℝ≥0) : ℝ) = _
    rw [linfNorm_def, hsup]
  · change ((‖x j‖₊ : ℝ≥0) : ℝ) ≤ ((‖x i‖₊ : ℝ≥0) : ℝ)
    rw [NNReal.coe_le_coe, ← hsup]
    exact Finset.le_sup (f := fun k : Fin d ↦ ‖x k‖₊) (Finset.mem_univ j)

theorem norm_vecMul_le_linfNorm_mul {d : ℕ} (a x : EuclideanSpace ℂ (Fin d)) :
    ‖vecMul a x‖ ≤ linfNorm a * ‖x‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (linfNorm_nonneg a) (norm_nonneg x)) ?_
  calc ‖vecMul a x‖ ^ 2
      = ∑ i : Fin d, (‖a i‖ * ‖x i‖) ^ 2 := by
        rw [norm_sq_eq_sum_norm_sq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [vecMul_apply, norm_mul]
    _ ≤ ∑ i : Fin d, (linfNorm a * ‖x i‖) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : 0 ≤ ‖a i‖ * ‖x i‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have h2 : ‖a i‖ * ‖x i‖ ≤ linfNorm a * ‖x i‖ :=
          mul_le_mul_of_nonneg_right (norm_apply_le_linfNorm a i) (norm_nonneg _)
        exact pow_le_pow_left₀ h1 h2 2
    _ = (linfNorm a * ‖x‖) ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum, ← norm_sq_eq_sum_norm_sq]

theorem norm_le_sqrt_card_mul_linfNorm {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    ‖x‖ ≤ Real.sqrt d * linfNorm x := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg d) (linfNorm_nonneg x)) ?_
  calc ‖x‖ ^ 2 = ∑ _i : Fin d, ‖x _i‖ ^ 2 := norm_sq_eq_sum_norm_sq x
    _ ≤ ∑ _i : Fin d, (linfNorm x) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_linfNorm x i) 2
    _ = (Real.sqrt d * linfNorm x) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg d)]

end BasicComplexOps

/-! ### Gradient-Pair Space and AITV Penalty -/

section GradPairOps

/-- Pixel `i` gradient vector `p_i = (p_x(i), p_y(i)) ∈ ℂ²` of
`p = (p_x, p_y) ∈ ℂ^{n²} × ℂ^{n²}`. -/
def gradEntry {n : ℕ} (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (i : Fin (n * n)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then p 0 i else p 1 i)

theorem gradEntry_def {n : ℕ} (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))))
    (i : Fin (n * n)) :
    gradEntry p i = WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then p 0 i else p 1 i) := rfl

@[simp, grind =]
theorem gradEntry_apply_zero {n : ℕ}
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) (i : Fin (n * n)) :
    gradEntry p i 0 = p 0 i := rfl

@[simp, grind =]
theorem gradEntry_apply_one {n : ℕ}
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) (i : Fin (n * n)) :
    gradEntry p i 1 = p 1 i := rfl

@[simp]
theorem gradEntry_add {n : ℕ}
    (p q : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) (i : Fin (n * n)) :
    gradEntry (p + q) i = gradEntry p i + gradEntry q i := by
  ext k; fin_cases k <;> simp [gradEntry_def]

@[simp]
theorem gradEntry_smul_real {n : ℕ} (c : ℝ)
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) (i : Fin (n * n)) :
    gradEntry (c • p) i = c • gradEntry p i := by
  ext k; fin_cases k <;> simp [gradEntry_def]

theorem norm_sq_gradEntry {n : ℕ}
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) (i : Fin (n * n)) :
    ‖gradEntry p i‖ ^ 2 = ‖p 0 i‖ ^ 2 + ‖p 1 i‖ ^ 2 := by
  rw [norm_sq_eq_sum_norm_sq, Fin.sum_univ_two, gradEntry_apply_zero, gradEntry_apply_one]

theorem l1Norm_gradEntry {n : ℕ}
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) (i : Fin (n * n)) :
    l1Norm (gradEntry p i) = ‖p 0 i‖ + ‖p 1 i‖ := by
  rw [l1Norm_def, Fin.sum_univ_two, gradEntry_apply_zero, gradEntry_apply_one]

/-- Pixelwise reordering equivalence
`(p_x, p_y) ∈ (ℂ^{n²})² ≃ₗᵢ[ℝ] (i ↦ (p_x(i), p_y(i))) ∈ (ℂ²)^{n²}`. -/
def gradSplitEquiv (n : ℕ) :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) ≃ₗᵢ[ℝ]
      PiLp 2 (fun _ : Fin (n * n) ↦ EuclideanSpace ℂ (Fin 2)) where
  toFun p := WithLp.toLp 2 (fun i ↦ gradEntry p i)
  invFun q := WithLp.toLp 2 (fun k ↦ WithLp.toLp 2 (fun i ↦ if k = 0 then q i 0 else q i 1))
  left_inv p := by
    ext k i; fin_cases k <;> simp
  right_inv q := by
    ext i k; fin_cases k <;> simp [gradEntry_def]
  map_add' p q := by
    ext i k; fin_cases k <;> simp
  map_smul' c p := by
    ext i k; fin_cases k <;> simp
  norm_map' p := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    refine congrArg Real.sqrt ?_
    calc ∑ i : Fin (n * n), ‖gradEntry p i‖ ^ 2
        = ∑ i : Fin (n * n), (‖p 0 i‖ ^ 2 + ‖p 1 i‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ norm_sq_gradEntry p i
      _ = ∑ i : Fin (n * n), ‖p 0 i‖ ^ 2 + ∑ i : Fin (n * n), ‖p 1 i‖ ^ 2 :=
          Finset.sum_add_distrib
      _ = ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 := by
          rw [norm_sq_eq_sum_norm_sq, norm_sq_eq_sum_norm_sq]
      _ = ∑ k : Fin 2, ‖p k‖ ^ 2 := (Fin.sum_univ_two fun k ↦ ‖p k‖ ^ 2).symm

@[simp, grind =]
theorem gradSplitEquiv_apply (n : ℕ)
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) (i : Fin (n * n)) :
    gradSplitEquiv n p i = gradEntry p i := rfl

@[simp, grind =]
theorem gradSplitEquiv_symm_apply_zero (n : ℕ)
    (q : PiLp 2 (fun _ : Fin (n * n) ↦ EuclideanSpace ℂ (Fin 2))) (i : Fin (n * n)) :
    (gradSplitEquiv n).symm q 0 i = q i 0 := rfl

@[simp, grind =]
theorem gradSplitEquiv_symm_apply_one (n : ℕ)
    (q : PiLp 2 (fun _ : Fin (n * n) ↦ EuclideanSpace ℂ (Fin 2))) (i : Fin (n * n)) :
    (gradSplitEquiv n).symm q 1 i = q i 1 := rfl

theorem inner_real_gradPair_eq {n : ℕ}
    (p q : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    ⟪p, q⟫_ℝ = ⟪p 0, q 0⟫_ℝ + ⟪p 1, q 1⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- Anisotropic `ℓ¹` norm `‖p‖₁ = ∑ i, (‖p_x(i)‖ + ‖p_y(i)‖)` on `ℂ^{n²} × ℂ^{n²}`. -/
noncomputable def l1NormGradPair {n : ℕ}
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) : ℝ :=
  ∑ i : Fin (n * n), l1Norm (gradEntry p i)

theorem l1NormGradPair_def {n : ℕ}
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    l1NormGradPair p = ∑ i : Fin (n * n), l1Norm (gradEntry p i) := rfl

theorem l1NormGradPair_eq_sum {n : ℕ}
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    l1NormGradPair p = ∑ i : Fin (n * n), (‖p 0 i‖ + ‖p 1 i‖) :=
  Finset.sum_congr rfl fun i _ ↦ l1Norm_gradEntry p i

/-- Isotropic `ℓ_{2,1}` norm `‖p‖_{2,1} = ∑ i, √(‖p_x(i)‖² + ‖p_y(i)‖²)` on `ℂ^{n²} × ℂ^{n²}`. -/
noncomputable def l21NormGradPair {n : ℕ}
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) : ℝ :=
  ∑ i : Fin (n * n), ‖gradEntry p i‖

theorem l21NormGradPair_def {n : ℕ}
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    l21NormGradPair p = ∑ i : Fin (n * n), ‖gradEntry p i‖ := rfl

/-- Sup norm `‖p‖_∞ = max (‖p_x‖_∞) (‖p_y‖_∞)` on `ℂ^{n²} × ℂ^{n²}`. -/
noncomputable def linfNormGradPair {n : ℕ}
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) : ℝ :=
  max (linfNorm (p 0)) (linfNorm (p 1))

theorem linfNormGradPair_def {n : ℕ}
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    linfNormGradPair p = max (linfNorm (p 0)) (linfNorm (p 1)) := rfl

theorem linfNorm_gradEntry_le_linfNormGradPair {n : ℕ}
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) (i : Fin (n * n)) :
    linfNorm (gradEntry p i) ≤ linfNormGradPair p := by
  rw [linfNormGradPair_def, linfNorm_le_iff _ (le_max_of_le_left (linfNorm_nonneg (p 0)))]
  intro k
  fin_cases k
  · exact (norm_apply_le_linfNorm (p 0) i).trans (le_max_left _ _)
  · exact (norm_apply_le_linfNorm (p 1) i).trans (le_max_right _ _)

theorem linfNormGradPair_le_norm {n : ℕ}
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    linfNormGradPair p ≤ ‖p‖ := by
  have hp01 : ∀ k : Fin 2, ‖p k‖ ≤ ‖p‖ := fun k ↦ by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg p) ?_
    rw [PiLp.norm_sq_eq_of_L2 _ p, Fin.sum_univ_two]
    fin_cases k
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  exact max_le ((linfNorm_le_norm (p 0)).trans (hp01 0))
    ((linfNorm_le_norm (p 1)).trans (hp01 1))

/-- Weighted difference of anisotropic and isotropic total variation penalty
`‖p‖₁ - α ‖p‖_{2,1}`. -/
noncomputable def aitvReg {n : ℕ} (α : ℝ)
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) : ℝ :=
  l1NormGradPair p - α * l21NormGradPair p

theorem aitvReg_def {n : ℕ} (α : ℝ)
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    aitvReg α p = l1NormGradPair p - α * l21NormGradPair p := rfl

theorem aitvReg_eq_sum {n : ℕ} (α : ℝ)
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    aitvReg α p = ∑ i : Fin (n * n), (l1Norm (gradEntry p i) - α * ‖gradEntry p i‖) := by
  rw [aitvReg_def, l1NormGradPair_def, l21NormGradPair_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib]

theorem aitvReg_nonneg {n : ℕ} {α : ℝ} (hα : α ≤ 1)
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    0 ≤ aitvReg α p := by
  rw [aitvReg_eq_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hle := norm_le_l1Norm (gradEntry p i)
  have h1 : α * ‖gradEntry p i‖ ≤ 1 * ‖gradEntry p i‖ :=
    mul_le_mul_of_nonneg_right hα (norm_nonneg _)
  linarith

theorem continuous_aitvReg {n : ℕ} (α : ℝ) :
    Continuous (aitvReg α : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) → ℝ) := by
  have h1 : Continuous (l1NormGradPair :
      PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) → ℝ) := by
    simp_rw [funext l1NormGradPair_eq_sum]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((PiLp.continuous_apply 2 _ i).comp (PiLp.continuous_apply 2 _ 0)).norm.add
      ((PiLp.continuous_apply 2 _ i).comp (PiLp.continuous_apply 2 _ 1)).norm
  have h2 : Continuous (l21NormGradPair :
      PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) → ℝ) := by
    simp_rw [funext l21NormGradPair_def]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((PiLp.continuous_apply 2 _ i).comp (gradSplitEquiv n).continuous).norm
  rw [show (aitvReg α :
      PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) → ℝ) =
      fun p ↦ l1NormGradPair p - α * l21NormGradPair p from funext (aitvReg_def α)]
  exact h1.sub (continuous_const.mul h2)

end GradPairOps

/-! ### 2D Periodic Finite-Difference Gradient, Laplacian, and Unitary DFT -/

section DiscreteOperators

/-- Identification of row-major flattened indices `Fin (n * n)` with the discrete torus
`ZMod n × ZMod n`. -/
def torusEquiv (n : ℕ) [NeZero n] : Fin (n * n) ≃ ZMod n × ZMod n :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (ZMod.finEquiv n).toEquiv (ZMod.finEquiv n).toEquiv)

theorem torusEquiv_def (n : ℕ) [NeZero n] :
    torusEquiv n =
      finProdFinEquiv.symm.trans
        (Equiv.prodCongr (ZMod.finEquiv n).toEquiv (ZMod.finEquiv n).toEquiv) := rfl

/-- Real matrix `M : Matrix (Fin a) (Fin b) ℝ` acting `ℝ`-linearly on complex Euclidean spaces
`EuclideanSpace ℂ (Fin b) →L[ℝ] EuclideanSpace ℂ (Fin a)`. -/
noncomputable def realMatrixCLM {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    EuclideanSpace ℂ (Fin b) →L[ℝ] EuclideanSpace ℂ (Fin a) :=
  { toFun := fun x ↦ WithLp.toLp 2 ((M.map Complex.ofReal) *ᵥ x.ofLp)
    map_add' := fun x y ↦ by ext i; simp [mulVec_add]
    map_smul' := fun c x ↦ by
      ext i
      simp only [RingHom.id_apply, PiLp.smul_apply, Complex.real_smul, mulVec, dotProduct,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((M i j : ℝ) : ℂ) * ((c : ℂ) * x j) = (c : ℂ) * (((M i j : ℝ) : ℂ) * x j)
      ring
    cont := by
      refine Continuous.comp (PiLp.continuous_toLp 2 _) (continuous_pi fun i ↦ ?_)
      simp only [mulVec, dotProduct]
      refine continuous_finsetSum _ fun j _ ↦ ?_
      exact continuous_const.mul
        ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) j).comp continuous_id) }

theorem realMatrixCLM_def {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (x : EuclideanSpace ℂ (Fin b)) :
    realMatrixCLM M x = WithLp.toLp 2 ((M.map Complex.ofReal) *ᵥ x.ofLp) := rfl

@[simp, grind =]
theorem realMatrixCLM_apply {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (x : EuclideanSpace ℂ (Fin b)) (i : Fin a) :
    realMatrixCLM M x i = ∑ j : Fin b, (M i j : ℂ) * x j := rfl

theorem inner_realMatrixCLM {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (x : EuclideanSpace ℂ (Fin b)) (y : EuclideanSpace ℂ (Fin a)) :
    ⟪realMatrixCLM M x, y⟫_ℝ = ⟪x, realMatrixCLM Mᵀ y⟫_ℝ := by
  rw [inner_real_eq_sum, inner_real_eq_sum]
  simp_rw [realMatrixCLM_apply, transpose_apply, star_sum, star_mul', Complex.star_def,
    Complex.conj_ofReal, ← Complex.star_def, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  ring

theorem realMatrixCLM_mul {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) (x : EuclideanSpace ℂ (Fin c)) :
    realMatrixCLM A (realMatrixCLM B x) = realMatrixCLM (A * B) x := by
  ext i
  change ((A.map (Complex.ofRealHom : ℝ →+* ℂ)) *ᵥ
      ((B.map (Complex.ofRealHom : ℝ →+* ℂ)) *ᵥ x.ofLp)) i =
    (((A * B).map (Complex.ofRealHom : ℝ →+* ℂ)) *ᵥ x.ofLp) i
  rw [mulVec_mulVec, ← Matrix.map_mul]

/-- Flattened 2D periodic backward horizontal difference matrix on `Fin (n * n)`. -/
def grad2DXMatrix (n : ℕ) [NeZero n] : Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  Matrix.reindex (torusEquiv n).symm (torusEquiv n).symm (Matrix.periodicBackwardDiffX n)

theorem grad2DXMatrix_def (n : ℕ) [NeZero n] :
    grad2DXMatrix n =
      Matrix.reindex (torusEquiv n).symm (torusEquiv n).symm (Matrix.periodicBackwardDiffX n) :=
  rfl

/-- Flattened 2D periodic backward vertical difference matrix on `Fin (n * n)`. -/
def grad2DYMatrix (n : ℕ) [NeZero n] : Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  Matrix.reindex (torusEquiv n).symm (torusEquiv n).symm (Matrix.periodicBackwardDiffY n)

theorem grad2DYMatrix_def (n : ℕ) [NeZero n] :
    grad2DYMatrix n =
      Matrix.reindex (torusEquiv n).symm (torusEquiv n).symm (Matrix.periodicBackwardDiffY n) :=
  rfl

/-- Flattened negative 2D periodic Laplacian matrix `-L_{2D}` on `Fin (n * n)`,
matching `Δ = -∇^⊤ ∇`. -/
def laplacian2DMatrix (n : ℕ) [NeZero n] : Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  -(Matrix.reindex (torusEquiv n).symm (torusEquiv n).symm (Matrix.periodicLaplacian2D n))

theorem laplacian2DMatrix_def (n : ℕ) [NeZero n] :
    laplacian2DMatrix n =
      -(Matrix.reindex (torusEquiv n).symm (torusEquiv n).symm (Matrix.periodicLaplacian2D n)) :=
  rfl

/-- Horizontal discrete difference operator `∇_x : ℂ^{n²} →L[ℝ] ℂ^{n²}`. -/
noncomputable def grad2DX (n : ℕ) [NeZero n] :
    EuclideanSpace ℂ (Fin (n * n)) →L[ℝ] EuclideanSpace ℂ (Fin (n * n)) :=
  realMatrixCLM (grad2DXMatrix n)

theorem grad2DX_def (n : ℕ) [NeZero n] : grad2DX n = realMatrixCLM (grad2DXMatrix n) := rfl

@[simp, grind =]
theorem grad2DX_apply (n : ℕ) [NeZero n] (z : EuclideanSpace ℂ (Fin (n * n))) (i : Fin (n * n)) :
    grad2DX n z i = ∑ j : Fin (n * n), (grad2DXMatrix n i j : ℂ) * z j := rfl

/-- Vertical discrete difference operator `∇_y : ℂ^{n²} →L[ℝ] ℂ^{n²}`. -/
noncomputable def grad2DY (n : ℕ) [NeZero n] :
    EuclideanSpace ℂ (Fin (n * n)) →L[ℝ] EuclideanSpace ℂ (Fin (n * n)) :=
  realMatrixCLM (grad2DYMatrix n)

theorem grad2DY_def (n : ℕ) [NeZero n] : grad2DY n = realMatrixCLM (grad2DYMatrix n) := rfl

@[simp, grind =]
theorem grad2DY_apply (n : ℕ) [NeZero n] (z : EuclideanSpace ℂ (Fin (n * n))) (i : Fin (n * n)) :
    grad2DY n z i = ∑ j : Fin (n * n), (grad2DYMatrix n i j : ℂ) * z j := rfl

/-- Discrete gradient operator `∇ z = (∇_x z, ∇_y z)`. -/
noncomputable def grad2D (n : ℕ) [NeZero n] :
    EuclideanSpace ℂ (Fin (n * n)) →L[ℝ]
      PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) :=
  { toFun := fun z ↦ WithLp.toLp 2 (fun k ↦ if k = 0 then grad2DX n z else grad2DY n z)
    map_add' := fun x y ↦ by ext k i; fin_cases k <;> simp
    map_smul' := fun c x ↦ by ext k i; fin_cases k <;> simp [map_smul]
    cont := by
      refine Continuous.comp (PiLp.continuous_toLp 2 _) (continuous_pi fun k ↦ ?_)
      fin_cases k
      · exact (grad2DX n).continuous
      · exact (grad2DY n).continuous }

theorem grad2D_def (n : ℕ) [NeZero n] (z : EuclideanSpace ℂ (Fin (n * n))) :
    grad2D n z = WithLp.toLp 2 (fun k ↦ if k = 0 then grad2DX n z else grad2DY n z) := rfl

@[simp, grind =]
theorem grad2D_apply_zero (n : ℕ) [NeZero n] (z : EuclideanSpace ℂ (Fin (n * n))) :
    grad2D n z 0 = grad2DX n z := rfl

@[simp, grind =]
theorem grad2D_apply_one (n : ℕ) [NeZero n] (z : EuclideanSpace ℂ (Fin (n * n))) :
    grad2D n z 1 = grad2DY n z := rfl

/-- Real-transpose divergence operator `∇^⊤ (p_x, p_y) = ∇_x^⊤ p_x + ∇_y^⊤ p_y`. -/
noncomputable def grad2DTranspose (n : ℕ) [NeZero n] :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n))) →L[ℝ]
      EuclideanSpace ℂ (Fin (n * n)) :=
  { toFun := fun p ↦ realMatrixCLM (grad2DXMatrix n)ᵀ (p 0) + realMatrixCLM (grad2DYMatrix n)ᵀ (p 1)
    map_add' := fun p q ↦ by
      simp only [PiLp.add_apply, map_add]
      abel
    map_smul' := fun c p ↦ by
      simp only [RingHom.id_apply, PiLp.smul_apply, map_smul, smul_add]
    cont :=
      ((realMatrixCLM (grad2DXMatrix n)ᵀ).continuous.comp (PiLp.continuous_apply 2 _ 0)).add
        ((realMatrixCLM (grad2DYMatrix n)ᵀ).continuous.comp (PiLp.continuous_apply 2 _ 1)) }

theorem grad2DTranspose_def (n : ℕ) [NeZero n]
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    grad2DTranspose n p =
      realMatrixCLM (grad2DXMatrix n)ᵀ (p 0) + realMatrixCLM (grad2DYMatrix n)ᵀ (p 1) := rfl

/-- Negative-semidefinite 2D periodic Laplacian `Δ = -∇^⊤ ∇`. -/
noncomputable def laplacian2D (n : ℕ) [NeZero n] :
    EuclideanSpace ℂ (Fin (n * n)) →L[ℝ] EuclideanSpace ℂ (Fin (n * n)) :=
  realMatrixCLM (laplacian2DMatrix n)

theorem laplacian2D_def (n : ℕ) [NeZero n] :
    laplacian2D n = realMatrixCLM (laplacian2DMatrix n) := rfl

private lemma reindex_mul_self {n : ℕ} [NeZero n] (e : ZMod n × ZMod n ≃ Fin (n * n))
    (A B : Matrix (ZMod n × ZMod n) (ZMod n × ZMod n) ℝ) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma laplacian2DMatrix_eq_neg_transpose_mul (n : ℕ) [NeZero n] :
    laplacian2DMatrix n =
      -((grad2DXMatrix n)ᵀ * grad2DXMatrix n + (grad2DYMatrix n)ᵀ * grad2DYMatrix n) := by
  have hx' : (Matrix.periodicBackwardDiffX n)ᵀ * Matrix.periodicBackwardDiffX n =
      (Matrix.periodicDiffX n)ᵀ * Matrix.periodicDiffX n := by
    have hcomm := Matrix.periodicDiffX_mul_periodicBackwardDiffX_comm n
    rw [Matrix.periodicBackwardDiffX_eq_neg_transpose] at hcomm ⊢
    rw [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [Matrix.mul_neg, Matrix.neg_mul] at hcomm
    exact neg_inj.mp hcomm
  have hy' : (Matrix.periodicBackwardDiffY n)ᵀ * Matrix.periodicBackwardDiffY n =
      (Matrix.periodicDiffY n)ᵀ * Matrix.periodicDiffY n := by
    have hcomm := Matrix.periodicDiffY_mul_periodicBackwardDiffY_comm n
    rw [Matrix.periodicBackwardDiffY_eq_neg_transpose] at hcomm ⊢
    rw [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [Matrix.mul_neg, Matrix.neg_mul] at hcomm
    exact neg_inj.mp hcomm
  rw [laplacian2DMatrix_def, grad2DXMatrix_def, grad2DYMatrix_def,
    Matrix.transpose_reindex, Matrix.transpose_reindex, reindex_mul_self, reindex_mul_self]
  ext i j
  simp only [Matrix.neg_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.periodicLaplacian2D_def, hx', hy']

theorem laplacian2D_eq_neg_gradTranspose_comp_grad2D (n : ℕ) [NeZero n]
    (z : EuclideanSpace ℂ (Fin (n * n))) :
    laplacian2D n z = -(grad2DTranspose n (grad2D n z)) := by
  rw [laplacian2D_def, laplacian2DMatrix_eq_neg_transpose_mul, grad2DTranspose_def,
    grad2D_apply_zero, grad2D_apply_one, grad2DX_def, grad2DY_def,
    realMatrixCLM_mul, realMatrixCLM_mul]
  ext i
  rw [realMatrixCLM_def]
  change (((-((grad2DXMatrix n)ᵀ * grad2DXMatrix n +
      (grad2DYMatrix n)ᵀ * grad2DYMatrix n)).map Complex.ofReal) *ᵥ z.ofLp) i = _
  rw [Matrix.map_neg Complex.ofReal Complex.ofReal_neg,
    Matrix.map_add Complex.ofReal Complex.ofReal_add, Matrix.neg_mulVec, Matrix.add_mulVec,
    Pi.neg_apply, Pi.add_apply]
  rfl

theorem inner_grad2D_eq_grad2DTranspose (n : ℕ) [NeZero n]
    (z : EuclideanSpace ℂ (Fin (n * n)))
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    ⟪grad2D n z, p⟫_ℝ = ⟪z, grad2DTranspose n p⟫_ℝ := by
  rw [inner_real_gradPair_eq, grad2D_apply_zero, grad2D_apply_one, grad2DX_def, grad2DY_def,
    inner_realMatrixCLM, inner_realMatrixCLM, ← inner_add_right, grad2DTranspose_def]

private lemma grad2DX_mulVec_real (n : ℕ) [NeZero n] (u : Fin (n * n) → ℝ) :
    ∑ k : Fin (n * n), (grad2DXMatrix n *ᵥ u) k ^ 2 ≤ 4 * ∑ k : Fin (n * n), u k ^ 2 := by
  have heq : grad2DXMatrix n *ᵥ u =
      (Matrix.periodicBackwardDiffX n *ᵥ (u ∘ (torusEquiv n).symm)) ∘ torusEquiv n := by
    ext k
    simp only [grad2DXMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply, mulVec, dotProduct]
    exact Fintype.sum_equiv (torusEquiv n) _ _ fun j ↦ by simp
  rw [heq]
  calc ∑ k : Fin (n * n), ((Matrix.periodicBackwardDiffX n *ᵥ (u ∘ (torusEquiv n).symm))
        (torusEquiv n k)) ^ 2
      = ∑ p : ZMod n × ZMod n,
          (Matrix.periodicBackwardDiffX n *ᵥ (u ∘ (torusEquiv n).symm)) p ^ 2 :=
        Fintype.sum_equiv (torusEquiv n) _ _ fun _ ↦ rfl
    _ ≤ 4 * ∑ p : ZMod n × ZMod n, (u ((torusEquiv n).symm p)) ^ 2 :=
        Matrix.sum_sq_periodicBackwardDiffX_mulVec_le n (u ∘ (torusEquiv n).symm)
    _ = 4 * ∑ k : Fin (n * n), u k ^ 2 := by
        rw [Equiv.sum_comp (torusEquiv n).symm (fun k ↦ u k ^ 2)]

private lemma grad2DY_mulVec_real (n : ℕ) [NeZero n] (u : Fin (n * n) → ℝ) :
    ∑ k : Fin (n * n), (grad2DYMatrix n *ᵥ u) k ^ 2 ≤ 4 * ∑ k : Fin (n * n), u k ^ 2 := by
  have heq : grad2DYMatrix n *ᵥ u =
      (Matrix.periodicBackwardDiffY n *ᵥ (u ∘ (torusEquiv n).symm)) ∘ torusEquiv n := by
    ext k
    simp only [grad2DYMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply, mulVec, dotProduct]
    exact Fintype.sum_equiv (torusEquiv n) _ _ fun j ↦ by simp
  rw [heq]
  calc ∑ k : Fin (n * n), ((Matrix.periodicBackwardDiffY n *ᵥ (u ∘ (torusEquiv n).symm))
        (torusEquiv n k)) ^ 2
      = ∑ p : ZMod n × ZMod n,
          (Matrix.periodicBackwardDiffY n *ᵥ (u ∘ (torusEquiv n).symm)) p ^ 2 :=
        Fintype.sum_equiv (torusEquiv n) _ _ fun _ ↦ rfl
    _ ≤ 4 * ∑ p : ZMod n × ZMod n, (u ((torusEquiv n).symm p)) ^ 2 :=
        Matrix.sum_sq_periodicBackwardDiffY_mulVec_le n (u ∘ (torusEquiv n).symm)
    _ = 4 * ∑ k : Fin (n * n), u k ^ 2 := by
        rw [Equiv.sum_comp (torusEquiv n).symm (fun k ↦ u k ^ 2)]

private lemma realMatrixCLM_split_re_im {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℂ (Fin d)) (i : Fin d) :
    (realMatrixCLM M z i).re = (M *ᵥ fun j ↦ (z j).re) i ∧
    (realMatrixCLM M z i).im = (M *ᵥ fun j ↦ (z j).im) i := by
  simp only [realMatrixCLM_apply, mulVec, dotProduct]
  constructor
  · rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  · rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma norm_sq_realMatrixCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℂ (Fin d)) :
    ‖realMatrixCLM M z‖ ^ 2 =
      ∑ i : Fin d, (M *ᵥ fun j ↦ (z j).re) i ^ 2 +
        ∑ i : Fin d, (M *ᵥ fun j ↦ (z j).im) i ^ 2 := by
  rw [norm_sq_eq_sum_norm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases realMatrixCLM_split_re_im M z i with ⟨hre, him⟩
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  ring

theorem norm_grad2D_le (n : ℕ) [NeZero n] (z : EuclideanSpace ℂ (Fin (n * n))) :
    ‖grad2D n z‖ ≤ Real.sqrt 8 * ‖z‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hsqz : ‖z‖ ^ 2 =
      ∑ j : Fin (n * n), (z j).re ^ 2 + ∑ j : Fin (n * n), (z j).im ^ 2 := by
    rw [norm_sq_eq_sum_norm_sq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hgx : ‖grad2DX n z‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
    rw [grad2DX_def, norm_sq_realMatrixCLM, hsqz]
    linarith [grad2DX_mulVec_real n (fun j ↦ (z j).re), grad2DX_mulVec_real n (fun j ↦ (z j).im)]
  have hgy : ‖grad2DY n z‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
    rw [grad2DY_def, norm_sq_realMatrixCLM, hsqz]
    linarith [grad2DY_mulVec_real n (fun j ↦ (z j).re), grad2DY_mulVec_real n (fun j ↦ (z j).im)]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, grad2D_apply_zero, grad2D_apply_one,
    mul_pow, Real.sq_sqrt (by norm_num)]
  linarith

theorem norm_grad2DTranspose_le (n : ℕ) [NeZero n]
    (p : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))) :
    ‖grad2DTranspose n p‖ ≤ Real.sqrt 8 * ‖p‖ := by
  set y := grad2DTranspose n p
  by_cases hy : y = 0
  · rw [hy, norm_zero]; positivity
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hsq : ‖y‖ ^ 2 ≤ Real.sqrt 8 * ‖y‖ * ‖p‖ := by
    calc ‖y‖ ^ 2 = ⟪y, y⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
      _ = ⟪grad2D n y, p⟫_ℝ := (inner_grad2D_eq_grad2DTranspose n y p).symm
      _ ≤ ‖grad2D n y‖ * ‖p‖ := real_inner_le_norm _ _
      _ ≤ (Real.sqrt 8 * ‖y‖) * ‖p‖ :=
          mul_le_mul_of_nonneg_right (norm_grad2D_le n y) (norm_nonneg p)
      _ = Real.sqrt 8 * ‖y‖ * ‖p‖ := by ring
  nlinarith

theorem norm_laplacian2D_le (n : ℕ) [NeZero n] (z : EuclideanSpace ℂ (Fin (n * n))) :
    ‖laplacian2D n z‖ ≤ 8 * ‖z‖ := by
  rw [laplacian2D_eq_neg_gradTranspose_comp_grad2D, norm_neg]
  calc ‖grad2DTranspose n (grad2D n z)‖
      ≤ Real.sqrt 8 * ‖grad2D n z‖ := norm_grad2DTranspose_le n (grad2D n z)
    _ ≤ Real.sqrt 8 * (Real.sqrt 8 * ‖z‖) :=
        mul_le_mul_of_nonneg_left (norm_grad2D_le n z) (Real.sqrt_nonneg 8)
    _ = 8 * ‖z‖ := by
        rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]

theorem grad2DX_apply_formula (n : ℕ) [NeZero n] (z : EuclideanSpace ℂ (Fin (n * n)))
    (i : Fin (n * n)) :
    grad2DX n z i =
      let r := i.val / n
      let c := i.val % n
      if c = 0 then
        z i - z ⟨n * r + (n - 1), by
          have hn : 0 < n := NeZero.pos n
          have hr : r < n := Nat.div_lt_of_lt_mul i.isLt
          have hsub : n - 1 < n := Nat.sub_lt hn Nat.one_pos
          nlinarith⟩
      else
        z i - z ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  rw [grad2DX_apply]
  have hsum :
      (∑ j : Fin (n * n), (grad2DXMatrix n i j : ℂ) * z j) =
        ∑ p : ZMod n × ZMod n,
          (Matrix.periodicBackwardDiffX n (torusEquiv n i) p : ℂ) *
            z ((torusEquiv n).symm p) := by
    simp only [grad2DXMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv (torusEquiv n) _ _ fun j ↦ by simp
  rw [hsum]
  set r0 : ZMod n := (torusEquiv n i).1
  set c0 : ZMod n := (torusEquiv n i).2
  have hterm :
      (∑ p : ZMod n × ZMod n,
        (Matrix.periodicBackwardDiffX n (r0, c0) p : ℂ) * z ((torusEquiv n).symm p)) =
      z i - z ((torusEquiv n).symm (r0, c0 - 1)) := by
    have hp : ∀ p : ZMod n × ZMod n,
        (Matrix.periodicBackwardDiffX n (r0, c0) p : ℂ) * z ((torusEquiv n).symm p) =
          (if p = (r0, c0) then z ((torusEquiv n).symm p) else 0) -
          (if p = (r0, c0 - 1) then z ((torusEquiv n).symm p) else 0) := fun p ↦ by
      rw [Matrix.periodicBackwardDiffX_apply]
      by_cases h1 : p.1 = r0
      · simp only [Prod.ext_iff, h1, true_and, ↓reduceIte, Complex.ofReal_sub,
          apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, sub_mul, ite_mul,
          one_mul, zero_mul]
      · simp [h1, Ne.symm h1, Prod.ext_iff]
    simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [r0, c0]
  rw [hterm]
  dsimp only
  have hn : 0 < n := NeZero.pos n
  have hfinEquiv : ∀ a : Fin n, ZMod.finEquiv n a = (a.val : ZMod n) := by
    intro a
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m => exact (Fin.cast_val_eq_self a).symm
  have htorus : ∀ j : Fin (n * n),
      (torusEquiv n j).1 = ((j.val / n : ℕ) : ZMod n) ∧
      (torusEquiv n j).2 = ((j.val % n : ℕ) : ZMod n) := by
    intro j
    simp only [torusEquiv_def, Equiv.trans_apply, finProdFinEquiv_symm_apply,
      Equiv.prodCongr_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, Prod.map_fst,
      Prod.map_snd, hfinEquiv, Fin.coe_divNat, Fin.coe_modNat, and_self]
  by_cases hc : i.val % n = 0
  · simp only [hc, ↓reduceIte]
    refine congrArg (fun j ↦ z i - z j) ((torusEquiv n).injective ?_)
    rw [(torusEquiv n).apply_symm_apply]
    ext
    · rw [show r0 = (torusEquiv n i).1 from rfl, (htorus i).1, (htorus _).1]
      have heq : (n * (i.val / n) + (n - 1)) / n = i.val / n := by
        rw [Nat.mul_add_div hn, Nat.div_eq_of_lt (Nat.sub_lt hn Nat.one_pos), add_zero]
      simp [heq]
    · rw [show c0 = (torusEquiv n i).2 from rfl, (htorus i).2, (htorus _).2]
      have hmod1 : (n * (i.val / n) + (n - 1)) % n = n - 1 := by
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
        exact Nat.mod_eq_of_lt (Nat.sub_lt hn Nat.one_pos)
      rw [hmod1, hc, Nat.cast_zero, zero_sub, Nat.cast_sub hn, ZMod.natCast_self, Nat.cast_one,
        zero_sub]
  · simp only [hc, ↓reduceIte]
    refine congrArg (fun j ↦ z i - z j) ((torusEquiv n).injective ?_)
    rw [(torusEquiv n).apply_symm_apply]
    ext
    · rw [show r0 = (torusEquiv n i).1 from rfl, (htorus i).1, (htorus _).1]
      have hid : i.val = n * (i.val / n) + i.val % n := (Nat.div_add_mod i.val n).symm
      have hpos : 0 < i.val % n := Nat.pos_of_ne_zero hc
      have hmod_lt : i.val % n < n := Nat.mod_lt _ hn
      have hsub : i.val - 1 = n * (i.val / n) + (i.val % n - 1) := by omega
      have heq : (i.val - 1) / n = i.val / n := by
        rw [hsub, Nat.mul_add_div hn, Nat.div_eq_of_lt (show i.val % n - 1 < n by omega),
          add_zero]
      simp [heq]
    · rw [show c0 = (torusEquiv n i).2 from rfl, (htorus i).2, (htorus _).2]
      have hid : i.val = n * (i.val / n) + i.val % n := (Nat.div_add_mod i.val n).symm
      have hpos : 0 < i.val % n := Nat.pos_of_ne_zero hc
      have hmod_lt : i.val % n < n := Nat.mod_lt _ hn
      have hsub : i.val - 1 = n * (i.val / n) + (i.val % n - 1) := by omega
      have hmod1 : (i.val - 1) % n = i.val % n - 1 := by
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hmod1, Nat.cast_sub hpos, Nat.cast_one]

/-- Explicit 2D row-major stencil formula for the periodic vertical backward difference
`grad2DY n z i`. -/
theorem grad2DY_apply_formula (n : ℕ) [NeZero n] (z : EuclideanSpace ℂ (Fin (n * n)))
    (i : Fin (n * n)) :
    grad2DY n z i =
      if hr : i.val < n then
        z i - z ⟨i.val + (n - 1) * n, by
          have hn : 1 ≤ n := NeZero.pos n
          have heq : n + (n - 1) * n = n * n := by
            calc n + (n - 1) * n = 1 * n + (n - 1) * n := by rw [one_mul]
              _ = (1 + (n - 1)) * n := (add_mul 1 (n - 1) n).symm
              _ = n * n := by rw [add_comm, Nat.sub_add_cancel hn]
          exact (Nat.add_lt_add_right hr ((n - 1) * n)).trans_eq heq⟩
      else
        z i - z ⟨i.val - n, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  rw [grad2DY_apply]
  have hsum :
      (∑ j : Fin (n * n), (grad2DYMatrix n i j : ℂ) * z j) =
        ∑ p : ZMod n × ZMod n,
          (Matrix.periodicBackwardDiffY n (torusEquiv n i) p : ℂ) *
            z ((torusEquiv n).symm p) := by
    simp only [grad2DYMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv (torusEquiv n) _ _ fun j ↦ by simp
  rw [hsum]
  set r0 : ZMod n := (torusEquiv n i).1
  set c0 : ZMod n := (torusEquiv n i).2
  have hterm :
      (∑ p : ZMod n × ZMod n,
        (Matrix.periodicBackwardDiffY n (r0, c0) p : ℂ) * z ((torusEquiv n).symm p)) =
      z i - z ((torusEquiv n).symm (r0 - 1, c0)) := by
    have hp : ∀ p : ZMod n × ZMod n,
        (Matrix.periodicBackwardDiffY n (r0, c0) p : ℂ) * z ((torusEquiv n).symm p) =
          (if p = (r0, c0) then z ((torusEquiv n).symm p) else 0) -
          (if p = (r0 - 1, c0) then z ((torusEquiv n).symm p) else 0) := fun p ↦ by
      rw [Matrix.periodicBackwardDiffY_apply]
      by_cases h2 : p.2 = c0
      · simp only [Prod.ext_iff, h2, and_true, ↓reduceIte, Complex.ofReal_sub,
          apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, sub_mul, ite_mul,
          one_mul, zero_mul]
      · simp [h2, Ne.symm h2, Prod.ext_iff]
    simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [r0, c0]
  rw [hterm]
  have hn : 0 < n := NeZero.pos n
  have hfinEquiv : ∀ a : Fin n, ZMod.finEquiv n a = (a.val : ZMod n) := fun a ↦ by
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m => exact (Fin.cast_val_eq_self a).symm
  have htorus : ∀ j : Fin (n * n),
      (torusEquiv n j).1 = ((j.val / n : ℕ) : ZMod n) ∧
      (torusEquiv n j).2 = ((j.val % n : ℕ) : ZMod n) := fun j ↦ by
    simp only [torusEquiv_def, Equiv.trans_apply, finProdFinEquiv_symm_apply,
      Equiv.prodCongr_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, Prod.map_fst,
      Prod.map_snd, hfinEquiv, Fin.coe_divNat, Fin.coe_modNat, and_self]
  by_cases hr : i.val < n
  · simp only [hr, ↓reduceDIte]
    refine congrArg (fun j ↦ z i - z j) ((torusEquiv n).injective ?_)
    rw [(torusEquiv n).apply_symm_apply]
    ext
    · rw [show r0 = (torusEquiv n i).1 from rfl, (htorus i).1, (htorus _).1]
      have hdiv0 : i.val / n = 0 := Nat.div_eq_of_lt hr
      have hdiv1 : (i.val + (n - 1) * n) / n = n - 1 := by
        rw [Nat.add_mul_div_right _ _ hn, hdiv0, zero_add]
      rw [hdiv0, hdiv1, Nat.cast_zero, zero_sub, Nat.cast_sub hn, ZMod.natCast_self,
        Nat.cast_one, zero_sub]
    · rw [show c0 = (torusEquiv n i).2 from rfl, (htorus i).2, (htorus _).2]
      rw [Nat.add_mul_mod_self_right]
  · simp only [hr, ↓reduceDIte]
    refine congrArg (fun j ↦ z i - z j) ((torusEquiv n).injective ?_)
    rw [(torusEquiv n).apply_symm_apply]
    ext
    · rw [show r0 = (torusEquiv n i).1 from rfl, (htorus i).1, (htorus _).1]
      have hle : n ≤ i.val := Nat.le_of_not_lt hr
      have hdiv_ge : 1 ≤ i.val / n := Nat.div_pos hle hn
      have hid : i.val = (i.val - n) + 1 * n := by omega
      have hdiv_sub : (i.val - n) / n = i.val / n - 1 := by
        have h : i.val / n = (i.val - n) / n + 1 := by
          conv_lhs => rw [hid, Nat.add_mul_div_right _ _ hn]
        omega
      rw [hdiv_sub, Nat.cast_sub hdiv_ge, Nat.cast_one]
    · rw [show c0 = (torusEquiv n i).2 from rfl, (htorus i).2, (htorus _).2]
      have hle : n ≤ i.val := Nat.le_of_not_lt hr
      have hid : i.val = (i.val - n) + 1 * n := by omega
      have hmod_sub : (i.val - n) % n = i.val % n := by
        conv_rhs => rw [hid, Nat.add_mul_mod_self_right]
      rw [hmod_sub]

/-- Normalized unitary 2D discrete Fourier transform `ℱ : ℂ^{m²} ≃ₗᵢ[ℂ] ℂ^{m²}`. -/
noncomputable def dftEquiv (m : ℕ) [NeZero m] :
    EuclideanSpace ℂ (Fin (m * m)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m * m)) :=
  let U := Matrix.unitaryDFT2DFlat m m
  have hU_left : Uᴴ * U = 1 := Matrix.conjTranspose_mul_unitaryDFT2DFlat m m
  have hU_right : U * Uᴴ = 1 := Matrix.unitaryDFT2DFlat_mul_conjTranspose m m
  { toFun := fun x ↦ WithLp.toLp 2 (U *ᵥ x.ofLp)
    invFun := fun y ↦ WithLp.toLp 2 (Uᴴ *ᵥ y.ofLp)
    left_inv := fun x ↦ by
      ext i
      change ((Uᴴ *ᵥ (U *ᵥ x.ofLp)) i) = x i
      rw [mulVec_mulVec, hU_left, one_mulVec]
    right_inv := fun y ↦ by
      ext i
      change ((U *ᵥ (Uᴴ *ᵥ y.ofLp)) i) = y i
      rw [mulVec_mulVec, hU_right, one_mulVec]
    map_add' := fun x y ↦ by ext i; simp [mulVec_add]
    map_smul' := fun c x ↦ by ext i; simp [mulVec_smul]
    norm_map' := fun x ↦ by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      refine congrArg Real.sqrt ?_
      simpa [norm_sq_eq_sum_norm_sq] using Matrix.sum_norm_sq_unitaryDFT2DFlat_mulVec m m x.ofLp }

theorem dftEquiv_apply_eq (m : ℕ) [NeZero m] (x : EuclideanSpace ℂ (Fin (m * m))) :
    dftEquiv m x = WithLp.toLp 2 (Matrix.unitaryDFT2DFlat m m *ᵥ x.ofLp) := rfl

theorem dftEquiv_symm_apply_eq (m : ℕ) [NeZero m] (y : EuclideanSpace ℂ (Fin (m * m))) :
    (dftEquiv m).symm y = WithLp.toLp 2 ((Matrix.unitaryDFT2DFlat m m)ᴴ *ᵥ y.ofLp) := rfl

theorem inner_real_dftEquiv_left (m : ℕ) [NeZero m] (x y : EuclideanSpace ℂ (Fin (m * m))) :
    ⟪dftEquiv m x, y⟫_ℝ = ⟪x, (dftEquiv m).symm y⟫_ℝ := by
  have h := (dftEquiv m).inner_map_map x ((dftEquiv m).symm y)
  simp only [LinearIsometryEquiv.apply_symm_apply] at h
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hr := congrArg Complex.re h
  simpa [PiLp.inner_apply] using hr

theorem inner_real_dftEquiv_right (m : ℕ) [NeZero m] (x y : EuclideanSpace ℂ (Fin (m * m))) :
    ⟪x, dftEquiv m y⟫_ℝ = ⟪(dftEquiv m).symm x, y⟫_ℝ := by
  rw [real_inner_comm, inner_real_dftEquiv_left, real_inner_comm]

end DiscreteOperators

end Papers.arxiv_2301_02386
