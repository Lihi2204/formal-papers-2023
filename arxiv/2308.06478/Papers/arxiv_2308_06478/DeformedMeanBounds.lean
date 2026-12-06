module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang,
"Tail bounds for Multivariate Random Tensor Means", arXiv:2308.06478 (v1),
https://arxiv.org/abs/2308.06478. Original paper copyright (c) 2023 Shih-Yu Chang,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated, verified, and formalized in Lean 4 (with statement repairs documented in
README.md#formalization-notes); no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2308_06478.KantorovichInequalities
public import Papers.arxiv_2308_06478.OperatorMeans

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Loewner Power Bounds and Reverse Kantorovich Tail Bounds for Deformed Tensor Means

Sections 5–7 (Lemmas 6–9 and Theorem 6) of Shih-Yu Chang, *Tail bounds for Multivariate Random
Tensor Means* (`arXiv:2308.06478v1`), covering Hansen–Pedersen convex power contractions on
`[1, 2]`, extremal-eigenvalue Loewner power bounds for deformed, weighted arithmetic, and weighted
harmonic operator means, reciprocal-power and power-deformed operator mean sandwiches, and reverse
Kantorovich Loewner and Markov tail bounds (with a `2 × 2` counterexample to the swapped
`λ_min` / `λ_max` formulation).

## Main declarations

- `rpow_conj_le_conj_rpow`, `isNonConstantRepFun_rpowRepFun`,
  `isNonConstantRepFun_rpowInvRepFun`.
- `IsMultivarKuboAndoMean.eigMin_rpow_sub_one_smul_le_of_mem_Icc`,
  `eigMin_rpow_sub_one_smul_deformedMean_le_of_mem_Icc`,
  `eigMin_rpow_sub_one_smul_deformedMean_le_of_forall_Icc`,
  `eigMin_rpow_sub_one_smul_deformedMean_le`,
  `deformedMean_rpow_le_eigMin_rpow_sub_one_smul`,
  `adjointMean_rpow_le_eigMax_rpow_sub_one_smul`,
  `eigMax_rpow_sub_one_smul_adjointMean_le`.
- `eigMin_rpow_sub_one_smul_weightedArithMean_le`,
  `weightedArithMean_rpow_le_eigMin_rpow_sub_one_smul`,
  `eigMin_rpow_sub_one_smul_deformedMean_weightedArithMean_le`,
  `deformedMean_weightedArithMean_rpow_le_eigMin_rpow_sub_one_smul`,
  `weightedHarmMean_rpow_le_eigMax_rpow_sub_one_smul`,
  `eigMax_rpow_sub_one_smul_weightedHarmMean_le`,
  `deformedMean_weightedHarmMean_rpow_le_eigMax_rpow_sub_one_smul`,
  `eigMax_rpow_sub_one_smul_deformedMean_weightedHarmMean_le`.
- `eigMin_rpow_sub_one_smul_deformedMean_le_rpowInv`,
  `deformedMean_rpowInv_le_eigMax_rpow_sub_one_smul`, `deformedMean_rpowInv_bounds`,
  `eigMax_rpow_sub_one_smul_deformedMean_rpow_le`,
  `deformedMean_rpow_le_eigMin_rpow_sub_one_smul_rpow`, `deformedMean_rpowRep_bounds`.
- `not_deformedMean_rpowInv_le_kantorovichConst_eigMin_fin_two`,
  `kantorovichConst_inv_eigMin_smul_le_deformedMean_rpowInv`,
  `deformedMean_rpowInv_le_kantorovichConst_eigMax_smul`,
  `deformedMean_rpowInv_kantorovichConst_bounds`,
  `deformedMean_rpowInv_kantorovichConst_div_bounds`,
  `probReal_deformedMean_rpowInv_not_le_le`,
  `probReal_kantorovichConst_inv_deformedMean_not_le_le`.

## Source correspondence

- Lemma 6:
  `IsMultivarKuboAndoMean.eigMin_rpow_sub_one_smul_le_of_mem_Icc`,
  `eigMin_rpow_sub_one_smul_deformedMean_le_of_mem_Icc`,
  `eigMin_rpow_sub_one_smul_deformedMean_le_of_forall_Icc`,
  `eigMin_rpow_sub_one_smul_deformedMean_le`,
  `deformedMean_rpow_le_eigMin_rpow_sub_one_smul`.
- Eqs. (93)–(94): `adjointMean_rpow_le_eigMax_rpow_sub_one_smul`,
  `eigMax_rpow_sub_one_smul_adjointMean_le`.
- Lemma 7: `eigMin_rpow_sub_one_smul_weightedArithMean_le`,
  `weightedArithMean_rpow_le_eigMin_rpow_sub_one_smul`,
  `eigMin_rpow_sub_one_smul_deformedMean_weightedArithMean_le`,
  `deformedMean_weightedArithMean_rpow_le_eigMin_rpow_sub_one_smul`,
  `weightedHarmMean_rpow_le_eigMax_rpow_sub_one_smul`,
  `eigMax_rpow_sub_one_smul_weightedHarmMean_le`,
  `deformedMean_weightedHarmMean_rpow_le_eigMax_rpow_sub_one_smul`,
  `eigMax_rpow_sub_one_smul_deformedMean_weightedHarmMean_le`.
- Lemma 8: `eigMin_rpow_sub_one_smul_deformedMean_le_rpowInv`,
  `deformedMean_rpowInv_le_eigMax_rpow_sub_one_smul`, `deformedMean_rpowInv_bounds`.
- Lemma 9: `eigMax_rpow_sub_one_smul_deformedMean_rpow_le`,
  `deformedMean_rpow_le_eigMin_rpow_sub_one_smul_rpow`, `deformedMean_rpowRep_bounds`.
- Theorem 6:
  `not_deformedMean_rpowInv_le_kantorovichConst_eigMin_fin_two`,
  `kantorovichConst_inv_eigMin_smul_le_deformedMean_rpowInv`,
  `deformedMean_rpowInv_le_kantorovichConst_eigMax_smul`,
  `deformedMean_rpowInv_kantorovichConst_bounds`,
  `deformedMean_rpowInv_kantorovichConst_div_bounds`,
  `probReal_deformedMean_rpowInv_not_le_le`,
  `probReal_kantorovichConst_inv_deformedMean_not_le_le`.

## Formalization Notes

1. **Swapped extremal eigenvalues in Theorem 6 (Eqs. 150–153, `arXiv:2308.06478v1`)**:
   In Eq. (152), applying the contraction form of Lemma 10 to
   $B = \lambda_{\min}^{1/2}(\mathcal{X}) \mathcal{X}^{-1/2}$ led Eq. (153) to
   pair $K(M, m, p)$ with $\lambda_{\min}^{p-1}(\mathcal{X}) \mathcal{X}$ above and
   $K(M, m, p)^{-1}$ with $\lambda_{\max}^{p-1}(\mathcal{X}) \mathcal{X}$ below. Because the
   unscaled congruence Kantorovich inequality requires an expansion $I \preceq B^2$ (or carries the
   factor $\beta^{-(p-1)} = (\lambda_{\max}(\mathcal{X}) / \lambda_{\min}(\mathcal{X}))^{p-1}$ when
   $\beta = \lambda_{\min}(\mathcal{X}) / \lambda_{\max}(\mathcal{X})$), both inequalities in
   Eq. (153) and Eq. (150) (even at $r = 1$) fail on $2 \times 2$
   diagonal positive definite matrices
   (`not_deformedMean_rpowInv_le_kantorovichConst_eigMin_fin_two`). Applying
   `conj_rpow_le_inv_rpow_kantorovichConst_smul_rpow_of_sq_ge` repairs the bounds by
   pairing $K(M, m, p)$ with $\lambda_{\max}^{p-1}(\mathcal{X}) \mathcal{X}$ (and
   $K(M, m, p) (M / m)^{p-1}$ with $\lambda_{\min}^{p-1}(\mathcal{X}) \mathcal{X}$) above and
   $K(M, m, p)^{-1}$ with $\lambda_{\min}^{p-1}(\mathcal{X}) \mathcal{X}$ (and
   $K(M, m, p)^{-1} (m / M)^{p-1}$ with $\lambda_{\max}^{p-1}(\mathcal{X}) \mathcal{X}$) below.
2. **Threshold exponent $\mathcal{C}^{-1}$ vs. $\mathcal{C}^{-r}$ in Theorem 6
   (Eqs. 150–151, `arXiv:2308.06478v1`)**:
   As in Sections 5–6 (`Papers/arxiv_2308_06478/TensorPreliminaries.lean`), for $r > 1$ scaling
   homogeneity requires $\mathcal{C}^{-r}$ rather than $\mathcal{C}^{-1}$ on the right-hand side;
   `probReal_deformedMean_rpowInv_not_le_le` and
   `probReal_kantorovichConst_inv_deformedMean_not_le_le` prove the $\mathcal{C}^{-r}$ bounds
   for all $r \ge 1$.
-/

public section
noncomputable section

open Finset Filter Matrix MeasureTheory Set TauCeti Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2308_06478

/-! ### Hansen–Pedersen Convex Power Contraction and Power-Deformed Representing Functions -/

section PowerContractionAndRepFuns
private lemma cfc_unitary_conj' {m : Type*} [Fintype m] [DecidableEq m]
    {D U : Matrix m m ℂ} (hD : D.IsHermitian) (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (f : ℝ → ℝ) : cfc f (Uᴴ * D * U) = Uᴴ * cfc f D * U := by
  have hc := (isHermitian_conjTranspose_mul_mul U hD).cfc_mul_eq_mul_cfc hD
    (by rw [Matrix.mul_assoc, hU₂, Matrix.mul_one]) f
  rw [← Matrix.mul_one (cfc f (Uᴴ * D * U)), ← hU₁, ← Matrix.mul_assoc, hc]
private lemma cfc_fromBlocks_diag' {m : Type*} [Fintype m] [DecidableEq m]
    {D₁ D₂ : Matrix m m ℂ} (hD₁ : D₁.IsHermitian) (hD₂ : D₂.IsHermitian) (f : ℝ → ℝ) :
    cfc f (fromBlocks D₁ 0 0 D₂) = fromBlocks (cfc f D₁) 0 0 (cfc f D₂) := by
  have hD : (fromBlocks D₁ 0 0 D₂).IsHermitian := by
    rw [IsHermitian, fromBlocks_conjTranspose, hD₁.eq, hD₂.eq, conjTranspose_zero]
  let ι₁ : Matrix (m ⊕ m) m ℂ := fromRows 1 0; let ι₂ : Matrix (m ⊕ m) m ℂ := fromRows 0 1
  have hc₁ := hD.cfc_mul_eq_mul_cfc hD₁
    (by ext (i | i) j <;> simp [ι₁, Matrix.mul_apply, Matrix.one_apply] :
      fromBlocks D₁ 0 0 D₂ * ι₁ = ι₁ * D₁) f
  have hc₂ := hD.cfc_mul_eq_mul_cfc hD₂
    (by ext (i | i) j <;> simp [ι₂, Matrix.mul_apply, Matrix.one_apply] :
      fromBlocks D₁ 0 0 D₂ * ι₂ = ι₂ * D₂) f
  ext (i | i) (j | j)
  · simpa [ι₁, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hc₁ (Sum.inl i)) j
  · simpa [ι₂, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hc₂ (Sum.inl i)) j
  · simpa [ι₁, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hc₁ (Sum.inr i)) j
  · simpa [ι₂, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hc₂ (Sum.inr i)) j
private lemma inl_conj_fromBlocks' {m : Type*} [Fintype m] [DecidableEq m]
    (P Q R S : Matrix m m ℂ) :
    (fromRows (1 : Matrix m m ℂ) (0 : Matrix m m ℂ))ᴴ * fromBlocks P Q R S *
      fromRows (1 : Matrix m m ℂ) (0 : Matrix m m ℂ) = P := by
  ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]

/-- Hansen–Pedersen operator convex power contraction inequality: for positive semidefinite
`A : Matrix n n ℂ`, a contraction `C` (`Cᴴ * C ≤ 1`), and `p ∈ [1, 2]`,
`(Cᴴ * A * C) ^ p ≤ Cᴴ * A ^ p * C`. -/
theorem rpow_conj_le_conj_rpow {n : Type*} [Fintype n] [DecidableEq n]
    {A C : Matrix n n ℂ} (hA : A.PosSemidef) (hC : Cᴴ * C ≤ 1) {p : ℝ}
    (hp : p ∈ Icc (1 : ℝ) 2) : (Cᴴ * A * C) ^ p ≤ Cᴴ * A ^ p * C := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp.1
  have hS_psd : (1 - Cᴴ * C).PosSemidef := Matrix.le_iff.mp hC
  have hT_psd : (1 - C * Cᴴ).PosSemidef := by
    open scoped Matrix.Norms.L2Operator in
    have hn1 : ‖Cᴴ * C‖ ≤ 1 := (posSemidef_conjTranspose_mul_self C).l2_opNorm_le_one_iff.mpr hC
    have hn2 : ‖C * Cᴴ‖ ≤ 1 := by
      rwa [← star_eq_conjTranspose, CStarRing.norm_self_mul_star,
        ← CStarRing.norm_star_mul_self, star_eq_conjTranspose]
    exact Matrix.le_iff.mp ((posSemidef_self_mul_conjTranspose C).l2_opNorm_le_one_iff.mp hn2)
  let S : Matrix n n ℂ := CFC.sqrt (1 - Cᴴ * C); let T : Matrix n n ℂ := CFC.sqrt (1 - C * Cᴴ)
  have hSh : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hTh : T.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hSS : S * S = 1 - Cᴴ * C := CFC.sqrt_mul_sqrt_self _ hS_psd.nonneg
  have hTT : T * T = 1 - C * Cᴴ := CFC.sqrt_mul_sqrt_self _ hT_psd.nonneg
  have hTC : T * C = C * S := by
    have hinter : (1 - C * Cᴴ) * C = C * (1 - Cᴴ * C) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    have hc := hT_psd.isHermitian.cfc_mul_eq_mul_cfc hS_psd.isHermitian hinter
      (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2))
    rwa [← CFC.rpow_eq_cfc_real hT_psd.nonneg, ← CFC.rpow_eq_cfc_real hS_psd.nonneg,
      ← CFC.sqrt_eq_rpow, ← CFC.sqrt_eq_rpow] at hc
  have hCT : Cᴴ * T = S * Cᴴ := by
    have h0 : (T * C)ᴴ = (C * S)ᴴ := by rw [hTC]
    rwa [conjTranspose_mul, conjTranspose_mul, hTh.eq, hSh.eq] at h0
  let U : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks C T S (-Cᴴ)
  let V : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks C (-T) S Cᴴ
  have hUH : Uᴴ = fromBlocks Cᴴ S T (-C) := by simp [U, fromBlocks_conjTranspose, hSh.eq, hTh.eq]
  have hVH : Vᴴ = fromBlocks Cᴴ S (-T) C := by simp [V, fromBlocks_conjTranspose, hSh.eq, hTh.eq]
  have hU₁ : Uᴴ * U = 1 := by
    rw [hUH]; simp [U, fromBlocks_multiply, hSS, hTT, hCT, hTC, ← fromBlocks_one]
  have hU₂ : U * Uᴴ = 1 := by
    rw [hUH]; simp [U, fromBlocks_multiply, hSS, hTT, hCT, hTC, ← fromBlocks_one]
  have hV₁ : Vᴴ * V = 1 := by
    rw [hVH]; simp [V, fromBlocks_multiply, hSS, hTT, hCT, hTC, ← fromBlocks_one]
  have hV₂ : V * Vᴴ = 1 := by
    rw [hVH]; simp [V, fromBlocks_multiply, hSS, hTT, hCT, hTC, ← fromBlocks_one]
  let D : Matrix (n ⊕ n) (n ⊕ n) ℂ := fromBlocks A 0 0 0
  have hD_psd : D.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [IsHermitian, fromBlocks_conjTranspose, hA.isHermitian.eq, conjTranspose_zero])
    fun x ↦ by
      rw [show star x ⬝ᵥ D *ᵥ x = star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) by
        simp [D, dotProduct, mulVec, fromBlocks]]
      exact hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have hUDU_psd : (Uᴴ * D * U).PosSemidef := hD_psd.conjTranspose_mul_mul_same U
  have hVDV_psd : (Vᴴ * D * V).PosSemidef := hD_psd.conjTranspose_mul_mul_same V
  have hmid : (1 - (1 / 2 : ℝ)) • (Uᴴ * D * U) + (1 / 2 : ℝ) • (Vᴴ * D * V) =
      fromBlocks (Cᴴ * A * C) 0 0 (T * A * T) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hUH, hVH]
    ext (i | i) (j | j) <;>
      simp [U, V, D, fromBlocks_multiply, Matrix.mul_assoc, Complex.real_smul] <;> ring
  have hconv := hUDU_psd.rpow_one_sub_smul_add_smul_le hp hVDV_psd (t := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hrpow_unit : ∀ {W : Matrix (n ⊕ n) (n ⊕ n) ℂ}, Wᴴ * W = 1 → W * Wᴴ = 1 →
      (Wᴴ * D * W) ^ p = Wᴴ * D ^ p * W := fun {W} hW₁ hW₂ ↦ by
    rw [CFC.rpow_eq_cfc_real (hD_psd.conjTranspose_mul_mul_same W).nonneg,
      CFC.rpow_eq_cfc_real hD_psd.nonneg, cfc_unitary_conj' hD_psd.isHermitian hW₁ hW₂]
  have hDp_eq : D ^ p = fromBlocks (A ^ p) 0 0 0 := by
    have h0p : (0 : Matrix n n ℂ) ^ p = 0 := by
      rw [CFC.rpow_eq_cfc_real (le_refl 0),
        show (0 : Matrix n n ℂ) = algebraMap ℝ (Matrix n n ℂ) 0 by simp,
        cfc_algebraMap (0 : ℝ) (fun x : ℝ ↦ x ^ p), Real.zero_rpow hp_pos.ne', map_zero]
    rw [CFC.rpow_eq_cfc_real hD_psd.nonneg, cfc_fromBlocks_diag' hA.isHermitian isHermitian_zero,
      ← CFC.rpow_eq_cfc_real hA.nonneg, ← CFC.rpow_eq_cfc_real (le_refl (0 : Matrix n n ℂ)), h0p]
  have hCAC_psd : (Cᴴ * A * C).PosSemidef := hA.conjTranspose_mul_mul_same C
  have hTAT_psd : (T * A * T).PosSemidef := by
    simpa only [hTh.eq] using hA.mul_mul_conjTranspose_same T
  have hlhs_eq : (fromBlocks (Cᴴ * A * C) 0 0 (T * A * T)) ^ p =
      fromBlocks ((Cᴴ * A * C) ^ p) 0 0 ((T * A * T) ^ p) := by
    have hblk_psd : (fromBlocks (Cᴴ * A * C) 0 0 (T * A * T)).PosSemidef :=
      hmid ▸ (hUDU_psd.smul (by norm_num)).add (hVDV_psd.smul (by norm_num))
    rw [CFC.rpow_eq_cfc_real hblk_psd.nonneg,
      cfc_fromBlocks_diag' hCAC_psd.isHermitian hTAT_psd.isHermitian,
      ← CFC.rpow_eq_cfc_real hCAC_psd.nonneg, ← CFC.rpow_eq_cfc_real hTAT_psd.nonneg]
  have hrhs_eq : (1 - (1 / 2 : ℝ)) • (Uᴴ * D ^ p * U) + (1 / 2 : ℝ) • (Vᴴ * D ^ p * V) =
      fromBlocks (Cᴴ * A ^ p * C) 0 0 (T * A ^ p * T) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hDp_eq, hUH, hVH]
    ext (i | i) (j | j) <;>
      simp [U, V, fromBlocks_multiply, Matrix.mul_assoc, Complex.real_smul] <;> ring
  rw [hmid, hlhs_eq, hrpow_unit hU₁ hU₂, hrpow_unit hV₁ hV₂, hrhs_eq] at hconv
  have h11 := (Matrix.le_iff.mp hconv).conjTranspose_mul_mul_same
    (fromRows (1 : Matrix n n ℂ) (0 : Matrix n n ℂ))
  rw [Matrix.mul_sub, Matrix.sub_mul, inl_conj_fromBlocks', inl_conj_fromBlocks'] at h11
  exact Matrix.le_iff.mpr h11

/-- `rpowRepFun g p` preserves `IsNonConstantRepFun` for every nonzero exponent `p ≠ 0`. -/
theorem isNonConstantRepFun_rpowRepFun {g : ℝ → ℝ} (hg_nc : IsNonConstantRepFun g)
    {p : ℝ} (hp : p ≠ 0) : IsNonConstantRepFun (rpowRepFun g p) := by
  rw [isNonConstantRepFun_iff] at hg_nc ⊢; obtain ⟨x, hx, hgx⟩ := hg_nc
  refine ⟨x ^ p⁻¹, Real.rpow_pos_of_pos hx p⁻¹, ?_⟩
  rwa [rpowRepFun_apply, ← Real.rpow_mul hx.le, inv_mul_cancel₀ hp, Real.rpow_one]

/-- `rpowInvRepFun g p` preserves `IsNonConstantRepFun` for every nonzero exponent `p ≠ 0`. -/
theorem isNonConstantRepFun_rpowInvRepFun {g : ℝ → ℝ} (hg_nc : IsNonConstantRepFun g)
    {p : ℝ} (hp : p ≠ 0) : IsNonConstantRepFun (rpowInvRepFun g p) := by
  rw [isNonConstantRepFun_iff] at hg_nc ⊢; obtain ⟨x, hx, hgx⟩ := hg_nc
  refine ⟨x ^ p, Real.rpow_pos_of_pos hx p, ?_⟩
  rwa [rpowInvRepFun_apply, ← Real.rpow_mul hx.le, mul_one_div_cancel hp, Real.rpow_one]
end PowerContractionAndRepFuns

/-! ### Square-Root Sandwich and Deformed-Mean Comparison Helpers -/

section DeformedHelpers
private lemma conjTranspose_real_smul_mat {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    (r • M)ᴴ = r • Mᴴ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r M, conjTranspose_smul, RCLike.star_def,
    RCLike.conj_ofReal, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
private lemma real_smul_le_smul_mat {n : Type*} {c : ℝ} (hc : 0 ≤ c) {A B : Matrix n n ℂ}
    (h : A ≤ B) : c • A ≤ c • B :=
  Matrix.le_iff.mpr (smul_sub c B A ▸ (Matrix.le_iff.mp h).smul hc)
private lemma smul_le_smul_of_posDef {n : Type*} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    {X : Matrix n n ℂ} (hX : X.PosDef) : c₁ • X ≤ c₂ • X :=
  Matrix.le_iff.mpr (by rw [← sub_smul]; exact hX.posSemidef.smul (sub_nonneg.mpr hc))
private lemma rpow_half_smul_mul {n : Type*} [Fintype n] {c : ℝ} (hc : 0 < c)
    (Z P : Matrix n n ℂ) :
    (c ^ ((1 : ℝ) / 2) • Z) * P * (c ^ ((1 : ℝ) / 2) • Z) = c • (Z * P * Z) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    ← Real.rpow_add hc, add_halves, Real.rpow_one]
private lemma rpow_half_smul_conj {n : Type*} [Fintype n] {c : ℝ} (hc : 0 < c)
    {Z : Matrix n n ℂ} (hZ : Z.IsHermitian) (P : Matrix n n ℂ) :
    (c ^ ((1 : ℝ) / 2) • Z)ᴴ * P * (c ^ ((1 : ℝ) / 2) • Z) = c • (Z * P * Z) := by
  rw [conjTranspose_real_smul_mat, hZ.eq, rpow_half_smul_mul hc]
private lemma conj_le_conj_herm {n : Type*} [Fintype n] {C A B : Matrix n n ℂ}
    (hC : C.IsHermitian) (hAB : A ≤ B) : C * A * C ≤ C * B * C :=
  Matrix.le_iff.mpr ((show C * B * C - C * A * C = C * (B - A) * Cᴴ by
    rw [hC.eq, Matrix.mul_sub, Matrix.sub_mul]) ▸
    (Matrix.le_iff.mp hAB).mul_mul_conjTranspose_same C)
private lemma posDef_conj_herm {n : Type*} [Fintype n] {C A : Matrix n n ℂ}
    (hC : C.PosDef) (hA : A.PosDef) : (C * A * C).PosDef := by
  classical
  exact (show C * A * C = Cᴴ * A * C by rw [hC.isHermitian.eq]) ▸
    hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hC.isUnit)

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma posDef_inv_inv {X : Matrix n n ℂ} (hX : X.PosDef) : (X⁻¹)⁻¹ = X :=
  Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit)
private lemma posDef_sqrt_inv_conj_mat {X A : Matrix n n ℂ} (hX : X.PosDef) (hA : A.PosDef) :
    (CFC.sqrt X⁻¹ * A * CFC.sqrt X⁻¹).PosDef :=
  posDef_conj_herm (by rw [CFC.sqrt_eq_rpow]; exact hX.inv.rpow_posDef (1 / 2)) hA
private lemma sqrt_mul_sqrt_inv_mat {X : Matrix n n ℂ} (hX : X.PosDef) :
    CFC.sqrt X * CFC.sqrt X⁻¹ = 1 := by
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, ← hX.rpow_neg, ← CFC.rpow_add hX.isUnit,
    add_neg_cancel, CFC.rpow_zero X hX.posSemidef.nonneg]
private lemma sqrt_inv_mul_sqrt_mat {X : Matrix n n ℂ} (hX : X.PosDef) :
    CFC.sqrt X⁻¹ * CFC.sqrt X = 1 := by
  rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, ← hX.rpow_neg, ← CFC.rpow_add hX.isUnit,
    neg_add_cancel, CFC.rpow_zero X hX.posSemidef.nonneg]
private lemma sqrt_inv_conj_kuboAndoMean (g : ℝ → ℝ) {X A : Matrix n n ℂ} (hX : X.PosDef) :
    CFC.sqrt X⁻¹ * kuboAndoMean g X A * CFC.sqrt X⁻¹ =
      cfc g (CFC.sqrt X⁻¹ * A * CFC.sqrt X⁻¹) := by
  rw [kuboAndoMean_def]
  calc CFC.sqrt X⁻¹ * (CFC.sqrt X * cfc g (CFC.sqrt X⁻¹ * A * CFC.sqrt X⁻¹) * CFC.sqrt X) *
        CFC.sqrt X⁻¹
      = (CFC.sqrt X⁻¹ * CFC.sqrt X) * cfc g (CFC.sqrt X⁻¹ * A * CFC.sqrt X⁻¹) *
          (CFC.sqrt X * CFC.sqrt X⁻¹) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [sqrt_inv_mul_sqrt_mat hX, sqrt_mul_sqrt_inv_mat hX,
          Matrix.one_mul, Matrix.mul_one]
private lemma posDef_cfc_repFun {S : Matrix n n ℂ} (hS : S.PosDef) {g : ℝ → ℝ}
    (hg : IsKuboAndoRepFun g) : (cfc g S).PosDef :=
  isStrictlyPositive_iff_posDef.mp <|
    (cfc_isStrictlyPositive_iff g S (hf := S.finite_real_spectrum.continuousOn g)
      (ha := hS.isHermitian.isSelfAdjoint)).mpr
      fun _ hx ↦ hg.pos (hS.isStrictlyPositive.spectrum_pos hx)
private lemma cfc_rpow_comp {S : Matrix n n ℂ} (hS : S.PosDef) (g : ℝ → ℝ) (q : ℝ) :
    cfc g (S ^ q) = cfc (fun x ↦ g (x ^ q)) S := by
  rw [CFC.rpow_eq_cfc_real hS.posSemidef.nonneg,
    ← cfc_comp g (fun x : ℝ ↦ x ^ q) S hS.isHermitian.isSelfAdjoint
      ((S.finite_real_spectrum.image _).continuousOn g) (S.finite_real_spectrum.continuousOn _)]
  rfl
private lemma cfc_rpowRepFun_eq {S : Matrix n n ℂ} (hS : S.PosDef) (g : ℝ → ℝ) (q : ℝ) :
    cfc (rpowRepFun g q) S = cfc g (S ^ q) :=
  (cfc_congr fun x _ ↦ rpowRepFun_apply g q x).trans (cfc_rpow_comp hS g q).symm
private lemma cfc_rpowInvRepFun_eq {S : Matrix n n ℂ} (hS : S.PosDef) (g : ℝ → ℝ) (q : ℝ) :
    cfc (rpowInvRepFun g q) S = cfc g (S ^ (1 / q)) :=
  (cfc_congr fun x _ ↦ rpowInvRepFun_apply g q x).trans (cfc_rpow_comp hS g (1 / q)).symm
private lemma rpow_cfc_comp {S : Matrix n n ℂ} (hS : S.PosDef) {g : ℝ → ℝ}
    (hg : IsKuboAndoRepFun g) (q : ℝ) : (cfc g S) ^ q = cfc (fun x ↦ g x ^ q) S := by
  have hcfc_pd := posDef_cfc_repFun hS hg
  rw [CFC.rpow_eq_cfc_real hcfc_pd.posSemidef.nonneg,
    ← cfc_comp (fun y : ℝ ↦ y ^ q) g S hS.isHermitian.isSelfAdjoint
      ((S.finite_real_spectrum.image _).continuousOn _) (S.finite_real_spectrum.continuousOn _)]
  rfl
private lemma inv_rpow_posDef {P : Matrix n n ℂ} (hP : P.PosDef) (p : ℝ) :
    (P ^ p)⁻¹ = P⁻¹ ^ p := by
  rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_rpow P p hP.isStrictlyPositive, hP.rpow_neg]
private lemma inv_pos_smul {c : ℝ} (hc : 0 < c) {P : Matrix n n ℂ} (hP : P.PosDef) :
    (c • P)⁻¹ = c⁻¹ • P⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit),
      smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
private lemma eigMin_smul_sqrt_inv_contraction [Nonempty n] {X : Matrix n n ℂ} (hX : X.PosDef) :
    (eigMin X ^ ((1 : ℝ) / 2) • CFC.sqrt X⁻¹)ᴴ *
      (eigMin X ^ ((1 : ℝ) / 2) • CFC.sqrt X⁻¹) ≤ 1 := by
  have hlam : 0 < eigMin X := eigMin_pos hX
  have hZh := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X⁻¹)).isHermitian
  rw [← Matrix.mul_one (eigMin X ^ ((1 : ℝ) / 2) • CFC.sqrt X⁻¹)ᴴ,
    rpow_half_smul_conj hlam hZh (1 : Matrix n n ℂ), Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self X⁻¹ hX.inv.posSemidef.nonneg]
  have hinv := (PosDef.one.smul hlam).inv_le_inv (eigMin_smul_one_le hX.isHermitian)
  rw [inv_pos_smul hlam PosDef.one, inv_one] at hinv
  simpa [smul_smul, mul_inv_cancel₀ hlam.ne'] using real_smul_le_smul_mat hlam.le hinv
private lemma eigMin_inv_smul_conj_rpow_le [Nonempty n] {X A : Matrix n n ℂ}
    (hX : X.PosDef) (hA : A.PosDef) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (eigMin X ^ (p - 1))⁻¹ • (CFC.sqrt X⁻¹ * A ^ p * CFC.sqrt X⁻¹) ≤
      (CFC.sqrt X⁻¹ * A * CFC.sqrt X⁻¹) ^ p := by
  set lam : ℝ := eigMin X; have hlam : 0 < lam := eigMin_pos hX
  let Z : Matrix n n ℂ := CFC.sqrt X⁻¹
  have hZh : Z.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X⁻¹)).isHermitian
  have hSi : (Z * A * Z).PosDef := posDef_sqrt_inv_conj_mat hX hA
  let C : Matrix n n ℂ := lam ^ ((1 : ℝ) / 2) • Z
  have hCAC : Cᴴ * A * C = lam • (Z * A * Z) := rpow_half_smul_conj hlam hZh A
  have hhp := (isKuboAndoRepFun_rpow ⟨hp0.le, hp1⟩).conj_cfc_le_cfc_conj hA
    (hCAC ▸ hSi.smul hlam) (eigMin_smul_sqrt_inv_contraction hX)
  rw [← CFC.rpow_eq_cfc_real hA.posSemidef.nonneg,
    ← CFC.rpow_eq_cfc_real (hCAC ▸ hSi.smul hlam).posSemidef.nonneg,
    rpow_half_smul_conj hlam hZh (A ^ p), hCAC, hSi.smul_rpow hlam p] at hhp
  have hscaled := real_smul_le_smul_mat (Real.rpow_nonneg hlam.le (-p)) hhp
  rwa [smul_smul, ← Real.rpow_add_one hlam.ne', show -p + 1 = -(p - 1) by ring,
    Real.rpow_neg hlam.le, smul_smul, ← Real.rpow_add hlam, neg_add_cancel,
    Real.rpow_zero, one_smul] at hscaled
private lemma sqrt_conj_cfc_inv_smul_eq {k : ℕ} {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {f : ℝ → ℝ} (hf : IsKuboAndoRepFun f)
    {B : Fin k → Matrix n n ℂ} (hB : ∀ i, (B i).PosDef)
    {X : Matrix n n ℂ} (hX : X.PosDef) {c : ℝ} (hc : 0 < c) :
    c • (CFC.sqrt X * M (fun i ↦ cfc f (c⁻¹ • (CFC.sqrt X⁻¹ * B i * CFC.sqrt X⁻¹))) * CFC.sqrt X) =
      M (fun i ↦ kuboAndoMean f (c • X) (B i)) := by
  have hZX : (CFC.sqrt X).PosDef := by rw [CFC.sqrt_eq_rpow]; exact hX.rpow_posDef (1 / 2)
  have hk_eq : ∀ i, kuboAndoMean f (c • X) (B i) = c • kuboAndoMean f X (c⁻¹ • B i) := fun i ↦ by
    conv_lhs => rw [show B i = c • (c⁻¹ • B i) by rw [smul_inv_smul₀ hc.ne']]
    exact kuboAndoMean_smul f hX ((hB i).smul (inv_pos.mpr hc)) hc
  simp_rw [hk_eq]
  rw [hM.smul_eq (fun i ↦ kuboAndoMean_posDef hf hX ((hB i).smul (inv_pos.mpr hc))) hc,
    (show CFC.sqrt X * M _ * CFC.sqrt X = (CFC.sqrt X)ᴴ * M _ * CFC.sqrt X by
      rw [hZX.isHermitian.eq]),
    hM.conj_isUnit (fun i ↦ posDef_cfc_repFun
      ((posDef_sqrt_inv_conj_mat hX (hB i)).smul (inv_pos.mpr hc)) hf) hZX.isUnit]
  congr 2; ext1 i; rw [hZX.isHermitian.eq, kuboAndoMean_def, Matrix.mul_smul, Matrix.smul_mul]

section WithDim
variable {k : ℕ} [NeZero k]
private lemma deformedMean_cfc_conj_eq_one {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    M (fun i ↦ cfc g
      (CFC.sqrt (deformedMean M g A)⁻¹ * A i * CFC.sqrt (deformedMean M g A)⁻¹)) = 1 := by
  set X := deformedMean M g A; have hX : X.PosDef := deformedMean_posDef hM hg hg_nc hA
  have hZ : (CFC.sqrt X⁻¹).PosDef := by rw [CFC.sqrt_eq_rpow]; exact hX.inv.rpow_posDef (1 / 2)
  have hconj := hM.conj_isUnit (fun i ↦ kuboAndoMean_posDef hg hX (hA i)) hZ.isUnit
  have hlhs : (CFC.sqrt X⁻¹)ᴴ * deformedMean M g A * CFC.sqrt X⁻¹ = 1 := by
    rw [hZ.isHermitian.eq]; change CFC.sqrt X⁻¹ * X * CFC.sqrt X⁻¹ = 1
    conv_lhs => enter [1, 2]; rw [← CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg]
    calc CFC.sqrt X⁻¹ * (CFC.sqrt X * CFC.sqrt X) * CFC.sqrt X⁻¹
        = (CFC.sqrt X⁻¹ * CFC.sqrt X) * (CFC.sqrt X * CFC.sqrt X⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [sqrt_inv_mul_sqrt_mat hX, sqrt_mul_sqrt_inv_mat hX, Matrix.mul_one]
  rw [← deformedMean_eq hM hg hg_nc hA, hlhs] at hconj
  exact (congrArg M (funext fun i ↦ by
    rw [← sqrt_inv_conj_kuboAndoMean g hX, hZ.isHermitian.eq])).trans hconj.symm
private lemma smul_le_deformedMean_of_one_le {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {f : ℝ → ℝ} (hf : IsKuboAndoRepFun f)
    (hf_nc : IsNonConstantRepFun f) {B : Fin k → Matrix n n ℂ} (hB : ∀ i, (B i).PosDef)
    {X : Matrix n n ℂ} (hX : X.PosDef) {c : ℝ} (hc : 0 < c)
    (hle : 1 ≤ M (fun i ↦ cfc f (c⁻¹ • (CFC.sqrt X⁻¹ * B i * CFC.sqrt X⁻¹)))) :
    c • X ≤ deformedMean M f B := by
  refine le_deformedMean_of_le hM hf hf_nc hB (hX.smul hc) ?_
  rw [← sqrt_conj_cfc_inv_smul_eq hM hf hB hX hc]; refine real_smul_le_smul_mat hc.le ?_
  have hstep := conj_le_conj_herm (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian hle
  rwa [Matrix.mul_one, CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg] at hstep
private lemma deformedMean_le_smul_of_le_one {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {f : ℝ → ℝ} (hf : IsKuboAndoRepFun f)
    (hf_nc : IsNonConstantRepFun f) {B : Fin k → Matrix n n ℂ} (hB : ∀ i, (B i).PosDef)
    {X : Matrix n n ℂ} (hX : X.PosDef) {c : ℝ} (hc : 0 < c)
    (hle : M (fun i ↦ cfc f (c⁻¹ • (CFC.sqrt X⁻¹ * B i * CFC.sqrt X⁻¹))) ≤ 1) :
    deformedMean M f B ≤ c • X := by
  refine deformedMean_le_of_ge hM hf hf_nc hB (hX.smul hc) ?_
  rw [← sqrt_conj_cfc_inv_smul_eq hM hf hB hX hc]; refine real_smul_le_smul_mat hc.le ?_
  have hstep := conj_le_conj_herm (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian hle
  rwa [Matrix.mul_one, CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg] at hstep
private lemma deformedMean_congr_on_Ioi {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsKuboAndoRepFun g₁) (hg₁_nc : IsNonConstantRepFun g₁)
    (hg₂ : IsKuboAndoRepFun g₂) (hg₂_nc : IsNonConstantRepFun g₂)
    (h_eq : ∀ x > 0, g₁ x = g₂ x) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    deformedMean M g₁ A = deformedMean M g₂ A := by
  have hX₁ := deformedMean_posDef hM hg₁ hg₁_nc hA
  refine eq_deformedMean_of_posDef_eq hM hg₂ hg₂_nc hA hX₁ ?_
  refine (deformedMean_eq hM hg₁ hg₁_nc hA).trans (congrArg M (funext fun i ↦ ?_))
  rw [kuboAndoMean_def, kuboAndoMean_def]; congr 2
  exact cfc_congr fun x hx ↦
    h_eq x ((posDef_sqrt_inv_conj_mat hX₁ (hA i)).isStrictlyPositive.spectrum_pos hx)
private lemma deformedMean_adjoint_inv {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsKuboAndoRepFun g₁) (hg₁_nc : IsNonConstantRepFun g₁)
    (hg₂ : IsKuboAndoRepFun g₂) (hg₂_nc : IsNonConstantRepFun g₂)
    (h_eq : ∀ x > 0, g₁ x = adjointRepFun g₂ x)
    {B : Fin k → Matrix n n ℂ} (hB : ∀ i, (B i).PosDef) :
    deformedMean (adjointMean M) g₁ (fun i ↦ (B i)⁻¹) = (deformedMean M g₂ B)⁻¹ := by
  have hcongr := deformedMean_congr_on_Ioi (isMultivarKuboAndoMean_adjointMean hM) hg₁ hg₁_nc
    (isKuboAndoRepFun_adjointRepFun hg₂) (isNonConstantRepFun_adjointRepFun hg₂_nc) h_eq
    (fun i ↦ (hB i).inv)
  rw [hcongr, ← adjointMean_deformedMean hM hg₂ hg₂_nc (fun i ↦ (hB i).inv), adjointMean_apply]
  congr 1; congr 1; ext1 i; exact posDef_inv_inv (hB i)
end WithDim
end DeformedHelpers

/-! ### Section 5: Lemma 6, Adjoint Corollaries, and Lemma 7 -/

section Section5
variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

/-- Dyadic power-doubling extension for multivariate Kubo–Ando means: if `N` satisfies
`eigMin (N B) ^ (q - 1) • N B ≤ N (fun i ↦ (B i) ^ q)` for all `q ∈ [1, 2]` and all positive
definite tuples `B`, then the same bound holds for every `p ≥ 1`. -/
theorem IsMultivarKuboAndoMean.eigMin_rpow_sub_one_smul_le_of_mem_Icc
    {N : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hN : IsMultivarKuboAndoMean N)
    (hIcc : ∀ q ∈ Icc (1 : ℝ) 2, ∀ B : Fin k → Matrix n n ℂ, (∀ i, (B i).PosDef) →
      eigMin (N B) ^ (q - 1) • N B ≤ N (fun i ↦ (B i) ^ q))
    {p : ℝ} (hp : 1 ≤ p) {B : Fin k → Matrix n n ℂ} (hB : ∀ i, (B i).PosDef) :
    eigMin (N B) ^ (p - 1) • N B ≤ N (fun i ↦ (B i) ^ p) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have hind : ∀ (m : ℕ) {q : ℝ}, q ∈ Icc (1 : ℝ) ((2 : ℝ) ^ (m + 1)) →
      ∀ C : Fin k → Matrix n n ℂ, (∀ i, (C i).PosDef) →
        eigMin (N C) ^ (q - 1) • N C ≤ N (fun i ↦ (C i) ^ q) := fun m ↦ by
    induction m with
    | zero => intro q hq C hC; exact hIcc q (by simpa using hq) C hC
    | succ m ih =>
      intro q hq C hC; rcases le_or_gt q ((2 : ℝ) ^ (m + 1)) with hle | hgt
      · exact ih ⟨hq.1, hle⟩ C hC
      · set q' : ℝ := q / 2
        have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (Nat.le_add_left 1 m)
        have hq' : q' ∈ Icc (1 : ℝ) ((2 : ℝ) ^ (m + 1)) := ⟨by dsimp [q']; linarith,
          by have htop : q ≤ (2 : ℝ) ^ (m + 1) * 2 := by simpa [pow_succ] using hq.2
             dsimp [q']; linarith⟩
        let C' : Fin k → Matrix n n ℂ := fun i ↦ (C i) ^ q'
        have hC' : ∀ i, (C' i).PosDef := fun i ↦ (hC i).rpow_posDef q'
        have hstep2 := hIcc 2 ⟨one_le_two, le_rfl⟩ C' hC'
        have hC'2 : (fun i ↦ (C' i) ^ (2 : ℝ)) = fun i ↦ (C i) ^ q := funext fun i ↦ by
          rw [CFC.rpow_rpow (C i) q' 2 (hC i).isStrictlyPositive,
            show q' * 2 = q by dsimp [q']; ring]
        rw [hC'2, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hstep2
        have hstep1 := ih hq' C hC
        have hNC_pd : (N C).PosDef := hN.posDef hC
        have hNC_min : 0 < eigMin (N C) := eigMin_pos hNC_pd
        have heig : eigMin (N C) ^ q' ≤ eigMin (N C') := by
          have hm1 := eigMin_mono
            (hNC_pd.smul (Real.rpow_pos_of_pos hNC_min (q' - 1))).isHermitian hstep1
          rwa [eigMin_smul_of_nonneg hNC_pd.isHermitian
            (Real.rpow_nonneg hNC_min.le (q' - 1)),
            ← Real.rpow_add_one hNC_min.ne', sub_add_cancel] at hm1
        rw [show (eigMin (N C) ^ (q - 1)) • N C =
          eigMin (N C) ^ q' • (eigMin (N C) ^ (q' - 1) • N C) by
            rw [smul_smul, ← Real.rpow_add hNC_min,
              show q' + (q' - 1) = q - 1 by dsimp [q']; ring]]
        exact ((smul_le_smul_of_posDef heig
          (hNC_pd.smul (Real.rpow_pos_of_pos hNC_min (q' - 1)))).trans
          (real_smul_le_smul_mat (eigMin_pos (hN.posDef hC')).le hstep1)).trans hstep2
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt p one_lt_two
  exact hind m ⟨hp, hm.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ m))⟩ B hB

section DeformedPMI
variable [NeZero k]

/-- Single-exponent transfer on `[1, 2]` of the lower extremal-eigenvalue Loewner power bound from
`M` to `deformedMean M g` for non-constant power-monotone-increasing `g`. -/
theorem eigMin_rpow_sub_one_smul_deformedMean_le_of_mem_Icc
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    (hpmi : IsPowerMonotoneIncreasing g) {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2)
    (hMp : ∀ B : Fin k → Matrix n n ℂ, (∀ i, (B i).PosDef) →
      eigMin (M B) ^ (p - 1) • M B ≤ M (fun i ↦ (B i) ^ p))
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMin (deformedMean M g A) ^ (p - 1) • deformedMean M g A ≤
      deformedMean M g (fun i ↦ (A i) ^ p) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  set X := deformedMean M g A; have hX : X.PosDef := deformedMean_posDef hM hg hg_nc hA
  set lam : ℝ := eigMin X; have hlam : 0 < lam := eigMin_pos hX
  refine smul_le_deformedMean_of_one_le hM hg hg_nc (fun i ↦ (hA i).rpow_posDef p) hX
    (Real.rpow_pos_of_pos hlam (p - 1)) ?_
  set Z : Matrix n n ℂ := CFC.sqrt X⁻¹
  have hZh : Z.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X⁻¹)).isHermitian
  let B : Fin k → Matrix n n ℂ := fun i ↦ cfc g (Z * A i * Z)
  have hB : ∀ i, (B i).PosDef := fun i ↦ posDef_cfc_repFun (posDef_sqrt_inv_conj_mat hX (hA i)) hg
  have h1 : (1 : Matrix n n ℂ) ≤ M (fun i ↦ (B i) ^ p) := by
    have hstep := hMp B hB
    rwa [deformedMean_cfc_conj_eq_one hM hg hg_nc hA, eigMin_one, Real.one_rpow, one_smul] at hstep
  refine h1.trans (hM.mono (fun i ↦ (hB i).rpow_posDef p)
    (fun i ↦ posDef_cfc_repFun ((posDef_sqrt_inv_conj_mat hX ((hA i).rpow_posDef p)).smul
      (inv_pos.mpr (Real.rpow_pos_of_pos hlam (p - 1)))) hg) fun i ↦ ?_)
  have hSi : (Z * A i * Z).PosDef := posDef_sqrt_inv_conj_mat hX (hA i)
  have hSip : (Z * (A i) ^ p * Z).PosDef := posDef_sqrt_inv_conj_mat hX ((hA i).rpow_posDef p)
  have hhp := rpow_conj_le_conj_rpow (hA i).posSemidef (eigMin_smul_sqrt_inv_contraction hX) hp
  rw [rpow_half_smul_conj hlam hZh (A i), hSi.smul_rpow hlam p,
    rpow_half_smul_conj hlam hZh ((A i) ^ p)] at hhp
  have hscaled := real_smul_le_smul_mat (Real.rpow_nonneg hlam.le (-p)) hhp
  rw [smul_smul, ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, one_smul,
    smul_smul, ← Real.rpow_add_one hlam.ne', show -p + 1 = -(p - 1) by ring,
    Real.rpow_neg hlam.le] at hscaled
  have hpmi_mat : (B i) ^ p ≤ cfc g ((Z * A i * Z) ^ p) := by
    dsimp only [B]; rw [rpow_cfc_comp hSi hg p, cfc_rpow_comp hSi g p]
    exact (cfc_le_iff _ _ _ ((Z * A i * Z).finite_real_spectrum.continuousOn _)
      ((Z * A i * Z).finite_real_spectrum.continuousOn _) hSi.isHermitian.isSelfAdjoint).mpr
      fun x hx ↦ (isPowerMonotoneIncreasing_iff.mp hpmi) x
        (hSi.isStrictlyPositive.spectrum_pos hx) p hp.1
  exact hpmi_mat.trans (hg.cfc_mono (hSi.rpow_posDef p)
    (hSip.smul (inv_pos.mpr (Real.rpow_pos_of_pos hlam (p - 1)))) hscaled)

/-- Transfer from `[1, 2]` on `M` to all `p ≥ 1` on `deformedMean M g` for non-constant
power-monotone-increasing `g`. -/
theorem eigMin_rpow_sub_one_smul_deformedMean_le_of_forall_Icc
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    (hpmi : IsPowerMonotoneIncreasing g) {p : ℝ} (hp : 1 ≤ p)
    (hM_Icc : ∀ q ∈ Icc (1 : ℝ) 2, ∀ B : Fin k → Matrix n n ℂ, (∀ i, (B i).PosDef) →
      eigMin (M B) ^ (q - 1) • M B ≤ M (fun i ↦ (B i) ^ q))
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMin (deformedMean M g A) ^ (p - 1) • deformedMean M g A ≤
      deformedMean M g (fun i ↦ (A i) ^ p) :=
  (isMultivarKuboAndoMean_deformedMean hM hg hg_nc).eigMin_rpow_sub_one_smul_le_of_mem_Icc
    (fun q hq _ hB ↦
      eigMin_rpow_sub_one_smul_deformedMean_le_of_mem_Icc hM hg hg_nc hpmi hq (hM_Icc q hq) hB)
    hp hA

/-- Lower extremal-eigenvalue Loewner power bound for `deformedMean M g` (`1 ≤ p`) when `g` is
non-constant and power monotone increasing. -/
theorem eigMin_rpow_sub_one_smul_deformedMean_le
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    (hpmi : IsPowerMonotoneIncreasing g) {p : ℝ} (hp : 1 ≤ p)
    (hM_ge : ∀ q ≥ (1 : ℝ), ∀ B : Fin k → Matrix n n ℂ, (∀ i, (B i).PosDef) →
      eigMin (M B) ^ (q - 1) • M B ≤ M (fun i ↦ (B i) ^ q))
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMin (deformedMean M g A) ^ (p - 1) • deformedMean M g A ≤
      deformedMean M g (fun i ↦ (A i) ^ p) :=
  eigMin_rpow_sub_one_smul_deformedMean_le_of_forall_Icc hM hg hg_nc hpmi hp
    (fun q hq ↦ hM_ge q hq.1) hA

/-- Upper extremal-eigenvalue Loewner power bound for `deformedMean M g` (`0 < p ≤ 1`) when `g` is
non-constant and power monotone increasing. -/
theorem deformedMean_rpow_le_eigMin_rpow_sub_one_smul
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    (hpmi : IsPowerMonotoneIncreasing g) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hMp : ∀ B : Fin k → Matrix n n ℂ, (∀ i, (B i).PosDef) →
      M (fun i ↦ (B i) ^ p) ≤ eigMin (M B) ^ (p - 1) • M B)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    deformedMean M g (fun i ↦ (A i) ^ p) ≤
      eigMin (deformedMean M g A) ^ (p - 1) • deformedMean M g A := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  set X := deformedMean M g A; have hX : X.PosDef := deformedMean_posDef hM hg hg_nc hA
  set Z : Matrix n n ℂ := CFC.sqrt X⁻¹
  let B : Fin k → Matrix n n ℂ := fun i ↦ cfc g (Z * A i * Z)
  have hB : ∀ i, (B i).PosDef := fun i ↦ posDef_cfc_repFun (posDef_sqrt_inv_conj_mat hX (hA i)) hg
  refine deformedMean_le_smul_of_le_one hM hg hg_nc (fun i ↦ (hA i).rpow_posDef p) hX
    (Real.rpow_pos_of_pos (eigMin_pos hX) (p - 1)) ?_
  have h1 : M (fun i ↦ (B i) ^ p) ≤ 1 := by
    have hstep := hMp B hB
    rwa [deformedMean_cfc_conj_eq_one hM hg hg_nc hA, eigMin_one, Real.one_rpow, one_smul] at hstep
  refine (hM.mono
    (fun i ↦ posDef_cfc_repFun ((posDef_sqrt_inv_conj_mat hX ((hA i).rpow_posDef p)).smul
      (inv_pos.mpr (Real.rpow_pos_of_pos (eigMin_pos hX) (p - 1)))) hg)
    (fun i ↦ (hB i).rpow_posDef p) fun i ↦ ?_).trans h1
  have hSi : (Z * A i * Z).PosDef := posDef_sqrt_inv_conj_mat hX (hA i)
  have hSip : (Z * (A i) ^ p * Z).PosDef := posDef_sqrt_inv_conj_mat hX ((hA i).rpow_posDef p)
  have hpmi_mat : cfc g ((Z * A i * Z) ^ p) ≤ (B i) ^ p := by
    dsimp only [B]; rw [cfc_rpow_comp hSi g p, rpow_cfc_comp hSi hg p]
    exact (cfc_le_iff _ _ _ ((Z * A i * Z).finite_real_spectrum.continuousOn _)
      ((Z * A i * Z).finite_real_spectrum.continuousOn _) hSi.isHermitian.isSelfAdjoint).mpr
      fun x hx ↦ hpmi.apply_rpow_le_of_le_one hg (hSi.isStrictlyPositive.spectrum_pos hx) hp0 hp1
  exact (hg.cfc_mono (hSip.smul (inv_pos.mpr (Real.rpow_pos_of_pos (eigMin_pos hX) (p - 1))))
    (hSi.rpow_posDef p) (eigMin_inv_smul_conj_rpow_le hX (hA i) hp0 hp1)).trans hpmi_mat
end DeformedPMI

/-- Adjoint upper extremal-eigenvalue Loewner power bound from a lower `eigMin` bound on `M`. -/
theorem adjointMean_rpow_le_eigMax_rpow_sub_one_smul
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M) {p : ℝ}
    (hMp : ∀ B : Fin k → Matrix n n ℂ, (∀ i, (B i).PosDef) →
      eigMin (M B) ^ (p - 1) • M B ≤ M (fun i ↦ (B i) ^ p))
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    adjointMean M (fun i ↦ (A i) ^ p) ≤
      eigMax (adjointMean M A) ^ (p - 1) • adjointMean M A := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have hB : ∀ i, ((A i)⁻¹).PosDef := fun i ↦ (hA i).inv
  have hW : (M (fun i ↦ (A i)⁻¹)).PosDef := hM.posDef hB
  have hstep := hMp (fun i ↦ (A i)⁻¹) hB
  rw [show (fun i ↦ ((A i)⁻¹) ^ p) = fun i ↦ ((A i) ^ p)⁻¹ from
    funext fun i ↦ (inv_rpow_posDef (hA i) p).symm] at hstep
  have hinv := (hW.smul (Real.rpow_pos_of_pos (eigMin_pos hW) (p - 1))).inv_le_inv hstep
  rwa [inv_pos_smul (Real.rpow_pos_of_pos (eigMin_pos hW) (p - 1)) hW,
    ← Real.inv_rpow (eigMin_pos hW).le, ← eigMax_inv hW, ← adjointMean_apply,
    ← adjointMean_apply] at hinv

/-- Adjoint lower extremal-eigenvalue Loewner power bound from an upper `eigMin` bound on `M`. -/
theorem eigMax_rpow_sub_one_smul_adjointMean_le
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M) {p : ℝ}
    (hMp : ∀ B : Fin k → Matrix n n ℂ, (∀ i, (B i).PosDef) →
      M (fun i ↦ (B i) ^ p) ≤ eigMin (M B) ^ (p - 1) • M B)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMax (adjointMean M A) ^ (p - 1) • adjointMean M A ≤
      adjointMean M (fun i ↦ (A i) ^ p) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have hB : ∀ i, ((A i)⁻¹).PosDef := fun i ↦ (hA i).inv
  have hW : (M (fun i ↦ (A i)⁻¹)).PosDef := hM.posDef hB
  have hstep := hMp (fun i ↦ (A i)⁻¹) hB
  rw [show (fun i ↦ ((A i)⁻¹) ^ p) = fun i ↦ ((A i) ^ p)⁻¹ from
    funext fun i ↦ (inv_rpow_posDef (hA i) p).symm] at hstep
  have hinv := (hM.posDef fun i ↦ ((hA i).rpow_posDef p).inv).inv_le_inv hstep
  rwa [inv_pos_smul (Real.rpow_pos_of_pos (eigMin_pos hW) (p - 1)) hW,
    ← Real.inv_rpow (eigMin_pos hW).le, ← eigMax_inv hW, ← adjointMean_apply,
    ← adjointMean_apply] at hinv

/-- Lower extremal-eigenvalue Loewner power bound for `weightedArithMean w` (`1 ≤ p`). -/
theorem eigMin_rpow_sub_one_smul_weightedArithMean_le {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {p : ℝ} (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMin (weightedArithMean w A) ^ (p - 1) • weightedArithMean w A ≤
      weightedArithMean w (fun i ↦ (A i) ^ p) := by
  have _ : NeZero k := hw.neZero
  have hM := isMultivarKuboAndoMean_weightedArithMean (n := n) hw
  refine hM.eigMin_rpow_sub_one_smul_le_of_mem_Icc (fun q hq B hB ↦ ?_) hp hA
  refine (eigMin_rpow_sub_one_smul_le_rpow (hM.posDef hB) hq.1).trans ?_
  rw [weightedArithMean_apply, weightedArithMean_apply]
  exact (convexOn_posSemidef_rpow (n := n) (𝕜 := ℂ) hq).map_sum_le
    (fun i _ ↦ (isProbabilityWeights_iff.mp hw).1 i)
    (isProbabilityWeights_iff.mp hw).2 (fun i _ ↦ (hB i).posSemidef)

/-- Upper extremal-eigenvalue Loewner power bound for `weightedArithMean w` (`0 < p ≤ 1`). -/
theorem weightedArithMean_rpow_le_eigMin_rpow_sub_one_smul {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    weightedArithMean w (fun i ↦ (A i) ^ p) ≤
      eigMin (weightedArithMean w A) ^ (p - 1) • weightedArithMean w A := by
  have _ : NeZero k := hw.neZero
  have hS_pd := (isMultivarKuboAndoMean_weightedArithMean (n := n) hw).posDef hA
  have hstep := ((isKuboAndoRepFun_rpow ⟨hp0.le, hp1⟩).concaveOn_cfc (m := n)).le_map_sum
    (fun i _ ↦ (isProbabilityWeights_iff.mp hw).1 i)
    (isProbabilityWeights_iff.mp hw).2 (fun i _ ↦ hA i)
  refine (le_trans ?_ (rpow_le_eigMin_rpow_sub_one_smul_of_le_one hS_pd hp0 hp1))
  rw [CFC.rpow_eq_cfc_real hS_pd.posSemidef.nonneg, weightedArithMean_apply,
    weightedArithMean_apply]
  exact (Finset.sum_congr rfl fun i _ ↦ by
    rw [CFC.rpow_eq_cfc_real (hA i).posSemidef.nonneg]).trans_le hstep

/-- Lower extremal-eigenvalue Loewner power bound (`1 ≤ p`) for `deformedMean (weightedArithMean w)
g` when `g` is non-constant and power monotone increasing. -/
theorem eigMin_rpow_sub_one_smul_deformedMean_weightedArithMean_le {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) (hpmi : IsPowerMonotoneIncreasing g) {p : ℝ} (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMin (deformedMean (weightedArithMean w) g A) ^ (p - 1) •
        deformedMean (weightedArithMean w) g A ≤
      deformedMean (weightedArithMean w) g (fun i ↦ (A i) ^ p) := by
  have _ : NeZero k := hw.neZero
  exact eigMin_rpow_sub_one_smul_deformedMean_le (isMultivarKuboAndoMean_weightedArithMean hw)
    hg hg_nc hpmi hp (fun _ hq _ hB ↦ eigMin_rpow_sub_one_smul_weightedArithMean_le hw hq hB) hA

/-- Upper extremal-eigenvalue Loewner power bound (`0 < p ≤ 1`) for `deformedMean
(weightedArithMean w) g` when `g` is non-constant and power monotone increasing. -/
theorem deformedMean_weightedArithMean_rpow_le_eigMin_rpow_sub_one_smul {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) (hpmi : IsPowerMonotoneIncreasing g)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    deformedMean (weightedArithMean w) g (fun i ↦ (A i) ^ p) ≤
      eigMin (deformedMean (weightedArithMean w) g A) ^ (p - 1) •
        deformedMean (weightedArithMean w) g A := by
  have _ : NeZero k := hw.neZero
  exact deformedMean_rpow_le_eigMin_rpow_sub_one_smul (isMultivarKuboAndoMean_weightedArithMean hw)
    hg hg_nc hpmi hp0 hp1
    (fun _ hB ↦ weightedArithMean_rpow_le_eigMin_rpow_sub_one_smul hw hp0 hp1 hB) hA

/-- Upper extremal-eigenvalue Loewner power bound for `weightedHarmMean w` (`1 ≤ p`). -/
theorem weightedHarmMean_rpow_le_eigMax_rpow_sub_one_smul {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {p : ℝ} (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    weightedHarmMean w (fun i ↦ (A i) ^ p) ≤
      eigMax (weightedHarmMean w A) ^ (p - 1) • weightedHarmMean w A := by
  have _ : NeZero k := hw.neZero; rw [weightedHarmMean_eq_adjointMean]
  exact adjointMean_rpow_le_eigMax_rpow_sub_one_smul (isMultivarKuboAndoMean_weightedArithMean hw)
    (fun _ hB ↦ eigMin_rpow_sub_one_smul_weightedArithMean_le hw hp hB) hA

/-- Lower extremal-eigenvalue Loewner power bound for `weightedHarmMean w` (`0 < p ≤ 1`). -/
theorem eigMax_rpow_sub_one_smul_weightedHarmMean_le {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMax (weightedHarmMean w A) ^ (p - 1) • weightedHarmMean w A ≤
      weightedHarmMean w (fun i ↦ (A i) ^ p) := by
  have _ : NeZero k := hw.neZero; rw [weightedHarmMean_eq_adjointMean]
  exact eigMax_rpow_sub_one_smul_adjointMean_le (isMultivarKuboAndoMean_weightedArithMean hw)
    (fun _ hB ↦ weightedArithMean_rpow_le_eigMin_rpow_sub_one_smul hw hp0 hp1 hB) hA

private lemma deformedMean_weightedHarmMean_eq_adjoint {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) {B : Fin k → Matrix n n ℂ} (hB : ∀ i, (B i).PosDef) :
    deformedMean (weightedHarmMean w) g B =
      adjointMean (deformedMean (weightedArithMean w) (adjointRepFun g)) B := by
  have _ : NeZero k := hw.neZero
  have hadj_idem : adjointRepFun (adjointRepFun g) = g := by ext x; simp [adjointRepFun_apply]
  rw [weightedHarmMean_eq_adjointMean,
    adjointMean_deformedMean (isMultivarKuboAndoMean_weightedArithMean hw)
      (isKuboAndoRepFun_adjointRepFun hg) (isNonConstantRepFun_adjointRepFun hg_nc) hB, hadj_idem]

/-- Upper extremal-eigenvalue Loewner power bound (`1 ≤ p`) for `deformedMean (weightedHarmMean w)
g` when `g` is non-constant and `adjointRepFun g` is power monotone increasing. -/
theorem deformedMean_weightedHarmMean_rpow_le_eigMax_rpow_sub_one_smul {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) (hpmi : IsPowerMonotoneIncreasing (adjointRepFun g))
    {p : ℝ} (hp : 1 ≤ p) {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    deformedMean (weightedHarmMean w) g (fun i ↦ (A i) ^ p) ≤
      eigMax (deformedMean (weightedHarmMean w) g A) ^ (p - 1) •
        deformedMean (weightedHarmMean w) g A := by
  have _ : NeZero k := hw.neZero
  rw [deformedMean_weightedHarmMean_eq_adjoint hw hg hg_nc (fun i ↦ (hA i).rpow_posDef p),
    deformedMean_weightedHarmMean_eq_adjoint hw hg hg_nc hA]
  exact adjointMean_rpow_le_eigMax_rpow_sub_one_smul
    (isMultivarKuboAndoMean_deformedMean (isMultivarKuboAndoMean_weightedArithMean hw)
      (isKuboAndoRepFun_adjointRepFun hg) (isNonConstantRepFun_adjointRepFun hg_nc))
    (fun _ hB ↦ eigMin_rpow_sub_one_smul_deformedMean_weightedArithMean_le hw
      (isKuboAndoRepFun_adjointRepFun hg) (isNonConstantRepFun_adjointRepFun hg_nc) hpmi hp hB) hA

/-- Lower extremal-eigenvalue Loewner power bound (`0 < p ≤ 1`) for `deformedMean
(weightedHarmMean w) g` when `g` is non-constant and `adjointRepFun g` is power monotone
increasing. -/
theorem eigMax_rpow_sub_one_smul_deformedMean_weightedHarmMean_le {w : Fin k → ℝ}
    (hw : IsProbabilityWeights w) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) (hpmi : IsPowerMonotoneIncreasing (adjointRepFun g))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMax (deformedMean (weightedHarmMean w) g A) ^ (p - 1) •
        deformedMean (weightedHarmMean w) g A ≤
      deformedMean (weightedHarmMean w) g (fun i ↦ (A i) ^ p) := by
  have _ : NeZero k := hw.neZero
  rw [deformedMean_weightedHarmMean_eq_adjoint hw hg hg_nc (fun i ↦ (hA i).rpow_posDef p),
    deformedMean_weightedHarmMean_eq_adjoint hw hg hg_nc hA]
  exact eigMax_rpow_sub_one_smul_adjointMean_le
    (isMultivarKuboAndoMean_deformedMean (isMultivarKuboAndoMean_weightedArithMean hw)
      (isKuboAndoRepFun_adjointRepFun hg) (isNonConstantRepFun_adjointRepFun hg_nc))
    (fun _ hB ↦ deformedMean_weightedArithMean_rpow_le_eigMin_rpow_sub_one_smul hw
      (isKuboAndoRepFun_adjointRepFun hg) (isNonConstantRepFun_adjointRepFun hg_nc) hpmi
      hp0 hp1 hB) hA
end Section5

/-! ### Section 6: Lemma 8 and Lemma 9 -/

section Section6
variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ} [NeZero k]

/-- Lower bound for reciprocal-power deformed means (`1 ≤ p`). -/
theorem eigMin_rpow_sub_one_smul_deformedMean_le_rpowInv
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g) {p : ℝ} (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMin (deformedMean M g A) ^ (p - 1) • deformedMean M g A ≤
      deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i) ^ p) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hg_inv := isKuboAndoRepFun_rpowInvRepFun hg hp
  have hg_inv_nc := isNonConstantRepFun_rpowInvRepFun hg_nc hp_pos.ne'
  set X := deformedMean M g A; have hX : X.PosDef := deformedMean_posDef hM hg hg_nc hA
  set lam : ℝ := eigMin X; have hlam : 0 < lam := eigMin_pos hX
  refine smul_le_deformedMean_of_one_le hM hg_inv hg_inv_nc (fun i ↦ (hA i).rpow_posDef p) hX
    (Real.rpow_pos_of_pos hlam (p - 1)) ?_
  set Z : Matrix n n ℂ := CFC.sqrt X⁻¹
  have hZh : Z.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X⁻¹)).isHermitian
  rw [← deformedMean_cfc_conj_eq_one hM hg hg_nc hA]
  refine hM.mono (fun i ↦ posDef_cfc_repFun (posDef_sqrt_inv_conj_mat hX (hA i)) hg)
    (fun i ↦ posDef_cfc_repFun ((posDef_sqrt_inv_conj_mat hX ((hA i).rpow_posDef p)).smul
      (inv_pos.mpr (Real.rpow_pos_of_pos hlam (p - 1)))) hg_inv) fun i ↦ ?_
  have hSi : (Z * A i * Z).PosDef := posDef_sqrt_inv_conj_mat hX (hA i)
  have hSip : (Z * (A i) ^ p * Z).PosDef := posDef_sqrt_inv_conj_mat hX ((hA i).rpow_posDef p)
  let C : Matrix n n ℂ := lam ^ ((1 : ℝ) / 2) • Z
  have hCApC : Cᴴ * (A i) ^ p * C = lam • (Z * (A i) ^ p * Z) :=
    rpow_half_smul_conj hlam hZh ((A i) ^ p)
  have hhp := (isKuboAndoRepFun_rpow ⟨one_div_nonneg.mpr hp_pos.le,
    div_le_one_of_le₀ hp hp_pos.le⟩).conj_cfc_le_cfc_conj ((hA i).rpow_posDef p)
    (hCApC ▸ hSip.smul hlam) (eigMin_smul_sqrt_inv_contraction hX)
  rw [← CFC.rpow_eq_cfc_real ((hA i).rpow_posDef p).posSemidef.nonneg,
    ← CFC.rpow_eq_cfc_real (hCApC ▸ hSip.smul hlam).posSemidef.nonneg,
    CFC.rpow_rpow (A i) p (1 / p) (hA i).isStrictlyPositive, mul_one_div_cancel hp_pos.ne',
    CFC.rpow_one (A i) (hA i).posSemidef.nonneg, rpow_half_smul_conj hlam hZh (A i), hCApC,
    hSip.smul_rpow hlam (1 / p)] at hhp
  have hscaled := real_smul_le_smul_mat (inv_nonneg.mpr hlam.le) hhp
  have hexp : lam⁻¹ * lam ^ (1 / p) = ((lam ^ (p - 1))⁻¹) ^ (1 / p) := by
    rw [← Real.rpow_neg hlam.le, ← Real.rpow_mul hlam.le,
      ← Real.rpow_neg_one lam, ← Real.rpow_add hlam]
    congr 1; field_simp [hp_pos.ne']; ring
  have hP_pd := hSip.smul (inv_pos.mpr (Real.rpow_pos_of_pos hlam (p - 1)))
  rw [inv_smul_smul₀ hlam.ne', smul_smul, hexp,
    ← hSip.smul_rpow (inv_pos.mpr (Real.rpow_pos_of_pos hlam (p - 1))) (1 / p)] at hscaled
  exact (hg.cfc_mono hSi (hP_pd.rpow_posDef (1 / p)) hscaled).trans_eq
    (cfc_rpowInvRepFun_eq hP_pd g p).symm

/-- Upper bound for reciprocal-power deformed means (`1 ≤ p`). -/
theorem deformedMean_rpowInv_le_eigMax_rpow_sub_one_smul
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g) {p : ℝ} (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i) ^ p) ≤
      eigMax (deformedMean M g A) ^ (p - 1) • deformedMean M g A := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hg_inv := isKuboAndoRepFun_rpowInvRepFun hg hp
  have hg_inv_nc := isNonConstantRepFun_rpowInvRepFun hg_nc hp_pos.ne'
  set X := deformedMean M g A; set Y := deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i) ^ p)
  have hX := deformedMean_posDef hM hg hg_nc hA
  have hY := deformedMean_posDef hM hg_inv hg_inv_nc (fun i ↦ (hA i).rpow_posDef p)
  have hdual := eigMin_rpow_sub_one_smul_deformedMean_le_rpowInv
    (isMultivarKuboAndoMean_adjointMean hM) (isKuboAndoRepFun_adjointRepFun hg)
    (isNonConstantRepFun_adjointRepFun hg_nc) hp (fun i ↦ (hA i).inv)
  rw [deformedMean_adjoint_inv hM (isKuboAndoRepFun_adjointRepFun hg)
      (isNonConstantRepFun_adjointRepFun hg_nc) hg hg_nc (fun _ _ ↦ rfl) hA,
    show (fun i ↦ ((A i)⁻¹) ^ p) = fun i ↦ ((A i) ^ p)⁻¹ from
      funext fun i ↦ (inv_rpow_posDef (hA i) p).symm,
    deformedMean_adjoint_inv hM (isKuboAndoRepFun_rpowInvRepFun (isKuboAndoRepFun_adjointRepFun hg)
      hp) (isNonConstantRepFun_rpowInvRepFun (isNonConstantRepFun_adjointRepFun hg_nc) hp_pos.ne')
      hg_inv hg_inv_nc (fun x hx ↦ by simp [rpowInvRepFun_apply, adjointRepFun_apply,
        Real.inv_rpow hx.le]) (fun i ↦ (hA i).rpow_posDef p)] at hdual
  have hinv :=
    (hX.inv.smul (Real.rpow_pos_of_pos (eigMin_pos hX.inv) (p - 1))).inv_le_inv hdual
  rwa [posDef_inv_inv hY,
    inv_pos_smul (Real.rpow_pos_of_pos (eigMin_pos hX.inv) (p - 1)) hX.inv,
    posDef_inv_inv hX, eigMin_inv hX, Real.inv_rpow (eigMax_pos hX).le, inv_inv] at hinv

/-- Two-sided extremal-eigenvalue Loewner sandwich for `deformedMean M (rpowInvRepFun g p)`
(`1 ≤ p`). -/
theorem deformedMean_rpowInv_bounds
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g) {p : ℝ} (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMin (deformedMean M g A) ^ (p - 1) • deformedMean M g A ≤
        deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i) ^ p) ∧
      deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i) ^ p) ≤
        eigMax (deformedMean M g A) ^ (p - 1) • deformedMean M g A :=
  ⟨eigMin_rpow_sub_one_smul_deformedMean_le_rpowInv hM hg hg_nc hp hA,
    deformedMean_rpowInv_le_eigMax_rpow_sub_one_smul hM hg hg_nc hp hA⟩

/-- Upper bound for `deformedMean M g (fun i ↦ (A i) ^ p)` in terms of `rpowRepFun g p`
(`0 < p ≤ 1`). -/
theorem deformedMean_rpow_le_eigMin_rpow_sub_one_smul_rpow
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    deformedMean M g (fun i ↦ (A i) ^ p) ≤
      eigMin (deformedMean M (rpowRepFun g p) A) ^ (p - 1) • deformedMean M (rpowRepFun g p) A := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have hgp := isKuboAndoRepFun_rpowRepFun hg hp0 hp1
  have hgp_nc := isNonConstantRepFun_rpowRepFun hg_nc hp0.ne'
  set X := deformedMean M (rpowRepFun g p) A
  have hX : X.PosDef := deformedMean_posDef hM hgp hgp_nc hA
  refine deformedMean_le_smul_of_le_one hM hg hg_nc (fun i ↦ (hA i).rpow_posDef p) hX
    (Real.rpow_pos_of_pos (eigMin_pos hX) (p - 1)) ?_
  rw [← deformedMean_cfc_conj_eq_one hM hgp hgp_nc hA]
  refine hM.mono
    (fun i ↦ posDef_cfc_repFun ((posDef_sqrt_inv_conj_mat hX ((hA i).rpow_posDef p)).smul
      (inv_pos.mpr (Real.rpow_pos_of_pos (eigMin_pos hX) (p - 1)))) hg)
    (fun i ↦ posDef_cfc_repFun (posDef_sqrt_inv_conj_mat hX (hA i)) hgp) fun i ↦ ?_
  have hSi := posDef_sqrt_inv_conj_mat hX (hA i)
  have hSip := posDef_sqrt_inv_conj_mat hX ((hA i).rpow_posDef p)
  exact (hg.cfc_mono (hSip.smul (inv_pos.mpr (Real.rpow_pos_of_pos (eigMin_pos hX) (p - 1))))
    (hSi.rpow_posDef p) (eigMin_inv_smul_conj_rpow_le hX (hA i) hp0 hp1)).trans_eq
    (cfc_rpowRepFun_eq hSi g p).symm

/-- Lower bound for `deformedMean M g (fun i ↦ (A i) ^ p)` in terms of `rpowRepFun g p`
(`0 < p ≤ 1`). -/
theorem eigMax_rpow_sub_one_smul_deformedMean_rpow_le
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMax (deformedMean M (rpowRepFun g p) A) ^ (p - 1) • deformedMean M (rpowRepFun g p) A ≤
      deformedMean M g (fun i ↦ (A i) ^ p) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  have hgp := isKuboAndoRepFun_rpowRepFun hg hp0 hp1
  have hgp_nc := isNonConstantRepFun_rpowRepFun hg_nc hp0.ne'
  set X := deformedMean M (rpowRepFun g p) A; set Y := deformedMean M g (fun i ↦ (A i) ^ p)
  have hX := deformedMean_posDef hM hgp hgp_nc hA
  have hY := deformedMean_posDef hM hg hg_nc (fun i ↦ (hA i).rpow_posDef p)
  have hdual := deformedMean_rpow_le_eigMin_rpow_sub_one_smul_rpow
    (isMultivarKuboAndoMean_adjointMean hM) (isKuboAndoRepFun_adjointRepFun hg)
    (isNonConstantRepFun_adjointRepFun hg_nc) hp0 hp1 (fun i ↦ (hA i).inv)
  rw [show (fun i ↦ ((A i)⁻¹) ^ p) = fun i ↦ ((A i) ^ p)⁻¹ from
      funext fun i ↦ (inv_rpow_posDef (hA i) p).symm,
    deformedMean_adjoint_inv hM (isKuboAndoRepFun_adjointRepFun hg)
      (isNonConstantRepFun_adjointRepFun hg_nc) hg hg_nc (fun _ _ ↦ rfl)
      (fun i ↦ (hA i).rpow_posDef p),
    deformedMean_adjoint_inv hM
      (isKuboAndoRepFun_rpowRepFun (isKuboAndoRepFun_adjointRepFun hg) hp0 hp1)
      (isNonConstantRepFun_rpowRepFun (isNonConstantRepFun_adjointRepFun hg_nc) hp0.ne')
      hgp hgp_nc (fun x hx ↦ by simp [rpowRepFun_apply, adjointRepFun_apply, Real.inv_rpow hx.le])
      hA] at hdual
  have hinv := hY.inv.inv_le_inv hdual
  rwa [posDef_inv_inv hY,
    inv_pos_smul (Real.rpow_pos_of_pos (eigMin_pos hX.inv) (p - 1)) hX.inv,
    posDef_inv_inv hX, eigMin_inv hX, Real.inv_rpow (eigMax_pos hX).le, inv_inv] at hinv

/-- Two-sided extremal-eigenvalue Loewner sandwich for `deformedMean M g (fun i ↦ (A i) ^ p)` in
terms of `deformedMean M (rpowRepFun g p) A` (`0 < p ≤ 1`). -/
theorem deformedMean_rpowRep_bounds
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef) :
    eigMax (deformedMean M (rpowRepFun g p) A) ^ (p - 1) • deformedMean M (rpowRepFun g p) A ≤
        deformedMean M g (fun i ↦ (A i) ^ p) ∧
      deformedMean M g (fun i ↦ (A i) ^ p) ≤
        eigMin (deformedMean M (rpowRepFun g p) A) ^ (p - 1) • deformedMean M (rpowRepFun g p) A :=
  ⟨eigMax_rpow_sub_one_smul_deformedMean_rpow_le hM hg hg_nc hp0 hp1 hA,
    deformedMean_rpow_le_eigMin_rpow_sub_one_smul_rpow hM hg hg_nc hp0 hp1 hA⟩
end Section6

/-! ### Section 7: Theorem 6 — Counterexample and Repaired Bounds -/

section Section7Counterexample
open scoped Matrix.Norms.L2Operator

private lemma diag_re_le_of_le {P Q : Matrix (Fin 2) (Fin 2) ℂ} (h : P ≤ Q) (i : Fin 2) :
    RCLike.re (P i i) ≤ RCLike.re (Q i i) := by
  have hv := (Matrix.le_iff.mp h).re_dotProduct_nonneg (Pi.single i 1)
  simpa [Matrix.mulVec_single_one] using hv

/-- Concrete `2 × 2` positive definite counterexample to the swapped `eigMin` / `eigMax`
formulation of the reciprocal-power deformed-mean Kantorovich bounds and both Markov tail
inequalities of Theorem 6 (Eqs. 150–151,
with `Ω = Unit`, `μ = Measure.dirac ()`, `k = 1`, `M = weightedArithMean (fun _ ↦ 1)`,
`g = fun x ↦ x ^ (1 / 2)`, `m = 1`, `U = 2`, `p = 2`, `r = 1`, `A _ _ = Matrix.diagonal ![1, 2]`,
`C = Matrix.diagonal ![100, 3]`, and `C' = Matrix.diagonal ![3 / 2, 100]`). -/
theorem not_deformedMean_rpowInv_le_kantorovichConst_eigMin_fin_two :
    let μ : Measure Unit := Measure.dirac ()
    let M : (Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
      weightedArithMean (fun _ ↦ 1)
    let g : ℝ → ℝ := fun x ↦ x ^ ((1 : ℝ) / 2)
    let A : Fin 1 → Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ Matrix.diagonal ![(1 : ℂ), 2]
    let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(100 : ℂ), 3]
    let C' : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(3 / 2 : ℂ), 100]
    let X : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun ω ↦ deformedMean M g (fun i ↦ A i ω)
    let Y : Unit → Matrix (Fin 2) (Fin 2) ℂ :=
      fun ω ↦ deformedMean M (rpowInvRepFun g 2) (fun i ↦ (A i ω) ^ (2 : ℝ))
    IsProbabilityMeasure μ ∧ IsMultivarKuboAndoMean M ∧ Measurable M ∧
      IsKuboAndoRepFun g ∧ IsNonConstantRepFun g ∧ C.PosDef ∧ C'.PosDef ∧
      (∀ i, AEMeasurable (A i) μ) ∧
      (∀ᵐ ω ∂μ, ∀ i, (A i ω).PosDef ∧
        (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A i ω ∧
        A i ω ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ¬ (((kantorovichConst 2 1 2)⁻¹ * eigMax (X ()) ^ ((2 : ℝ) - 1)) • X () ≤ Y ()) ∧
      ¬ (Y () ≤ (kantorovichConst 2 1 2 * eigMin (X ()) ^ ((2 : ℝ) - 1)) • X ()) ∧
      μ.real {ω | ¬ (Y ω ≤ C)} = 1 ∧
      RCLike.re (((∫ ω,
        ((kantorovichConst 2 1 2 * eigMin (X ω) ^ ((2 : ℝ) - 1)) • X ω) ^ (1 : ℝ) ∂μ) *
        C⁻¹).trace) = 609 / 800 ∧
      ¬ (μ.real {ω | ¬ (Y ω ≤ C)} ≤
        RCLike.re (((∫ ω,
          ((kantorovichConst 2 1 2 * eigMin (X ω) ^ ((2 : ℝ) - 1)) • X ω) ^ (1 : ℝ) ∂μ) *
          C⁻¹).trace)) ∧
      μ.real {ω | ¬ (((kantorovichConst 2 1 2)⁻¹ * eigMax (X ω) ^ ((2 : ℝ) - 1)) • X ω ≤ C')} =
        1 ∧
      RCLike.re (((∫ ω, (Y ω) ^ (1 : ℝ) ∂μ) * C'⁻¹).trace) = 53 / 75 ∧
      ¬ (μ.real {ω | ¬ (((kantorovichConst 2 1 2)⁻¹ * eigMax (X ω) ^ ((2 : ℝ) - 1)) • X ω ≤ C')} ≤
        RCLike.re (((∫ ω, (Y ω) ^ (1 : ℝ) ∂μ) * C'⁻¹).trace)) := by
  intro μ M g A C C' X Y
  have hw : IsProbabilityWeights (fun _ : Fin 1 ↦ (1 : ℝ)) :=
    isProbabilityWeights_iff.mpr ⟨fun _ ↦ zero_le_one, by simp⟩
  have hM : IsMultivarKuboAndoMean M := isMultivarKuboAndoMean_weightedArithMean hw
  have hg : IsKuboAndoRepFun g := isKuboAndoRepFun_rpow ⟨by norm_num, by norm_num⟩
  have hg_nc : IsNonConstantRepFun g := isNonConstantRepFun_rpow (by norm_num)
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 2]
  have hA₀ : A₀.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hC : C.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hC' : C'.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAm : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A₀ := Matrix.le_iff.mpr <|
    (show A₀ - (1 : ℝ) • 1 = Matrix.diagonal ![(0 : ℂ), 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]; norm_num) ▸
      PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAU : A₀ ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := Matrix.le_iff.mpr <|
    (show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A₀ = Matrix.diagonal ![(1 : ℂ), 0] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, Complex.real_smul]; norm_num) ▸
      PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hX_eq : X () = A₀ := (eq_deformedMean_of_posDef_eq hM hg hg_nc (fun _ ↦ hA₀) hA₀ <| by
    change A₀ = weightedArithMean (fun _ : Fin 1 ↦ 1) (fun _ ↦ kuboAndoMean g A₀ A₀)
    rw [weightedArithMean_apply, Finset.univ_unique, Finset.sum_singleton, one_smul,
      kuboAndoMean_self hg hA₀]).symm
  have hY_eq : Y () = Matrix.diagonal ![(1 : ℂ), 4] := by
    have hg2 := isKuboAndoRepFun_rpowInvRepFun hg one_le_two
    have hg2_nc := isNonConstantRepFun_rpowInvRepFun hg_nc two_ne_zero
    have hA₀_sq : A₀ ^ (2 : ℝ) = Matrix.diagonal ![(1 : ℂ), 4] := by
      rw [show A₀ ^ (2 : ℝ) = A₀ ^ (2 : ℕ) from CFC.rpow_natCast A₀ 2 hA₀.posSemidef.nonneg]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, sq]; norm_num
    refine (eq_deformedMean_of_posDef_eq hM hg2 hg2_nc (fun _ ↦ hA₀.rpow_posDef 2)
      (hA₀.rpow_posDef 2) ?_).symm.trans hA₀_sq
    change A₀ ^ (2 : ℝ) = weightedArithMean (fun _ : Fin 1 ↦ 1)
      (fun _ ↦ kuboAndoMean (rpowInvRepFun g 2) (A₀ ^ (2 : ℝ)) (A₀ ^ (2 : ℝ)))
    rw [weightedArithMean_apply, Finset.univ_unique, Finset.sum_singleton, one_smul,
      kuboAndoMean_self hg2 (hA₀.rpow_posDef 2)]
  have heigMin : eigMin A₀ = 1 := le_antisymm
    (by simpa [A₀, Complex.real_smul] using diag_re_le_of_le (eigMin_smul_one_le hA₀.isHermitian) 0)
    ((le_eigMin_iff hA₀.isHermitian 1).mpr hAm)
  have heigMax : eigMax A₀ = 2 := le_antisymm ((eigMax_le_iff hA₀.isHermitian 2).mpr hAU)
    (by simpa [A₀, Complex.real_smul] using diag_re_le_of_le (le_eigMax_smul_one hA₀.isHermitian) 1)
  have hK : kantorovichConst 2 1 2 = 9 / 8 := by
    rw [kantorovichConst_two zero_lt_one one_le_two]; norm_num
  have hnot_lo :
      ¬ (((kantorovichConst 2 1 2)⁻¹ * eigMax (X ()) ^ ((2 : ℝ) - 1)) • X () ≤ Y ()) := by
    rw [hX_eq, hY_eq, heigMax, hK, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; intro hle
    have h0 := diag_re_le_of_le hle 0; simp [A₀, Complex.real_smul] at h0; norm_num at h0
  have hnot_hi : ¬ (Y () ≤ (kantorovichConst 2 1 2 * eigMin (X ()) ^ ((2 : ℝ) - 1)) • X ()) := by
    rw [hX_eq, hY_eq, heigMin, hK, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; intro hle
    have h1 := diag_re_le_of_le hle 1; simp [A₀, Complex.real_smul] at h1; norm_num at h1
  have hnot_YC : ¬ (Y () ≤ C) := by
    rw [hY_eq]; intro hle; have h1 := diag_re_le_of_le hle 1; simp [C] at h1; norm_num at h1
  have hprob : μ.real {ω | ¬ (Y ω ≤ C)} = 1 := by
    rw [show {ω : Unit | ¬ (Y ω ≤ C)} = Set.univ by ext ⟨⟩; simp [hnot_YC], probReal_univ]
  have hC_inv : C⁻¹ = Matrix.diagonal ![(1 / 100 : ℂ), 1 / 3] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have htrace : RCLike.re (((∫ ω,
      ((kantorovichConst 2 1 2 * eigMin (X ω) ^ ((2 : ℝ) - 1)) • X ω) ^ (1 : ℝ) ∂μ) *
      C⁻¹).trace) = 609 / 800 := by
    rw [integral_dirac _ (), hX_eq, heigMin, hK, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      CFC.rpow_one _ (hA₀.smul (by norm_num : (0 : ℝ) < 9 / 8 * 1)).posSemidef.nonneg, hC_inv]
    simp [A₀, Matrix.trace, Fin.sum_univ_two, Complex.real_smul]; norm_num
  have hnot_XC' :
      ¬ (((kantorovichConst 2 1 2)⁻¹ * eigMax (X ()) ^ ((2 : ℝ) - 1)) • X () ≤ C') := by
    rw [hX_eq, heigMax, hK, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; intro hle
    have h0 := diag_re_le_of_le hle 0; simp [A₀, C', Complex.real_smul] at h0; norm_num at h0
  have hprob' :
      μ.real {ω | ¬ (((kantorovichConst 2 1 2)⁻¹ * eigMax (X ω) ^ ((2 : ℝ) - 1)) • X ω ≤ C')} =
        1 := by
    rw [show {ω : Unit | ¬ (((kantorovichConst 2 1 2)⁻¹ * eigMax (X ω) ^ ((2 : ℝ) - 1)) • X ω ≤
      C')} = Set.univ by ext ⟨⟩; simp [hnot_XC'], probReal_univ]
  have hC'_inv : C'⁻¹ = Matrix.diagonal ![(2 / 3 : ℂ), 1 / 100] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C']
  have hY_pd : (Y ()).PosDef := by
    rw [hY_eq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have htrace' : RCLike.re (((∫ ω, (Y ω) ^ (1 : ℝ) ∂μ) * C'⁻¹).trace) = 53 / 75 := by
    rw [integral_dirac _ (), CFC.rpow_one _ hY_pd.posSemidef.nonneg, hY_eq, hC'_inv]
    simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  exact ⟨inferInstance, hM, measurable_weightedArithMean _, hg, hg_nc, hC, hC',
    fun _ ↦ aemeasurable_const, Eventually.of_forall fun _ _ ↦ ⟨hA₀, hAm, hAU⟩,
    hnot_lo, hnot_hi, hprob, htrace, by rw [hprob, htrace]; norm_num,
    hprob', htrace', by rw [hprob', htrace']; norm_num⟩
end Section7Counterexample

section Section7RepairedBounds
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ} [NeZero k]

omit [Fintype n] [DecidableEq n] in
private lemma le_of_smul_one_le_le_smul_one' {n : Type*} [Finite n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {m U : ℝ} (hAm : m • (1 : Matrix n n ℂ) ≤ A)
    (hAU : A ≤ U • (1 : Matrix n n ℂ)) : m ≤ U := by
  cases nonempty_fintype n; exact ((le_eigMin_iff hA.isHermitian m).mpr hAm).trans
    ((eigMin_le_eigMax hA.isHermitian).trans ((eigMax_le_iff hA.isHermitian U).mpr hAU))

/-- Repaired Kantorovich upper Loewner bound for `deformedMean M (rpowInvRepFun g p)` (`1 ≤ p`). -/
theorem deformedMean_rpowInv_le_kantorovichConst_eigMax_smul
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    {U m p : ℝ} (hm : 0 < m) (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    (hAm : ∀ i, m • (1 : Matrix n n ℂ) ≤ A i) (hAU : ∀ i, A i ≤ U • (1 : Matrix n n ℂ)) :
    deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i) ^ p) ≤
      (kantorovichConst U m p * eigMax (deformedMean M g A) ^ (p - 1)) • deformedMean M g A := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  have hmU : m ≤ U := le_of_smul_one_le_le_smul_one' (hA i₀) (hAm i₀) (hAU i₀)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hg_inv := isKuboAndoRepFun_rpowInvRepFun hg hp
  have hg_inv_nc := isNonConstantRepFun_rpowInvRepFun hg_nc hp_pos.ne'
  set X := deformedMean M g A; have hX : X.PosDef := deformedMean_posDef hM hg hg_nc hA
  set μmax : ℝ := eigMax X; have hμmax : 0 < μmax := eigMax_pos hX
  set K₁ : ℝ := kantorovichConst U m p; have hK₁ : 0 < K₁ := kantorovichConst_pos hm hmU hp
  have hc_pos : 0 < K₁ * μmax ^ (p - 1) := mul_pos hK₁ (Real.rpow_pos_of_pos hμmax (p - 1))
  refine deformedMean_le_smul_of_le_one hM hg_inv hg_inv_nc (fun i ↦ (hA i).rpow_posDef p) hX
    hc_pos ?_
  set Z : Matrix n n ℂ := CFC.sqrt X⁻¹; let B : Matrix n n ℂ := μmax ^ ((1 : ℝ) / 2) • Z
  have hZ : Z.PosDef := by dsimp [Z]; rw [CFC.sqrt_eq_rpow]; exact hX.inv.rpow_posDef (1 / 2)
  have hB1 : (1 : Matrix n n ℂ) ≤ B ^ 2 := by
    rw [sq, show B * B = B * 1 * B by rw [Matrix.mul_one], rpow_half_smul_mul hμmax Z 1,
      Matrix.mul_one, CFC.sqrt_mul_sqrt_self X⁻¹ hX.inv.posSemidef.nonneg]
    have hinv := hX.inv_le_inv (le_eigMax_smul_one hX.isHermitian)
    rw [inv_pos_smul hμmax PosDef.one, inv_one] at hinv
    simpa [smul_smul, mul_inv_cancel₀ hμmax.ne'] using real_smul_le_smul_mat hμmax.le hinv
  rw [← deformedMean_cfc_conj_eq_one hM hg hg_nc hA]
  refine hM.mono
    (fun i ↦ posDef_cfc_repFun ((posDef_sqrt_inv_conj_mat hX ((hA i).rpow_posDef p)).smul
      (inv_pos.mpr hc_pos)) hg_inv)
    (fun i ↦ posDef_cfc_repFun (posDef_sqrt_inv_conj_mat hX (hA i)) hg) fun i ↦ ?_
  have hSi := posDef_sqrt_inv_conj_mat hX (hA i)
  have hSip := posDef_sqrt_inv_conj_mat hX ((hA i).rpow_posDef p)
  have hkant := conj_rpow_le_kantorovichConst_smul_rpow_of_one_le_sq (hA i)
    (hZ.smul (Real.rpow_pos_of_pos hμmax (1 / 2))) hm hmU hp (hAm i) (hAU i) hB1
  rw [rpow_half_smul_mul hμmax Z ((A i) ^ p), rpow_half_smul_mul hμmax Z (A i),
    hSi.smul_rpow hμmax p, smul_smul] at hkant
  have hscaled := real_smul_le_smul_mat
    (inv_nonneg.mpr (mul_pos hK₁ (Real.rpow_pos_of_pos hμmax p)).le) hkant
  have hscal_eq : (K₁ * μmax ^ p)⁻¹ * μmax = (K₁ * μmax ^ (p - 1))⁻¹ := by
    rw [show μmax ^ p = μmax ^ (p - 1) * μmax by rw [← Real.rpow_add_one hμmax.ne', sub_add_cancel]]
    field_simp [hK₁.ne', hμmax.ne', (Real.rpow_pos_of_pos hμmax (p - 1)).ne']
  rw [inv_smul_smul₀ (mul_pos hK₁ (Real.rpow_pos_of_pos hμmax p)).ne', smul_smul,
    hscal_eq] at hscaled
  have hP_pd := hSip.smul (inv_pos.mpr hc_pos)
  have hrpow := hP_pd.posSemidef.rpow_le_rpow_of_mem_Icc_zero_one
    ⟨one_div_nonneg.mpr hp_pos.le, div_le_one_of_le₀ hp hp_pos.le⟩ hscaled
  rw [CFC.rpow_rpow _ p (1 / p) hSi.isStrictlyPositive, mul_one_div_cancel hp_pos.ne',
    CFC.rpow_one _ hSi.posSemidef.nonneg] at hrpow
  exact (cfc_rpowInvRepFun_eq hP_pd g p).trans_le
    (hg.cfc_mono (hP_pd.rpow_posDef (1 / p)) hSi hrpow)

/-- Repaired Kantorovich lower Loewner bound for `deformedMean M (rpowInvRepFun g p)` (`1 ≤ p`). -/
theorem kantorovichConst_inv_eigMin_smul_le_deformedMean_rpowInv
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    {U m p : ℝ} (hm : 0 < m) (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    (hAm : ∀ i, m • (1 : Matrix n n ℂ) ≤ A i) (hAU : ∀ i, A i ≤ U • (1 : Matrix n n ℂ)) :
    ((kantorovichConst U m p)⁻¹ * eigMin (deformedMean M g A) ^ (p - 1)) • deformedMean M g A ≤
      deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i) ^ p) := by
  rcases isEmpty_or_nonempty n with hE | hNE; · exact le_of_eq (Subsingleton.elim _ _)
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  have hmU : m ≤ U := le_of_smul_one_le_le_smul_one' (hA i₀) (hAm i₀) (hAU i₀)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp; have hU : 0 < U := hm.trans_le hmU
  have hg_inv := isKuboAndoRepFun_rpowInvRepFun hg hp
  have hg_inv_nc := isNonConstantRepFun_rpowInvRepFun hg_nc hp_pos.ne'
  set X := deformedMean M g A; set Y := deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i) ^ p)
  have hX := deformedMean_posDef hM hg hg_nc hA
  have hY := deformedMean_posDef hM hg_inv hg_inv_nc (fun i ↦ (hA i).rpow_posDef p)
  have hdual := deformedMean_rpowInv_le_kantorovichConst_eigMax_smul
    (isMultivarKuboAndoMean_adjointMean hM) (isKuboAndoRepFun_adjointRepFun hg)
    (isNonConstantRepFun_adjointRepFun hg_nc) (inv_pos.mpr hU) hp
    (fun i ↦ (hA i).inv)
    (fun i ↦ by simpa [inv_pos_smul hU PosDef.one, inv_one] using (hA i).inv_le_inv (hAU i))
    (fun i ↦ by simpa [inv_pos_smul hm PosDef.one, inv_one] using
      (PosDef.one.smul hm).inv_le_inv (hAm i))
  rw [kantorovichConst_inv_swap hm hmU hp,
    deformedMean_adjoint_inv hM (isKuboAndoRepFun_adjointRepFun hg)
      (isNonConstantRepFun_adjointRepFun hg_nc) hg hg_nc (fun _ _ ↦ rfl) hA,
    show (fun i ↦ ((A i)⁻¹) ^ p) = fun i ↦ ((A i) ^ p)⁻¹ from
      funext fun i ↦ (inv_rpow_posDef (hA i) p).symm,
    deformedMean_adjoint_inv hM
      (isKuboAndoRepFun_rpowInvRepFun (isKuboAndoRepFun_adjointRepFun hg) hp)
      (isNonConstantRepFun_rpowInvRepFun (isNonConstantRepFun_adjointRepFun hg_nc) hp_pos.ne')
      hg_inv hg_inv_nc (fun x hx ↦ by simp [rpowInvRepFun_apply, adjointRepFun_apply,
        Real.inv_rpow hx.le]) (fun i ↦ (hA i).rpow_posDef p)] at hdual
  have hinv := hY.inv.inv_le_inv hdual
  rwa [posDef_inv_inv hY, inv_pos_smul (mul_pos (kantorovichConst_pos hm hmU hp)
      (Real.rpow_pos_of_pos (eigMax_pos hX.inv) (p - 1))) hX.inv,
    posDef_inv_inv hX, mul_inv, eigMax_inv hX, Real.inv_rpow (eigMin_pos hX).le, inv_inv] at hinv

/-- Bundled two-sided Kantorovich Loewner sandwich for `deformedMean M (rpowInvRepFun g p)`
(`1 ≤ p`). -/
theorem deformedMean_rpowInv_kantorovichConst_bounds
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    {U m p : ℝ} (hm : 0 < m) (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    (hAm : ∀ i, m • (1 : Matrix n n ℂ) ≤ A i) (hAU : ∀ i, A i ≤ U • (1 : Matrix n n ℂ)) :
    ((kantorovichConst U m p)⁻¹ * eigMin (deformedMean M g A) ^ (p - 1)) • deformedMean M g A ≤
        deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i) ^ p) ∧
      deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i) ^ p) ≤
        (kantorovichConst U m p * eigMax (deformedMean M g A) ^ (p - 1)) • deformedMean M g A :=
  ⟨kantorovichConst_inv_eigMin_smul_le_deformedMean_rpowInv hM hg hg_nc hm hp hA hAm hAU,
    deformedMean_rpowInv_le_kantorovichConst_eigMax_smul hM hg hg_nc hm hp hA hAm hAU⟩

/-- Condition-number Kantorovich Loewner sandwich pairing `eigMax` in the lower bound and `eigMin`
in the upper bound via `(m / U) ^ (p - 1)` and `(U / m) ^ (p - 1)`. -/
theorem deformedMean_rpowInv_kantorovichConst_div_bounds
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    {U m p : ℝ} (hm : 0 < m) (hp : 1 ≤ p)
    {A : Fin k → Matrix n n ℂ} (hA : ∀ i, (A i).PosDef)
    (hAm : ∀ i, m • (1 : Matrix n n ℂ) ≤ A i) (hAU : ∀ i, A i ≤ U • (1 : Matrix n n ℂ)) :
    ((kantorovichConst U m p)⁻¹ * (m / U) ^ (p - 1) *
        eigMax (deformedMean M g A) ^ (p - 1)) • deformedMean M g A ≤
        deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i) ^ p) ∧
      deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i) ^ p) ≤
        (kantorovichConst U m p * (U / m) ^ (p - 1) *
          eigMin (deformedMean M g A) ^ (p - 1)) • deformedMean M g A := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · exact ⟨le_of_eq (Subsingleton.elim _ _), le_of_eq (Subsingleton.elim _ _)⟩
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  have hmU : m ≤ U := le_of_smul_one_le_le_smul_one' (hA i₀) (hAm i₀) (hAU i₀)
  have hU : 0 < U := hm.trans_le hmU; have hM_def := isMultivarKuboAndoMean_deformedMean hM hg hg_nc
  set X := deformedMean M g A; have hX : X.PosDef := deformedMean_posDef hM hg hg_nc hA
  have hX_lo : m ≤ eigMin X := (le_eigMin_iff hX.isHermitian m).mpr <|
    (hM_def.idempotent (PosDef.one.smul hm)).symm.trans_le
      (hM_def.mono (fun _ ↦ PosDef.one.smul hm) hA hAm)
  have hX_hi : eigMax X ≤ U := (eigMax_le_iff hX.isHermitian U).mpr <|
    (hM_def.mono hA (fun _ ↦ PosDef.one.smul hU) hAU).trans_eq
      (hM_def.idempotent (PosDef.one.smul hU))
  have hK₁ := kantorovichConst_pos hm hmU hp
  obtain ⟨hlo, hhi⟩ := deformedMean_rpowInv_kantorovichConst_bounds hM hg hg_nc hm hp hA hAm hAU
  refine ⟨?_, ?_⟩
  · have hscal : (m / U) ^ (p - 1) * eigMax X ^ (p - 1) ≤ eigMin X ^ (p - 1) := by
      have h1 : m / U * eigMax X ≤ eigMin X :=
        (mul_le_mul_of_nonneg_left hX_hi (div_nonneg hm.le hU.le)).trans
          ((div_mul_cancel₀ m hU.ne').le.trans hX_lo)
      rw [← Real.mul_rpow (div_nonneg hm.le hU.le) (eigMax_pos hX).le]
      exact Real.rpow_le_rpow (mul_nonneg (div_nonneg hm.le hU.le) (eigMax_pos hX).le) h1
        (sub_nonneg.mpr hp)
    have hmul := mul_le_mul_of_nonneg_left hscal (inv_nonneg.mpr hK₁.le); rw [← mul_assoc] at hmul
    exact (smul_le_smul_of_posDef hmul hX).trans hlo
  · have hscal : eigMax X ^ (p - 1) ≤ (U / m) ^ (p - 1) * eigMin X ^ (p - 1) := by
      have h1 : eigMax X ≤ U / m * eigMin X :=
        hX_hi.trans ((div_mul_cancel₀ U hm.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left hX_lo (div_nonneg hU.le hm.le)))
      rw [← Real.mul_rpow (div_nonneg hU.le hm.le) (eigMin_pos hX).le]
      exact Real.rpow_le_rpow (eigMax_pos hX).le h1 (sub_nonneg.mpr hp)
    have hmul := mul_le_mul_of_nonneg_left hscal hK₁.le; rw [← mul_assoc] at hmul
    exact hhi.trans (smul_le_smul_of_posDef hmul hX)

private lemma aemeasurable_deformedMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ} (hM : IsMultivarKuboAndoMean M)
    {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g) (hg_nc : IsNonConstantRepFun g)
    {B : Fin k → Ω → Matrix n n ℂ} (hB_meas : ∀ i, AEMeasurable (B i) μ)
    (hB_pd : ∀ᵐ ω ∂μ, ∀ i, (B i ω).PosDef) :
    AEMeasurable (fun ω ↦ deformedMean M g (fun i ↦ B i ω)) μ := by
  refine ((measurable_deformedMean_ite hM hg hg_nc).comp_aemeasurable
    (AEMeasurable.of_eval hB_meas)).congr ?_
  filter_upwards [hB_pd] with ω hω; simp [hω]

/-- Repaired upper random-tensor Markov tail bound for `deformedMean M (rpowInvRepFun g p)`
(`1 ≤ p`, `1 ≤ r`) with threshold power `C ^ (-r)`. -/
theorem probReal_deformedMean_rpowInv_not_le_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) {U m p r : ℝ} (hm : 0 < m) (hp : 1 ≤ p)
    (hr : 1 ≤ r) {A : Fin k → Ω → Matrix n n ℂ} (hA_meas : ∀ i, AEMeasurable (A i) μ)
    (hA_bounds : ∀ᵐ ω ∂μ, ∀ i, (A i ω).PosDef ∧
      m • (1 : Matrix n n ℂ) ≤ A i ω ∧ A i ω ≤ U • (1 : Matrix n n ℂ))
    {C : Matrix n n ℂ} (hC : C.PosDef) :
    μ.real {ω | ¬ (deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i ω) ^ p) ≤ C)} ≤
      RCLike.re (((∫ ω,
        (((kantorovichConst U m p * eigMax (deformedMean M g (fun i ↦ A i ω)) ^ (p - 1)) •
          deformedMean M g (fun i ↦ A i ω)) ^ r) ∂μ) * C ^ (-r)).trace) := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · have hemp : {ω : Ω | ¬ (deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i ω) ^ p) ≤ C)} = ∅ := by
      ext ω; simp [Subsingleton.elim _ C]
    rw [hemp, measureReal_empty]; simp [Matrix.trace]
  obtain ⟨ω₀, hω₀⟩ := hA_bounds.exists
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  have hmU : m ≤ U := le_of_smul_one_le_le_smul_one' (hω₀ i₀).1 (hω₀ i₀).2.1 (hω₀ i₀).2.2
  have hU : 0 < U := hm.trans_le hmU; set K₁ : ℝ := kantorovichConst U m p
  have hK₁ : 0 < K₁ := kantorovichConst_pos hm hmU hp
  let X : Ω → Matrix n n ℂ := fun ω ↦ deformedMean M g (fun i ↦ A i ω)
  let V : Ω → Matrix n n ℂ := fun ω ↦ (K₁ * eigMax (X ω) ^ (p - 1)) • X ω
  have hX_meas := aemeasurable_deformedMean hM hg hg_nc hA_meas
    (by filter_upwards [hA_bounds] with ω hω i using (hω i).1)
  have hV_meas : AEMeasurable V μ :=
    ((((Real.continuous_rpow_const (sub_nonneg.mpr hp)).measurable.comp
      measurable_eigMax).const_mul K₁).comp_aemeasurable hX_meas).smul hX_meas
  have hM_def := isMultivarKuboAndoMean_deformedMean hM hg hg_nc
  have hV_ae : ∀ᵐ ω ∂μ, (V ω).PosDef ∧ V ω ≤ (K₁ * U ^ (p - 1) * U) • (1 : Matrix n n ℂ) := by
    filter_upwards [hA_bounds] with ω hω
    have hXω : (X ω).PosDef := hM_def.posDef fun i ↦ (hω i).1
    have hX_le : X ω ≤ U • (1 : Matrix n n ℂ) :=
      (hM_def.mono (fun i ↦ (hω i).1) (fun _ ↦ PosDef.one.smul hU) fun i ↦ (hω i).2.2).trans_eq
        (hM_def.idempotent (PosDef.one.smul hU))
    have hc_le : K₁ * eigMax (X ω) ^ (p - 1) ≤ K₁ * U ^ (p - 1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (eigMax_pos hXω).le
        ((eigMax_le_iff hXω.isHermitian U).mpr hX_le) (sub_nonneg.mpr hp)) hK₁.le
    exact ⟨hXω.smul (mul_pos hK₁ (Real.rpow_pos_of_pos (eigMax_pos hXω) (p - 1))),
      (smul_le_smul_of_posDef hc_le hXω).trans
        ((real_smul_le_smul_mat (mul_pos hK₁ (Real.rpow_pos_of_pos hU (p - 1))).le
          hX_le).trans_eq (smul_smul _ _ _))⟩
  have hV_int : Integrable (fun ω ↦ (V ω) ^ r) μ :=
    integrable_rpow_of_ae_posDef_le_smul_one hV_meas (by positivity) (zero_le_one.trans hr) hV_ae
  refine (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hV_int ?_).1
  filter_upwards [hV_ae, hA_bounds] with ω hVω hω
  exact ⟨hVω.1, deformedMean_rpowInv_le_kantorovichConst_eigMax_smul hM hg hg_nc hm hp
    (fun i ↦ (hω i).1) (fun i ↦ (hω i).2.1) (fun i ↦ (hω i).2.2)⟩

/-- Repaired lower random-tensor Markov tail bound for `deformedMean M (rpowInvRepFun g p)`
(`1 ≤ p`, `1 ≤ r`) with threshold power `C ^ (-r)`. -/
theorem probReal_kantorovichConst_inv_deformedMean_not_le_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M : (Fin k → Matrix n n ℂ) → Matrix n n ℂ}
    (hM : IsMultivarKuboAndoMean M) {g : ℝ → ℝ} (hg : IsKuboAndoRepFun g)
    (hg_nc : IsNonConstantRepFun g) {U m p r : ℝ} (hm : 0 < m) (hp : 1 ≤ p)
    (hr : 1 ≤ r) {A : Fin k → Ω → Matrix n n ℂ} (hA_meas : ∀ i, AEMeasurable (A i) μ)
    (hA_bounds : ∀ᵐ ω ∂μ, ∀ i, (A i ω).PosDef ∧
      m • (1 : Matrix n n ℂ) ≤ A i ω ∧ A i ω ≤ U • (1 : Matrix n n ℂ))
    {C : Matrix n n ℂ} (hC : C.PosDef) :
    μ.real {ω | ¬ ((((kantorovichConst U m p)⁻¹ *
        eigMin (deformedMean M g (fun i ↦ A i ω)) ^ (p - 1)) •
        deformedMean M g (fun i ↦ A i ω)) ≤ C)} ≤
      RCLike.re (((∫ ω,
        (deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i ω) ^ p)) ^ r ∂μ) * C ^ (-r)).trace) := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · have hemp : {ω : Ω | ¬ ((((kantorovichConst U m p)⁻¹ *
        eigMin (deformedMean M g (fun i ↦ A i ω)) ^ (p - 1)) •
        deformedMean M g (fun i ↦ A i ω)) ≤ C)} = ∅ := by
      ext ω; simp [Subsingleton.elim _ C]
    rw [hemp, measureReal_empty]; simp [Matrix.trace]
  obtain ⟨ω₀, hω₀⟩ := hA_bounds.exists
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  have hmU : m ≤ U := le_of_smul_one_le_le_smul_one' (hω₀ i₀).1 (hω₀ i₀).2.1 (hω₀ i₀).2.2
  have hp_pos : 0 < p := zero_lt_one.trans_le hp; have hU : 0 < U := hm.trans_le hmU
  have hg_inv := isKuboAndoRepFun_rpowInvRepFun hg hp
  have hg_inv_nc := isNonConstantRepFun_rpowInvRepFun hg_nc hp_pos.ne'
  have hM_inv := isMultivarKuboAndoMean_deformedMean hM hg_inv hg_inv_nc
  let W : Ω → Matrix n n ℂ := fun ω ↦ deformedMean M (rpowInvRepFun g p) (fun i ↦ (A i ω) ^ p)
  have hAp_meas : ∀ i, AEMeasurable (fun ω ↦ (A i ω) ^ p) μ := fun i ↦ by
    refine ((TauCeti.measurable_matrix_cfc (Real.continuous_rpow_const hp_pos.le)).comp_aemeasurable
      (hA_meas i)).congr ?_
    filter_upwards [hA_bounds] with ω hω
    exact (CFC.rpow_eq_cfc_real (hω i).1.posSemidef.nonneg).symm
  have hW_meas := aemeasurable_deformedMean hM hg_inv hg_inv_nc hAp_meas
    (by filter_upwards [hA_bounds] with ω hω i using (hω i).1.rpow_posDef p)
  have hW_ae : ∀ᵐ ω ∂μ, (W ω).PosDef ∧ W ω ≤ U ^ p • (1 : Matrix n n ℂ) := by
    filter_upwards [hA_bounds] with ω hω
    have hAp_pd : ∀ i, ((A i ω) ^ p).PosDef := fun i ↦ (hω i).1.rpow_posDef p
    have hAp_le : ∀ i, (A i ω) ^ p ≤ U ^ p • (1 : Matrix n n ℂ) := fun i ↦
      (eigMax_le_iff (hAp_pd i).isHermitian (U ^ p)).mp
        ((eigMax_rpow_of_nonneg (hω i).1 hp_pos.le).trans_le
          (Real.rpow_le_rpow (eigMax_pos (hω i).1).le
            ((eigMax_le_iff (hω i).1.isHermitian U).mpr (hω i).2.2) hp_pos.le))
    exact ⟨hM_inv.posDef hAp_pd,
      (hM_inv.mono hAp_pd (fun _ ↦ PosDef.one.smul (Real.rpow_pos_of_pos hU p)) hAp_le).trans_eq
        (hM_inv.idempotent (PosDef.one.smul (Real.rpow_pos_of_pos hU p)))⟩
  have hW_int : Integrable (fun ω ↦ (W ω) ^ r) μ :=
    integrable_rpow_of_ae_posDef_le_smul_one hW_meas (Real.rpow_nonneg hU.le p)
      (zero_le_one.trans hr) hW_ae
  refine (probReal_not_le_le_re_trace_integral_rpow_mul_rpow_neg hr hC hW_int ?_).1
  filter_upwards [hW_ae, hA_bounds] with ω hWω hω
  exact ⟨hWω.1, kantorovichConst_inv_eigMin_smul_le_deformedMean_rpowInv hM hg hg_nc hm hp
    (fun i ↦ (hω i).1) (fun i ↦ (hω i).2.1) (fun i ↦ (hω i).2.2)⟩
end Section7RepairedBounds

end Papers.arxiv_2308_06478
