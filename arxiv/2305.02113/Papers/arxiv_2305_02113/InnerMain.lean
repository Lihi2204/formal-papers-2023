module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raziel Gartsman, Nati Linial, "On the
   Löwner-John Ellipsoids of the Metric Polytope", arXiv:2305.02113,
   https://arxiv.org/abs/2305.02113, DOI: https://doi.org/10.1007/s00454-024-00703-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2305_02113.InnerMaximization

/-!
# The Inner Löwner–John Ellipsoid of the Metric Polytope and Optimal Inflation Bounds

This module completes the characterization of the inner Löwner–John ellipsoid `innerEllipsoid n`
of `metricPolytope n` (`3 ≤ n`) and establishes the linear upper and lower bounds on the optimal
concentric inflation factor `innerInflationFactor n` from Raziel Gartsman and Nati Linial, *On the
Löwner-John Ellipsoids of the Metric Polytope* (`arXiv:2305.02113`), under standard Lean axioms.

## Main declarations

- **Positivity & uniqueness**: `innerMatrix_apply`, `innerMatrix_posDef`, `innerMatrix_posSemidef`,
  `innerEllipsoid_eq_image_innerOp`, `innerEllipsoid_unique_maximal_volume`.
- **Optimal inflation factor**: `innerInflationFactor`, `mem_dilateEllipsoid_innerEllipsoid_iff`,
  `metricPolytope_subset_dilateEllipsoid_innerEllipsoid_iff`, `isLeast_innerInflationFactor`,
  `innerInflationFactor_pos`, `metricPolytope_subset_dilateEllipsoid_innerInflationFactor`,
  `norm_innerOpEquiv_symm_le_innerInflationFactor`, `innerInflationFactor_le_iff`.
- **Inflation bounds, cut polytope & main theorem**: `norm_sq_sub_innerCenter_of_zero_one`,
  `norm_sub_innerCenter_le_of_mem_unitCube`, `unitCube_subset_dilateEllipsoid_innerEllipsoid`,
  `innerInflationFactor_le_of_four_le`, `innerUpperErr`, `isLittleO_innerUpperErr`,
  `innerInflationFactor_le_sqrt_three_choose_two_add`, `starVec_inner_cutMetric`,
  `constVec_inner_cutMetric`, `norm_sq_cutMetric_sub_innerCenter`, `balancedCutSet`,
  `balancedCutMetric_notMem_dilateEllipsoid`, `tendsto_balancedCut_inflation_div`,
  `balancedCutInflation`, `balancedCutInflation_pos`, `norm_innerOpEquiv_symm_cutMetric_le`,
  `cutPolytope_subset_dilateEllipsoid_balancedCutInflation`, `isLeast_cutPolytope_inflation`,
  `isLittleO_balancedCutInflation`, `innerLowerErr`, `isLittleO_innerLowerErr`,
  `mul_le_innerInflationFactor`, `inner_main`.

## Source correspondence & errata

Source paper: `arXiv:2305.02113` (`templateArxiv.tex`).
- Theorem 1.3 (`\label{th:inner_main}`, lines 116–146 and 511–535): `innerMatrix_posSemidef`,
  `innerEllipsoid_unique_maximal_volume`, `isLeast_innerInflationFactor`,
  `mul_le_innerInflationFactor`, `innerInflationFactor_le_sqrt_three_choose_two_add`, `inner_main`;
  `inner_main` uses the repaired `n⁻²` coefficient `(√3 - 1)/2 · (2 · 3^{1/4} + 2 - 4√(3 - √3))`
  for `optGamma` from `Papers.arxiv_2305_02113.InnerAsymptotics` (`isLittleO_optGamma`).
- Remark on Cut Polytope containment (lines 536–540): `balancedCutInflation`,
  `cutPolytope_subset_dilateEllipsoid_balancedCutInflation`, `isLeast_cutPolytope_inflation`,
  `isLittleO_balancedCutInflation`.
-/

public section

namespace Papers.arxiv_2305_02113

open Convex Filter InnerProductSpace Matrix MeasureTheory Metric Module Set Topology
open scoped Asymptotics InnerProductSpace Pointwise RealInnerProductSpace

/-! ### Positive Definiteness and Unique Maximal-Volume Characterization -/

/-- Entrywise formula for `innerMatrix n` by pair intersection size. -/
@[simp, grind =]
theorem innerMatrix_apply (n : ℕ) (e f : UnorderedPair n) :
    innerMatrix n e f =
      if e = f then optAlpha n else if (e.1 ∩ f.1).card = 1 then optBeta n else optGamma n := by
  rw [innerMatrix_def, pairMatrix_apply]

/-- For `3 ≤ n`, the optimal pair matrix `innerMatrix n` is strictly positive definite. -/
theorem innerMatrix_posDef {n : ℕ} (hn : 3 ≤ n) : (innerMatrix n).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨innerMatrix_def n ▸ pairMatrix_isHermitian n _ _ _, fun x hx ↦ ?_⟩
  let v : PairSpace n := WithLp.toLp 2 x
  have hv : v ≠ 0 := fun h0 ↦ hx (funext fun e ↦ congrArg (fun z : PairSpace n ↦ z.ofLp e) h0)
  have hquad : star x ⬝ᵥ (innerMatrix n).mulVec x = ⟪v, innerOp n v⟫_ℝ := by
    simp only [v, dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, conj_trivial,
      PiLp.inner_apply, RCLike.inner_apply, innerOp_def, pairOp_apply, innerMatrix_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hquad, innerOp_def]
  exact (pairOp_posDef_iff hn (optAlpha n) (optBeta n) (optGamma n)).2
    ⟨eigVal1_opt hn ▸ optEig1_pos hn, eigVal2_opt hn ▸ optEig2_pos hn,
      fun _ ↦ eigVal3_opt hn ▸ optEig3_pos hn⟩ v hv

/-- For `3 ≤ n`, the optimal pair matrix `innerMatrix n` is positive semidefinite. -/
theorem innerMatrix_posSemidef {n : ℕ} (hn : 3 ≤ n) : (innerMatrix n).PosSemidef :=
  (innerMatrix_posDef hn).posSemidef

/-- Affine image representation `innerEllipsoid n = A_n B + c_n` via `innerOp` and `innerCenter`. -/
theorem innerEllipsoid_eq_image_innerOp (n : ℕ) :
    innerEllipsoid n =
      (fun x ↦ innerOp n x + innerCenter n) '' closedBall (0 : PairSpace n) 1 := by
  rw [innerEllipsoid_def, pairEllipsoid_def, innerOp_def, innerCenter_def]

/-- For `3 ≤ n`, `innerEllipsoid n` is the unique largest-volume ellipsoid in `metricPolytope n`. -/
theorem innerEllipsoid_unique_maximal_volume {n : ℕ} (hn : 3 ≤ n) :
    IsEllipsoid (innerEllipsoid n) ∧ innerEllipsoid n ⊆ metricPolytope n ∧
      (∀ S', IsEllipsoid S' → S' ⊆ metricPolytope n →
        volume.real S' ≤ volume.real (innerEllipsoid n)) ∧
      (∀ S', IsEllipsoid S' → S' ⊆ metricPolytope n →
        volume.real (innerEllipsoid n) ≤ volume.real S' → S' = innerEllipsoid n) := by
  obtain ⟨hEll, hSub, hMax⟩ := (isJohnEllipsoid_iff_maximal_volume volume (metricPolytope n)
    (innerEllipsoid n)).1 (isJohnEllipsoid_metricPolytope_innerEllipsoid hn)
  refine ⟨hEll, hSub, hMax, fun S' hS'_ell hS'_sub hvol_ge ↦ ?_⟩
  have hS'_J : IsJohnEllipsoid (metricPolytope n) S' :=
    (isJohnEllipsoid_iff_maximal_volume volume (metricPolytope n) S').2
      ⟨hS'_ell, hS'_sub, fun S'' hS''_ell hS''_sub ↦ (hMax S'' hS''_ell hS''_sub).trans hvol_ge⟩
  rw [(isJohnEllipsoid_metricPolytope_iff_eq_opt hn S').1 hS'_J, innerEllipsoid_def]

private lemma norm_sq_innerOpEquiv_symm_of_decomp {n : ℕ} (hn : 3 ≤ n) {x₁ x₂ x₃ : PairSpace n}
    (hx₁ : x₁ ∈ eigenspaceV1 n) (hx₂ : x₂ ∈ eigenspaceV2 n) (hx₃ : x₃ ∈ eigenspaceV3 n) :
    ‖(innerOpEquiv hn).symm (x₁ + x₂ + x₃)‖ ^ 2 = (optEig1 n)⁻¹ ^ 2 * ‖x₁‖ ^ 2 +
      (optEig2 n)⁻¹ ^ 2 * ‖x₂‖ ^ 2 + (optEig3 n)⁻¹ ^ 2 * ‖x₃‖ ^ 2 := by
  have hsymm : (innerOpEquiv hn).symm (x₁ + x₂ + x₃) =
      (optEig1 n)⁻¹ • x₁ + (optEig2 n)⁻¹ • x₂ + (optEig3 n)⁻¹ • x₃ :=
    (innerOpEquiv hn).injective <| by
      rw [(innerOpEquiv hn).apply_symm_apply, innerOpEquiv_apply, innerOp_def, map_add, map_add,
        map_smul, map_smul, map_smul, pairOp_eq_smul_of_mem_eigenspaceV1 _ _ _ hx₁,
        pairOp_eq_smul_of_mem_eigenspaceV2 _ _ _ hx₂, pairOp_eq_smul_of_mem_eigenspaceV3 _ _ _ hx₃,
        eigVal1_opt hn, eigVal2_opt hn, eigVal3_opt hn, smul_smul, smul_smul, smul_smul,
        inv_mul_cancel₀ (optEig1_pos hn).ne', inv_mul_cancel₀ (optEig2_pos hn).ne',
        inv_mul_cancel₀ (optEig3_pos hn).ne', one_smul, one_smul, one_smul]
  rw [hsymm, norm_sq_eq_of_decomp
    (Submodule.smul_mem _ _ hx₁) (Submodule.smul_mem _ _ hx₂) (Submodule.smul_mem _ _ hx₃)]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma norm_innerOpEquiv_symm_le_of_four_le {n : ℕ} (hn : 4 ≤ n) (v : PairSpace n) :
    ‖(innerOpEquiv (by omega : 3 ≤ n)).symm v‖ ≤ ‖v‖ / optEig3 n := by
  have hn3 : 3 ≤ n := by omega
  obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, rfl⟩ := exists_orthogonal_eigenspace_decomp n v
  have he3_pos : 0 < optEig3 n := optEig3_pos hn3
  have he32 : optEig3 n ≤ optEig2 n := optEig3_le_optEig2 hn
  have hinv1 := pow_le_pow_left₀ (inv_nonneg.2 (optEig1_pos hn3).le)
    (inv_anti₀ he3_pos (he32.trans (optEig2_le_optEig1 hn3))) 2
  have hinv2 := pow_le_pow_left₀ (inv_nonneg.2 (optEig2_pos hn3).le) (inv_anti₀ he3_pos he32) 2
  have hsq : ‖(innerOpEquiv hn3).symm (v₁ + v₂ + v₃)‖ ^ 2 ≤ (‖v₁ + v₂ + v₃‖ / optEig3 n) ^ 2 := by
    rw [norm_sq_innerOpEquiv_symm_of_decomp hn3 hv₁ hv₂ hv₃, div_eq_mul_inv, mul_comm, mul_pow,
      norm_sq_eq_of_decomp hv₁ hv₂ hv₃]
    nlinarith [mul_le_mul_of_nonneg_right hinv1 (sq_nonneg ‖v₁‖),
      mul_le_mul_of_nonneg_right hinv2 (sq_nonneg ‖v₂‖)]
  nlinarith [norm_nonneg ((innerOpEquiv hn3).symm (v₁ + v₂ + v₃)),
    div_nonneg (norm_nonneg (v₁ + v₂ + v₃)) he3_pos.le]

/-! ### Optimal Concentric Inflation Factor -/

/-- Optimal concentric inflation factor `r_n` of `innerEllipsoid n` containing `M_n`. -/
noncomputable def innerInflationFactor (n : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ metricPolytope n ⊆ dilateEllipsoid r (innerEllipsoid n)}

/-- Definitional unfolding of `innerInflationFactor`. -/
theorem innerInflationFactor_def (n : ℕ) : innerInflationFactor n =
    sInf {r : ℝ | 0 < r ∧ metricPolytope n ⊆ dilateEllipsoid r (innerEllipsoid n)} := by rfl

/-- Membership in `dilateEllipsoid r (innerEllipsoid n)` (`3 ≤ n`, `0 < r`) via `innerOpEquiv`. -/
theorem mem_dilateEllipsoid_innerEllipsoid_iff {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r)
    {x : PairSpace n} : x ∈ dilateEllipsoid r (innerEllipsoid n) ↔
      ‖(innerOpEquiv hn).symm (x - innerCenter n)‖ ≤ r := by
  rw [IsEllipsoid.dilateEllipsoid_eq_image r (innerEllipsoid_eq_image_innerOpEquiv hn)]
  simp only [mem_image, mem_closedBall_zero_iff]
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hle ↦ ⟨r⁻¹ • (innerOpEquiv hn).symm (x - innerCenter n),
    by rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_one₀ hr],
    by rw [map_smul, (innerOpEquiv hn).apply_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne',
      one_smul, sub_add_cancel]⟩⟩
  rw [← hxy, add_sub_cancel_right, ← map_smul, (innerOpEquiv hn).symm_apply_apply, norm_smul,
    Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le hy

/-- Containment `metricPolytope n ⊆ dilateEllipsoid r (innerEllipsoid n)` (`3 ≤ n`, `0 < r`). -/
theorem metricPolytope_subset_dilateEllipsoid_innerEllipsoid_iff {n : ℕ} (hn : 3 ≤ n) {r : ℝ}
    (hr : 0 < r) : metricPolytope n ⊆ dilateEllipsoid r (innerEllipsoid n) ↔
      ∀ x ∈ metricPolytope n, ‖(innerOpEquiv hn).symm (x - innerCenter n)‖ ≤ r := by
  simp_rw [Set.subset_def, mem_dilateEllipsoid_innerEllipsoid_iff hn hr]

/-- For `3 ≤ n`, `innerInflationFactor n` is the least `r > 0` with `M_n ⊆ r • E_n`. -/
theorem isLeast_innerInflationFactor {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {r : ℝ | 0 < r ∧ metricPolytope n ⊆ dilateEllipsoid r (innerEllipsoid n)}
      (innerInflationFactor n) := by
  have h0_mem : (0 : PairSpace n) ∈ metricPolytope n :=
    mem_metricPolytope_iff.2 ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ _ _ _ _ ↦ by simp⟩
  let g : PairSpace n → ℝ := fun x ↦ ‖(innerOpEquiv hn).symm (x - innerCenter n)‖
  have hlin : Continuous ((innerOpEquiv hn).symm : PairSpace n →ₗ[ℝ] PairSpace n) :=
    LinearMap.continuous_of_finiteDimensional _
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := (isCompact_metricPolytope n).exists_isMaxOn ⟨0, h0_mem⟩
    (continuous_norm.comp (hlin.comp (continuous_id.sub continuous_const))).continuousOn
  have hg0_pos : 0 < g 0 := by
    obtain ⟨e⟩ := nonempty_unorderedPair (by omega : 2 ≤ n)
    have hc_ne : innerCenter n ≠ 0 := fun h0 ↦ by
      have he := congrArg (fun z : PairSpace n ↦ z.ofLp e) h0
      simp only [innerCenter_apply, PiLp.zero_apply] at he; linarith [optDelta_gt_half hn]
    refine norm_pos_iff.2 fun h ↦ hc_ne ((innerOpEquiv hn).symm.injective ?_)
    rw [zero_sub, map_neg, neg_eq_zero] at h; exact h.trans (map_zero _).symm
  have hR_pos : 0 < g x₀ := lt_of_lt_of_le hg0_pos (hx₀_max h0_mem)
  have hleast : IsLeast
      {r : ℝ | 0 < r ∧ metricPolytope n ⊆ dilateEllipsoid r (innerEllipsoid n)} (g x₀) :=
    ⟨⟨hR_pos, (metricPolytope_subset_dilateEllipsoid_innerEllipsoid_iff hn hR_pos).2
        fun _ hx ↦ hx₀_max hx⟩, fun _ ⟨hr_pos, hsub⟩ ↦
        (metricPolytope_subset_dilateEllipsoid_innerEllipsoid_iff hn hr_pos).1 hsub x₀ hx₀_mem⟩
  rwa [innerInflationFactor_def, hleast.csInf_eq]

/-- Strict positivity `0 < innerInflationFactor n` for `3 ≤ n`. -/
theorem innerInflationFactor_pos {n : ℕ} (hn : 3 ≤ n) : 0 < innerInflationFactor n :=
  (isLeast_innerInflationFactor hn).1.1

/-- Dilating `innerEllipsoid n` by `innerInflationFactor n` contains `metricPolytope n`. -/
theorem metricPolytope_subset_dilateEllipsoid_innerInflationFactor {n : ℕ} (hn : 3 ≤ n) :
    metricPolytope n ⊆ dilateEllipsoid (innerInflationFactor n) (innerEllipsoid n) :=
  (isLeast_innerInflationFactor hn).1.2

/-- Standardized ellipsoid norm bound on `metricPolytope n` by `innerInflationFactor n`. -/
theorem norm_innerOpEquiv_symm_le_innerInflationFactor {n : ℕ} (hn : 3 ≤ n) {x : PairSpace n}
    (hx : x ∈ metricPolytope n) :
    ‖(innerOpEquiv hn).symm (x - innerCenter n)‖ ≤ innerInflationFactor n :=
  (metricPolytope_subset_dilateEllipsoid_innerEllipsoid_iff hn (innerInflationFactor_pos hn)).1
    (metricPolytope_subset_dilateEllipsoid_innerInflationFactor hn) x hx

/-- For `3 ≤ n` and `0 < r`, `innerInflationFactor n ≤ r` iff `M_n ⊆ r • E_n`. -/
theorem innerInflationFactor_le_iff {n : ℕ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) :
    innerInflationFactor n ≤ r ↔ metricPolytope n ⊆ dilateEllipsoid r (innerEllipsoid n) :=
  ⟨fun hle ↦ (metricPolytope_subset_dilateEllipsoid_innerInflationFactor hn).trans
      ((isEllipsoid_innerEllipsoid hn).dilateEllipsoid_mono (innerInflationFactor_pos hn).le hle),
   fun hsub ↦ (isLeast_innerInflationFactor hn).2 ⟨hr, hsub⟩⟩

/-! ### Unit-Hypercube Upper Bound on the Inflation Factor -/

private lemma one_lt_sqrt_three : (1 : ℝ) < √3 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma upperRadius_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < √(n.choose 2 : ℝ) * optDelta n / optEig3 n :=
  div_pos (mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.choose_pos (by omega : 2 ≤ n))))
    (by linarith [optDelta_gt_half hn])) (optEig3_pos hn)

/-- Squared Euclidean distance from any `{0, 1}`-vector `x : PairSpace n` to `innerCenter n`. -/
theorem norm_sq_sub_innerCenter_of_zero_one {n : ℕ} {x : PairSpace n}
    (hx : ∀ e, x.ofLp e = 0 ∨ x.ofLp e = 1) :
    ‖x - innerCenter n‖ ^ 2 =
      ((Finset.univ.filter fun e : UnorderedPair n ↦ x.ofLp e = 0).card : ℝ) * (optDelta n) ^ 2 +
        ((Finset.univ.filter fun e : UnorderedPair n ↦ x.ofLp e = 1).card : ℝ) *
          (1 - optDelta n) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm (e : UnorderedPair n) : ‖(x - innerCenter n).ofLp e‖ ^ 2 =
      (if x.ofLp e = 0 then (1 : ℝ) else 0) * (optDelta n) ^ 2 +
        (if x.ofLp e = 1 then (1 : ℝ) else 0) * (1 - optDelta n) ^ 2 := by
    rw [PiLp.sub_apply, innerCenter_apply, Real.norm_eq_abs, sq_abs]
    rcases hx e with h0 | h1 <;> [simp [h0]; simp [h1]]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole]

/-- For `3 ≤ n`, every `x ∈ [0, 1]^{C(n, 2)}` satisfies `‖x - c_n‖ ≤ √(n.choose 2) * optDelta n`. -/
theorem norm_sub_innerCenter_le_of_mem_unitCube {n : ℕ} (hn : 3 ≤ n) {x : PairSpace n}
    (hx : ∀ e, x.ofLp e ∈ Set.Icc (0 : ℝ) 1) :
    ‖x - innerCenter n‖ ≤ √(n.choose 2 : ℝ) * optDelta n := by
  have hd_half : 1 / 2 < optDelta n := optDelta_gt_half hn
  have hsq : ‖x - innerCenter n‖ ^ 2 ≤ (√(n.choose 2 : ℝ) * optDelta n) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ e : UnorderedPair n, ‖(x - innerCenter n).ofLp e‖ ^ 2
        ≤ ∑ _e : UnorderedPair n, (optDelta n) ^ 2 := Finset.sum_le_sum fun e _ ↦ by
          rcases hx e with ⟨he0, he1⟩
          rw [PiLp.sub_apply, innerCenter_apply, Real.norm_eq_abs, sq_abs]; nlinarith
      _ = (n.choose 2 : ℝ) * (optDelta n) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, card_unorderedPair, nsmul_eq_mul]
  nlinarith [norm_nonneg (x - innerCenter n),
    mul_nonneg (Real.sqrt_nonneg (n.choose 2 : ℝ)) (by linarith : 0 ≤ optDelta n)]

/-- Containment of `[0, 1]^{C(n, 2)}` in the dilated inner ellipsoid (`4 ≤ n`). -/
theorem unitCube_subset_dilateEllipsoid_innerEllipsoid {n : ℕ} (hn : 4 ≤ n) :
    {x : PairSpace n | ∀ e, x.ofLp e ∈ Set.Icc (0 : ℝ) 1} ⊆
      dilateEllipsoid (√(n.choose 2 : ℝ) * optDelta n / optEig3 n) (innerEllipsoid n) := by
  have hn3 : 3 ≤ n := by omega
  intro x hx; rw [mem_dilateEllipsoid_innerEllipsoid_iff hn3 (upperRadius_pos hn3)]
  exact (norm_innerOpEquiv_symm_le_of_four_le hn (x - innerCenter n)).trans
    (div_le_div_of_nonneg_right (norm_sub_innerCenter_le_of_mem_unitCube hn3 hx)
      (optEig3_pos hn3).le)

/-- Explicit upper bound `innerInflationFactor n ≤ √(n.choose 2) * optDelta n / optEig3 n`. -/
theorem innerInflationFactor_le_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    innerInflationFactor n ≤ √(n.choose 2 : ℝ) * optDelta n / optEig3 n :=
  (innerInflationFactor_le_iff (by omega) (upperRadius_pos (by omega))).2
    (Subset.trans (fun _ hx ↦ (metricPolytope_def n ▸ hx).2)
      (unitCube_subset_dilateEllipsoid_innerEllipsoid hn))

private lemma isLittleO_nat_of_tendsto_div_zero {f : ℕ → ℝ}
    (h : Filter.Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) Filter.atTop (nhds 0)) :
    f =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 h
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
  exact absurd h0 (Nat.cast_ne_zero.2 (by omega))

/-- Nonnegative asymptotic error sequence for the upper bound on `innerInflationFactor n`. -/
noncomputable def innerUpperErr (n : ℕ) : ℝ :=
  if 3 ≤ n then max 0 (innerInflationFactor n - √(3 * (n.choose 2 : ℝ))) else 0

/-- Definitional unfolding of `innerUpperErr`. -/
theorem innerUpperErr_def (n : ℕ) : innerUpperErr n =
    if 3 ≤ n then max 0 (innerInflationFactor n - √(3 * (n.choose 2 : ℝ))) else 0 := by rfl

/-- The upper-bound error sequence satisfies `innerUpperErr =o[atTop] n`. -/
theorem isLittleO_innerUpperErr : innerUpperErr =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hden_ne : (√3 - 1) / 2 ≠ 0 := by linarith [one_lt_sqrt_three]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ |optDelta n / optEig3 n - √3|) Filter.atTop (nhds 0) := by
    have hquot := (tendsto_optDelta.div tendsto_optEig3 hden_ne).sub_const √3
    rw [mul_div_cancel_left₀ √3 hden_ne, sub_self] at hquot; simpa using hquot.abs
  have hrad : (fun n : ℕ ↦ √(n.choose 2 : ℝ) * optDelta n / optEig3 n - √(3 * (n.choose 2 : ℝ)))
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    refine isLittleO_nat_of_tendsto_div_zero (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim))
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hch_le : √(n.choose 2 : ℝ) ≤ (n : ℝ) :=
      (Real.sqrt_le_sqrt (by rw [choose_two_cast]; nlinarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq
        (Real.sqrt_sq (Nat.cast_nonneg n))
    have hfac : √(n.choose 2 : ℝ) * optDelta n / optEig3 n - √(3 * (n.choose 2 : ℝ)) =
        √(n.choose 2 : ℝ) * (optDelta n / optEig3 n - √3) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), mul_div_assoc, mul_comm √3]; ring
    rw [Real.dist_eq, sub_zero, hfac, mul_div_right_comm, abs_mul,
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hn_pos.le)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hn_pos).2 hch_le)
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO hrad
  filter_upwards [Filter.eventually_ge_atTop 4] with n hn
  have hn3 : 3 ≤ n := by omega
  have hle := sub_le_sub_right (innerInflationFactor_le_of_four_le hn) (√(3 * (n.choose 2 : ℝ)))
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, innerUpperErr_def]
  simp only [hn3, ↓reduceIte]; rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (hle.trans (le_abs_self _))

/-- Asymptotic upper bound `innerInflationFactor n ≤ √(3 * n.choose 2) + innerUpperErr n`. -/
theorem innerInflationFactor_le_sqrt_three_choose_two_add {n : ℕ} (hn : 3 ≤ n) :
    innerInflationFactor n ≤ √(3 * (n.choose 2 : ℝ)) + innerUpperErr n := by
  rw [innerUpperErr_def]; simp only [hn, ↓reduceIte]
  linarith [le_max_right (0 : ℝ) (innerInflationFactor n - √(3 * (n.choose 2 : ℝ)))]

/-! ### Balanced Cut Metric and Lower Bound on the Inflation Factor -/

private lemma starVec_inner_cutMetric_of_mem {n : ℕ} {S : Finset (Fin n)} {r : Fin n}
    (hr : r ∈ S) : ⟪starVec n r, cutMetric n S⟫_ℝ = ((n - S.card : ℕ) : ℝ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, starVec_apply, cutMetric_apply]
  have hboole (e : UnorderedPair n) :
      (if (e.1 ∩ S).card = 1 then (1 : ℝ) else 0) * (if r ∈ e.1 then 1 else 0) =
        if r ∈ e.1 ∧ (e.1 ∩ S).card = 1 then 1 else 0 := by
    by_cases h1 : (e.1 ∩ S).card = 1 <;> by_cases h2 : r ∈ e.1 <;> simp [h1, h2]
  simp_rw [hboole, Finset.sum_boole]; congr 1
  rw [show n - S.card = Sᶜ.card by rw [Finset.card_compl, Fintype.card_fin]]; symm
  have hjr {j : Fin n} (hj : j ∈ Sᶜ) : r ≠ j := fun h ↦ (Finset.mem_compl.1 hj) (h ▸ hr)
  refine Finset.card_bij (fun j hj ↦ mkPair (hjr hj)) (fun j hj ↦ ?_)
    (fun _ _ _ hj₂ heq ↦ ((mkPair_eq_iff _ _).1 heq).elim (·.2) fun ⟨h1, _⟩ ↦ absurd h1 (hjr hj₂))
    fun e he ↦ ?_
  · have hinter : (mkPair (hjr hj)).1 ∩ S = {r} := by
      ext x; simp only [mkPair_val, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim id fun h ↦ absurd (h ▸ hxS) (Finset.mem_compl.1 hj),
        fun h ↦ ⟨Or.inl h, h ▸ hr⟩⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [mkPair_val],
      by rw [hinter, Finset.card_singleton]⟩
  · rcases (Finset.mem_filter.1 he).2 with ⟨hre, hcard⟩
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (by rw [Finset.card_erase_of_mem hre, e.2])
    have hje : j ∈ e.1.erase r := hj ▸ Finset.mem_singleton_self j
    have he_eq : e.1 = {r, j} := by rw [← Finset.insert_erase hre, hj]
    refine ⟨j, Finset.mem_compl.2 fun hj_in ↦ ?_, Subtype.ext (by rw [mkPair_val, he_eq])⟩
    have hinter : e.1 ∩ S = {r, j} := by
      rw [he_eq]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (· ▸ hr) (· ▸ hj_in)⟩⟩
    rw [hinter, Finset.card_pair (Finset.mem_erase.1 hje).1.symm] at hcard; omega

/-- Inner product of `starVec n r` with any cut metric `cutMetric n S`. -/
theorem starVec_inner_cutMetric (n : ℕ) (S : Finset (Fin n)) (r : Fin n) :
    ⟪starVec n r, cutMetric n S⟫_ℝ =
      if r ∈ S then ((n - S.card : ℕ) : ℝ) else (S.card : ℝ) := by
  by_cases hr : r ∈ S
  · simp [hr, starVec_inner_cutMetric_of_mem hr]
  · have hle : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    simp only [hr, ↓reduceIte, ← cutMetric_compl n S,
      starVec_inner_cutMetric_of_mem (Finset.mem_compl.2 hr), Finset.card_compl, Fintype.card_fin]
    congr 1; omega

/-- Inner product of `constVec n 1` with `cutMetric n S` equals `|S| (n - |S|)`. -/
theorem constVec_inner_cutMetric (n : ℕ) (S : Finset (Fin n)) :
    ⟪constVec n 1, cutMetric n S⟫_ℝ = (S.card : ℝ) * ((n - S.card : ℕ) : ℝ) := by
  have h2 : ⟪constVec n 2, cutMetric n S⟫_ℝ = 2 * ⟪constVec n 1, cutMetric n S⟫_ℝ := by
    rw [show constVec n 2 = (2 : ℝ) • constVec n 1 by rw [constVec_smul]; norm_num,
      inner_smul_left, RCLike.conj_to_real]
  have hsum : ⟪constVec n 2, cutMetric n S⟫_ℝ = 2 * ((S.card : ℝ) * ((n - S.card : ℕ) : ℝ)) := by
    rw [← sum_starVec n, sum_inner]; simp_rw [starVec_inner_cutMetric, Finset.sum_ite]
    rw [show Finset.univ.filter (fun x : Fin n ↦ x ∈ S) = S by ext x; simp,
      show Finset.univ.filter (fun x : Fin n ↦ x ∉ S) = Sᶜ by ext x; simp,
      Finset.sum_const, Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul]; ring
  linarith

/-- Squared Euclidean distance from any cut metric `cutMetric n S` to `innerCenter n`. -/
theorem norm_sq_cutMetric_sub_innerCenter (n : ℕ) (S : Finset (Fin n)) :
    ‖cutMetric n S - innerCenter n‖ ^ 2 =
      (S.card : ℝ) * ((n - S.card : ℕ) : ℝ) * (1 - optDelta n) ^ 2 +
        ((n.choose 2 : ℝ) - (S.card : ℝ) * ((n - S.card : ℕ) : ℝ)) * (optDelta n) ^ 2 := by
  have hcut_sq : ‖cutMetric n S‖ ^ 2 = (S.card : ℝ) * ((n - S.card : ℕ) : ℝ) := by
    rw [← constVec_inner_cutMetric n S, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, constVec_apply, mul_one,
      cutMetric_apply, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> norm_num
  have hinner : ⟪cutMetric n S, innerCenter n⟫_ℝ =
      optDelta n * ((S.card : ℝ) * ((n - S.card : ℕ) : ℝ)) := by
    rw [real_inner_comm, innerCenter_def,
      show constVec n (optDelta n) = optDelta n • constVec n 1 by rw [constVec_smul, mul_one],
      inner_smul_left, RCLike.conj_to_real, constVec_inner_cutMetric]
  rw [norm_sub_sq_real, hcut_sq, hinner, innerCenter_def, norm_sq_constVec]; ring

/-- The balanced vertex subset `{i : Fin n | i.1 < n / 2}` of cardinality `⌊n / 2⌋`. -/
def balancedCutSet (n : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < n / 2)
/-- Definitional unfolding of `balancedCutSet`. -/
theorem balancedCutSet_def (n : ℕ) :
    balancedCutSet n = Finset.univ.filter (fun i : Fin n ↦ i.1 < n / 2) := by rfl
/-- Membership characterization for `balancedCutSet`. -/
@[simp, grind =]
theorem mem_balancedCutSet_iff {n : ℕ} {i : Fin n} :
    i ∈ balancedCutSet n ↔ i.1 < n / 2 := by simp [balancedCutSet_def]

/-- The cardinality of `balancedCutSet n` is `n / 2`. -/
@[simp]
theorem card_balancedCutSet (n : ℕ) : (balancedCutSet n).card = n / 2 := by
  symm; calc n / 2 = (Finset.univ : Finset (Fin (n / 2))).card := by simp
    _ = (balancedCutSet n).card := Finset.card_bij
        (fun (j : Fin (n / 2)) _ ↦ (⟨j.1, lt_of_lt_of_le j.2 (Nat.div_le_self n 2)⟩ : Fin n))
        (fun j _ ↦ by simp [j.2]) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i hi ↦ ⟨⟨i.1, mem_balancedCutSet_iff.1 hi⟩, Finset.mem_univ _, rfl⟩)

/-- The balanced cut metric `cutMetric n (balancedCutSet n)` belongs to `metricPolytope n`. -/
theorem balancedCutMetric_mem_metricPolytope (n : ℕ) :
    cutMetric n (balancedCutSet n) ∈ metricPolytope n :=
  cutMetric_mem_metricPolytope n (balancedCutSet n)

/-- If `0 < r' < ‖A_n⁻¹ (δ(S_n) - c_n)‖`, `cutMetric n (balancedCutSet n)` lies outside
`dilateEllipsoid r' (innerEllipsoid n)`. -/
theorem balancedCutMetric_notMem_dilateEllipsoid {n : ℕ} (hn : 3 ≤ n) {r' : ℝ} (hr' : 0 < r')
    (hlt : r' < ‖(innerOpEquiv hn).symm (cutMetric n (balancedCutSet n) - innerCenter n)‖) :
    cutMetric n (balancedCutSet n) ∉ dilateEllipsoid r' (innerEllipsoid n) :=
  (mem_dilateEllipsoid_innerEllipsoid_iff hn hr').not.2 (not_le.2 hlt)

/-- Balanced-cut lower bound on `innerInflationFactor n` (`3 ≤ n`). -/
theorem norm_innerOpEquiv_symm_balancedCutMetric_le {n : ℕ} (hn : 3 ≤ n) :
    ‖(innerOpEquiv hn).symm (cutMetric n (balancedCutSet n) - innerCenter n)‖ ≤
      innerInflationFactor n :=
  norm_innerOpEquiv_symm_le_innerInflationFactor hn (balancedCutMetric_mem_metricPolytope n)

private noncomputable def cutCompV1 (n : ℕ) (S : Finset (Fin n)) : PairSpace n :=
  ((S.card : ℝ) * ((n - S.card : ℕ) : ℝ) / (n.choose 2 : ℝ) - optDelta n) • constVec n 1
private noncomputable def cutCompV2 (n : ℕ) (S : Finset (Fin n)) : PairSpace n :=
  (((n : ℝ) - 2 * (S.card : ℝ)) / ((n : ℝ) - 2)) •
    (∑ i ∈ S, starVec n i - (2 * (S.card : ℝ) / (n : ℝ)) • constVec n 1)
private noncomputable def cutCompV3 (n : ℕ) (S : Finset (Fin n)) : PairSpace n :=
  (cutMetric n S - innerCenter n) - cutCompV1 n S - cutCompV2 n S

private lemma cutComp_mem_and_norm_sq_v2 {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    cutCompV1 n S ∈ eigenspaceV1 n ∧ cutCompV2 n S ∈ eigenspaceV2 n ∧
      cutCompV3 n S ∈ eigenspaceV3 n ∧ ‖cutCompV2 n S‖ ^ 2 =
        (S.card : ℝ) * ((n - S.card : ℕ) : ℝ) * ((n : ℝ) - 2 * (S.card : ℝ)) ^ 2 /
          ((n : ℝ) * ((n : ℝ) - 2)) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ⟨h0, h1, h2⟩ : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 ∧ (n : ℝ) - 2 ≠ 0 :=
    ⟨by linarith, by linarith, by linarith⟩
  have hsub_cast : ((n - S.card : ℕ) : ℝ) = (n : ℝ) - (S.card : ℝ) :=
    Nat.cast_sub ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))
  have hsum_star (r : Fin n) : ∑ i ∈ S, ⟪starVec n r, starVec n i⟫_ℝ =
      (S.card : ℝ) + if r ∈ S then (n : ℝ) - 2 else 0 := by
    have heach (i : Fin n) : ⟪starVec n r, starVec n i⟫_ℝ =
        1 + if i = r then (n : ℝ) - 2 else 0 := by
      rw [starVec_inner]; by_cases h : r = i <;> simp [h, eq_comm]; ring
    simp_rw [heach, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq']
  let u : PairSpace n := ∑ i ∈ S, starVec n i - (2 * (S.card : ℝ) / (n : ℝ)) • constVec n 1
  have hu_const : ⟪constVec n 1, u⟫_ℝ = 0 := by
    simp only [u, inner_sub_right, inner_sum, constVec_inner_starVec, one_mul, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_sq_constVec, choose_two_cast, Finset.sum_const, nsmul_eq_mul]
    field_simp; ring
  have hu_star (r : Fin n) : ⟪starVec n r, u⟫_ℝ =
      ((S.card : ℝ) + if r ∈ S then (n : ℝ) - 2 else 0) -
        (2 * (S.card : ℝ) / (n : ℝ)) * ((n : ℝ) - 1) := by
    simp only [u, inner_sub_right, inner_sum, hsum_star, inner_smul_right, starVec_inner_constVec,
      one_mul]
  refine ⟨mem_eigenspaceV1_iff.2 ⟨_, by rw [cutCompV1, constVec_smul, mul_one]⟩, ?_, ?_, ?_⟩
  · rw [mem_eigenspaceV2_iff]
    exact ⟨by rw [cutCompV2, inner_smul_right, hu_const, mul_zero],
      Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩)
        (eigenspaceV1_le_starSpan n (mem_eigenspaceV1_iff.2 ⟨_, by rw [constVec_smul, mul_one]⟩)))⟩
  · rw [mem_eigenspaceV3_iff]; intro r
    rw [cutCompV3, inner_sub_right, inner_sub_right, inner_sub_right, starVec_inner_cutMetric,
      hsub_cast, innerCenter_def, starVec_inner_constVec, cutCompV1, inner_smul_right,
      starVec_inner_constVec, one_mul, hsub_cast, choose_two_cast, cutCompV2, inner_smul_right,
      hu_star]
    by_cases hr : r ∈ S <;> simp [hr] <;> field_simp <;> ring
  · have hu_mem {r : Fin n} (hr : r ∈ S) :
        ⟪starVec n r, u⟫_ℝ = ((n : ℝ) - 2) * ((n : ℝ) - (S.card : ℝ)) / (n : ℝ) := by
      rw [hu_star]; simp [hr]; field_simp; ring
    have hu_sq : ‖u‖ ^ 2 = (S.card : ℝ) * ((n : ℝ) - (S.card : ℝ)) * ((n : ℝ) - 2) / (n : ℝ) := by
      rw [← real_inner_self_eq_norm_sq u, inner_sub_left, sum_inner,
        Finset.sum_congr rfl fun r hr ↦ hu_mem hr, Finset.sum_const, nsmul_eq_mul,
        inner_smul_left, RCLike.conj_to_real, hu_const, mul_zero, sub_zero]; ring
    rw [cutCompV2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_sq, hsub_cast]; field_simp

private lemma tendsto_balancedCut_comp_sq_div :
    Filter.Tendsto (fun n : ℕ ↦ ‖cutCompV1 n (balancedCutSet n)‖ ^ 2 / (n : ℝ) ^ 2)
        Filter.atTop (nhds ((2 - √3) ^ 2 / 8)) ∧
      Filter.Tendsto (fun n : ℕ ↦ ‖cutCompV2 n (balancedCutSet n)‖ ^ 2 / (n : ℝ) ^ 2)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n : ℕ ↦ ‖cutCompV3 n (balancedCutSet n)‖ ^ 2 / (n : ℝ) ^ 2)
        Filter.atTop (nhds (1 / 8)) := by
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrem (n : ℕ) : 0 ≤ (n : ℝ) - 2 * ((n / 2 : ℕ) : ℝ) ∧ (n : ℝ) - 2 * ((n / 2 : ℕ) : ℝ) ≤ 1 :=
    ⟨by linarith [show (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ n by exact_mod_cast Nat.mul_div_le n 2],
     by linarith [show (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 by exact_mod_cast (by omega :
       n ≤ 2 * (n / 2) + 1)]⟩
  have hf1 : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) / 2) Filter.atTop (nhds (1 / 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat 1)).div_const 2
  have hc2 : Filter.Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 2)) := hf1.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
    dsimp only; have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [choose_two_cast]; field_simp⟩)
  have hk : Filter.Tendsto (fun n : ℕ ↦ ((n / 2 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf1 tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [show (1 - 1 / (n : ℝ)) / 2 = ((n : ℝ) - 1) / (2 * (n : ℝ)) by field_simp,
        div_le_div_iff₀ (by positivity) hn_pos]; nlinarith [(hrem n).2]
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact (div_le_div_iff₀ (by exact_mod_cast hn) (by norm_num)).2 (by linarith [(hrem n).1])
  have hedges : Filter.Tendsto (fun n : ℕ ↦
      ((balancedCutSet n).card : ℝ) * ((n - (balancedCutSet n).card : ℕ) : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 4)) := by
    have h := hk.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hk)
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num] at h
    refine h.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only; have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [card_balancedCutSet, Nat.cast_sub (Nat.div_le_self n 2)]; field_simp
  have hv1 : Filter.Tendsto (fun n : ℕ ↦ ‖cutCompV1 n (balancedCutSet n)‖ ^ 2 / (n : ℝ) ^ 2)
      Filter.atTop (nhds ((2 - √3) ^ 2 / 8)) := by
    have hfrac := ((hedges.div hc2 (by norm_num)).sub tendsto_optDelta_alt).pow 2 |>.mul hc2
    rw [show (1 / 4 / (1 / 2) - (3 - √3) / 2) ^ 2 * (1 / 2) = (2 - √3) ^ 2 / 8 by ring] at hfrac
    refine hfrac.congr' (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
    dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, Pi.div_apply]
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq_ne : (n : ℝ) ^ 2 ≠ 0 := by positivity
    have hch_ne : (n.choose 2 : ℝ) ≠ 0 := by rw [choose_two_cast]; nlinarith
    rw [cutCompV1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_constVec]; field_simp
  have hv2 : Filter.Tendsto (fun n : ℕ ↦ ‖cutCompV2 n (balancedCutSet n)‖ ^ 2 / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
      ?_ (tendsto_const_div_atTop_nhds_zero_nat 1)
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rcases hrem n with ⟨hr0, hr1⟩
    have hle1 : ‖cutCompV2 n (balancedCutSet n)‖ ^ 2 ≤ 1 := by
      rw [(cutComp_mem_and_norm_sq_v2 hn (balancedCutSet n)).2.2.2, card_balancedCutSet,
        Nat.cast_sub (Nat.div_le_self n 2), div_le_one (by nlinarith)]
      have hprod : ((n / 2 : ℕ) : ℝ) * ((n : ℝ) - ((n / 2 : ℕ) : ℝ)) ≤ (n : ℝ) ^ 2 / 4 := by
        nlinarith [sq_nonneg ((n : ℝ) - 2 * ((n / 2 : ℕ) : ℝ))]
      have hsq1 : ((n : ℝ) - 2 * ((n / 2 : ℕ) : ℝ)) ^ 2 ≤ 1 := by nlinarith
      exact (mul_le_mul hprod hsq1 (sq_nonneg _) (by positivity)).trans (by nlinarith)
    exact (div_le_div_of_nonneg_right hle1 (sq_nonneg _)).trans
      ((div_le_div_iff₀ (by positivity) (by linarith)).2 (by nlinarith))
  refine ⟨hv1, hv2, ?_⟩
  have htot : Filter.Tendsto
      (fun n : ℕ ↦ ‖cutMetric n (balancedCutSet n) - innerCenter n‖ ^ 2 / (n : ℝ) ^ 2)
      Filter.atTop (nhds (1 - √3 / 2)) := by
    have h := (hedges.mul (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_optDelta_alt).pow
      2)).add ((hc2.sub hedges).mul (tendsto_optDelta_alt.pow 2))
    rw [show 1 / 4 * (1 - (3 - √3) / 2) ^ 2 + (1 / 2 - 1 / 4) * ((3 - √3) / 2) ^ 2 =
        1 - √3 / 2 by linear_combination hs / 8] at h
    exact h.congr' (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ by
      dsimp only; rw [norm_sq_cutMetric_sub_innerCenter]; ring⟩)
  have hdiff := (htot.sub hv1).sub hv2
  rw [show 1 - √3 / 2 - (2 - √3) ^ 2 / 8 - 0 = 1 / 8 by linear_combination -hs / 8] at hdiff
  refine hdiff.congr' (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
  dsimp only; obtain ⟨hw1, hw2, hw3, -⟩ := cutComp_mem_and_norm_sq_v2 hn (balancedCutSet n)
  have hpyth := norm_sq_eq_of_decomp hw1 hw2 hw3
  rw [show cutCompV1 n (balancedCutSet n) + cutCompV2 n (balancedCutSet n) +
      cutCompV3 n (balancedCutSet n) = cutMetric n (balancedCutSet n) - innerCenter n by
      simp only [cutCompV3]; abel] at hpyth
  rw [show ‖cutCompV3 n (balancedCutSet n)‖ ^ 2 =
      ‖cutMetric n (balancedCutSet n) - innerCenter n‖ ^ 2 -
        ‖cutCompV1 n (balancedCutSet n)‖ ^ 2 - ‖cutCompV2 n (balancedCutSet n)‖ ^ 2 by linarith]
  ring

/-- Exact asymptotic limit `‖A_n⁻¹ (δ(S_n) - c_n)‖ / n → 3^{3/4} √(5 + √3) / 6` as `n → ∞`. -/
theorem tendsto_balancedCut_inflation_div :
    Filter.Tendsto (fun n : ℕ ↦ ‖(if hn : 3 ≤ n then
        (innerOpEquiv hn).symm (cutMetric n (balancedCutSet n) - innerCenter n) else 0)‖ / (n : ℝ))
      Filter.atTop (nhds ((3 : ℝ) ^ (3 / 4 : ℝ) * √(5 + √3) / 6)) := by
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 := one_lt_sqrt_three
  have hs2 : √3 < (2 : ℝ) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨ht1, ht2, ht3⟩ := tendsto_balancedCut_comp_sq_div
  have h1_ne : (√3 - 1) / 2 * (3 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 :=
    (mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  have h2_ne : (√3 - 1) / 2 * √(3 - √3) ≠ 0 :=
    (mul_pos (by linarith) (Real.sqrt_pos.2 (by linarith))).ne'
  have hsq_lim := (((tendsto_optEig1.inv₀ h1_ne).pow 2 |>.mul ht1).add
    ((tendsto_optEig2.inv₀ h2_ne).pow 2 |>.mul ht2)).add
    ((tendsto_optEig3.inv₀ (by linarith)).pow 2 |>.mul ht3)
  have hid : ((√3 - 1) / 2 * (3 : ℝ) ^ (1 / 4 : ℝ))⁻¹ ^ 2 * ((2 - √3) ^ 2 / 8) +
      ((√3 - 1) / 2 * √(3 - √3))⁻¹ ^ 2 * 0 + ((√3 - 1) / 2)⁻¹ ^ 2 * (1 / 8) =
      ((3 : ℝ) ^ (3 / 4 : ℝ) * √(5 + √3) / 6) ^ 2 := by
    have hr1 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_eq_rpow]
      norm_num
    have hr3 : ((3 : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = 3 * √3 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        show (3 / 4 : ℝ) * (2 : ℕ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, Real.sqrt_eq_rpow]
    have hne1 : 4 - 2 * √3 ≠ 0 := by
      have : (√3 - 1) ^ 2 = 4 - 2 * √3 := by linear_combination hs
      nlinarith [sq_pos_of_pos (by linarith : 0 < √3 - 1)]
    have hne3 : √3 ≠ 0 := by linarith
    rw [mul_zero, add_zero, inv_pow, inv_pow, mul_pow ((√3 - 1) / 2), hr1,
      div_pow (_ * √(5 + √3)), mul_pow ((3 : ℝ) ^ (3 / 4 : ℝ)), hr3,
      Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 5 + √3),
      show ((√3 - 1) / 2) ^ 2 = (4 - 2 * √3) / 4 by linear_combination hs / 4,
      show (2 - √3) ^ 2 = 7 - 4 * √3 by linear_combination hs]
    field_simp; linear_combination (48 * (√3) ^ 2 + 144 * √3 - 336) * hs
  rw [hid] at hsq_lim
  have hsqrt := hsq_lim.sqrt
  rw [Real.sqrt_sq (by positivity : 0 ≤ (3 : ℝ) ^ (3 / 4 : ℝ) * √(5 + √3) / 6)] at hsqrt
  refine hsqrt.congr' (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
  dsimp only; simp only [hn, ↓reduceDIte]
  obtain ⟨hv1, hv2, hv3, -⟩ := cutComp_mem_and_norm_sq_v2 hn (balancedCutSet n)
  have hsum : cutMetric n (balancedCutSet n) - innerCenter n =
      cutCompV1 n (balancedCutSet n) + cutCompV2 n (balancedCutSet n) +
        cutCompV3 n (balancedCutSet n) := by simp only [cutCompV3]; abel
  have hnorm_sq :
      (‖(innerOpEquiv hn).symm (cutMetric n (balancedCutSet n) - innerCenter n)‖ / (n : ℝ)) ^ 2 =
        (optEig1 n)⁻¹ ^ 2 * (‖cutCompV1 n (balancedCutSet n)‖ ^ 2 / (n : ℝ) ^ 2) +
          (optEig2 n)⁻¹ ^ 2 * (‖cutCompV2 n (balancedCutSet n)‖ ^ 2 / (n : ℝ) ^ 2) +
          (optEig3 n)⁻¹ ^ 2 * (‖cutCompV3 n (balancedCutSet n)‖ ^ 2 / (n : ℝ) ^ 2) := by
    rw [div_pow, hsum, norm_sq_innerOpEquiv_symm_of_decomp hn hv1 hv2 hv3]; ring
  rw [← hnorm_sq, Real.sqrt_sq (div_nonneg (norm_nonneg _) (Nat.cast_nonneg n))]

/-- Nonpositive asymptotic error sequence for the lower bound on `innerInflationFactor n`. -/
noncomputable def innerLowerErr (n : ℕ) : ℝ :=
  if 3 ≤ n then min 0 (innerInflationFactor n - (3 : ℝ) ^ (3 / 4 : ℝ) * √(5 + √3) / 6 * (n : ℝ))
  else 0
/-- Definitional unfolding of `innerLowerErr`. -/
theorem innerLowerErr_def (n : ℕ) : innerLowerErr n = if 3 ≤ n then
    min 0 (innerInflationFactor n - (3 : ℝ) ^ (3 / 4 : ℝ) * √(5 + √3) / 6 * (n : ℝ))
  else 0 := by rfl

/-- The lower-bound error sequence satisfies `innerLowerErr =o[atTop] n`. -/
theorem isLittleO_innerLowerErr : innerLowerErr =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hcut_o : (fun n : ℕ ↦ ‖(if hn : 3 ≤ n then
        (innerOpEquiv hn).symm (cutMetric n (balancedCutSet n) - innerCenter n) else 0)‖ -
      (3 : ℝ) ^ (3 / 4 : ℝ) * √(5 + √3) / 6 * (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    refine isLittleO_nat_of_tendsto_div_zero ?_
    have h := tendsto_balancedCut_inflation_div.sub_const ((3 : ℝ) ^ (3 / 4 : ℝ) * √(5 + √3) / 6)
    rw [sub_self] at h
    refine h.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only; have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega); field_simp
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO hcut_o
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hge := norm_innerOpEquiv_symm_balancedCutMetric_le hn
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, innerLowerErr_def]
  simp only [hn, ↓reduceIte, ↓reduceDIte]
  let d := innerInflationFactor n - (3 : ℝ) ^ (3 / 4 : ℝ) * √(5 + √3) / 6 * (n : ℝ)
  change |min 0 d| ≤ _
  by_cases hd : 0 ≤ d
  · rw [min_eq_left hd, abs_zero]; exact abs_nonneg _
  · push Not at hd
    rw [min_eq_right hd.le, abs_of_neg hd, abs_of_neg (by dsimp [d] at hd; linarith)]
    dsimp [d]; linarith

/-- Asymptotic lower bound on `innerInflationFactor n` (`3 ≤ n`). -/
theorem mul_le_innerInflationFactor {n : ℕ} (hn : 3 ≤ n) :
    (3 : ℝ) ^ (3 / 4 : ℝ) * √(5 + √3) / 6 * (n : ℝ) + innerLowerErr n ≤
      innerInflationFactor n := by
  rw [innerLowerErr_def]; simp only [hn, ↓reduceIte]
  linarith [min_le_right (0 : ℝ)
    (innerInflationFactor n - (3 : ℝ) ^ (3 / 4 : ℝ) * √(5 + √3) / 6 * (n : ℝ))]

/-- Exact inflation factor `r'_n = ‖A_n⁻¹ (δ(S_n) - c_n)‖` of `innerEllipsoid n` required to
contain the balanced cut metric `cutMetric n (balancedCutSet n)` (and all of `cutPolytope n`). -/
noncomputable def balancedCutInflation (n : ℕ) : ℝ :=
  if hn : 3 ≤ n then
    ‖(innerOpEquiv hn).symm (cutMetric n (balancedCutSet n) - innerCenter n)‖
  else 0

/-- Definitional unfolding of `balancedCutInflation`. -/
theorem balancedCutInflation_def (n : ℕ) :
    balancedCutInflation n = if hn : 3 ≤ n then
      ‖(innerOpEquiv hn).symm (cutMetric n (balancedCutSet n) - innerCenter n)‖ else 0 := by rfl

/-- Strict positivity `0 < balancedCutInflation n` for `3 ≤ n`. -/
theorem balancedCutInflation_pos {n : ℕ} (hn : 3 ≤ n) : 0 < balancedCutInflation n := by
  rw [balancedCutInflation_def]; simp only [hn, ↓reduceDIte]
  refine norm_pos_iff.2 fun h0 ↦ ?_
  have heq : cutMetric n (balancedCutSet n) - innerCenter n = 0 :=
    (innerOpEquiv hn).symm.injective (h0.trans (map_zero _).symm)
  obtain ⟨e⟩ := nonempty_unorderedPair (by omega : 2 ≤ n)
  have he := congrArg (fun z : PairSpace n ↦ z.ofLp e) (sub_eq_zero.1 heq)
  simp only [cutMetric_apply, innerCenter_apply] at he
  split_ifs at he
  · linarith [optDelta_lt_one hn]
  · linarith [optDelta_gt_half hn]

private lemma cutComp_norm_sq_formula {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    let m : ℝ := (S.card : ℝ) * ((n - S.card : ℕ) : ℝ)
    ‖(innerOpEquiv hn).symm (cutMetric n S - innerCenter n)‖ ^ 2 =
      (optEig1 n)⁻¹ ^ 2 * ((m / (n.choose 2 : ℝ) - optDelta n) ^ 2 * (n.choose 2 : ℝ)) +
        (optEig2 n)⁻¹ ^ 2 * (m * ((n : ℝ) ^ 2 - 4 * m) / ((n : ℝ) * ((n : ℝ) - 2))) +
        (optEig3 n)⁻¹ ^ 2 * (2 * m * (m - (n : ℝ) + 1) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) := by
  intro m
  obtain ⟨hw1, hw2, hw3, hsq2⟩ := cutComp_mem_and_norm_sq_v2 hn S
  have hsum : cutMetric n S - innerCenter n =
      cutCompV1 n S + cutCompV2 n S + cutCompV3 n S := by simp only [cutCompV3]; abel
  have hpyth := norm_sq_eq_of_decomp hw1 hw2 hw3
  rw [← hsum] at hpyth
  have hsub_cast : ((n - S.card : ℕ) : ℝ) = (n : ℝ) - (S.card : ℝ) :=
    Nat.cast_sub ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))
  have hsq1 : ‖cutCompV1 n S‖ ^ 2 =
      (m / (n.choose 2 : ℝ) - optDelta n) ^ 2 * (n.choose 2 : ℝ) := by
    rw [cutCompV1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_constVec]
    dsimp only [m]; ring
  have hsq2' : ‖cutCompV2 n S‖ ^ 2 =
      m * ((n : ℝ) ^ 2 - 4 * m) / ((n : ℝ) * ((n : ℝ) - 2)) := by
    rw [hsq2]; dsimp only [m]; rw [hsub_cast]; ring
  have hsq3 : ‖cutCompV3 n S‖ ^ 2 =
      2 * m * (m - (n : ℝ) + 1) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have ⟨h0, h1, h2⟩ : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 ∧ (n : ℝ) - 2 ≠ 0 :=
      ⟨by linarith, by linarith, by linarith⟩
    have hdiff : ‖cutCompV3 n S‖ ^ 2 =
        ‖cutMetric n S - innerCenter n‖ ^ 2 - ‖cutCompV1 n S‖ ^ 2 - ‖cutCompV2 n S‖ ^ 2 := by
      linarith
    rw [hdiff, norm_sq_cutMetric_sub_innerCenter, hsq1, hsq2', choose_two_cast]
    dsimp only [m]; field_simp; ring
  rw [hsum, norm_sq_innerOpEquiv_symm_of_decomp hn hw1 hw2 hw3, hsq1, hsq2', hsq3]

private lemma cut_edges_mul_three_eq_zero {n : ℕ} (S : Finset (Fin n)) (hn3 : n = 3) :
    let m : ℝ := (S.card : ℝ) * ((n - S.card : ℕ) : ℝ)
    m * (m - 2) = 0 := by
  subst hn3
  dsimp only
  have hle : S.card ≤ 3 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 3)
  interval_cases S.card <;> norm_num

private lemma cut_edges_le_balanced (n : ℕ) (S : Finset (Fin n)) :
    (S.card : ℝ) * ((n - S.card : ℕ) : ℝ) ≤
      ((balancedCutSet n).card : ℝ) * ((n - (balancedCutSet n).card : ℕ) : ℝ) := by
  rw [card_balancedCutSet]
  have hk : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hq0 : n / 2 ≤ n := Nat.div_le_self n 2
  have hdiv0 : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  generalize n / 2 = q at hq0 hdiv0 ⊢
  have hnat : S.card * (n - S.card) ≤ q * (n - q) := by
    zify [hk, hq0] at hdiv0 ⊢
    rcases hdiv0 with hn_even | hn_odd
    · nlinarith [sq_nonneg ((q : ℤ) - (S.card : ℤ))]
    · rcases le_or_gt S.card q with hkq | hkq
      · have h1 : (S.card : ℤ) ≤ (q : ℤ) := by exact_mod_cast hkq
        nlinarith [sq_nonneg ((q : ℤ) - (S.card : ℤ))]
      · have h1 : (q : ℤ) + 1 ≤ (S.card : ℤ) := by exact_mod_cast hkq
        nlinarith [sq_nonneg ((S.card : ℤ) - (q : ℤ) - 1)]
  exact_mod_cast hnat

/-- Every cut metric `cutMetric n S` (`3 ≤ n`) has standardized ellipsoid distance at most
`balancedCutInflation n`. -/
theorem norm_innerOpEquiv_symm_cutMetric_le {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    ‖(innerOpEquiv hn).symm (cutMetric n S - innerCenter n)‖ ≤ balancedCutInflation n := by
  rw [balancedCutInflation_def]; simp only [hn, ↓reduceDIte]
  have hsq : ‖(innerOpEquiv hn).symm (cutMetric n S - innerCenter n)‖ ^ 2 ≤
      ‖(innerOpEquiv hn).symm (cutMetric n (balancedCutSet n) - innerCenter n)‖ ^ 2 := by
    rw [cutComp_norm_sq_formula hn S, cutComp_norm_sq_formula hn (balancedCutSet n)]
    exact cut_spectral_sum_mono hn (cut_edges_le_balanced n S)
      (cut_edges_mul_three_eq_zero S) (cut_edges_mul_three_eq_zero (balancedCutSet n))
  nlinarith [norm_nonneg ((innerOpEquiv hn).symm (cutMetric n S - innerCenter n)),
    norm_nonneg ((innerOpEquiv hn).symm (cutMetric n (balancedCutSet n) - innerCenter n))]

/-- **Cut Polytope containment at the balanced-cut inflation factor.** For `3 ≤ n`, inflating
`innerEllipsoid n` by `balancedCutInflation n` contains the entire cut polytope `cutPolytope n`. -/
theorem cutPolytope_subset_dilateEllipsoid_balancedCutInflation {n : ℕ} (hn : 3 ≤ n) :
    cutPolytope n ⊆ dilateEllipsoid (balancedCutInflation n) (innerEllipsoid n) := by
  have hr : 0 < balancedCutInflation n := balancedCutInflation_pos hn
  have hconv : Convex ℝ (dilateEllipsoid (balancedCutInflation n) (innerEllipsoid n)) := by
    intro x hx y hy a b ha hb hab
    rw [mem_dilateEllipsoid_innerEllipsoid_iff hn hr] at hx hy ⊢
    have hsub :
        a • x + b • y - innerCenter n = a • (x - innerCenter n) + b • (y - innerCenter n) := by
      calc a • x + b • y - innerCenter n
          = a • x + b • y - (a + b) • innerCenter n := by rw [hab, one_smul]
        _ = a • (x - innerCenter n) + b • (y - innerCenter n) := by
            rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsub, map_add, map_smul, map_smul]
    calc ‖a • (innerOpEquiv hn).symm (x - innerCenter n) +
            b • (innerOpEquiv hn).symm (y - innerCenter n)‖
        ≤ ‖a • (innerOpEquiv hn).symm (x - innerCenter n)‖ +
            ‖b • (innerOpEquiv hn).symm (y - innerCenter n)‖ := norm_add_le _ _
      _ = a * ‖(innerOpEquiv hn).symm (x - innerCenter n)‖ +
            b * ‖(innerOpEquiv hn).symm (y - innerCenter n)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * balancedCutInflation n + b * balancedCutInflation n :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = balancedCutInflation n := by rw [← add_mul, hab, one_mul]
  rw [cutPolytope_def]
  refine convexHull_min ?_ hconv
  rintro _ ⟨S, rfl⟩
  exact (mem_dilateEllipsoid_innerEllipsoid_iff hn hr).2 (norm_innerOpEquiv_symm_cutMetric_le hn S)

/-- For `3 ≤ n`, `balancedCutInflation n` is the exact smallest positive inflation factor `r'`
such that `cutPolytope n ⊆ dilateEllipsoid r' (innerEllipsoid n)`. -/
theorem isLeast_cutPolytope_inflation {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {r' : ℝ | 0 < r' ∧ cutPolytope n ⊆ dilateEllipsoid r' (innerEllipsoid n)}
      (balancedCutInflation n) := by
  refine ⟨⟨balancedCutInflation_pos hn,
      cutPolytope_subset_dilateEllipsoid_balancedCutInflation hn⟩, ?_⟩
  rintro r' ⟨hr', hsub⟩
  have hmem : cutMetric n (balancedCutSet n) ∈ dilateEllipsoid r' (innerEllipsoid n) :=
    hsub (by rw [cutPolytope_def]; exact subset_convexHull ℝ _ ⟨balancedCutSet n, rfl⟩)
  rw [mem_dilateEllipsoid_innerEllipsoid_iff hn hr'] at hmem
  simpa [balancedCutInflation_def, hn] using hmem

/-- Asymptotic expansion `balancedCutInflation n = (3^{3/4} √(5 + √3) / 6) * n + o(n)` as
`n → ∞`. -/
theorem isLittleO_balancedCutInflation :
    (fun n : ℕ ↦ balancedCutInflation n - (3 : ℝ) ^ (3 / 4 : ℝ) * √(5 + √3) / 6 * (n : ℝ))
      =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine isLittleO_nat_of_tendsto_div_zero ?_
  have h := tendsto_balancedCut_inflation_div.sub_const ((3 : ℝ) ^ (3 / 4 : ℝ) * √(5 + √3) / 6)
  rw [sub_self] at h
  refine h.congr' (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
  dsimp only; rw [balancedCutInflation_def]; simp only [hn, ↓reduceDIte]
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-! ### Main Inner Löwner–John Ellipsoid Theorem -/

/-- **Inner Löwner–John Ellipsoid of the metric polytope `M_n`.**
For `n ≥ 3`, `innerEllipsoid n = (fun x ↦ innerOp n x + innerCenter n) '' closedBall 0 1` is the
unique largest-volume ellipsoid in `metricPolytope n`, with positive semidefinite three-entry pair
matrix `innerMatrix n` and constant center `innerCenter n`; `optAlpha`, `optBeta`, `optGamma`
(repaired `n⁻²` coefficient), and `optDelta` satisfy their `=o[atTop]` expansions; and the least
inflation factor `innerInflationFactor n` lies between
`3^{3/4} √(5 + √3) / 6 · n + innerLowerErr n` and `√(3 * n.choose 2) + innerUpperErr n` with
`innerLowerErr =o[atTop] n` and `innerUpperErr =o[atTop] n`. -/
theorem inner_main :
    (∀ ⦃n : ℕ⦄, 3 ≤ n →
      IsJohnEllipsoid (metricPolytope n) (innerEllipsoid n) ∧
      IsEllipsoid (innerEllipsoid n) ∧ innerEllipsoid n ⊆ metricPolytope n ∧
      (∀ S', IsEllipsoid S' → S' ⊆ metricPolytope n →
        volume.real S' ≤ volume.real (innerEllipsoid n)) ∧
      (∀ S', IsEllipsoid S' → S' ⊆ metricPolytope n →
        volume.real (innerEllipsoid n) ≤ volume.real S' → S' = innerEllipsoid n) ∧
      (innerMatrix n).PosSemidef ∧ (∀ e : UnorderedPair n, (innerCenter n).ofLp e = optDelta n) ∧
      (∀ e f : UnorderedPair n, innerMatrix n e f = if e = f then optAlpha n
        else if (e.1 ∩ f.1).card = 1 then optBeta n else optGamma n) ∧
      innerEllipsoid n =
        (fun x ↦ innerOp n x + innerCenter n) '' closedBall (0 : PairSpace n) 1 ∧
      IsLeast {r : ℝ | 0 < r ∧ metricPolytope n ⊆ dilateEllipsoid r (innerEllipsoid n)}
        (innerInflationFactor n) ∧
      (3 : ℝ) ^ (3 / 4 : ℝ) * √(5 + √3) / 6 * (n : ℝ) + innerLowerErr n ≤
        innerInflationFactor n ∧
      innerInflationFactor n ≤ √(3 * (n.choose 2 : ℝ)) + innerUpperErr n) ∧
    (fun n : ℕ ↦ optAlpha n - (√3 - 1) / 2) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
    (fun n : ℕ ↦ optBeta n - (√3 - 1) / 2 * (√(3 - √3) - 1) * (1 / (n : ℝ))) =o[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) ∧
    (fun n : ℕ ↦ optGamma n - (√3 - 1) / 2 * (2 * (3 : ℝ) ^ (1 / 4 : ℝ) + 2 - 4 * √(3 - √3)) *
        (1 / ((n : ℝ) ^ 2))) =o[Filter.atTop] (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) ∧
    (fun n : ℕ ↦ optDelta n - (√3 - 1) / 2 * √3) =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
    innerLowerErr =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
    innerUpperErr =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine ⟨fun n hn ↦ ?_, isLittleO_optAlpha, isLittleO_optBeta, isLittleO_optGamma,
    isLittleO_optDelta, isLittleO_innerLowerErr, isLittleO_innerUpperErr⟩
  obtain ⟨hEll, hSub, hMax, hUniq⟩ := innerEllipsoid_unique_maximal_volume hn
  exact ⟨isJohnEllipsoid_metricPolytope_innerEllipsoid hn, hEll, hSub, hMax, hUniq,
    innerMatrix_posSemidef hn, innerCenter_apply n, innerMatrix_apply n,
    innerEllipsoid_eq_image_innerOp n, isLeast_innerInflationFactor hn,
    mul_le_innerInflationFactor hn, innerInflationFactor_le_sqrt_three_choose_two_add hn⟩

end Papers.arxiv_2305_02113

end
