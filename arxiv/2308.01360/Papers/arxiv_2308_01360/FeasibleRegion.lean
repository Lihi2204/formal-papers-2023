module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shafiu Jibrin, James W. Swift,
   "On Second-Order Cone Functions", arXiv:2308.01360, https://arxiv.org/abs/2308.01360.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2308_01360.Boundedness

/-!
# Semidefinite Boundedness and Feasible Regions of Second-Order Cone Functions

Necessary and sufficient conditions for upper boundedness of positive-semidefinite second-order
cone functions via the Moore–Penrose pseudoinverse and column space, together with closedness,
convexity, boundedness, and the compact-case trichotomy of the feasible region
`{x | 0 ≤ f(x)}` from Section 2 of Shafiu Jibrin and James W. Swift, *On Second-Order Cone
Functions* (`arXiv:2308.01360`, lines 989–1085).

## Main declarations

- **Positive-semidefinite boundedness and Moore–Penrose criterion**:
  `bddAbove_range_socfQuad_iff_of_posSemidef`, `posDef_range_and_pinv`.
- **Singular `ℝ²` benchmark example**: `ex18Mat`, `ex18Mat_def`, `posSemidef_ex18Mat`,
  `ex18Mat_pinv`, `mem_range_ex18Mat_iff`, `inner_ex18Mat_pinv`, `bddAbove_ex18_iff`.
- **Feasible-region geometry, boundedness, and compact-case trichotomy**:
  `IsSOCF.isClosed_socfFeasibleSet`, `isClosed_socfFeasibleSet_socfQuad`,
  `IsSOCF.convex_socfFeasibleSet`, `convex_socfFeasibleSet_socfQuad`,
  `isBounded_socfFeasibleSet_of_posDef_of_lt_one`, `isBounded_socfFeasibleSet_socfQuad_iff`,
  `socfFeasibleSet_eq_empty_of_max_neg`, `socfFeasibleSet_eq_singleton_of_max_zero`,
  `interior_socfFeasibleSet_nonempty_of_max_pos`, `socfFeasibleSet_trichotomy_of_posDef`,
  `socfFeasibleSet_nonempty_of_unshifted_dTilde_neg_fin_one`,
  `socfFeasibleSet_empty_of_unshifted_dTilde_pos_fin_one`.

## Source correspondence

Coverage of `socf.tex` (`arXiv:2308.01360`, lines 989–1085):
- Theorem 16 (`\label{fBoundedSemiDef}`, lines 989–1035):
  `bddAbove_range_socfQuad_iff_of_posSemidef`.
- Remark 17 (lines 1036–1039): `posDef_range_and_pinv`.
- Example 18 (lines 1040–1053): `ex18Mat`, `posSemidef_ex18Mat`, `ex18Mat_pinv`,
  `mem_range_ex18Mat_iff`, `inner_ex18Mat_pinv`, `bddAbove_ex18_iff`.
- Theorem 19 (lines 1058–1081): `isClosed_socfFeasibleSet_socfQuad`,
  `convex_socfFeasibleSet_socfQuad`, `isBounded_socfFeasibleSet_socfQuad_iff`.
- Remark 20 (lines 1082–1085): `socfFeasibleSet_eq_empty_of_max_neg`,
  `socfFeasibleSet_eq_singleton_of_max_zero`, `interior_socfFeasibleSet_nonempty_of_max_pos`,
  `socfFeasibleSet_trichotomy_of_posDef`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2308_01360

/-! ### Positive-semidefinite boundedness, Moore–Penrose criterion, and `ℝ²` singular example -/

section PosSemidefBoundedness

/-- For positive-semidefinite `M`, `socfQuad c d δ M xStar` is bounded above if and only if
`c ∈ LinearMap.range M.toEuclideanLin` and `⟪c, M.pinv c⟫_ℝ ≤ 1`. -/
theorem bddAbove_range_socfQuad_iff_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) :
    BddAbove (Set.range (socfQuad c d δ M xStar)) ↔
      c ∈ LinearMap.range M.toEuclideanLin ∧ ⟪c, M.pinv.toEuclideanLin c⟫_ℝ ≤ 1 := by
  refine ⟨fun hB ↦ ?_, fun ⟨hc, hle⟩ ↦ ?_⟩
  · have hc_mem : c ∈ LinearMap.range M.toEuclideanLin := by
      by_contra hc_not
      set cr : EuclideanSpace ℝ ι := M.toEuclideanLin (M.pinv.toEuclideanLin c)
      set cn : EuclideanSpace ℝ ι := c - cr
      have hcn_ne : cn ≠ 0 := fun h0 ↦ hc_not ⟨M.pinv.toEuclideanLin c, (sub_eq_zero.mp h0).symm⟩
      have horth : ∀ v : EuclideanSpace ℝ ι, ⟪M.toEuclideanLin v, cn⟫_ℝ = 0 := by
        intro v
        have h := inner_toEuclideanLin_mul_pinv_sub_eq_zero M c v
        have hneg : cr - c = -cn := by dsimp only [cn]; abel
        rwa [hneg, inner_neg_right, neg_eq_zero] at h
      have hMcn : M.toEuclideanLin cn = 0 := by
        have hself : ⟪M.toEuclideanLin cn, M.toEuclideanLin cn⟫_ℝ = 0 := by
          rw [inner_toEuclideanLin_comm hM.isHermitian cn (M.toEuclideanLin cn)]
          simpa [real_inner_comm] using horth (M.toEuclideanLin cn)
        exact inner_self_eq_zero.mp hself
      have hslope : √⟪cn, M.toEuclideanLin cn⟫_ℝ < ⟪c, cn⟫_ℝ := by
        rw [hMcn, inner_zero_right, Real.sqrt_zero, show c = cr + cn by dsimp only [cn]; abel,
          inner_add_left, horth (M.pinv.toEuclideanLin c), zero_add, real_inner_self_eq_norm_sq]
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hcn_ne)
      exact not_bddAbove_of_ray_slope_pos c d δ hM xStar cn hslope hB
    refine ⟨hc_mem, ?_⟩
    by_contra hgt
    push Not at hgt
    set u : EuclideanSpace ℝ ι := M.pinv.toEuclideanLin c
    have hMu : M.toEuclideanLin u = c := (mem_range_toEuclideanLin_iff_pinv_eq M c).mp hc_mem
    have hq0 : 0 ≤ ⟪c, u⟫_ℝ := by linarith
    have hslope : √⟪u, M.toEuclideanLin u⟫_ℝ < ⟪c, u⟫_ℝ := by
      rw [hMu, real_inner_comm]
      conv_rhs => rw [← Real.sqrt_sq hq0]
      exact Real.sqrt_lt_sqrt hq0 (by nlinarith)
    exact not_bddAbove_of_ray_slope_pos c d δ hM xStar u hslope hB
  · set u : EuclideanSpace ℝ ι := M.pinv.toEuclideanLin c
    have hMu : M.toEuclideanLin u = c := (mem_range_toEuclideanLin_iff_pinv_eq M c).mp hc
    refine ⟨⟪c, xStar⟫_ℝ + d, ?_⟩
    rintro _ ⟨x, rfl⟩
    set y : EuclideanSpace ℝ ι := x - xStar
    have hcy_le := inner_le_sqrt_mul_sqrt_of_eq hM hMu y
    have hy0 : 0 ≤ √⟪y, M.toEuclideanLin y⟫_ℝ := Real.sqrt_nonneg _
    have hq_le : √⟪c, u⟫_ℝ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hle
    have hsqrt_le : √⟪y, M.toEuclideanLin y⟫_ℝ ≤ √(δ ^ 2 + ⟪y, M.toEuclideanLin y⟫_ℝ) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hx : ⟪c, x⟫_ℝ = ⟪c, xStar⟫_ℝ + ⟪c, y⟫_ℝ := by dsimp only [y]; rw [inner_sub_right]; ring
    rw [socfQuad_apply, hx]
    nlinarith [mul_le_mul_of_nonneg_right hq_le hy0]

/-- When `M` is positive definite, its column space is all of `EuclideanSpace ℝ ι` and its
Moore–Penrose pseudoinverse equals `M⁻¹`. -/
theorem posDef_range_and_pinv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    LinearMap.range M.toEuclideanLin = ⊤ ∧ M.pinv = M⁻¹ :=
  ⟨LinearMap.range_eq_top.mpr fun v ↦
      ⟨M⁻¹.toEuclideanLin v, toEuclideanLin_inv_cancel hM.isUnit v⟩,
    Matrix.IsUnit.pinv_eq_inv hM.isUnit⟩

/-- Singular positive-semidefinite `2 × 2` matrix `[[4, 0], [0, 0]]`. -/
def ex18Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 0], ![0, 0]]

/-- Definitional unfolding of `ex18Mat`. -/
theorem ex18Mat_def : ex18Mat = Matrix.of ![![4, 0], ![0, 0]] := rfl

/-- `ex18Mat` is positive semidefinite. -/
theorem posSemidef_ex18Mat : ex18Mat.PosSemidef := by
  have heq : ex18Mat = Matrix.diagonal ![4, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex18Mat]
  rw [heq, Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- Exact Moore–Penrose pseudoinverse `ex18Mat.pinv = (1 / 4) • [[1, 0], [0, 0]]`. -/
theorem ex18Mat_pinv : ex18Mat.pinv = (1 / 4 : ℝ) • Matrix.of ![![1, 0], ![0, 0]] := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ex18Mat, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ex18Mat, Matrix.mul_apply, Fin.sum_univ_two]
  · exact Matrix.IsHermitian.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [ex18Mat, Matrix.mul_apply, Fin.sum_univ_two]
  · exact Matrix.IsHermitian.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [ex18Mat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Membership in the column space of `ex18Mat` is equivalent to vanishing of the second
coordinate `c 1 = 0`. -/
theorem mem_range_ex18Mat_iff (c : EuclideanSpace ℝ (Fin 2)) :
    c ∈ LinearMap.range ex18Mat.toEuclideanLin ↔ c 1 = 0 := by
  refine ⟨?_, fun hc1 ↦ ⟨WithLp.toLp 2 ![c 0 / 4, 0], ?_⟩⟩
  · rintro ⟨x, rfl⟩; simp [ex18Mat, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i
    · simp [ex18Mat, Matrix.toLpLin_apply]
    · simpa [ex18Mat, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two] using hc1.symm

/-- `⟪c, ex18Mat.pinv c⟫_ℝ = c 0 ^ 2 / 4`. -/
theorem inner_ex18Mat_pinv (c : EuclideanSpace ℝ (Fin 2)) :
    ⟪c, ex18Mat.pinv.toEuclideanLin c⟫_ℝ = c 0 ^ 2 / 4 := by
  rw [ex18Mat_pinv]
  simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]; ring

/-- `socfQuad c 0 δ ex18Mat 0` on `ℝ²` is bounded above if and only if `c 1 = 0` and
`c 0 ^ 2 ≤ 4`. -/
theorem bddAbove_ex18_iff (c : EuclideanSpace ℝ (Fin 2)) (δ : ℝ) :
    BddAbove (Set.range (socfQuad c 0 δ ex18Mat 0)) ↔ c 1 = 0 ∧ c 0 ^ 2 ≤ 4 := by
  rw [bddAbove_range_socfQuad_iff_of_posSemidef c 0 δ posSemidef_ex18Mat 0,
    mem_range_ex18Mat_iff, inner_ex18Mat_pinv]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end PosSemidefBoundedness

/-! ### Feasible-region closedness, convexity, boundedness, and compact-case trichotomy -/

section FeasibleRegion

/-- For any second-order cone function `f` (`IsSOCF f`), the feasible region `socfFeasibleSet f`
is closed. -/
theorem IsSOCF.isClosed_socfFeasibleSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsSOCF f) : IsClosed (socfFeasibleSet f) :=
  isClosed_Ici.preimage hf.continuous

/-- For any `c`, `d`, `δ`, `M`, and `xStar`, `socfFeasibleSet (socfQuad c d δ M xStar)` is
closed. -/
theorem isClosed_socfFeasibleSet_socfQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) (M : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) :
    IsClosed (socfFeasibleSet (socfQuad c d δ M xStar)) :=
  isClosed_Ici.preimage (continuous_socfQuad c d δ M xStar)

/-- For any second-order cone function `f` (`IsSOCF f`), the feasible region `socfFeasibleSet f`
is convex. -/
theorem IsSOCF.convex_socfFeasibleSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsSOCF f) : Convex ℝ (socfFeasibleSet f) := by
  obtain ⟨_, _, c, d, A, b, rfl⟩ := hf
  intro x hx y hy u v hu hv huv
  rw [mem_socfFeasibleSet_iff] at hx hy ⊢
  have hconc := (concaveOn_socf c d A b).2 (Set.mem_univ x) (Set.mem_univ y) hu hv huv
  rw [smul_eq_mul, smul_eq_mul] at hconc
  exact (add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)).trans hconc

/-- For positive-semidefinite `M`, `socfFeasibleSet (socfQuad c d δ M xStar)` is convex. -/
theorem convex_socfFeasibleSet_socfQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) :
    Convex ℝ (socfFeasibleSet (socfQuad c d δ M xStar)) :=
  (isSOCF_socfQuad c d δ hM xStar).convex_socfFeasibleSet

private lemma posDef_coercive_norm_sq {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ y : EuclideanSpace ℝ ι, μ * ‖y‖ ^ 2 ≤ ⟪y, M.toEuclideanLin y⟫_ℝ := by
  let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single (Classical.arbitrary ι) 1, by simp [S]⟩
  have hcont : Continuous fun y : EuclideanSpace ℝ ι ↦ ⟪y, M.toEuclideanLin y⟫_ℝ :=
    continuous_id.inner (M.toEuclideanLin.continuous_of_finiteDimensional)
  obtain ⟨y₀, hy₀S, hy₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn
    hS_ne hcont.continuousOn
  have hy₀_norm : ‖y₀‖ = 1 := by simpa [S] using hy₀S
  have hy₀_ne : y₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hy₀_norm]; exact one_ne_zero)
  refine ⟨⟪y₀, M.toEuclideanLin y₀⟫_ℝ, posDef_inner_pos hM hy₀_ne, fun y ↦ ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hunit : ‖y‖⁻¹ • y ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ hy_pos.ne']
    have hle : ⟪y₀, M.toEuclideanLin y₀⟫_ℝ ≤
        ⟪‖y‖⁻¹ • y, M.toEuclideanLin (‖y‖⁻¹ • y)⟫_ℝ := hy₀_min hunit
    rw [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
    calc ⟪y₀, M.toEuclideanLin y₀⟫_ℝ * ‖y‖ ^ 2
        ≤ (‖y‖⁻¹ * (‖y‖⁻¹ * ⟪y, M.toEuclideanLin y⟫_ℝ)) * ‖y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg ‖y‖)
      _ = ⟪y, M.toEuclideanLin y⟫_ℝ := by field_simp [hy_pos.ne']

private lemma not_isBounded_of_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (x₀ : E) {v : E} (hv : v ≠ 0) (hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • v ∈ S) :
    ¬ Bornology.IsBounded S := by
  intro hB
  obtain ⟨C, hC⟩ := hB.exists_norm_le
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set t : ℝ := (max 0 (C + ‖x₀‖) + 1) / ‖v‖
  have ht0 : 0 ≤ t := by positivity
  have hmem : ‖x₀ + t • v‖ ≤ C := hC (x₀ + t • v) (hray t ht0)
  have hrev : t * ‖v‖ - ‖x₀‖ ≤ ‖x₀ + t • v‖ := by
    simpa [norm_smul, Real.norm_of_nonneg ht0, sub_neg_eq_add, add_comm] using
      norm_sub_norm_le (t • v) (-x₀)
  have htv : t * ‖v‖ = max 0 (C + ‖x₀‖) + 1 := div_mul_cancel₀ _ hv_pos.ne'
  linarith [le_max_right 0 (C + ‖x₀‖)]

/-- When `M` is positive definite and `⟪c, M⁻¹ c⟫_ℝ < 1`, the feasible region
`socfFeasibleSet (socfQuad c d δ M xStar)` is bounded. -/
theorem isBounded_socfFeasibleSet_of_posDef_of_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1) (xStar : EuclideanSpace ℝ ι) :
    Bornology.IsBounded (socfFeasibleSet (socfQuad c d δ M xStar)) := by
  by_cases hι : Nonempty ι
  · obtain ⟨μ, hμ_pos, hμ⟩ := posDef_coercive_norm_sq hM
    set u : EuclideanSpace ℝ ι := M⁻¹.toEuclideanLin c
    have hMu : M.toEuclideanLin u = c := toEuclideanLin_inv_cancel hM.isUnit c
    have hq0 : 0 ≤ ⟪c, u⟫_ℝ := posSemidef_inner_nonneg hM.inv.posSemidef c
    have hsq_lt : √⟪c, u⟫_ℝ < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq0 hq
    have hcoef_pos : 0 < (1 - √⟪c, u⟫_ℝ) * √μ :=
      mul_pos (sub_pos.mpr hsq_lt) (Real.sqrt_pos.mpr hμ_pos)
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖xStar‖ + max 0 (⟪c, xStar⟫_ℝ + d) / ((1 - √⟪c, u⟫_ℝ) * √μ), fun x hx ↦ ?_⟩
    rw [mem_socfFeasibleSet_iff, socfQuad_apply] at hx
    set y : EuclideanSpace ℝ ι := x - xStar
    have hcy := inner_le_sqrt_mul_sqrt_of_eq hM.posSemidef hMu y
    have hsqrt_ge : √⟪y, M.toEuclideanLin y⟫_ℝ ≤ √(δ ^ 2 + ⟪y, M.toEuclideanLin y⟫_ℝ) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hnorm_y : √μ * ‖y‖ ≤ √⟪y, M.toEuclideanLin y⟫_ℝ := by
      have h1 := Real.sqrt_le_sqrt (hμ y)
      rwa [Real.sqrt_mul hμ_pos.le, Real.sqrt_sq (norm_nonneg y)] at h1
    have hx_in : ⟪c, x⟫_ℝ = ⟪c, xStar⟫_ℝ + ⟪c, y⟫_ℝ := by dsimp only [y]; rw [inner_sub_right]; ring
    rw [hx_in] at hx
    have hprod : (1 - √⟪c, u⟫_ℝ) * √μ * ‖y‖ ≤ max 0 (⟪c, xStar⟫_ℝ + d) := by
      have hstep1 : (1 - √⟪c, u⟫_ℝ) * √⟪y, M.toEuclideanLin y⟫_ℝ ≤ ⟪c, xStar⟫_ℝ + d := by
        dsimp only [y] at hsqrt_ge; nlinarith
      have hstep2 :
          (1 - √⟪c, u⟫_ℝ) * (√μ * ‖y‖) ≤ (1 - √⟪c, u⟫_ℝ) * √⟪y, M.toEuclideanLin y⟫_ℝ :=
        mul_le_mul_of_nonneg_left hnorm_y (sub_pos.mpr hsq_lt).le
      linarith [le_max_right 0 (⟪c, xStar⟫_ℝ + d)]
    have hy_le : ‖y‖ ≤ max 0 (⟪c, xStar⟫_ℝ + d) / ((1 - √⟪c, u⟫_ℝ) * √μ) :=
      (le_div_iff₀' hcoef_pos).mpr (by linarith)
    calc ‖x‖ = ‖xStar + y‖ := by dsimp only [y]; rw [add_sub_cancel]
      _ ≤ ‖xStar‖ + ‖y‖ := norm_add_le xStar y
      _ ≤ ‖xStar‖ + max 0 (⟪c, xStar⟫_ℝ + d) / ((1 - √⟪c, u⟫_ℝ) * √μ) := by linarith
  · rw [not_nonempty_iff] at hι
    exact isBounded_iff_forall_norm_le.mpr ⟨0, fun x _ ↦ by rw [Subsingleton.elim x 0, norm_zero]⟩

/-- For positive-semidefinite `M`, a nonempty feasible region
`socfFeasibleSet (socfQuad c d δ M xStar)` is bounded if and only if `M` is positive definite and
`⟪c, M⁻¹ c⟫_ℝ < 1`. -/
theorem isBounded_socfFeasibleSet_socfQuad_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (xStar : EuclideanSpace ℝ ι)
    (hR : (socfFeasibleSet (socfQuad c d δ M xStar)).Nonempty) :
    Bornology.IsBounded (socfFeasibleSet (socfQuad c d δ M xStar)) ↔
      M.PosDef ∧ ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1 := by
  set f := socfQuad c d δ M xStar
  set R := socfFeasibleSet f
  refine ⟨fun hBdd ↦ ?_,
    fun ⟨hPD, hq⟩ ↦ isBounded_socfFeasibleSet_of_posDef_of_lt_one c d δ hPD hq xStar⟩
  have hcomp : IsCompact R :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_socfFeasibleSet_socfQuad c d δ M xStar) hBdd
  have hBddAbove : BddAbove (Set.range f) := by
    obtain ⟨K, hK⟩ := (hcomp.image (continuous_socfQuad c d δ M xStar)).bddAbove
    refine ⟨max 0 K, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : 0 ≤ f x
    · exact (hK ⟨x, hx, rfl⟩).trans (le_max_right 0 K)
    · exact (le_of_lt (not_le.mp hx)).trans (le_max_left 0 K)
  obtain ⟨hc_mem, hpinv_le⟩ :=
    (bddAbove_range_socfQuad_iff_of_posSemidef c d δ hM xStar).mp hBddAbove
  obtain ⟨x₀, hx₀⟩ := hR
  have hPD : M.PosDef := by
    rw [hM.posDef_iff_mulVec_injective]
    intro u₁ u₂ hu
    by_contra hne
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (u₁ - u₂)
    have hv_ne : v ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (congrArg WithLp.ofLp h0))
    have hMv : M.toEuclideanLin v = 0 := by
      ext i; simpa [v, Matrix.toLpLin_apply, Matrix.mulVec_sub, sub_eq_zero] using congrFun hu i
    obtain ⟨w, hw⟩ := hc_mem
    have hcv : ⟪c, v⟫_ℝ = 0 := by
      rw [← hw, inner_toEuclideanLin_comm hM.isHermitian w v, hMv, inner_zero_right]
    have hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • v ∈ R := by
      intro t _
      rw [mem_socfFeasibleSet_iff]
      have hval : f (x₀ + t • v) = f x₀ := by
        dsimp only [f]; simp only [socfQuad_apply]
        have hdiff : x₀ + t • v - xStar = (x₀ - xStar) + t • v := by abel
        have hMdiff : M.toEuclideanLin (x₀ + t • v - xStar) = M.toEuclideanLin (x₀ - xStar) := by
          rw [hdiff, map_add, map_smul, hMv, smul_zero, add_zero]
        have hquad_eq : ⟪x₀ + t • v - xStar, M.toEuclideanLin (x₀ + t • v - xStar)⟫_ℝ =
            ⟪x₀ - xStar, M.toEuclideanLin (x₀ - xStar)⟫_ℝ := by
          rw [hMdiff, hdiff, inner_add_left, real_inner_smul_left,
            ← inner_toEuclideanLin_comm hM.isHermitian v (x₀ - xStar), hMv, inner_zero_left,
            mul_zero, add_zero]
        rw [inner_add_right, real_inner_smul_right, hcv, mul_zero, add_zero, hquad_eq]
      exact hval ▸ hx₀
    exact not_isBounded_of_ray x₀ hv_ne hray hBdd
  rw [Matrix.IsUnit.pinv_eq_inv hPD.isUnit] at hpinv_le
  refine ⟨hPD, lt_of_le_of_ne hpinv_le fun hq1 ↦ ?_⟩
  set u : EuclideanSpace ℝ ι := M⁻¹.toEuclideanLin c
  have hMu : M.toEuclideanLin u = c := toEuclideanLin_inv_cancel hPD.isUnit c
  have huMu : ⟪u, M.toEuclideanLin u⟫_ℝ = 1 := by rw [hMu, real_inner_comm, hq1]
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at huMu
  have hray : ∀ t : ℝ, 0 ≤ t → x₀ + t • u ∈ R := by
    intro t ht
    rw [mem_socfFeasibleSet_iff]
    set y₀ : EuclideanSpace ℝ ι := x₀ - xStar
    have hcy₀ := inner_le_sqrt_mul_sqrt_of_eq hM hMu y₀
    rw [hq1, Real.sqrt_one, one_mul] at hcy₀
    have hcy₀' : ⟪c, y₀⟫_ℝ ≤ √(δ ^ 2 + ⟪y₀, M.toEuclideanLin y₀⟫_ℝ) :=
      hcy₀.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg δ]))
    have hdiff : x₀ + t • u - xStar = y₀ + t • u := by dsimp only [y₀]; abel
    have hquad : δ ^ 2 + ⟪y₀ + t • u, M.toEuclideanLin (y₀ + t • u)⟫_ℝ ≤
        (√(δ ^ 2 + ⟪y₀, M.toEuclideanLin y₀⟫_ℝ) + t) ^ 2 := by
      have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg δ) (posSemidef_inner_nonneg hM y₀))
      have hMy₀ : ⟪y₀, M.toEuclideanLin u⟫_ℝ = ⟪c, y₀⟫_ℝ := by rw [hMu, real_inner_comm]
      have huMy₀ := inner_eq_of_toEuclideanLin_eq hM.isHermitian hMu y₀
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hMy₀, huMy₀, huMu]
      nlinarith [hsq, mul_le_mul_of_nonneg_left hcy₀' ht]
    have hsqrt_le : √(δ ^ 2 + ⟪y₀ + t • u, M.toEuclideanLin (y₀ + t • u)⟫_ℝ) ≤
        √(δ ^ 2 + ⟪y₀, M.toEuclideanLin y₀⟫_ℝ) + t := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ √(δ ^ 2 + ⟪y₀, M.toEuclideanLin y₀⟫_ℝ) + t)]
      exact Real.sqrt_le_sqrt hquad
    have hfx₀ : 0 ≤ f x₀ := hx₀
    dsimp only [f] at hfx₀ ⊢
    rw [socfQuad_apply] at hfx₀ ⊢
    rw [hdiff, inner_add_right, real_inner_smul_right, hq1, mul_one]
    dsimp only [y₀] at hsqrt_le; linarith
  exact not_isBounded_of_ray x₀ hu_ne hray hBdd

/-- When `M` is positive definite, `⟪c, M⁻¹ c⟫_ℝ < 1`, `0 ≤ δ`, and
`⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹ c⟫_ℝ) < 0`, the feasible region
`socfFeasibleSet (socfQuad c d δ M xStar)` is empty. -/
theorem socfFeasibleSet_eq_empty_of_max_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1) (xStar : EuclideanSpace ℝ ι)
    (hd : ⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) < 0) :
    socfFeasibleSet (socfQuad c d δ M xStar) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact fun x hx ↦ not_lt_of_ge (mem_socfFeasibleSet_iff.mp hx)
    ((socfQuad_le_socfCritPt c d hδ hM hq xStar x).trans_lt hd)

/-- When `M` is positive definite, `⟪c, M⁻¹ c⟫_ℝ < 1`, `0 ≤ δ`, and
`⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹ c⟫_ℝ) = 0`, the feasible region
`socfFeasibleSet (socfQuad c d δ M xStar)` is the singleton `{socfCritPt c δ M xStar}`. -/
theorem socfFeasibleSet_eq_singleton_of_max_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1) (xStar : EuclideanSpace ℝ ι)
    (hd : ⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) = 0) :
    socfFeasibleSet (socfQuad c d δ M xStar) = {socfCritPt c δ M xStar} := by
  ext x
  rw [mem_socfFeasibleSet_iff, Set.mem_singleton_iff,
    ← socfQuad_eq_max_iff_eq_socfCritPt c d hδ hM hq xStar x, hd]
  have hle : socfQuad c d δ M xStar x ≤ 0 := hd ▸ socfQuad_le_socfCritPt c d hδ hM hq xStar x
  exact ⟨fun hge ↦ le_antisymm hle hge, fun heq ↦ heq.ge⟩

/-- When `M` is positive definite, `⟪c, M⁻¹ c⟫_ℝ < 1`, `0 ≤ δ`, and
`0 < ⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹ c⟫_ℝ)`, `socfCritPt c δ M xStar` lies in the interior
of `socfFeasibleSet (socfQuad c d δ M xStar)`, so that interior is nonempty. -/
theorem interior_socfFeasibleSet_nonempty_of_max_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1) (xStar : EuclideanSpace ℝ ι)
    (hd : 0 < ⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ)) :
    socfCritPt c δ M xStar ∈ interior (socfFeasibleSet (socfQuad c d δ M xStar)) ∧
      (interior (socfFeasibleSet (socfQuad c d δ M xStar))).Nonempty := by
  let U : Set (EuclideanSpace ℝ ι) := {x | 0 < socfQuad c d δ M xStar x}
  have hU_open : IsOpen U := isOpen_Ioi.preimage (continuous_socfQuad c d δ M xStar)
  have hU_sub : U ⊆ socfFeasibleSet (socfQuad c d δ M xStar) :=
    fun _ hx ↦ mem_socfFeasibleSet_iff.mpr (le_of_lt hx)
  have hx_mem : socfCritPt c δ M xStar ∈ U := by
    change 0 < socfQuad c d δ M xStar (socfCritPt c δ M xStar)
    rwa [socfQuad_socfCritPt c d hδ hM hq xStar]
  have hint := interior_maximal hU_sub hU_open hx_mem
  exact ⟨hint, ⟨socfCritPt c δ M xStar, hint⟩⟩

/-- Complete trichotomy of the compact feasible region `socfFeasibleSet (socfQuad c d δ M xStar)`
for positive-definite `M`, `⟪c, M⁻¹ c⟫_ℝ < 1`, and `0 ≤ δ` according to the sign of
`dTilde = ⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹ c⟫_ℝ)`. -/
theorem socfFeasibleSet_trichotomy_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1) (xStar : EuclideanSpace ℝ ι) :
    let dTilde := ⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ)
    (dTilde < 0 → socfFeasibleSet (socfQuad c d δ M xStar) = ∅) ∧
      (dTilde = 0 → socfFeasibleSet (socfQuad c d δ M xStar) = {socfCritPt c δ M xStar}) ∧
      (0 < dTilde → (interior (socfFeasibleSet (socfQuad c d δ M xStar))).Nonempty) :=
  ⟨socfFeasibleSet_eq_empty_of_max_neg c d hδ hM hq xStar,
    socfFeasibleSet_eq_singleton_of_max_zero c d hδ hM hq xStar,
    fun hd ↦ (interior_socfFeasibleSet_nonempty_of_max_pos c d hδ hM hq xStar hd).2⟩

/-- Concrete `ℝ¹` witness with positive-definite `M = [[1]]`, `0 < δ = 1`,
`⟪c, M⁻¹ c⟫_ℝ = 1 / 4 < 1`, and `xStar = [10]` where the unshifted quantity
`d - δ * √(1 - ⟪c, M⁻¹ c⟫_ℝ)` is strictly negative yet the feasible region has nonempty interior
(and hence is nonempty). -/
theorem socfFeasibleSet_nonempty_of_unshifted_dTilde_neg_fin_one :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![10]
    M.PosDef ∧ (0 : ℝ) < 1 ∧ ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1 ∧
      (0 : ℝ) - 1 * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) < 0 ∧
      (interior (socfFeasibleSet (socfQuad c 0 1 M xStar))).Nonempty ∧
      socfFeasibleSet (socfQuad c 0 1 M xStar) ≠ ∅ := by
  intro M c xStar
  have hM : M.PosDef := Matrix.PosDef.one
  have h1 : (M⁻¹).toEuclideanLin c = c := by simp [M, Matrix.toEuclideanLin]
  have hq_eq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ = 1 / 4 := by
    rw [h1, PiLp.inner_apply]; simp [c]; norm_num
  have hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1 := by rw [hq_eq]; norm_num
  have hunshifted : (0 : ℝ) - 1 * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) < 0 := by
    rw [hq_eq]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 - 1 / 4)]
  have hd_pos : 0 < ⟪c, xStar⟫_ℝ + 0 - 1 * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) := by
    have hcx : ⟪c, xStar⟫_ℝ = 5 := by simp [c, xStar, PiLp.inner_apply]; norm_num
    have hs_lt : √(1 - (1 / 4 : ℝ)) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hcx, hq_eq]; linarith
  have hint := (interior_socfFeasibleSet_nonempty_of_max_pos c 0 zero_le_one hM hq xStar hd_pos).2
  refine ⟨hM, zero_lt_one, hq, hunshifted, hint, fun hempty ↦ ?_⟩
  rw [hempty, interior_empty] at hint
  exact Set.not_nonempty_empty hint

/-- Concrete `ℝ¹` witness with positive-definite `M = [[1]]`, `0 < δ = 1`,
`⟪c, M⁻¹ c⟫_ℝ = 1 / 4 < 1`, and `xStar = [-10]` where the unshifted quantity
`d - δ * √(1 - ⟪c, M⁻¹ c⟫_ℝ)` is strictly positive yet the feasible region is empty. -/
theorem socfFeasibleSet_empty_of_unshifted_dTilde_pos_fin_one :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-10]
    M.PosDef ∧ (0 : ℝ) < 1 ∧ ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1 ∧
      0 < (2 : ℝ) - 1 * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) ∧
      socfFeasibleSet (socfQuad c 2 1 M xStar) = ∅ := by
  intro M c xStar
  have hM : M.PosDef := Matrix.PosDef.one
  have h1 : (M⁻¹).toEuclideanLin c = c := by simp [M, Matrix.toEuclideanLin]
  have hq_eq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ = 1 / 4 := by
    rw [h1, PiLp.inner_apply]; simp [c]; norm_num
  have hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1 := by rw [hq_eq]; norm_num
  have hs_lt : √(1 - (1 / 4 : ℝ)) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hunshifted : 0 < (2 : ℝ) - 1 * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) := by rw [hq_eq]; linarith
  have hd_neg : ⟪c, xStar⟫_ℝ + 2 - 1 * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) < 0 := by
    have hcx : ⟪c, xStar⟫_ℝ = -5 := by simp [c, xStar, PiLp.inner_apply]; norm_num
    rw [hcx, hq_eq]; linarith [Real.sqrt_nonneg (1 - (1 / 4 : ℝ))]
  exact ⟨hM, zero_lt_one, hq, hunshifted,
    socfFeasibleSet_eq_empty_of_max_neg c 2 zero_le_one hM hq xStar hd_neg⟩

end FeasibleRegion

end Papers.arxiv_2308_01360
