module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Kirsten, Luca Saluzzi, "A
   multilinear HJB-POD method for the optimal control of PDEs", arXiv:2305.08803 (v1),
   https://arxiv.org/abs/2305.08803. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08803.Defs

/-!
# Semi-Implicit HO-POD-DEIM State Error Estimate (Section 6 Proposition 4 and Appendix A)

This module formalizes Section 6 Proposition 4 (`\label{prop_estimate}`) and the complete
step-by-step error analysis and remarks of Appendix A (`\label{appendixA}`) in Gerhard Kirsten
and Luca Saluzzi, *A multilinear HJB-POD method for the optimal control of PDEs*
(`arXiv:2305.08803v1`).

## Main declarations

- `complexRayleighLogNorm_map_ofReal_eq_logNorm`, `norm_exp_smul_toEuclideanCLM_le`,
  `one_sub_mul_lpLogNorm_mul_norm_le`, `isUnit_one_sub_smul_of_lpLogNorm_lt_one`,
  `norm_inv_one_sub_smul_mulVec_le`, `isSemiImplicitFullSeq_iff_eq_step`: Rayleigh log-norm.
- `hoDeimCoeff`, `hoDeimKronProj_eq_modeKronOp`, `norm_toEuclideanCLM_hoDeimKronProj`,
  `norm_sub_hoDeimKronProj_mulVec_le`: Kronecker DEIM factorization, norm, and error bound.
- `semiImplicitErrorConst`, `mul_lpLogNorm_lt_one_of_le`, `semiImplicitResidual_norm_le`,
  `semiImplicitResidual_missing_lag_counterexample`, `sum_sq_semiImplicitResidual_le`,
  `semi_implicit_variable_first_step_error_sq_le`, `semi_implicit_matrix_pod_deim_error_estimate`,
  `semi_implicit_pod_deim_error_estimate_of_proj_bound`,
  `semi_implicit_tensor_pod_deim_error_estimate`: Appendix A error bounds and Proposition 4.
- `remark1_nonstrict_counterexample`, `remark1_geom_bound_counterexample`,
  `remark1_strict_dissipative_bound`, `remark1_nonstrict_dissipative_bound`,
  `semiImplicitErrorBeta_hoDeimCoeff_eq`: Remarks 1 and 2 counterexamples and sharp bounds.

## Source correspondence

- `KS_JSC.tex` lines 1002–1055 (Section 6, Proposition 4
  `\label{prop_estimate}`) and lines 1726–1833 (Appendix A `\label{appendixA}`).

## Formalization notes

- `KS_JSC.tex` lines 1047 and 1730 write `{\bm f}(y^j, t^j, u^j)` in `\mathcal{E}_f` and `f_k`,
  swapping control and time relative to `\eqref{semi_implicit_full}`; `deimBasisErrorSq` uses the
  consistent `(y, u, t)` order.
- `KS_JSC.tex` line 1797 drops the lagged term `\gamma \Vert \rho_{k-1} \Vert` from the step
  residual (falsified at `k = 1` by `semiImplicitResidual_missing_lag_counterexample`), though the
  summed bound `2 \alpha^2 \mathcal{E}_y + 2 \beta^2 \mathcal{E}_f` at line 1804 still holds.
- `KS_JSC.tex` lines 1818–1824 (Remark 1): `\gamma \le -\mu(\hat{L})` allows `\zeta \eta = 1`
  (`\gamma = \mu(\hat{L}) = 0`, `\Delta t = 1`), and `\gamma < -\mu(\hat{L})` gives
  `q \le 1 / (1 - (\zeta \eta)^2)` (at `N_t = 2`, `\zeta \eta = 1/2`, `q = 5/4 > 16/15`).
-/

public section

namespace Papers.arxiv_2305_08803

open MeasureTheory PaperLib Set
open scoped InnerProductSpace Matrix

/-! ### 1. Complex Rayleigh Logarithmic Norm Bridge and Semi-Implicit Resolvents -/

section LogNormAndResolvent

/-- For any real square matrix `A`, the logarithmic norm of `Matrix.toEuclideanCLM (𝕜 := ℝ) A`
coincides with `Matrix.lpLogNorm 2 A`. -/
theorem logNorm_toEuclideanCLM_eq_lpLogNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).logNorm = Matrix.lpLogNorm 2 A := by
  rw [Matrix.lpLogNorm_def, show Matrix.toEuclideanCLM (𝕜 := ℝ) A = Matrix.toLpCLM 2 A from by
    ext x i; simp [Matrix.toLpCLM_apply]]

private lemma complex_re_inner_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (z : EuclideanSpace ℂ ι) :
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (z.ofLp i).re)
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (z.ofLp i).im)
    Complex.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal) z, z⟫_ℂ =
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫_ℝ +
        ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) A y⟫_ℝ ∧
    ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  intro x y; refine ⟨?_, ?_⟩
  · simp only [PiLp.inner_apply, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hre : ∀ a b : ℂ, Complex.re ⟪a, b⟫_ℂ = a.re * b.re + a.im * b.im := fun a b ↦ by
      rw [RCLike.inner_apply, Complex.mul_re]; simp [Complex.conj_re, Complex.conj_im]; ring
    rw [hre, show ((Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal) z).ofLp i).re =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp i from by simp [x, Matrix.mulVec, dotProduct],
      show ((Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal) z).ofLp i).im =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A y).ofLp i from by simp [y, Matrix.mulVec, dotProduct]]
    simp [x, y, RCLike.inner_apply]
  · simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- For a real matrix `A : Matrix ι ι ℝ` on a nonempty finite index type, the complex Rayleigh
logarithmic norm `\eqref{log_norm}` (`KS_JSC.tex` line 1031) equals the real operator logarithmic
norm of `Matrix.toEuclideanCLM (𝕜 := ℝ) A`. -/
theorem complexRayleighLogNorm_map_ofReal_eq_logNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) :
    complexRayleighLogNorm (A.map Complex.ofReal) =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).logNorm := by
  rw [complexRayleighLogNorm_def]
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let S : Set ℝ := {q : ℝ | ∃ z : EuclideanSpace ℂ ι, z ≠ 0 ∧
    q = Complex.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (A.map Complex.ofReal) z, z⟫_ℂ / ‖z‖ ^ 2}
  change sSup S = T.logNorm
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hNontriv : Nontrivial (EuclideanSpace ℝ ι) := ⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i₀) h; simp at h0⟩
  have hUpper : ∀ q ∈ S, q ≤ T.logNorm := by
    rintro q ⟨z, hz, rfl⟩
    obtain ⟨hre, hnorm⟩ := complex_re_inner_map_ofReal A z
    rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz)), hre, hnorm, mul_add]
    exact add_le_add (T.inner_le_logNorm_mul_norm_sq _) (T.inner_le_logNorm_mul_norm_sq _)
  have hS_ne : S.Nonempty := ⟨_, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i₀) h; simp at h0, rfl⟩
  refine le_antisymm (csSup_le hS_ne hUpper) ?_
  rw [ContinuousLinearMap.logNorm_eq_sSup_inner_sphere T]
  have hSphere_ne :
      ((fun x : EuclideanSpace ℝ ι ↦ ⟪x, T x⟫_ℝ) '' Metric.sphere 0 1).Nonempty :=
    ⟨_, WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else 0),
      by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp, rfl⟩
  refine csSup_le hSphere_ne ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  let z : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ (x.ofLp i : ℂ))
  have hz_re : WithLp.toLp 2 (fun i ↦ (z.ofLp i).re) = x := by ext i; simp [z]
  have hz_im : WithLp.toLp 2 (fun i ↦ (z.ofLp i).im) = 0 := by ext i; simp [z]
  obtain ⟨hre, hnorm⟩ := complex_re_inner_map_ofReal A z
  rw [hz_re, hz_im, map_zero, inner_zero_left, add_zero] at hre
  rw [hz_re, hz_im, norm_zero, hx1] at hnorm
  refine le_csSup ⟨T.logNorm, hUpper⟩ ⟨z, fun hz0 ↦ by
    rw [hz0, norm_zero] at hnorm; norm_num at hnorm,
    by rw [hre, show ‖z‖ ^ 2 = 1 by linarith, div_one]⟩

/-- For a real matrix `A : Matrix ι ι ℝ` on a nonempty finite index type, the complex Rayleigh
logarithmic norm `\eqref{log_norm}` equals `Matrix.lpLogNorm 2 A`. -/
theorem complexRayleighLogNorm_map_ofReal_eq_lpLogNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) :
    complexRayleighLogNorm (A.map Complex.ofReal) = Matrix.lpLogNorm 2 A := by
  rw [complexRayleighLogNorm_map_ofReal_eq_logNorm, logNorm_toEuclideanCLM_eq_lpLogNorm]

/-- Continuous matrix semigroup stability bound `‖exp(t A)‖ ≤ exp(t μ₂(A))` for `0 ≤ t`
(`KS_JSC.tex` line 1034). -/
theorem norm_exp_smul_toEuclideanCLM_le_exp_lpLogNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)‖ ≤
      Real.exp (t * Matrix.lpLogNorm 2 A) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  rw [show NormedSpace.exp (t • T) = ODE.l1LinearPropagator (fun _ ↦ T) t 0 by
    rw [ODE.l1LinearPropagator_const, sub_zero], ← logNorm_toEuclideanCLM_eq_lpLogNorm]
  refine (ODE.norm_l1LinearPropagator_le_exp_logNorm ht measurable_const.aestronglyMeasurable
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))).trans ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Continuous matrix semigroup stability bound `‖exp(t A)‖ ≤ exp(t μ(A))` in terms of
`complexRayleighLogNorm` for `0 ≤ t` (`KS_JSC.tex` line 1034). -/
theorem norm_exp_smul_toEuclideanCLM_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)‖ ≤
      Real.exp (t * complexRayleighLogNorm (A.map Complex.ofReal)) :=
  complexRayleighLogNorm_map_ofReal_eq_lpLogNorm A ▸
    norm_exp_smul_toEuclideanCLM_le_exp_lpLogNorm A ht

/-- Lower coercivity bound `(1 - Δt μ₂(A)) ‖x‖ ≤ ‖(I - Δt A) x‖` on `EuclideanSpace ℝ ι` for
`0 ≤ dt`. -/
theorem one_sub_mul_lpLogNorm_mul_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (x : EuclideanSpace ℝ ι) :
    (1 - dt * Matrix.lpLogNorm 2 A) * ‖x‖ ≤
      ‖(1 - dt • Matrix.toEuclideanCLM (𝕜 := ℝ) A) x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    have hinner : ⟪x, (1 - dt • T) x⟫_ℝ = ‖x‖ ^ 2 - dt * ⟪x, T x⟫_ℝ := by
      change ⟪x, x - dt • T x⟫_ℝ = ‖x‖ ^ 2 - dt * ⟪x, T x⟫_ℝ
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
    have hlog : dt * ⟪x, T x⟫_ℝ ≤ dt * (Matrix.lpLogNorm 2 A * ‖x‖ ^ 2) :=
      logNorm_toEuclideanCLM_eq_lpLogNorm A ▸
        mul_le_mul_of_nonneg_left (T.inner_le_logNorm_mul_norm_sq x) hdt
    exact le_of_mul_le_mul_left (by nlinarith [real_inner_le_norm x ((1 - dt • T) x)])
      (norm_pos_iff.mpr hx)

/-- Implicit Euler resolvent invertibility: if `0 ≤ dt` and `dt * Matrix.lpLogNorm 2 A < 1`, then
`1 - dt • A` is a unit in `Matrix ι ι ℝ`. -/
theorem isUnit_one_sub_smul_of_lpLogNorm_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {dt : ℝ} (hdt : 0 ≤ dt) (hmu : dt * Matrix.lpLogNorm 2 A < 1) :
    IsUnit (1 - dt • A) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro u v huv
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (u - v)
  have hTx : (1 - dt • Matrix.toEuclideanCLM (𝕜 := ℝ) A) x = 0 := by
    ext i; have hi := congrFun (show (1 - dt • A) *ᵥ (u - v) = 0 by
      rw [Matrix.mulVec_sub, sub_eq_zero, huv]) i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub] at hi
    simpa [x] using hi
  have hle := one_sub_mul_lpLogNorm_mul_norm_le A hdt x; rw [hTx, norm_zero] at hle
  have hx0 : x = 0 := norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hle (sub_pos.mpr hmu)) (norm_nonneg x))
  exact sub_eq_zero.mp (funext fun i ↦ congrArg (fun w : EuclideanSpace ℝ ι ↦ w.ofLp i) hx0)

/-- Euclidean norm bound `‖(I - Δt A)⁻¹ b‖₂ ≤ (1 - Δt μ₂(A))⁻¹ ‖b‖₂` for the implicit Euler
resolvent when `0 ≤ dt` and `dt * Matrix.lpLogNorm 2 A < 1`. -/
theorem norm_inv_one_sub_smul_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {dt : ℝ} (hdt : 0 ≤ dt) (hmu : dt * Matrix.lpLogNorm 2 A < 1)
    (b : ι → ℝ) :
    ‖WithLp.toLp 2 ((1 - dt • A)⁻¹ *ᵥ b)‖ ≤
      (1 - dt * Matrix.lpLogNorm 2 A)⁻¹ * ‖WithLp.toLp 2 b‖ := by
  have hdet :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_lpLogNorm_lt_one hdt hmu)
  have hTx : (1 - dt • Matrix.toEuclideanCLM (𝕜 := ℝ) A)
      (WithLp.toLp 2 ((1 - dt • A)⁻¹ *ᵥ b)) = WithLp.toLp 2 b := by
    ext i; have hi := congrFun (show (1 - dt • A) *ᵥ ((1 - dt • A)⁻¹ *ᵥ b) = b by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]) i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hi; simpa using hi
  have hle := one_sub_mul_lpLogNorm_mul_norm_le A hdt (WithLp.toLp 2 ((1 - dt • A)⁻¹ *ᵥ b))
  rw [hTx] at hle; exact (le_inv_mul_iff₀ (sub_pos.mpr hmu)).mpr hle

/-- Operator norm bound `‖(I - Δt A)⁻¹‖_{2→2} ≤ (1 - Δt μ₂(A))⁻¹` when `0 ≤ dt` and
`dt * Matrix.lpLogNorm 2 A < 1`. -/
theorem norm_toEuclideanCLM_inv_one_sub_smul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {dt : ℝ} (hdt : 0 ≤ dt) (hmu : dt * Matrix.lpLogNorm 2 A < 1) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) ((1 - dt • A)⁻¹)‖ ≤
      (1 - dt * Matrix.lpLogNorm 2 A)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_pos.mpr hmu).le) fun x ↦ ?_
  rw [show Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) ((1 - dt • A)⁻¹) x =
    WithLp.toLp 2 ((1 - dt • A)⁻¹ *ᵥ x.ofLp) from by ext i; simp]
  exact norm_inv_one_sub_smul_mulVec_le hdt hmu x.ofLp

private lemma sub_eq_smul_add_iff_eq_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} {A : Matrix ι ι ℝ} (hUnit : IsUnit (1 - dt • A)) (z_curr z_prev rhs : ι → ℝ) :
    z_curr - z_prev = dt • (A *ᵥ z_curr + rhs) ↔
      z_curr = (1 - dt • A)⁻¹ *ᵥ (z_prev + dt • rhs) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  have hlin : z_curr - z_prev = dt • (A *ᵥ z_curr + rhs) ↔
      (1 - dt • A) *ᵥ z_curr = z_prev + dt • rhs := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, smul_add]
    constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;> dsimp at hi ⊢ <;> linarith
  rw [hlin]
  exact ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec], fun h ↦ by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]⟩

/-- When `0 ≤ dt` and `dt * Matrix.lpLogNorm 2 L_mat < 1`, the implicit equation
`IsSemiImplicitFullSeq` is equivalent to the resolved step recursion `semiImplicitFullStep`. -/
theorem isSemiImplicitFullSeq_iff_eq_step {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} {L_mat : Matrix ι ι ℝ} (hdt : 0 ≤ dt) (hmu : dt * Matrix.lpLogNorm 2 L_mat < 1)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (u : ℕ → U_sp) (t_grid : ℕ → ℝ) (N_t : ℕ)
    (y : ℕ → ι → ℝ) :
    IsSemiImplicitFullSeq dt L_mat f_nl u t_grid N_t y ↔
      ∀ j ∈ Finset.Icc 1 N_t,
        y j = semiImplicitFullStep dt L_mat f_nl (t_grid (j - 1)) (y (j - 1)) (u (j - 1)) :=
  isSemiImplicitFullSeq_iff.trans (forall₂_congr fun _ _ ↦ by
    rw [semiImplicitFullStep_def]
    exact sub_eq_smul_add_iff_eq_inv_mulVec
      (isUnit_one_sub_smul_of_lpLogNorm_lt_one hdt hmu) _ _ _)

/-- When `0 ≤ dt` and `dt * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) < 1`, the implicit reduced
equation `IsSemiImplicitRedSeq` is equivalent to the resolved recursion `semiImplicitRedStep`. -/
theorem isSemiImplicitRedSeq_iff_eq_step {ι κ U_sp : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {dt : ℝ} {L_mat : Matrix ι ι ℝ} {V_Y : Matrix ι κ ℝ} (hdt : 0 ≤ dt)
    (hmu : dt * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) < 1) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (u : ℕ → U_sp) (t_grid : ℕ → ℝ) (N_t : ℕ)
    (yhat : ℕ → κ → ℝ) :
    IsSemiImplicitRedSeq dt L_mat V_Y P_deim f_nl u t_grid N_t yhat ↔
      ∀ j ∈ Finset.Icc 1 N_t,
        yhat j = semiImplicitRedStep dt L_mat V_Y P_deim f_nl
          (t_grid (j - 1)) (yhat (j - 1)) (u (j - 1)) :=
  isSemiImplicitRedSeq_iff.trans (forall₂_congr fun _ _ ↦ by
    rw [semiImplicitRedStep_def]
    exact sub_eq_smul_add_iff_eq_inv_mulVec
      (isUnit_one_sub_smul_of_lpLogNorm_lt_one hdt hmu) _ _ _)

/-- Any `Dynamics.stateRollout` of `semiImplicitFullStep` satisfies `IsSemiImplicitFullSeq` when
`0 ≤ dt` and `dt * Matrix.lpLogNorm 2 L_mat < 1`. -/
theorem isSemiImplicitFullSeq_stateRollout {ι U_sp : Type*} [Fintype ι] [DecidableEq ι]
    {dt : ℝ} {L_mat : Matrix ι ι ℝ} (hdt : 0 ≤ dt) (hmu : dt * Matrix.lpLogNorm 2 L_mat < 1)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (u : ℕ → U_sp) (t_grid : ℕ → ℝ) (N_t : ℕ)
    (y₀ : ι → ℝ) :
    IsSemiImplicitFullSeq dt L_mat f_nl u t_grid N_t
      (Dynamics.stateRollout
        (fun k z uk ↦ semiImplicitFullStep dt L_mat f_nl (t_grid k) z uk) y₀ u) :=
  (isSemiImplicitFullSeq_iff_eq_step hdt hmu _ _ _ _ _).mpr fun _ hj ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
    simp [Dynamics.stateRollout_succ]

/-- Any `Dynamics.stateRollout` of `semiImplicitRedStep` satisfies `IsSemiImplicitRedSeq` when
`0 ≤ dt` and `dt * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) < 1`. -/
theorem isSemiImplicitRedSeq_stateRollout {ι κ U_sp : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {dt : ℝ} {L_mat : Matrix ι ι ℝ} {V_Y : Matrix ι κ ℝ} (hdt : 0 ≤ dt)
    (hmu : dt * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) < 1) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (u : ℕ → U_sp) (t_grid : ℕ → ℝ) (N_t : ℕ)
    (yhat₀ : κ → ℝ) :
    IsSemiImplicitRedSeq dt L_mat V_Y P_deim f_nl u t_grid N_t
      (Dynamics.stateRollout
        (fun k z uk ↦ semiImplicitRedStep dt L_mat V_Y P_deim f_nl (t_grid k) z uk) yhat₀ u) :=
  (isSemiImplicitRedSeq_iff_eq_step hdt hmu _ _ _ _ _ _).mpr fun _ hj ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hj).1
    simp [Dynamics.stateRollout_succ]

end LogNormAndResolvent

/-! ### 2. Multilinear Kronecker DEIM Projector Norm and Error Bound -/

section KroneckerDeim

/-- Multilinear DEIM conditioning product `{\bf c} = ∏_{m=1}^d ‖(P_mᵀ Φ_m)⁻¹‖₂` (`KS_JSC.tex`
lines 1794 and 1827, Remark 2). -/
noncomputable def hoDeimCoeff {d : ℕ} {n r : Fin d → ℕ}
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m)) : ℝ :=
  ∏ m : Fin d,
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m)⁻¹)‖

/-- Definitional expansion of `hoDeimCoeff`. -/
theorem hoDeimCoeff_def {d : ℕ} {n r : Fin d → ℕ}
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m)) :
    hoDeimCoeff Φ p = ∏ m : Fin d,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m)⁻¹)‖ := by rfl

/-- Nonnegativity of `hoDeimCoeff`. -/
theorem hoDeimCoeff_nonneg {d : ℕ} {n r : Fin d → ℕ}
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m)) : 0 ≤ hoDeimCoeff Φ p :=
  Finset.prod_nonneg fun _ _ ↦ norm_nonneg _

private lemma transpose_hoDeimKronSelection_mul_hoDeimKronBasis {d : ℕ} {n r : Fin d → ℕ}
    (Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ)
    (p : (m : Fin d) → Fin (r m) → Fin (n m)) :
    (hoDeimKronSelection p)ᵀ * hoDeimKronBasis Φ =
      Matrix.modeKronOp (fun m ↦ (Matrix.deimSelectionMatrix (p m))ᵀ * Φ m) := by
  rw [hoDeimKronSelection_def, hoDeimKronBasis_def, Matrix.modeKronOp_transpose,
    Matrix.modeKronOp_mul]

private lemma modeKronOp_mul_inv_eq_one {d : ℕ} {r : Fin d → ℕ}
    {M : (m : Fin d) → Matrix (Fin (r m)) (Fin (r m)) ℝ} (hM : ∀ m, IsUnit (M m)) :
    Matrix.modeKronOp M * Matrix.modeKronOp (fun m ↦ (M m)⁻¹) = 1 ∧
      Matrix.modeKronOp (fun m ↦ (M m)⁻¹) * Matrix.modeKronOp M = 1 := by
  have hdet : ∀ m, IsUnit (M m).det := fun m ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hM m)
  refine ⟨?_, ?_⟩ <;>
    · rw [Matrix.modeKronOp_mul]
      convert Matrix.modeKronOp_one (ι := Fin d) (Θ := fun m ↦ Fin (r m)) (R := ℝ) with m
      first | exact Matrix.mul_nonsing_inv _ (hdet m) | exact Matrix.nonsing_inv_mul _ (hdet m)

private lemma inv_modeKronOp_eq {d : ℕ} {r : Fin d → ℕ}
    {M : (m : Fin d) → Matrix (Fin (r m)) (Fin (r m)) ℝ} (hM : ∀ m, IsUnit (M m)) :
    (Matrix.modeKronOp M)⁻¹ = Matrix.modeKronOp (fun m ↦ (M m)⁻¹) := by
  obtain ⟨hR, hL⟩ := modeKronOp_mul_inv_eq_one hM
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_iff_exists.mpr ⟨_, hR, hL⟩)
  rw [← Matrix.one_mul (Matrix.modeKronOp (fun m ↦ (M m)⁻¹)), ← Matrix.nonsing_inv_mul _ hdet,
    Matrix.mul_assoc, hR, Matrix.mul_one]

/-- If each modewise compressed matrix `P_mᵀ Φ_m` is invertible, then the Kronecker compressed
matrix `(P_d ⊗ ⋯ ⊗ P_1)ᵀ (Φ_d ⊗ ⋯ ⊗ Φ_1)` is invertible. -/
theorem isUnit_transpose_hoDeimKronSelection_mul_hoDeimKronBasis {d : ℕ} {n r : Fin d → ℕ}
    {Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ}
    {p : (m : Fin d) → Fin (r m) → Fin (n m)}
    (hInv : ∀ m, IsUnit ((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m)) :
    IsUnit ((hoDeimKronSelection p)ᵀ * hoDeimKronBasis Φ) :=
  (transpose_hoDeimKronSelection_mul_hoDeimKronBasis Φ p).symm ▸
    let ⟨hR, hL⟩ := modeKronOp_mul_inv_eq_one hInv; isUnit_iff_exists.mpr ⟨_, hR, hL⟩

/-- Kronecker-product factorization of the multilinear HO-DEIM projector `\mathbb{P}` into
modewise DEIM projectors (`KS_JSC.tex` line 1018). -/
theorem hoDeimKronProj_eq_modeKronOp {d : ℕ} {n r : Fin d → ℕ}
    {Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ}
    {p : (m : Fin d) → Fin (r m) → Fin (n m)}
    (hInv : ∀ m, IsUnit ((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m)) :
    hoDeimKronProj Φ p =
      Matrix.modeKronOp (fun m ↦ Matrix.deimProj (Φ m) (Matrix.deimSelectionMatrix (p m))) := by
  rw [hoDeimKronProj_def, Matrix.deimProj_def, transpose_hoDeimKronSelection_mul_hoDeimKronBasis,
    inv_modeKronOp_eq hInv, hoDeimKronBasis_def, hoDeimKronSelection_def,
    Matrix.modeKronOp_transpose, Matrix.modeKronOp_mul, Matrix.modeKronOp_mul]
  congr 1; ext m i j; rw [Matrix.deimProj_def]

private lemma hoDeimKronSelection_eq_deimSelectionMatrix {d : ℕ} {n r : Fin d → ℕ}
    (p : (m : Fin d) → Fin (r m) → Fin (n m)) :
    hoDeimKronSelection p =
      Matrix.deimSelectionMatrix (fun (idx : TensorIdx d r) (m : Fin d) ↦ p m (idx m)) := by
  ext i j
  rw [hoDeimKronSelection_def, Matrix.modeKronOp_apply, Matrix.deimSelectionMatrix_apply]
  simp_rw [Matrix.deimSelectionMatrix_apply]
  by_cases hij : i = fun m ↦ p m (j m)
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    obtain ⟨m₀, hm₀⟩ := not_forall.mp fun h ↦ hij (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ m₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hm₀)

private lemma qNorm_one_eq_norm_toLp {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    Matrix.qNorm (1 : Matrix ι ι ℝ) v = ‖WithLp.toLp 2 v‖ := by
  rw [Matrix.qNorm_def, Matrix.qNormSq_one, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq])

private lemma qOpNorm_one_eq_norm_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    Matrix.qOpNorm (1 : Matrix ι ι ℝ) M = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  refine le_antisymm
    (Matrix.qOpNorm_le_of_forall_le (norm_nonneg T) fun x ↦ by
      rw [qNorm_one_eq_norm_toLp, qNorm_one_eq_norm_toLp, ← Matrix.toEuclideanCLM_toLp]
      exact T.le_opNorm _)
    (T.opNorm_le_bound (Matrix.qOpNorm_nonneg _ M) fun u ↦ by
      rw [show T u = WithLp.toLp 2 (M *ᵥ u.ofLp) from by ext i; simp [T],
        ← qNorm_one_eq_norm_toLp, ← qNorm_one_eq_norm_toLp u.ofLp]
      exact Matrix.qNorm_mulVec_le_qOpNorm (Matrix.PosDef.one (n := ι) (R := ℝ)) M u.ofLp)

private lemma norm_toEuclideanCLM_singleModeEndo_le {d : ℕ} {r : Fin d → ℕ} (m : Fin d)
    (M : Matrix (Fin (r m)) (Fin (r m)) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.modeKronOp (Matrix.singleModeEndo (Θ := fun k ↦ Fin (r k)) m M))‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := by
  let S := Matrix.toEuclideanCLM (𝕜 := ℝ)
    (Matrix.modeKronOp (Matrix.singleModeEndo (Θ := fun k ↦ Fin (r k)) m M))
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  refine S.opNorm_le_bound (norm_nonneg T) fun x ↦ ?_
  let e := Equiv.piSplitAt m (fun k ↦ Fin (r k))
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg x))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, ← e.symm.sum_comp,
    ← e.symm.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun rest _ ↦ ?_
  let fib : EuclideanSpace ℝ (Fin (r m)) := WithLp.toLp 2 (fun a ↦ x.ofLp (e.symm (a, rest)))
  have hact : ∀ a : Fin (r m), (S x).ofLp (e.symm (a, rest)) = (T fib).ofLp a := fun a ↦ by
    have hmv := congrFun (Matrix.ofLp_toEuclideanCLM
      (Matrix.modeKronOp (Matrix.singleModeEndo (Θ := fun k ↦ Fin (r k)) m M)) x)
      (e.symm (a, rest))
    rw [Matrix.modeKronOp_mulVec, ← Matrix.modeEndo_def] at hmv
    rw [hmv, Matrix.modeEndo_apply, show (T fib).ofLp a = ∑ s : Fin (r m), M a s * fib.ofLp s
      from by simp [T, Matrix.mulVec, dotProduct], show (e.symm (a, rest)) m = a by simp [e]]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [show Function.update (e.symm (a, rest)) m s = e.symm (s, rest) from funext fun k ↦ by
        rcases eq_or_ne k m with rfl | hk <;> simp [e, *]]
  rw [show ∑ a : Fin (r m), ‖(S x).ofLp (e.symm (a, rest))‖ ^ 2 = ‖T fib‖ ^ 2 by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hact a],
    show ∑ a : Fin (r m), ‖x.ofLp (e.symm (a, rest))‖ ^ 2 = ‖fib‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq], ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm fib) 2

private lemma norm_toEuclideanCLM_modeKronOp_le {d : ℕ} {r : Fin d → ℕ}
    (A : (m : Fin d) → Matrix (Fin (r m)) (Fin (r m)) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.modeKronOp A)‖ ≤
      ∏ m : Fin d, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A m)‖ := by
  suffices hS : ∀ s : Finset (Fin d),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.modeKronOp (fun k ↦ if k ∈ s then A k else 1))‖ ≤
        ∏ k ∈ s, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A k)‖ by simpa using hS Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, Matrix.modeKronOp_one, map_one, Finset.prod_empty]
    exact ContinuousLinearMap.norm_id_le
  | @insert m s' hm ih =>
    have hfac : Matrix.modeKronOp (fun k ↦ if k ∈ insert m s' then A k else 1) =
        Matrix.modeKronOp (Matrix.singleModeEndo (Θ := fun k ↦ Fin (r k)) m (A m)) *
          Matrix.modeKronOp (fun k ↦ if k ∈ s' then A k else 1) := by
      rw [Matrix.modeKronOp_mul]; congr 1; ext k i j
      rcases eq_or_ne k m with rfl | hk
      · simp [hm, Matrix.singleModeEndo_same]
      · simp [Finset.mem_insert, hk]
    rw [hfac, map_mul, Finset.prod_insert hm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (norm_toEuclideanCLM_singleModeEndo_le m (A m)) ih (norm_nonneg _) (norm_nonneg _))

private lemma exists_closedBall_norm_eq_opNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (T : E →L[ℝ] E) :
    ∃ u : E, ‖u‖ ≤ 1 ∧ ‖T u‖ = ‖T‖ := by
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (continuous_norm.comp T.continuous).continuousOn
  have hu₀_le : ‖u₀‖ ≤ 1 := by simpa using hu₀_mem
  refine ⟨u₀, hu₀_le, le_antisymm
    ((T.le_opNorm u₀).trans (mul_le_of_le_one_right (norm_nonneg T) hu₀_le))
    (T.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_)⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hTv : ‖T (‖x‖⁻¹ • x)‖ ≤ ‖T u₀‖ := hu₀_max (by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne'])
    rwa [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
      inv_mul_le_iff₀ hx_pos, mul_comm] at hTv

private lemma norm_toEuclideanCLM_modeKronOp {d : ℕ} {r : Fin d → ℕ}
    (A : (m : Fin d) → Matrix (Fin (r m)) (Fin (r m)) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.modeKronOp A)‖ =
      ∏ m : Fin d, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A m)‖ := by
  refine le_antisymm (norm_toEuclideanCLM_modeKronOp_le A) ?_
  choose u hu_le hu_eq using fun m : Fin d ↦
    exists_closedBall_norm_eq_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) (A m))
  let w : EuclideanSpace ℝ (TensorIdx d r) :=
    WithLp.toLp 2 (Matrix.outerProd (fun m ↦ (u m).ofLp))
  have hw_le : ‖w‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg w)).mp (by
    simp only [w, EuclideanSpace.norm_sq_eq, Matrix.outerProd_apply, Real.norm_eq_abs, sq_abs]
    simp_rw [← Finset.prod_pow]; rw [← Fintype.prod_sum (fun m j ↦ ((u m).ofLp j) ^ 2)]
    exact Finset.prod_le_one₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun m _ ↦ by
      simpa [EuclideanSpace.norm_sq_eq] using pow_le_one₀ (norm_nonneg _) (hu_le m) (n := 2))
  let S := Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.modeKronOp A)
  have hSw : S w = WithLp.toLp 2 (Matrix.outerProd (fun m ↦ A m *ᵥ (u m).ofLp)) := by
    ext idx; have hmv := congrFun (Matrix.ofLp_toEuclideanCLM (Matrix.modeKronOp A) w) idx
    rwa [Matrix.modeKronOp_mulVec, Matrix.multilinearContract_outerProd] at hmv
  have hSw_sq : ‖S w‖ ^ 2 = (∏ m : Fin d, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A m)‖) ^ 2 := by
    rw [hSw, EuclideanSpace.norm_sq_eq, ← Finset.prod_pow]
    simp only [Matrix.outerProd_apply, Real.norm_eq_abs, sq_abs]; simp_rw [← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun m j ↦ (A m *ᵥ (u m).ofLp) j ^ 2)]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [← hu_eq m, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [congrFun (Matrix.ofLp_toEuclideanCLM (A m) (u m)) j]; simp [Real.norm_eq_abs, sq_abs]
  exact ((sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).mp hSw_sq) ▸
    (S.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg S) hw_le)

private lemma isQOrthonormal_hoDeimKronBasis {d : ℕ} {n r : Fin d → ℕ}
    {Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ} (hΦ : ∀ m, (Φ m).IsOrthonormalCols) :
    Matrix.IsQOrthonormal (1 : Matrix (TensorIdx d n) (TensorIdx d n) ℝ)
      (hoDeimKronBasis Φ) := by
  rw [Matrix.isQOrthonormal_def, Matrix.mul_one, ← Matrix.isOrthonormalCols_iff,
    hoDeimKronBasis_def]; exact Matrix.IsOrthonormalCols.modeKronOp hΦ

/-- Euclidean operator norm of the multilinear HO-DEIM projector `\mathbb{P}` equals
`hoDeimCoeff Φ p = ∏_{m=1}^d ‖(P_mᵀ Φ_m)⁻¹‖₂` (`KS_JSC.tex` lines 1826–1828, Remark 2). -/
theorem norm_toEuclideanCLM_hoDeimKronProj {d : ℕ} {n r : Fin d → ℕ}
    {Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ}
    {p : (m : Fin d) → Fin (r m) → Fin (n m)}
    (hΦ : ∀ m, (Φ m).IsOrthonormalCols) (hp : ∀ m, Function.Injective (p m))
    (hInv : ∀ m, IsUnit ((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hoDeimKronProj Φ p)‖ = hoDeimCoeff Φ p := by
  rw [← qOpNorm_one_eq_norm_toEuclideanCLM, hoDeimKronProj_def,
    hoDeimKronSelection_eq_deimSelectionMatrix,
    Matrix.qOpNorm_deimProj_eq_qOpNorm_inv (isQOrthonormal_hoDeimKronBasis hΦ)
      (fun _ _ h ↦ funext fun m ↦ hp m (congrFun h m)),
    ← hoDeimKronSelection_eq_deimSelectionMatrix,
    transpose_hoDeimKronSelection_mul_hoDeimKronBasis, inv_modeKronOp_eq hInv,
    qOpNorm_one_eq_norm_toEuclideanCLM, norm_toEuclideanCLM_modeKronOp, hoDeimCoeff_def]

/-- Multilinear Kronecker DEIM oblique interpolation error bound (`KS_JSC.tex` line 1792, citing
Kirsten and Simoncini 2022 Proposition 1): for orthonormal mode bases `Φ m` and injective DEIM
indices `p m` with invertible `P_mᵀ Φ_m` and positive ranks `r m`,
`‖w - \mathbb{P} w‖₂ ≤ hoDeimCoeff Φ p * ‖w - V_F V_Fᵀ w‖₂`. -/
theorem norm_sub_hoDeimKronProj_mulVec_le {d : ℕ} {n r : Fin d → ℕ} [∀ m, NeZero (r m)]
    {Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ}
    {p : (m : Fin d) → Fin (r m) → Fin (n m)}
    (hΦ : ∀ m, (Φ m).IsOrthonormalCols) (hp : ∀ m, Function.Injective (p m))
    (hInv : ∀ m, IsUnit ((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m))
    (w : TensorIdx d n → ℝ) :
    ‖WithLp.toLp 2 (w - hoDeimKronProj Φ p *ᵥ w)‖ ≤
      hoDeimCoeff Φ p *
        ‖WithLp.toLp 2 (w - (hoDeimKronBasis Φ * (hoDeimKronBasis Φ)ᵀ) *ᵥ w)‖ := by
  have : Nonempty (TensorIdx d r) := ⟨fun m ↦ ⟨0, NeZero.pos (r m)⟩⟩
  have hbound := Matrix.qNorm_sub_deimProj_one_le (isQOrthonormal_hoDeimKronBasis hΦ)
    (fun _ _ h ↦ funext fun m ↦ hp m (congrFun h m))
    (hoDeimKronSelection_eq_deimSelectionMatrix p ▸
      isUnit_transpose_hoDeimKronSelection_mul_hoDeimKronBasis hInv) w
  rwa [← hoDeimKronSelection_eq_deimSelectionMatrix, ← hoDeimKronProj_def, qNorm_one_eq_norm_toLp,
    qOpNorm_one_eq_norm_toEuclideanCLM, transpose_hoDeimKronSelection_mul_hoDeimKronBasis,
    inv_modeKronOp_eq hInv, norm_toEuclideanCLM_modeKronOp, ← hoDeimCoeff_def,
    Matrix.qOrthProj_def, Matrix.mul_one, Matrix.sub_mulVec, Matrix.one_mulVec,
    qNorm_one_eq_norm_toLp] at hbound

end KroneckerDeim

/-! ### 3. Step-by-Step Appendix A Proof and Section 6 Proposition 4 -/

section Proposition4

/-- Appendix A constant `γ = L_f ‖V_Yᵀ \mathbb{P}‖_{2→2}` (`KS_JSC.tex` line 1769). -/
noncomputable def semiImplicitErrorGamma {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L_fnl : ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ) : ℝ :=
  L_fnl * ‖(V_Yᵀ * P_deim).toEuclideanLin.toContinuousLinearMap‖

/-- Definitional expansion of `semiImplicitErrorGamma`. -/
theorem semiImplicitErrorGamma_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L_fnl : ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ) :
    semiImplicitErrorGamma L_fnl V_Y P_deim =
      L_fnl * ‖(V_Yᵀ * P_deim).toEuclideanLin.toContinuousLinearMap‖ := by rfl

/-- Appendix A resolvent factor `ζ = (1 - Δt μ₂(\hat{L}))⁻¹` (`KS_JSC.tex` line 1770). -/
noncomputable def semiImplicitErrorZeta {κ : Type*} [Fintype κ] [DecidableEq κ] (dt : ℝ)
    (L_hat : Matrix κ κ ℝ) : ℝ :=
  (1 - dt * Matrix.lpLogNorm 2 L_hat)⁻¹

/-- Definitional expansion of `semiImplicitErrorZeta`. -/
theorem semiImplicitErrorZeta_def {κ : Type*} [Fintype κ] [DecidableEq κ] (dt : ℝ)
    (L_hat : Matrix κ κ ℝ) :
    semiImplicitErrorZeta dt L_hat = (1 - dt * Matrix.lpLogNorm 2 L_hat)⁻¹ := by rfl

/-- Appendix A explicit-step growth factor `η = 1 + Δt γ` (`KS_JSC.tex` line 1770). -/
def semiImplicitErrorEta (dt γ : ℝ) : ℝ := 1 + dt * γ

/-- Definitional expansion of `semiImplicitErrorEta`. -/
theorem semiImplicitErrorEta_def (dt γ : ℝ) :
    semiImplicitErrorEta dt γ = 1 + dt * γ := by rfl

/-- Appendix A geometric amplification sum `q = ∑_{k=0}^{N_t - 1} (ζ η)^{2k}` (`KS_JSC.tex`
line 1779). -/
def semiImplicitErrorQ (N_t : ℕ) (ζ η : ℝ) : ℝ := ∑ k ∈ Finset.range N_t, (ζ * η) ^ (2 * k)

/-- Definitional expansion of `semiImplicitErrorQ`. -/
theorem semiImplicitErrorQ_def (N_t : ℕ) (ζ η : ℝ) :
    semiImplicitErrorQ N_t ζ η = ∑ k ∈ Finset.range N_t, (ζ * η) ^ (2 * k) := by rfl

/-- Appendix A state-projection residual coefficient `α = ‖V_Yᵀ L‖_{2→2} + γ` (`KS_JSC.tex`
line 1799). -/
noncomputable def semiImplicitErrorAlpha {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L_fnl : ℝ) (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ) : ℝ :=
  ‖(V_Yᵀ * L_mat).toEuclideanLin.toContinuousLinearMap‖ +
    semiImplicitErrorGamma L_fnl V_Y P_deim

/-- Definitional expansion of `semiImplicitErrorAlpha`. -/
theorem semiImplicitErrorAlpha_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (L_fnl : ℝ) (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ) :
    semiImplicitErrorAlpha L_fnl L_mat V_Y P_deim =
      ‖(V_Yᵀ * L_mat).toEuclideanLin.toContinuousLinearMap‖ +
        semiImplicitErrorGamma L_fnl V_Y P_deim := by rfl

/-- Appendix A DEIM-residual coefficient `β = c ‖V_Yᵀ‖_{2→2}` (`KS_JSC.tex` line 1799). -/
noncomputable def semiImplicitErrorBeta {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (c : ℝ) (V_Y : Matrix ι κ ℝ) : ℝ :=
  c * ‖(V_Yᵀ).toEuclideanLin.toContinuousLinearMap‖

/-- Definitional expansion of `semiImplicitErrorBeta`. -/
theorem semiImplicitErrorBeta_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (c : ℝ) (V_Y : Matrix ι κ ℝ) :
    semiImplicitErrorBeta c V_Y = c * ‖(V_Yᵀ).toEuclideanLin.toContinuousLinearMap‖ := by rfl

/-- Proposition 4 error constant `C(T) = max(1 + 2 q ζ² T Δt α², 2 q ζ² T Δt β²)` (`KS_JSC.tex`
lines 1042 and 1812). -/
noncomputable def semiImplicitErrorConst {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (dt : ℝ) (N_t : ℕ) (L_fnl c : ℝ) (L_mat : Matrix ι ι ℝ)
    (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ) (T : ℝ) : ℝ :=
  let γ := semiImplicitErrorGamma L_fnl V_Y P_deim
  let ζ := semiImplicitErrorZeta dt (V_Yᵀ * L_mat * V_Y)
  let η := semiImplicitErrorEta dt γ
  let q := semiImplicitErrorQ N_t ζ η
  let α := semiImplicitErrorAlpha L_fnl L_mat V_Y P_deim
  let β := semiImplicitErrorBeta c V_Y
  max (1 + 2 * q * ζ ^ 2 * T * dt * α ^ 2) (2 * q * ζ ^ 2 * T * dt * β ^ 2)

/-- Definitional expansion of `semiImplicitErrorConst`. -/
theorem semiImplicitErrorConst_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (dt : ℝ) (N_t : ℕ) (L_fnl c : ℝ) (L_mat : Matrix ι ι ℝ)
    (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ) (T : ℝ) :
    semiImplicitErrorConst dt N_t L_fnl c L_mat V_Y P_deim T =
      let γ := semiImplicitErrorGamma L_fnl V_Y P_deim
      let ζ := semiImplicitErrorZeta dt (V_Yᵀ * L_mat * V_Y)
      let η := semiImplicitErrorEta dt γ
      let q := semiImplicitErrorQ N_t ζ η
      let α := semiImplicitErrorAlpha L_fnl L_mat V_Y P_deim
      let β := semiImplicitErrorBeta c V_Y
      max (1 + 2 * q * ζ ^ 2 * T * dt * α ^ 2) (2 * q * ζ ^ 2 * T * dt * β ^ 2) := by rfl

/-- Nonnegativity of `semiImplicitErrorQ`. -/
theorem semiImplicitErrorQ_nonneg (N_t : ℕ) (ζ η : ℝ) : 0 ≤ semiImplicitErrorQ N_t ζ η :=
  Finset.sum_nonneg fun k _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k

/-- Nonnegativity of `semiImplicitErrorConst` when `0 ≤ dt` and `0 ≤ T`. -/
theorem semiImplicitErrorConst_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {dt T : ℝ} (hdt : 0 ≤ dt) (hT : 0 ≤ T) (N_t : ℕ) (L_fnl c : ℝ)
    (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ) :
    0 ≤ semiImplicitErrorConst dt N_t L_fnl c L_mat V_Y P_deim T := by
  have hq := semiImplicitErrorQ_nonneg N_t (semiImplicitErrorZeta dt (V_Yᵀ * L_mat * V_Y))
    (semiImplicitErrorEta dt (semiImplicitErrorGamma L_fnl V_Y P_deim))
  rw [semiImplicitErrorConst_def]; exact le_trans (by positivity) (le_max_right _ _)

/-- Appendix A projected consistency residual `\hat{R}_j` (`KS_JSC.tex` lines 1753 and 1782). -/
def semiImplicitResidual {ι κ U_sp : Type*} [Fintype ι] [Fintype κ]
    (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (u : ℕ → U_sp) (t_grid : ℕ → ℝ)
    (y : ℕ → ι → ℝ) (j : ℕ) : κ → ℝ :=
  V_Yᵀ *ᵥ (L_mat *ᵥ y j) + V_Yᵀ *ᵥ f_nl (y (j - 1)) (u (j - 1)) (t_grid (j - 1)) -
    (V_Yᵀ * L_mat * V_Y) *ᵥ (V_Yᵀ *ᵥ y j) -
    (V_Yᵀ * P_deim) *ᵥ f_nl ((V_Y * V_Yᵀ) *ᵥ y (j - 1)) (u (j - 1)) (t_grid (j - 1))

/-- Definitional expansion of `semiImplicitResidual`. -/
theorem semiImplicitResidual_def {ι κ U_sp : Type*} [Fintype ι] [Fintype κ]
    (L_mat : Matrix ι ι ℝ) (V_Y : Matrix ι κ ℝ) (P_deim : Matrix ι ι ℝ)
    (f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)) (u : ℕ → U_sp) (t_grid : ℕ → ℝ)
    (y : ℕ → ι → ℝ) (j : ℕ) :
    semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y j =
      V_Yᵀ *ᵥ (L_mat *ᵥ y j) + V_Yᵀ *ᵥ f_nl (y (j - 1)) (u (j - 1)) (t_grid (j - 1)) -
        (V_Yᵀ * L_mat * V_Y) *ᵥ (V_Yᵀ *ᵥ y j) -
        (V_Yᵀ * P_deim) *ᵥ
          f_nl ((V_Y * V_Yᵀ) *ᵥ y (j - 1)) (u (j - 1)) (t_grid (j - 1)) := by rfl

private lemma sum_norm_sq_eq_dotProduct {m : Type*} [Fintype m] (w : m → ℝ) :
    ∑ i, ‖w i‖ ^ 2 = dotProduct w w := Finset.sum_congr rfl fun i _ ↦ by simp [sq]

/-- Appendix A orthogonal error splitting `y^j - V_Y \hat{y}^j = ρ_j + θ_j` (`KS_JSC.tex`
lines 1735–1744, 1770, and 1808): when `V_Y` has orthonormal columns, `ρ_j` and `θ_j` are
orthogonal in `EuclideanSpace ℝ ι`, `‖y^j - V_Y \hat{y}^j‖₂² = ‖ρ_j‖₂² + ‖θ_j‖₂²`, and
`‖θ_j‖₂ = ‖V_Yᵀ y^j - \hat{y}^j‖₂`. -/
theorem semiImplicit_error_orth_decomp {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {V_Y : Matrix ι κ ℝ} (hVY : V_Y.IsOrthonormalCols) (v : ι → ℝ) (zhat : κ → ℝ) :
    let ρ := v - (V_Y * V_Yᵀ) *ᵥ v
    let θ := (V_Y * V_Yᵀ) *ᵥ v - V_Y *ᵥ zhat
    ⟪WithLp.toLp 2 ρ, WithLp.toLp 2 θ⟫_ℝ = 0 ∧
      ‖WithLp.toLp 2 (v - V_Y *ᵥ zhat)‖ ^ 2 =
        ‖WithLp.toLp 2 ρ‖ ^ 2 + ‖WithLp.toLp 2 θ‖ ^ 2 ∧
      ‖WithLp.toLp 2 θ‖ = ‖WithLp.toLp 2 (V_Yᵀ *ᵥ v - zhat)‖ := by
  intro ρ θ; have hVtV : V_Yᵀ * V_Y = 1 := Matrix.isOrthonormalCols_iff.mp hVY
  have hθ_eq : θ = V_Y *ᵥ (V_Yᵀ *ᵥ v - zhat) := by
    dsimp [θ]; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  have horth : ⟪WithLp.toLp 2 ρ, WithLp.toLp 2 θ⟫_ℝ = 0 := by
    rw [hθ_eq, PiLp.inner_apply]; change dotProduct (V_Y *ᵥ (V_Yᵀ *ᵥ v - zhat)) ρ = 0
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show V_Yᵀ *ᵥ ρ = 0 by dsimp [ρ]; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, hVtV, Matrix.one_mul, sub_self], zero_dotProduct]
  have hpyth : ‖WithLp.toLp 2 (v - V_Y *ᵥ zhat)‖ ^ 2 =
      ‖WithLp.toLp 2 ρ‖ ^ 2 + ‖WithLp.toLp 2 θ‖ ^ 2 := by
    rw [show WithLp.toLp 2 (v - V_Y *ᵥ zhat) = WithLp.toLp 2 ρ + WithLp.toLp 2 θ from by
      ext i; simp [ρ, θ], norm_add_sq_real, horth, mul_zero, add_zero]
  refine ⟨horth, hpyth, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [hθ_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_norm_sq_eq_dotProduct,
    sum_norm_sq_eq_dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec]

private lemma norm_toEuclideanLin_mulVec_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix κ ι ℝ) (x : ι → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ x)‖ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖WithLp.toLp 2 x‖ := by
  rw [show WithLp.toLp 2 (M *ᵥ x) = M.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 x)
    from by ext i; simp [Matrix.toLpLin_apply]]
  exact M.toEuclideanLin.toContinuousLinearMap.le_opNorm _

private lemma semiImplicit_logNorm_step_le_at {ι κ U_sp : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {h_step L_fnl : ℝ} {L_mat : Matrix ι ι ℝ}
    {V_Y : Matrix ι κ ℝ} {P_deim : Matrix ι ι ℝ} {f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)}
    {u : ℕ → U_sp} {t_grid : ℕ → ℝ} {y : ℕ → ι → ℝ} {yhat : ℕ → κ → ℝ}
    (hVY : V_Y.IsOrthonormalCols) (hh_nn : 0 ≤ h_step) {j : ℕ}
    (hy_j : y j - y (j - 1) =
      h_step • (L_mat *ᵥ y j + f_nl (y (j - 1)) (u (j - 1)) (t_grid (j - 1))))
    (hyhat_j : yhat j - yhat (j - 1) =
      h_step • ((V_Yᵀ * L_mat * V_Y) *ᵥ yhat j +
        (V_Yᵀ * P_deim) *ᵥ f_nl (V_Y *ᵥ yhat (j - 1)) (u (j - 1)) (t_grid (j - 1))))
    (hf_lip_j : ∀ z₁ z₂ : ι → ℝ,
      ‖WithLp.toLp 2 (f_nl z₁ (u (j - 1)) (t_grid (j - 1)) -
        f_nl z₂ (u (j - 1)) (t_grid (j - 1)))‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖) :
    let θhat_curr := WithLp.toLp 2 (V_Yᵀ *ᵥ y j - yhat j)
    let θhat_prev := WithLp.toLp 2 (V_Yᵀ *ᵥ y (j - 1) - yhat (j - 1))
    let Rhat_j := WithLp.toLp 2 (semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y j)
    (1 - h_step * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y)) * ‖θhat_curr‖ ≤
      semiImplicitErrorEta h_step (semiImplicitErrorGamma L_fnl V_Y P_deim) * ‖θhat_prev‖ +
        h_step * ‖Rhat_j‖ := by
  intro θhat_curr θhat_prev Rhat_j
  let L_hat := V_Yᵀ * L_mat * V_Y
  let γ := semiImplicitErrorGamma L_fnl V_Y P_deim
  have hθ_prev :
      ‖WithLp.toLp 2 ((V_Y * V_Yᵀ) *ᵥ y (j - 1) - V_Y *ᵥ yhat (j - 1))‖ = ‖θhat_prev‖ :=
    (semiImplicit_error_orth_decomp hVY (y (j - 1)) (yhat (j - 1))).2.2
  rcases eq_or_ne θhat_curr 0 with hcurr0 | hcurr_ne
  · rw [hcurr0, norm_zero, mul_zero]
    rcases eq_or_ne θhat_prev 0 with hprev0 | hprev_ne
    · rw [hprev0, norm_zero, mul_zero, zero_add]; exact mul_nonneg hh_nn (norm_nonneg Rhat_j)
    · have hL_nn : 0 ≤ L_fnl := nonneg_of_mul_nonneg_left
        ((norm_nonneg _).trans (hf_lip_j ((V_Y * V_Yᵀ) *ᵥ y (j - 1)) (V_Y *ᵥ yhat (j - 1))))
        (hθ_prev ▸ norm_pos_iff.mpr hprev_ne)
      have hγ_nn : 0 ≤ γ := by dsimp [γ]; rw [semiImplicitErrorGamma_def]; positivity
      rw [semiImplicitErrorEta_def]; positivity
  · have hcurr_pos : 0 < ‖θhat_curr‖ := norm_pos_iff.mpr hcurr_ne
    let df_vec := f_nl ((V_Y * V_Yᵀ) *ᵥ y (j - 1)) (u (j - 1)) (t_grid (j - 1)) -
      f_nl (V_Y *ᵥ yhat (j - 1)) (u (j - 1)) (t_grid (j - 1))
    let df_lp : EuclideanSpace ℝ κ := WithLp.toLp 2 ((V_Yᵀ * P_deim) *ᵥ df_vec)
    let T_hat := Matrix.toEuclideanCLM (𝕜 := ℝ) L_hat
    have hdiff_lp : θhat_curr - θhat_prev = h_step • (T_hat θhat_curr + df_lp + Rhat_j) := by
      have hVy := congrArg (V_Yᵀ *ᵥ ·) hy_j
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_add] at hVy
      ext i; have hi := congrFun (congrArg₂ (· - ·) hVy hyhat_j) i
      dsimp [θhat_curr, θhat_prev, T_hat, df_lp, Rhat_j, L_hat, df_vec]
      rw [semiImplicitResidual_def, Matrix.mulVec_sub, Matrix.mulVec_sub]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
    have hdf_norm : ‖df_lp‖ ≤ γ * ‖θhat_prev‖ := by
      have hlip := hf_lip_j ((V_Y * V_Yᵀ) *ᵥ y (j - 1)) (V_Y *ᵥ yhat (j - 1))
      rw [hθ_prev] at hlip; dsimp [γ]; rw [semiImplicitErrorGamma_def]
      exact ((norm_toEuclideanLin_mulVec_le (V_Yᵀ * P_deim) df_vec).trans
        (mul_le_mul_of_nonneg_left hlip (norm_nonneg _))).trans_eq (by ring)
    have h1 : ‖θhat_curr‖ * (‖θhat_curr‖ - ‖θhat_prev‖) ≤
        ⟪θhat_curr, h_step • (T_hat θhat_curr + df_lp + Rhat_j)⟫_ℝ := by
      rw [← hdiff_lp, inner_sub_right, real_inner_self_eq_norm_sq]
      nlinarith [real_inner_le_norm θhat_curr θhat_prev]
    rw [real_inner_smul_right, inner_add_right, inner_add_right] at h1
    have h2 := logNorm_toEuclideanCLM_eq_lpLogNorm L_hat ▸
      T_hat.inner_le_logNorm_mul_norm_sq θhat_curr
    exact le_of_mul_le_mul_left (by
      rw [semiImplicitErrorEta_def]
      nlinarith [(real_inner_le_norm θhat_curr df_lp).trans
        (mul_le_mul_of_nonneg_left hdf_norm hcurr_pos.le),
        real_inner_le_norm θhat_curr Rhat_j]) hcurr_pos

/-- Appendix A logarithmic-norm one-step error inequality (`KS_JSC.tex` lines 1755–1769):
`(1 - Δt μ₂(\hat{L})) ‖\hat{θ}_j‖₂ ≤ (1 + Δt γ) ‖\hat{θ}_{j-1}‖₂ + Δt ‖\hat{R}_j‖₂`. -/
theorem semiImplicit_logNorm_step_le {ι κ U_sp : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {dt L_fnl : ℝ} {L_mat : Matrix ι ι ℝ} {V_Y : Matrix ι κ ℝ}
    {P_deim : Matrix ι ι ℝ} {f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)} {u : ℕ → U_sp}
    {t_grid : ℕ → ℝ} {N_t : ℕ} {y : ℕ → ι → ℝ} {yhat : ℕ → κ → ℝ}
    (hVY : V_Y.IsOrthonormalCols) (hdt : 0 ≤ dt)
    (hy : IsSemiImplicitFullSeq dt L_mat f_nl u t_grid N_t y)
    (hyhat : IsSemiImplicitRedSeq dt L_mat V_Y P_deim f_nl u t_grid N_t yhat)
    (hf_lip : ∀ k < N_t, ∀ z₁ z₂ : ι → ℝ,
      ‖WithLp.toLp 2 (f_nl z₁ (u k) (t_grid k) - f_nl z₂ (u k) (t_grid k))‖ ≤
        L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 N_t) :
    let θhat_curr := WithLp.toLp 2 (V_Yᵀ *ᵥ y j - yhat j)
    let θhat_prev := WithLp.toLp 2 (V_Yᵀ *ᵥ y (j - 1) - yhat (j - 1))
    let Rhat_j := WithLp.toLp 2 (semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y j)
    (1 - dt * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y)) * ‖θhat_curr‖ ≤
      semiImplicitErrorEta dt (semiImplicitErrorGamma L_fnl V_Y P_deim) * ‖θhat_prev‖ +
        dt * ‖Rhat_j‖ :=
  semiImplicit_logNorm_step_le_at hVY hdt ((isSemiImplicitFullSeq_iff.mp hy) j hj)
    ((isSemiImplicitRedSeq_iff.mp hyhat) j hj)
    (hf_lip (j - 1) (by have := Finset.mem_Icc.mp hj; omega))

private lemma sum_Icc_sub_one_eq_range (j : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 j, f (k - 1) = ∑ m ∈ Finset.range j, f m :=
  Finset.sum_bij (fun k _ ↦ k - 1)
    (fun _ hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun _ h₁ _ h₂ _ ↦ by have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
    (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hm⟩, by simp⟩)
    fun _ _ ↦ rfl

private lemma sum_Icc_one_sub_eq_range (j : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 j, f (j - k) = ∑ m ∈ Finset.range j, f m :=
  Finset.sum_bij (fun k _ ↦ j - k)
    (fun _ hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun _ h₁ _ h₂ _ ↦ by have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
    (fun m hm ↦ ⟨j - m, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hm; omega, by omega⟩,
      by have := Finset.mem_range.mp hm; omega⟩) fun _ _ ↦ rfl

/-- Appendix A discrete Gronwall unrolling (`KS_JSC.tex` lines 1771–1773): if
`a_m ≤ (ζ η) a_{m-1} + Δt ζ r_m` for `1 ≤ m ≤ N_t` and `0 ≤ ζ η`, then for every `j ≤ N_t`,
`a_j ≤ (ζ η)^j a_0 + Δt ζ ∑_{k=1}^j (ζ η)^{j-k} r_k`. -/
theorem semiImplicit_discrete_gronwall {N_t : ℕ} {dt ζ η : ℝ} {a r : ℕ → ℝ}
    (hζη : 0 ≤ ζ * η)
    (hstep : ∀ m ∈ Finset.Icc 1 N_t, a m ≤ (ζ * η) * a (m - 1) + dt * ζ * r m)
    {j : ℕ} (hj : j ≤ N_t) :
    a j ≤ (ζ * η) ^ j * a 0 + dt * ζ * ∑ k ∈ Finset.Icc 1 j, (ζ * η) ^ (j - k) * r k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := (hstep (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hj⟩)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) hζη) le_rfl)
    have hsum : (ζ * η) * (dt * ζ * ∑ k ∈ Finset.Icc 1 j, (ζ * η) ^ (j - k) * r k) =
        dt * ζ * ∑ k ∈ Finset.Icc 1 j, (ζ * η) ^ (j + 1 - k) * r k := by
      rw [← mul_assoc, mul_comm (ζ * η) (dt * ζ), mul_assoc, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k hk ↦ by
        have := (Finset.mem_Icc.mp hk).2
        rw [show j + 1 - k = j - k + 1 by omega, pow_succ']; ring)
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 j), Nat.sub_self, pow_zero, one_mul]
    rw [mul_add, ← mul_assoc, ← pow_succ', hsum] at h1; linarith

/-- Appendix A Cauchy-Schwarz bound (`KS_JSC.tex` lines 1775–1779 and 1804): when `a_0 = 0`,
`0 ≤ a_j`, `0 ≤ ζ η`, and `j ≤ N_t`,
`a_j ^ 2 ≤ (dt * ζ) ^ 2 * semiImplicitErrorQ N_t ζ η * ∑_{k=1}^j r_k ^ 2`. -/
theorem semiImplicit_gronwall_sq_le {N_t : ℕ} {dt ζ η : ℝ} {a r : ℕ → ℝ}
    (ha_nn : ∀ j ≤ N_t, 0 ≤ a j) (ha0 : a 0 = 0) (hζη : 0 ≤ ζ * η)
    (hstep : ∀ m ∈ Finset.Icc 1 N_t, a m ≤ (ζ * η) * a (m - 1) + dt * ζ * r m)
    {j : ℕ} (hj : j ≤ N_t) :
    a j ^ 2 ≤
      (dt * ζ) ^ 2 * semiImplicitErrorQ N_t ζ η * ∑ k ∈ Finset.Icc 1 j, r k ^ 2 := by
  have hgron := semiImplicit_discrete_gronwall hζη hstep hj
  rw [ha0, mul_zero, zero_add] at hgron
  have hsq : a j ^ 2 ≤ (dt * ζ) ^ 2 * (∑ k ∈ Finset.Icc 1 j, (ζ * η) ^ (j - k) * r k) ^ 2 :=
    (pow_le_pow_left₀ (ha_nn j hj) hgron 2).trans_eq (mul_pow _ _ 2)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 j) (fun k ↦ (ζ * η) ^ (j - k)) r
  have hsum_q : ∑ k ∈ Finset.Icc 1 j, ((ζ * η) ^ (j - k)) ^ 2 ≤ semiImplicitErrorQ N_t ζ η := by
    rw [sum_Icc_one_sub_eq_range j (fun m ↦ ((ζ * η) ^ m) ^ 2), semiImplicitErrorQ_def,
      Finset.sum_congr rfl fun m _ ↦ by rw [← pow_mul, mul_comm m 2]]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
      fun m _ _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
  exact (hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))).trans
    (by rw [mul_assoc ((dt * ζ) ^ 2)]; gcongr)

/-- Monotonicity of `semiImplicitErrorQ` in the step horizon `N_t`. -/
theorem semiImplicitErrorQ_mono {M N_t : ℕ} (hMN : M ≤ N_t) (ζ η : ℝ) :
    semiImplicitErrorQ M ζ η ≤ semiImplicitErrorQ N_t ζ η := by
  rw [semiImplicitErrorQ_def, semiImplicitErrorQ_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
    fun m _ _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m

/-- Resolvent step-size monotonicity: for `0 ≤ h₀ ≤ dt` and `dt * μ₂(A) < 1`, we have
`h₀ * μ₂(A) < 1` and `(1 - h₀ * μ₂(A))⁻¹ ≤ max 1 (semiImplicitErrorZeta dt A)`. -/
theorem mul_lpLogNorm_lt_one_of_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} {h₀ dt : ℝ} (hh₀_nn : 0 ≤ h₀) (hh₀_le : h₀ ≤ dt)
    (hmu : dt * Matrix.lpLogNorm 2 A < 1) :
    h₀ * Matrix.lpLogNorm 2 A < 1 ∧
      (1 - h₀ * Matrix.lpLogNorm 2 A)⁻¹ ≤ max 1 (semiImplicitErrorZeta dt A) := by
  rw [semiImplicitErrorZeta_def]
  rcases le_total 0 (Matrix.lpLogNorm 2 A) with hμ_nn | hμ_np
  · exact ⟨(mul_le_mul_of_nonneg_right hh₀_le hμ_nn).trans_lt hmu,
      (by gcongr : (1 - h₀ * Matrix.lpLogNorm 2 A)⁻¹ ≤
        (1 - dt * Matrix.lpLogNorm 2 A)⁻¹).trans (le_max_right _ _)⟩
  · have hmul_np : h₀ * Matrix.lpLogNorm 2 A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh₀_nn hμ_np
    exact ⟨by linarith, (inv_le_one_of_one_le₀ (by linarith)).trans (le_max_left _ _)⟩

/-- Exact single-step projected residual bound (`KS_JSC.tex` lines 1782–1799):
`‖\hat{R}_k‖₂ ≤ ‖V_Yᵀ L‖_{2→2} ‖ρ_k‖₂ + γ ‖ρ_{k-1}‖₂ + β ‖w_{k-1}‖₂`. -/
theorem semiImplicitResidual_norm_le {ι κ ρ U_sp : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype ρ] {L_fnl c : ℝ} {L_mat : Matrix ι ι ℝ} {V_Y : Matrix ι κ ℝ}
    {P_deim : Matrix ι ι ℝ} {V_F : Matrix ι ρ ℝ} {f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)}
    {u : ℕ → U_sp} {t_grid : ℕ → ℝ} {y : ℕ → ι → ℝ} {k : ℕ}
    (hf_lip : ∀ z₁ z₂ : ι → ℝ,
      ‖WithLp.toLp 2 (f_nl z₁ (u (k - 1)) (t_grid (k - 1)) -
        f_nl z₂ (u (k - 1)) (t_grid (k - 1)))‖ ≤ L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hp_deim :
      ‖WithLp.toLp 2 (f_nl (y (k - 1)) (u (k - 1)) (t_grid (k - 1)) -
        P_deim *ᵥ f_nl (y (k - 1)) (u (k - 1)) (t_grid (k - 1)))‖ ≤
        c * ‖WithLp.toLp 2 (f_nl (y (k - 1)) (u (k - 1)) (t_grid (k - 1)) -
          (V_F * V_Fᵀ) *ᵥ f_nl (y (k - 1)) (u (k - 1)) (t_grid (k - 1)))‖) :
    let ρ_k := WithLp.toLp 2 (y k - (V_Y * V_Yᵀ) *ᵥ y k)
    let ρ_prev := WithLp.toLp 2 (y (k - 1) - (V_Y * V_Yᵀ) *ᵥ y (k - 1))
    let w_prev := WithLp.toLp 2 (f_nl (y (k - 1)) (u (k - 1)) (t_grid (k - 1)) -
      (V_F * V_Fᵀ) *ᵥ f_nl (y (k - 1)) (u (k - 1)) (t_grid (k - 1)))
    ‖WithLp.toLp 2 (semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y k)‖ ≤
      ‖(V_Yᵀ * L_mat).toEuclideanLin.toContinuousLinearMap‖ * ‖ρ_k‖ +
        semiImplicitErrorGamma L_fnl V_Y P_deim * ‖ρ_prev‖ +
        semiImplicitErrorBeta c V_Y * ‖w_prev‖ := by
  intro ρ_k ρ_prev w_prev
  let fk := f_nl (y (k - 1)) (u (k - 1)) (t_grid (k - 1))
  let fkV := f_nl ((V_Y * V_Yᵀ) *ᵥ y (k - 1)) (u (k - 1)) (t_grid (k - 1))
  let t1 := WithLp.toLp 2 ((V_Yᵀ * L_mat) *ᵥ (y k - (V_Y * V_Yᵀ) *ᵥ y k))
  let t2 := WithLp.toLp 2 ((V_Yᵀ * P_deim) *ᵥ (fk - fkV))
  let t3 := WithLp.toLp 2 (V_Yᵀ *ᵥ (fk - P_deim *ᵥ fk))
  have hsplit : WithLp.toLp 2 (semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y k) =
      t1 + t2 + t3 := by
    ext i; simp only [semiImplicitResidual_def, PiLp.add_apply, t1, t2, t3, fk, fkV,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.sub_apply, Pi.add_apply]; ring
  have ht1 : ‖t1‖ ≤ ‖(V_Yᵀ * L_mat).toEuclideanLin.toContinuousLinearMap‖ * ‖ρ_k‖ :=
    norm_toEuclideanLin_mulVec_le (V_Yᵀ * L_mat) _
  have ht2 : ‖t2‖ ≤ semiImplicitErrorGamma L_fnl V_Y P_deim * ‖ρ_prev‖ := by
    rw [semiImplicitErrorGamma_def]
    exact ((norm_toEuclideanLin_mulVec_le (V_Yᵀ * P_deim) (fk - fkV)).trans
      (mul_le_mul_of_nonneg_left (hf_lip _ _) (norm_nonneg _))).trans_eq (by ring)
  have ht3 : ‖t3‖ ≤ semiImplicitErrorBeta c V_Y * ‖w_prev‖ := by
    rw [semiImplicitErrorBeta_def]
    exact ((norm_toEuclideanLin_mulVec_le V_Yᵀ (fk - P_deim *ᵥ fk)).trans
      (mul_le_mul_of_nonneg_left hp_deim (norm_nonneg _))).trans_eq (by ring)
  rw [hsplit]; linarith [norm_add_le (t1 + t2) t3, norm_add_le t1 t2]

/-- Counterexample to `KS_JSC.tex` line 1797: dropping the lagged projection term `γ ‖ρ_{k-1}‖₂`
in the single-step residual estimate fails at `k = 1` even when all hypotheses of Proposition 4
hold (`ρ_1 = 0`, `w_0 = 0`, `ρ_0 ≠ 0`, `Rhat_1 ≠ 0`). -/
theorem semiImplicitResidual_missing_lag_counterexample :
    let L_mat : Matrix (Fin 2) (Fin 2) ℝ := 0
    let V_Y : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let V_F : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (3 / 5 : ℝ) else -(4 / 5)
    let p : Fin 1 → Fin 2 := fun _ ↦ 0
    let P_deim : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.deimProj V_F (Matrix.deimSelectionMatrix p)
    let f_nl : (Fin 2 → ℝ) → Unit → ℝ → (Fin 2 → ℝ) := fun z _ _ ↦ ![(3 / 4) * z 1, -z 1]
    let u : ℕ → Unit := fun _ ↦ ()
    let t_grid : ℕ → ℝ := fun _ ↦ 0
    let y : ℕ → Fin 2 → ℝ := fun k ↦ if k = 0 then ![0, 4] else ![3, 0]
    let yhat : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    let ρ := fun k ↦ WithLp.toLp 2 (y k - (V_Y * V_Yᵀ) *ᵥ y k)
    let w := fun k ↦ WithLp.toLp 2 (f_nl (y k) (u k) (t_grid k) -
      (V_F * V_Fᵀ) *ᵥ f_nl (y k) (u k) (t_grid k))
    let c := ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (((Matrix.deimSelectionMatrix p)ᵀ * V_F)⁻¹)‖
    V_Y.IsOrthonormalCols ∧ V_F.IsOrthonormalCols ∧ Function.Injective p ∧
      IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * V_F) ∧
      1 * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) < 1 ∧
      IsSemiImplicitFullSeq 1 L_mat f_nl u t_grid 1 y ∧
      IsSemiImplicitRedSeq 1 L_mat V_Y P_deim f_nl u t_grid 1 yhat ∧
      yhat 0 = V_Yᵀ *ᵥ y 0 ∧
      (∀ z₁ z₂ : Fin 2 → ℝ,
        ‖WithLp.toLp 2 (f_nl z₁ (u 0) (t_grid 0) - f_nl z₂ (u 0) (t_grid 0))‖ ≤
          (5 / 4 : ℝ) * ‖WithLp.toLp 2 (z₁ - z₂)‖) ∧
      ‖WithLp.toLp 2 (f_nl (y 0) (u 0) (t_grid 0) - P_deim *ᵥ f_nl (y 0) (u 0) (t_grid 0))‖ ≤
        c * ‖w 0‖ ∧
      ρ 1 = 0 ∧ w 0 = 0 ∧ ρ 0 ≠ 0 ∧
      semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y 1 ≠ 0 ∧
      semiImplicitErrorAlpha (5 / 4) L_mat V_Y P_deim * ‖ρ 1‖ +
        semiImplicitErrorBeta c V_Y * ‖w 0‖ <
        ‖WithLp.toLp 2 (semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y 1)‖ := by
  intro L_mat V_Y V_F p P_deim f_nl u t_grid y yhat ρ w c
  have hp : Function.Injective p := Function.injective_of_subsingleton p
  have hInv : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * V_F) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [Matrix.mul_apply, p, V_F]
  have hf0_range : f_nl (y 0) (u 0) (t_grid 0) = V_F *ᵥ (fun _ ↦ (5 : ℝ)) := by
    ext i; fin_cases i <;> simp [f_nl, y, u, t_grid, V_F, Matrix.mulVec, dotProduct]
  have hPf0 : P_deim *ᵥ f_nl (y 0) (u 0) (t_grid 0) = f_nl (y 0) (u 0) (t_grid 0) :=
    hf0_range ▸ Matrix.deimProj_mulVec_of_mem_range hInv _
  have hVy0 : f_nl ((V_Y * V_Yᵀ) *ᵥ y 0) (u 0) (t_grid 0) = 0 := by
    ext i; fin_cases i <;>
      simp [f_nl, V_Y, y, u, t_grid, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hρ1 : ρ 1 = 0 := by
    ext i; fin_cases i <;> simp [ρ, V_Y, y, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hw0 : w 0 = 0 := by
    ext i; fin_cases i <;>
      · simp [w, V_F, f_nl, y, u, t_grid, Matrix.mulVec, dotProduct, Matrix.mul_apply]; norm_num
  have hR1 : semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y 1 = ![3] := by
    rw [semiImplicitResidual_def]
    simp only [Nat.sub_self]
    rw [hVy0]
    ext i; fin_cases i
    simp [L_mat, V_Y, f_nl, y, u, t_grid, Matrix.vecHead, Matrix.vecTail]
  refine ⟨?_, ?_, hp, hInv, ?_, ?_, ?_, ?_, ?_, ?_, hρ1, hw0, ?_, ?_, ?_⟩
  · rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [V_Y, Matrix.mul_apply]
  · rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [V_F, Matrix.mul_apply]; norm_num
  · rw [show V_Yᵀ * L_mat * V_Y = 0 by simp [L_mat], Matrix.lpLogNorm_zero]; norm_num
  · rw [isSemiImplicitFullSeq_iff]; intro j hj
    obtain rfl : j = 1 := by have := Finset.mem_Icc.mp hj; omega
    ext i; fin_cases i <;> simp [L_mat, f_nl, y, u, t_grid]
  · rw [isSemiImplicitRedSeq_iff]; intro j hj
    obtain rfl : j = 1 := by have := Finset.mem_Icc.mp hj; omega
    have hVyh0 : f_nl (V_Y *ᵥ yhat 0) (u 0) (t_grid 0) = 0 := by
      ext i; fin_cases i <;> simp [f_nl, yhat]
    simp only [Nat.sub_self]
    rw [hVyh0]
    ext i; fin_cases i; simp [L_mat, V_Y, yhat]
  · ext i; fin_cases i; simp [V_Y, y, yhat, Matrix.mulVec, dotProduct]
  · intro z₁ z₂
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp ?_
    simp only [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Pi.sub_apply, f_nl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z₁ 0 - z₂ 0)]
  · rw [hPf0, sub_self, show (WithLp.toLp 2 (0 : Fin 2 → ℝ)) = 0 from rfl, norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · intro h0; simpa [ρ, V_Y, y, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
  · intro h0; have := congrFun h0 0; rw [hR1] at this; norm_num at this
  · rw [hρ1, hw0, norm_zero, mul_zero, mul_zero, add_zero,
      show ‖WithLp.toLp 2 (semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y 1)‖ = 3 by
        rw [hR1, EuclideanSpace.norm_eq]; simp]; norm_num

/-- Summed residual squared bound (`KS_JSC.tex` line 1804): despite the missing `ρ_{k-1}` lag in
line 1797, summing `‖\hat{R}_k‖₂²` for `1 ≤ k ≤ j ≤ N_t` gives
`∑_{k=1}^j ‖\hat{R}_k‖₂² ≤ 2 α² \mathcal{E}_y + 2 β² \mathcal{E}_f`. -/
theorem sum_sq_semiImplicitResidual_le {ι κ ρ U_sp : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype ρ] {L_fnl c : ℝ} (hL_nn : 0 ≤ L_fnl)
    {L_mat : Matrix ι ι ℝ} {V_Y : Matrix ι κ ℝ} {P_deim : Matrix ι ι ℝ} {V_F : Matrix ι ρ ℝ}
    {f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)} {u : ℕ → U_sp} {t_grid : ℕ → ℝ} {N_t : ℕ}
    {y : ℕ → ι → ℝ}
    (hf_lip : ∀ k < N_t, ∀ z₁ z₂ : ι → ℝ,
      ‖WithLp.toLp 2 (f_nl z₁ (u k) (t_grid k) - f_nl z₂ (u k) (t_grid k))‖ ≤
        L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hp_deim : ∀ k < N_t,
      ‖WithLp.toLp 2 (f_nl (y k) (u k) (t_grid k) - P_deim *ᵥ f_nl (y k) (u k) (t_grid k))‖ ≤
        c * ‖WithLp.toLp 2 (f_nl (y k) (u k) (t_grid k) -
          (V_F * V_Fᵀ) *ᵥ f_nl (y k) (u k) (t_grid k))‖)
    {j : ℕ} (hj : j ≤ N_t) :
    ∑ k ∈ Finset.Icc 1 j,
        ‖WithLp.toLp 2 (semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y k)‖ ^ 2 ≤
      2 * (semiImplicitErrorAlpha L_fnl L_mat V_Y P_deim) ^ 2 * podProjErrorSq V_Y N_t y +
        2 * (semiImplicitErrorBeta c V_Y) ^ 2 * deimBasisErrorSq V_F f_nl u t_grid N_t y := by
  let A := ‖(V_Yᵀ * L_mat).toEuclideanLin.toContinuousLinearMap‖
  let γ := semiImplicitErrorGamma L_fnl V_Y P_deim
  let α := semiImplicitErrorAlpha L_fnl L_mat V_Y P_deim
  let β := semiImplicitErrorBeta c V_Y
  let ρ_vec : ℕ → EuclideanSpace ℝ ι := fun m ↦ WithLp.toLp 2 (y m - (V_Y * V_Yᵀ) *ᵥ y m)
  let w_vec : ℕ → EuclideanSpace ℝ ι := fun m ↦ WithLp.toLp 2
    (f_nl (y m) (u m) (t_grid m) - (V_F * V_Fᵀ) *ᵥ f_nl (y m) (u m) (t_grid m))
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; rw [semiImplicitErrorGamma_def]; positivity
  have hα_eq : α = A + γ := semiImplicitErrorAlpha_def L_fnl L_mat V_Y P_deim
  have hpt : ∀ k ∈ Finset.Icc 1 j,
      ‖WithLp.toLp 2 (semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y k)‖ ^ 2 ≤
        2 * α * (A * ‖ρ_vec k‖ ^ 2 + γ * ‖ρ_vec (k - 1)‖ ^ 2) +
          2 * β ^ 2 * ‖w_vec (k - 1)‖ ^ 2 := by
    intro k hk
    have hk_lt : k - 1 < N_t := by have := Finset.mem_Icc.mp hk; omega
    have hR : ‖WithLp.toLp 2 (semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y k)‖ ≤
        A * ‖ρ_vec k‖ + γ * ‖ρ_vec (k - 1)‖ + β * ‖w_vec (k - 1)‖ :=
      semiImplicitResidual_norm_le (V_F := V_F) (hf_lip (k - 1) hk_lt) (hp_deim (k - 1) hk_lt)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hR 2
    have hid : α * (A * ‖ρ_vec k‖ ^ 2 + γ * ‖ρ_vec (k - 1)‖ ^ 2) -
        (A * ‖ρ_vec k‖ + γ * ‖ρ_vec (k - 1)‖) ^ 2 =
        A * γ * (‖ρ_vec k‖ - ‖ρ_vec (k - 1)‖) ^ 2 := by rw [hα_eq]; ring
    nlinarith [sq_nonneg ((A * ‖ρ_vec k‖ + γ * ‖ρ_vec (k - 1)‖) - β * ‖w_vec (k - 1)‖),
      show 0 ≤ A * γ * (‖ρ_vec k‖ - ‖ρ_vec (k - 1)‖) ^ 2 by positivity]
  have hsum_ρ_curr : ∑ k ∈ Finset.Icc 1 j, ‖ρ_vec k‖ ^ 2 ≤ podProjErrorSq V_Y N_t y :=
    podProjErrorSq_def V_Y N_t y ▸ Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      fun _ _ _ ↦ sq_nonneg _
  have hsum_ρ_prev : ∑ k ∈ Finset.Icc 1 j, ‖ρ_vec (k - 1)‖ ^ 2 ≤ podProjErrorSq V_Y N_t y :=
    sum_Icc_sub_one_eq_range j (fun m ↦ ‖ρ_vec m‖ ^ 2) ▸ podProjErrorSq_def V_Y N_t y ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ sq_nonneg _
  have hsum_w :
      ∑ k ∈ Finset.Icc 1 j, ‖w_vec (k - 1)‖ ^ 2 ≤ deimBasisErrorSq V_F f_nl u t_grid N_t y :=
    sum_Icc_sub_one_eq_range j (fun m ↦ ‖w_vec m‖ ^ 2) ▸
      deimBasisErrorSq_def V_F f_nl u t_grid N_t y ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun _ _ _ ↦ sq_nonneg _
  calc ∑ k ∈ Finset.Icc 1 j,
        ‖WithLp.toLp 2 (semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y k)‖ ^ 2
      ≤ ∑ k ∈ Finset.Icc 1 j, (2 * α * (A * ‖ρ_vec k‖ ^ 2 + γ * ‖ρ_vec (k - 1)‖ ^ 2) +
          2 * β ^ 2 * ‖w_vec (k - 1)‖ ^ 2) := Finset.sum_le_sum hpt
    _ = 2 * α * (A * ∑ k ∈ Finset.Icc 1 j, ‖ρ_vec k‖ ^ 2 +
          γ * ∑ k ∈ Finset.Icc 1 j, ‖ρ_vec (k - 1)‖ ^ 2) +
          2 * β ^ 2 * ∑ k ∈ Finset.Icc 1 j, ‖w_vec (k - 1)‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    _ ≤ 2 * α * (A * podProjErrorSq V_Y N_t y + γ * podProjErrorSq V_Y N_t y) +
          2 * β ^ 2 * deimBasisErrorSq V_F f_nl u t_grid N_t y := by
        have hα_nn : 0 ≤ α := add_nonneg (norm_nonneg _) hγ_nn; gcongr
    _ = 2 * α ^ 2 * podProjErrorSq V_Y N_t y +
          2 * β ^ 2 * deimBasisErrorSq V_F f_nl u t_grid N_t y := by rw [hα_eq]; ring

private lemma semiImplicit_error_sq_sum_of_gronwall_step {ι κ ρ U_sp : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ρ] {dt L_fnl c T ζ_eff : ℝ}
    {L_mat : Matrix ι ι ℝ} {V_Y : Matrix ι κ ℝ} {P_deim : Matrix ι ι ℝ} {V_F : Matrix ι ρ ℝ}
    {f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)} {u : ℕ → U_sp} {t_grid : ℕ → ℝ} {M : ℕ}
    {y : ℕ → ι → ℝ} {yhat : ℕ → κ → ℝ}
    (hVY : V_Y.IsOrthonormalCols) (hdt : 0 ≤ dt) (hMT : (M : ℝ) * dt ≤ T)
    (hζ_nn : 0 ≤ ζ_eff) (hy0 : yhat 0 = V_Yᵀ *ᵥ y 0) (hL_nn : 0 ≤ L_fnl)
    (hf_lip : ∀ k < M, ∀ z₁ z₂ : ι → ℝ,
      ‖WithLp.toLp 2 (f_nl z₁ (u k) (t_grid k) - f_nl z₂ (u k) (t_grid k))‖ ≤
        L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hp_deim : ∀ k < M,
      ‖WithLp.toLp 2 (f_nl (y k) (u k) (t_grid k) - P_deim *ᵥ f_nl (y k) (u k) (t_grid k))‖ ≤
        c * ‖WithLp.toLp 2 (f_nl (y k) (u k) (t_grid k) -
          (V_F * V_Fᵀ) *ᵥ f_nl (y k) (u k) (t_grid k))‖)
    (hstep : ∀ m ∈ Finset.Icc 1 M,
      ‖WithLp.toLp 2 (V_Yᵀ *ᵥ y m - yhat m)‖ ≤
        (ζ_eff * semiImplicitErrorEta dt (semiImplicitErrorGamma L_fnl V_Y P_deim)) *
          ‖WithLp.toLp 2 (V_Yᵀ *ᵥ y (m - 1) - yhat (m - 1))‖ +
        dt * ζ_eff *
          ‖WithLp.toLp 2 (semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y m)‖) :
    ∑ k ∈ Finset.range (M + 1), ‖WithLp.toLp 2 (y k - V_Y *ᵥ yhat k)‖ ^ 2 ≤
      let γ := semiImplicitErrorGamma L_fnl V_Y P_deim
      let η := semiImplicitErrorEta dt γ
      let q := semiImplicitErrorQ M ζ_eff η
      let α := semiImplicitErrorAlpha L_fnl L_mat V_Y P_deim
      let β := semiImplicitErrorBeta c V_Y
      max (1 + 2 * q * ζ_eff ^ 2 * T * dt * α ^ 2)
          (2 * q * ζ_eff ^ 2 * T * dt * β ^ 2) *
        (podProjErrorSq V_Y M y + deimBasisErrorSq V_F f_nl u t_grid M y) := by
  let γ := semiImplicitErrorGamma L_fnl V_Y P_deim
  let η := semiImplicitErrorEta dt γ
  let q := semiImplicitErrorQ M ζ_eff η
  let α := semiImplicitErrorAlpha L_fnl L_mat V_Y P_deim
  let β := semiImplicitErrorBeta c V_Y
  let a : ℕ → ℝ := fun k ↦ ‖WithLp.toLp 2 (V_Yᵀ *ᵥ y k - yhat k)‖
  let r : ℕ → ℝ := fun k ↦
    ‖WithLp.toLp 2 (semiImplicitResidual L_mat V_Y P_deim f_nl u t_grid y k)‖
  let Ey := podProjErrorSq V_Y M y
  let Ef := deimBasisErrorSq V_F f_nl u t_grid M y
  have hη_nn : 0 ≤ η := by
    have hγ_nn : 0 ≤ γ := by dsimp [γ]; rw [semiImplicitErrorGamma_def]; positivity
    dsimp [η]; rw [semiImplicitErrorEta_def]; positivity
  have hq_nn : 0 ≤ q := semiImplicitErrorQ_nonneg M ζ_eff η
  have hEy_nn : 0 ≤ Ey := by dsimp [Ey]; rw [podProjErrorSq_def]; positivity
  have hEf_nn : 0 ≤ Ef := by dsimp [Ef]; rw [deimBasisErrorSq_def]; positivity
  have ha0 : a 0 = 0 := by dsimp [a]; rw [hy0, sub_self, norm_zero]
  have hsplit : ∑ k ∈ Finset.range (M + 1), a k ^ 2 = ∑ k ∈ Finset.Icc 1 M, a k ^ 2 := by
    rw [Finset.sum_range_succ', ha0, zero_pow two_ne_zero, add_zero,
      ← sum_Icc_sub_one_eq_range M (fun m ↦ a (m + 1) ^ 2)]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]
  have hθ_sum : ∑ k ∈ Finset.range (M + 1), a k ^ 2 ≤
      2 * q * ζ_eff ^ 2 * T * dt * α ^ 2 * Ey + 2 * q * ζ_eff ^ 2 * T * dt * β ^ 2 * Ef := by
    calc ∑ k ∈ Finset.range (M + 1), a k ^ 2
        ≤ (M : ℝ) * (2 * q * ζ_eff ^ 2 * dt ^ 2 * α ^ 2 * Ey +
            2 * q * ζ_eff ^ 2 * dt ^ 2 * β ^ 2 * Ef) := by
          rw [hsplit]
          refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq (by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul])
          have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
          have hg := semiImplicit_gronwall_sq_le (a := a) (r := r) (fun _ _ ↦ norm_nonneg _) ha0
            (mul_nonneg hζ_nn hη_nn) hstep hkM
          have hr : ∑ m ∈ Finset.Icc 1 k, r m ^ 2 ≤ 2 * α ^ 2 * Ey + 2 * β ^ 2 * Ef :=
            sum_sq_semiImplicitResidual_le (L_mat := L_mat) (V_Y := V_Y) (V_F := V_F)
              hL_nn hf_lip hp_deim hkM
          exact (hg.trans (mul_le_mul_of_nonneg_left hr
            (mul_nonneg (sq_nonneg _) hq_nn))).trans_eq (by ring)
      _ = 2 * q * ζ_eff ^ 2 * ((M : ℝ) * dt) * dt * α ^ 2 * Ey +
            2 * q * ζ_eff ^ 2 * ((M : ℝ) * dt) * dt * β ^ 2 * Ef := by ring
      _ ≤ _ := by gcongr
  have horth : ∑ k ∈ Finset.range (M + 1), ‖WithLp.toLp 2 (y k - V_Y *ᵥ yhat k)‖ ^ 2 =
      Ey + ∑ k ∈ Finset.range (M + 1), a k ^ 2 := by
    rw [show Ey = podProjErrorSq V_Y M y from rfl, podProjErrorSq_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      obtain ⟨_, hpyth, hnorm⟩ := semiImplicit_error_orth_decomp hVY (y k) (yhat k)
      rw [hpyth, hnorm]
  have hmax : (1 + 2 * q * ζ_eff ^ 2 * T * dt * α ^ 2) * Ey +
      (2 * q * ζ_eff ^ 2 * T * dt * β ^ 2) * Ef ≤
      max (1 + 2 * q * ζ_eff ^ 2 * T * dt * α ^ 2) (2 * q * ζ_eff ^ 2 * T * dt * β ^ 2) *
        (Ey + Ef) := by
    rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hEy_nn)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hEf_nn)
  change _ ≤ _ * (Ey + Ef); linarith

/-- Variable-first-step semi-implicit POD-DEIM error bound (`KS_JSC.tex` Section 6 Theorem 1 and
Appendix A): when step `1` uses `0 ≤ h₀ ≤ dt` and steps `j ≥ 2` use `dt`, the total squared state
error is bounded using `ζ_tilde = max 1 (semiImplicitErrorZeta dt (V_Yᵀ * L_mat * V_Y))`. -/
theorem semi_implicit_variable_first_step_error_sq_le {ι κ ρ U_sp : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ρ] {h₀ dt L_fnl c T : ℝ}
    {L_mat : Matrix ι ι ℝ} {V_Y : Matrix ι κ ℝ} {P_deim : Matrix ι ι ℝ} {V_F : Matrix ι ρ ℝ}
    {f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)} {u : ℕ → U_sp} {t_grid : ℕ → ℝ} {M : ℕ}
    {y : ℕ → ι → ℝ} {yhat : ℕ → κ → ℝ}
    (hVY : V_Y.IsOrthonormalCols) (hh₀_nn : 0 ≤ h₀) (hh₀_le : h₀ ≤ dt)
    (hMT : (M : ℝ) * dt ≤ T) (hmu : dt * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) < 1)
    (hy : ∀ j ∈ Finset.Icc 1 M,
      y j - y (j - 1) = (if j = 1 then h₀ else dt) •
        (L_mat *ᵥ y j + f_nl (y (j - 1)) (u (j - 1)) (t_grid (j - 1))))
    (hyhat : ∀ j ∈ Finset.Icc 1 M,
      yhat j - yhat (j - 1) = (if j = 1 then h₀ else dt) •
        ((V_Yᵀ * L_mat * V_Y) *ᵥ yhat j +
          (V_Yᵀ * P_deim) *ᵥ f_nl (V_Y *ᵥ yhat (j - 1)) (u (j - 1)) (t_grid (j - 1))))
    (hy0 : yhat 0 = V_Yᵀ *ᵥ y 0) (hL_nn : 0 ≤ L_fnl)
    (hf_lip : ∀ k < M, ∀ z₁ z₂ : ι → ℝ,
      ‖WithLp.toLp 2 (f_nl z₁ (u k) (t_grid k) - f_nl z₂ (u k) (t_grid k))‖ ≤
        L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hp_deim : ∀ k < M,
      ‖WithLp.toLp 2 (f_nl (y k) (u k) (t_grid k) - P_deim *ᵥ f_nl (y k) (u k) (t_grid k))‖ ≤
        c * ‖WithLp.toLp 2 (f_nl (y k) (u k) (t_grid k) -
          (V_F * V_Fᵀ) *ᵥ f_nl (y k) (u k) (t_grid k))‖) :
    ∑ k ∈ Finset.range (M + 1), ‖WithLp.toLp 2 (y k - V_Y *ᵥ yhat k)‖ ^ 2 ≤
      let γ := semiImplicitErrorGamma L_fnl V_Y P_deim
      let ζ_tilde := max 1 (semiImplicitErrorZeta dt (V_Yᵀ * L_mat * V_Y))
      let η := semiImplicitErrorEta dt γ
      let q_tilde := semiImplicitErrorQ M ζ_tilde η
      let α := semiImplicitErrorAlpha L_fnl L_mat V_Y P_deim
      let β := semiImplicitErrorBeta c V_Y
      max (1 + 2 * q_tilde * ζ_tilde ^ 2 * T * dt * α ^ 2)
          (2 * q_tilde * ζ_tilde ^ 2 * T * dt * β ^ 2) *
        (podProjErrorSq V_Y M y + deimBasisErrorSq V_F f_nl u t_grid M y) := by
  have hdt : 0 ≤ dt := hh₀_nn.trans hh₀_le
  let γ := semiImplicitErrorGamma L_fnl V_Y P_deim
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; rw [semiImplicitErrorGamma_def]; positivity
  refine semiImplicit_error_sq_sum_of_gronwall_step hVY hdt hMT
    (zero_le_one.trans (le_max_left _ _)) hy0 hL_nn hf_lip hp_deim fun m hm ↦ ?_
  let s : ℝ := if m = 1 then h₀ else dt
  have hs_nn : 0 ≤ s := by dsimp [s]; split_ifs <;> assumption
  have hs_le : s ≤ dt := by by_cases h : m = 1 <;> simp [s, h, hh₀_le]
  obtain ⟨hmu_m, hζ_le⟩ := mul_lpLogNorm_lt_one_of_le hs_nn hs_le hmu
  have hpos : 0 < 1 - s * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) := sub_pos.mpr hmu_m
  have hinv := (le_inv_mul_iff₀ hpos).mpr (semiImplicit_logNorm_step_le_at hVY hs_nn
    (hy m hm) (hyhat m hm) (hf_lip (m - 1) (by have := Finset.mem_Icc.mp hm; omega)))
  rw [mul_add, ← mul_assoc, ← mul_assoc] at hinv
  have hη_le : semiImplicitErrorEta s γ ≤ semiImplicitErrorEta dt γ := by
    rw [semiImplicitErrorEta_def, semiImplicitErrorEta_def]; gcongr
  have hη_nn : 0 ≤ semiImplicitErrorEta s γ := by rw [semiImplicitErrorEta_def]; positivity
  exact hinv.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul hζ_le hη_le hη_nn
    (zero_le_one.trans (le_max_left _ _))) (norm_nonneg _)) (mul_le_mul_of_nonneg_right
    (mul_comm s _ ▸ mul_le_mul hs_le hζ_le (inv_nonneg.mpr hpos.le) hdt) (norm_nonneg _)))

/-- Section 6 Proposition 4 (`\label{prop_estimate}`, `KS_JSC.tex` lines 1038–1049 and 1808–1813)
under an abstract DEIM oblique-projection error bound `hp_deim`. -/
theorem semi_implicit_pod_deim_error_estimate_of_proj_bound {ι κ ρ U_sp : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ρ] {dt L_fnl c T : ℝ}
    {L_mat : Matrix ι ι ℝ} {V_Y : Matrix ι κ ℝ} {P_deim : Matrix ι ι ℝ} {V_F : Matrix ι ρ ℝ}
    {f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)} {u : ℕ → U_sp} {t_grid : ℕ → ℝ} {N_t : ℕ}
    {y : ℕ → ι → ℝ} {yhat : ℕ → κ → ℝ}
    (hVY : V_Y.IsOrthonormalCols) (hdt : 0 ≤ dt) (hNT : (N_t : ℝ) * dt ≤ T)
    (hmu : dt * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) < 1)
    (hy : IsSemiImplicitFullSeq dt L_mat f_nl u t_grid N_t y)
    (hyhat : IsSemiImplicitRedSeq dt L_mat V_Y P_deim f_nl u t_grid N_t yhat)
    (hy0 : yhat 0 = V_Yᵀ *ᵥ y 0) (hL_nn : 0 ≤ L_fnl)
    (hf_lip : ∀ k < N_t, ∀ z₁ z₂ : ι → ℝ,
      ‖WithLp.toLp 2 (f_nl z₁ (u k) (t_grid k) - f_nl z₂ (u k) (t_grid k))‖ ≤
        L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖)
    (hp_deim : ∀ k < N_t,
      ‖WithLp.toLp 2 (f_nl (y k) (u k) (t_grid k) - P_deim *ᵥ f_nl (y k) (u k) (t_grid k))‖ ≤
        c * ‖WithLp.toLp 2 (f_nl (y k) (u k) (t_grid k) -
          (V_F * V_Fᵀ) *ᵥ f_nl (y k) (u k) (t_grid k))‖) :
    ∑ k ∈ Finset.range (N_t + 1), ‖WithLp.toLp 2 (y k - V_Y *ᵥ yhat k)‖ ^ 2 ≤
      semiImplicitErrorConst dt N_t L_fnl c L_mat V_Y P_deim T *
        (podProjErrorSq V_Y N_t y + deimBasisErrorSq V_F f_nl u t_grid N_t y) := by
  have hpos : 0 < 1 - dt * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) := sub_pos.mpr hmu
  rw [semiImplicitErrorConst_def]
  refine semiImplicit_error_sq_sum_of_gronwall_step hVY hdt hNT (inv_nonneg.mpr hpos.le)
    hy0 hL_nn hf_lip hp_deim fun m hm ↦ ?_
  have hinv := (le_inv_mul_iff₀ hpos).mpr
    (semiImplicit_logNorm_step_le hVY hdt hy hyhat hf_lip hm)
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm dt _] at hinv
  simpa only [semiImplicitErrorZeta_def, mul_comm _ dt] using hinv

/-- Section 6 Proposition 4 specialized to a single matrix DEIM projector
`P_deim = Matrix.deimProj V_F (Matrix.deimSelectionMatrix p)`. -/
theorem semi_implicit_matrix_pod_deim_error_estimate {ι κ ρ U_sp : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
    {dt L_fnl T : ℝ} {L_mat : Matrix ι ι ℝ} {V_Y : Matrix ι κ ℝ} {V_F : Matrix ι ρ ℝ}
    {p : ρ → ι} {f_nl : (ι → ℝ) → U_sp → ℝ → (ι → ℝ)} {u : ℕ → U_sp} {t_grid : ℕ → ℝ}
    {N_t : ℕ} {y : ℕ → ι → ℝ} {yhat : ℕ → κ → ℝ}
    (hVY : V_Y.IsOrthonormalCols) (hVF : V_F.IsOrthonormalCols) (hp : Function.Injective p)
    (hInv : IsUnit ((Matrix.deimSelectionMatrix p)ᵀ * V_F))
    (hdt : 0 ≤ dt) (hNT : (N_t : ℝ) * dt ≤ T)
    (hmu : dt * Matrix.lpLogNorm 2 (V_Yᵀ * L_mat * V_Y) < 1)
    (hy : IsSemiImplicitFullSeq dt L_mat f_nl u t_grid N_t y)
    (hyhat : IsSemiImplicitRedSeq dt L_mat V_Y
      (Matrix.deimProj V_F (Matrix.deimSelectionMatrix p)) f_nl u t_grid N_t yhat)
    (hy0 : yhat 0 = V_Yᵀ *ᵥ y 0) (hL_nn : 0 ≤ L_fnl)
    (hf_lip : ∀ k < N_t, ∀ z₁ z₂ : ι → ℝ,
      ‖WithLp.toLp 2 (f_nl z₁ (u k) (t_grid k) - f_nl z₂ (u k) (t_grid k))‖ ≤
        L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖) :
    let P_deim := Matrix.deimProj V_F (Matrix.deimSelectionMatrix p)
    let c := ‖Matrix.toEuclideanCLM (n := ρ) (𝕜 := ℝ)
      (((Matrix.deimSelectionMatrix p)ᵀ * V_F)⁻¹)‖
    ∑ k ∈ Finset.range (N_t + 1), ‖WithLp.toLp 2 (y k - V_Y *ᵥ yhat k)‖ ^ 2 ≤
      semiImplicitErrorConst dt N_t L_fnl c L_mat V_Y P_deim T *
        (podProjErrorSq V_Y N_t y + deimBasisErrorSq V_F f_nl u t_grid N_t y) := by
  refine semi_implicit_pod_deim_error_estimate_of_proj_bound hVY hdt hNT hmu hy hyhat hy0
    hL_nn hf_lip fun k _ ↦ ?_
  have hbd := Matrix.qNorm_sub_deimProj_one_le (show Matrix.IsQOrthonormal (1 : Matrix ι ι ℝ) V_F
    from by
      rw [Matrix.isQOrthonormal_def, Matrix.mul_one, ← Matrix.isOrthonormalCols_iff]; exact hVF)
    hp hInv (f_nl (y k) (u k) (t_grid k))
  rwa [qNorm_one_eq_norm_toLp, qOpNorm_one_eq_norm_toEuclideanCLM, Matrix.qOrthProj_def,
    Matrix.mul_one, Matrix.sub_mulVec, Matrix.one_mulVec, qNorm_one_eq_norm_toLp] at hbd

/-- Section 6 Proposition 4 (`\label{prop_estimate}`, `KS_JSC.tex` lines 1038–1049) specialized to
the multilinear Kronecker HO-POD-DEIM bases `hoPodKronBasis V`, `hoDeimKronBasis Φ`, and projector
`hoDeimKronProj Φ p` with conditioning constant `hoDeimCoeff Φ p`. -/
theorem semi_implicit_tensor_pod_deim_error_estimate {d : ℕ} {n k r : Fin d → ℕ} {U_sp : Type*}
    [∀ m, NeZero (r m)] {dt L_fnl T : ℝ}
    {L_mat : Matrix (TensorIdx d n) (TensorIdx d n) ℝ}
    {V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ}
    {Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ}
    {p : (m : Fin d) → Fin (r m) → Fin (n m)}
    {f_nl : (TensorIdx d n → ℝ) → U_sp → ℝ → (TensorIdx d n → ℝ)}
    {u : ℕ → U_sp} {t_grid : ℕ → ℝ} {N_t : ℕ}
    {y : ℕ → TensorIdx d n → ℝ} {yhat : ℕ → TensorIdx d k → ℝ}
    (hV : ∀ m, (V m).IsOrthonormalCols) (hΦ : ∀ m, (Φ m).IsOrthonormalCols)
    (hp : ∀ m, Function.Injective (p m))
    (hInv : ∀ m, IsUnit ((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m))
    (hdt : 0 ≤ dt) (hNT : (N_t : ℝ) * dt ≤ T)
    (hmu : dt * Matrix.lpLogNorm 2 ((hoPodKronBasis V)ᵀ * L_mat * hoPodKronBasis V) < 1)
    (hy : IsSemiImplicitFullSeq dt L_mat f_nl u t_grid N_t y)
    (hyhat : IsSemiImplicitRedSeq dt L_mat (hoPodKronBasis V) (hoDeimKronProj Φ p)
      f_nl u t_grid N_t yhat)
    (hy0 : yhat 0 = (hoPodKronBasis V)ᵀ *ᵥ y 0) (hL_nn : 0 ≤ L_fnl)
    (hf_lip : ∀ j < N_t, ∀ z₁ z₂ : TensorIdx d n → ℝ,
      ‖WithLp.toLp 2 (f_nl z₁ (u j) (t_grid j) - f_nl z₂ (u j) (t_grid j))‖ ≤
        L_fnl * ‖WithLp.toLp 2 (z₁ - z₂)‖) :
    ∑ j ∈ Finset.range (N_t + 1),
        ‖WithLp.toLp 2 (y j - hoPodKronBasis V *ᵥ yhat j)‖ ^ 2 ≤
      semiImplicitErrorConst dt N_t L_fnl (hoDeimCoeff Φ p) L_mat
          (hoPodKronBasis V) (hoDeimKronProj Φ p) T *
        (podProjErrorSq (hoPodKronBasis V) N_t y +
          deimBasisErrorSq (hoDeimKronBasis Φ) f_nl u t_grid N_t y) :=
  semi_implicit_pod_deim_error_estimate_of_proj_bound
    (hoPodKronBasis_def V ▸ Matrix.IsOrthonormalCols.modeKronOp hV) hdt hNT hmu hy hyhat hy0
    hL_nn hf_lip fun j _ ↦
      norm_sub_hoDeimKronProj_mulVec_le hΦ hp hInv (f_nl (y j) (u j) (t_grid j))

private lemma remark1_ratio_bounds {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dt γ : ℝ} {L_hat : Matrix κ κ ℝ} (hdt : 0 ≤ dt) (hγ : 0 ≤ γ)
    (hle : γ ≤ -Matrix.lpLogNorm 2 L_hat) :
    let ζ := semiImplicitErrorZeta dt L_hat
    let η := semiImplicitErrorEta dt γ
    0 < ζ * η ∧ ζ * η ≤ 1 ∧ (0 < dt → γ < -Matrix.lpLogNorm 2 L_hat → ζ * η < 1) := by
  intro ζ η
  have hη_pos : 0 < η := by dsimp [η]; rw [semiImplicitErrorEta_def]; positivity
  have hden_pos : 0 < 1 - dt * Matrix.lpLogNorm 2 L_hat := by nlinarith
  have hζη_eq : ζ * η = η / (1 - dt * Matrix.lpLogNorm 2 L_hat) := by
    dsimp [ζ]; rw [semiImplicitErrorZeta_def, div_eq_inv_mul]
  refine ⟨hζη_eq ▸ div_pos hη_pos hden_pos, hζη_eq ▸ (div_le_one hden_pos).mpr ?_, fun h1 h2 ↦
    hζη_eq ▸ (div_lt_one hden_pos).mpr ?_⟩ <;> dsimp [η] <;> rw [semiImplicitErrorEta_def] <;>
      nlinarith

/-- Repaired Appendix A Remark 1 (strict dissipative regime, `KS_JSC.tex` lines 1818–1824):
when `0 < dt`, `0 ≤ γ`, and `γ < -μ₂(L_hat)`, we have `0 < ζ * η < 1` and
`q = (1 - (ζ * η) ^ (2 * N_t)) / (1 - (ζ * η) ^ 2) ≤ 1 / (1 - (ζ * η) ^ 2)`. -/
theorem remark1_strict_dissipative_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dt γ : ℝ} {L_hat : Matrix κ κ ℝ} (N_t : ℕ) (hdt : 0 < dt) (hγ : 0 ≤ γ)
    (hstrict : γ < -Matrix.lpLogNorm 2 L_hat) :
    let ζ := semiImplicitErrorZeta dt L_hat
    let η := semiImplicitErrorEta dt γ
    0 < ζ * η ∧ ζ * η < 1 ∧
      semiImplicitErrorQ N_t ζ η = (1 - (ζ * η) ^ (2 * N_t)) / (1 - (ζ * η) ^ 2) ∧
      semiImplicitErrorQ N_t ζ η ≤ 1 / (1 - (ζ * η) ^ 2) := by
  intro ζ η
  obtain ⟨hζη_pos, _, hlt⟩ := remark1_ratio_bounds hdt.le hγ hstrict.le
  have hζη_lt := hlt hdt hstrict
  have hq_eq : semiImplicitErrorQ N_t ζ η = (1 - (ζ * η) ^ (2 * N_t)) / (1 - (ζ * η) ^ 2) := by
    rw [semiImplicitErrorQ_def]; simp_rw [pow_mul]
    rw [geom_sum_eq (show (ζ * η) ^ 2 < 1 by nlinarith).ne N_t, ← pow_mul, ← neg_div_neg_eq]
    ring_nf
  exact ⟨hζη_pos, hζη_lt, hq_eq, hq_eq ▸ div_le_div_of_nonneg_right
    (by linarith [pow_nonneg hζη_pos.le (2 * N_t)]) (by nlinarith)⟩

/-- Appendix A Remark 1 (nonstrict dissipative regime): when `0 ≤ dt`, `0 ≤ γ`, and
`γ ≤ -μ₂(L_hat)`, we have `0 < ζ * η ≤ 1` and `semiImplicitErrorQ N_t ζ η ≤ N_t`. -/
theorem remark1_nonstrict_dissipative_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {dt γ : ℝ} {L_hat : Matrix κ κ ℝ} (N_t : ℕ) (hdt : 0 ≤ dt) (hγ : 0 ≤ γ)
    (hnonstrict : γ ≤ -Matrix.lpLogNorm 2 L_hat) :
    let ζ := semiImplicitErrorZeta dt L_hat
    let η := semiImplicitErrorEta dt γ
    0 < ζ * η ∧ ζ * η ≤ 1 ∧ semiImplicitErrorQ N_t ζ η ≤ N_t := by
  intro ζ η
  obtain ⟨hζη_pos, hζη_le, _⟩ := remark1_ratio_bounds hdt hγ hnonstrict
  exact ⟨hζη_pos, hζη_le, semiImplicitErrorQ_def N_t ζ η ▸
    (Finset.sum_le_sum fun k _ ↦ pow_le_one₀ (n := 2 * k) hζη_pos.le hζη_le).trans_eq (by simp)⟩

/-- Counterexample to `KS_JSC.tex` line 1820 (Appendix A Remark 1): under the nonstrict inequality
`γ ≤ -μ₂(L_hat)`, taking `L_hat = 0`, `γ = 0`, and `dt = 1` gives `ζ * η = 1` (not `< 1`). -/
theorem remark1_nonstrict_counterexample :
    let L_hat : Matrix (Fin 1) (Fin 1) ℝ := 0
    let dt : ℝ := 1
    let γ : ℝ := 0
    0 < dt ∧ 0 ≤ γ ∧ γ ≤ -Matrix.lpLogNorm 2 L_hat ∧
      semiImplicitErrorZeta dt L_hat * semiImplicitErrorEta dt γ = 1 := by
  intro L_hat dt γ
  have hmu : Matrix.lpLogNorm 2 L_hat = 0 := Matrix.lpLogNorm_zero 2
  exact ⟨zero_lt_one, le_rfl, by rw [hmu]; norm_num,
    by rw [semiImplicitErrorZeta_def, semiImplicitErrorEta_def, hmu]; norm_num⟩

/-- Counterexample to `KS_JSC.tex` line 1822 (Appendix A Remark 1): even under strict
`γ < -μ₂(L_hat)` with `L_hat = -1`, `dt = 1`, `γ = 0`, `N_t = 2`, we have `ζ = 1/2`, `η = 1`, and
`q = 5/4 > 16/15 = 1 / (1 - (ζ * η)^{2 N_t})`. -/
theorem remark1_geom_bound_counterexample :
    let L_hat : Matrix (Fin 1) (Fin 1) ℝ := -1
    let dt : ℝ := 1
    let γ : ℝ := 0
    let ζ := semiImplicitErrorZeta dt L_hat
    let η := semiImplicitErrorEta dt γ
    0 < dt ∧ 0 ≤ γ ∧ γ < -Matrix.lpLogNorm 2 L_hat ∧ ζ = 1 / 2 ∧ η = 1 ∧
      semiImplicitErrorQ 2 ζ η = 5 / 4 ∧
      1 / (1 - (ζ * η) ^ (2 * 2)) = (16 / 15 : ℝ) ∧
      1 / (1 - (ζ * η) ^ (2 * 2)) < semiImplicitErrorQ 2 ζ η := by
  intro L_hat dt γ ζ η
  have hmu : Matrix.lpLogNorm 2 L_hat = -1 := by
    rw [show L_hat = -Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) from
      by simp [L_hat, Matrix.diagonal_one], Matrix.lpLogNorm_neg_diagonal]; simp
  have hζ : ζ = 1 / 2 := by dsimp [ζ]; rw [semiImplicitErrorZeta_def, hmu]; norm_num
  have hη : η = 1 := by dsimp [η]; rw [semiImplicitErrorEta_def]; norm_num
  have hq : semiImplicitErrorQ 2 ζ η = 5 / 4 := by
    rw [semiImplicitErrorQ_def, hζ, hη, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  exact ⟨zero_lt_one, le_rfl, by rw [hmu]; norm_num, hζ, hη, hq,
    by rw [hζ, hη]; norm_num, by rw [hq, hζ, hη]; norm_num⟩

/-- For any orthonormal-column matrix `V_Y`, `‖V_Yᵀ‖_{2→2} ≤ 1`. -/
theorem norm_transpose_toEuclideanLin_le_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {V_Y : Matrix ι κ ℝ} (hVY : V_Y.IsOrthonormalCols) :
    ‖(V_Yᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, show (V_Yᵀ).toEuclideanLin.toContinuousLinearMap x = WithLp.toLp 2 (V_Yᵀ *ᵥ x.ofLp)
    from by ext i; simp [Matrix.toLpLin_apply]]
  obtain ⟨_, hpyth, hnorm⟩ := semiImplicit_error_orth_decomp hVY x.ofLp 0
  simp only [Matrix.mulVec_zero, sub_zero, WithLp.toLp_ofLp] at hpyth hnorm
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [← hnorm, hpyth]; linarith [sq_nonneg ‖WithLp.toLp 2 (x.ofLp - (V_Y * V_Yᵀ) *ᵥ x.ofLp)‖])

/-- For any orthonormal-column matrix `V_Y` with nonempty column index type `κ`,
`‖V_Yᵀ‖_{2→2} = 1`. -/
theorem norm_transpose_toEuclideanLin_eq_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {V_Y : Matrix ι κ ℝ}
    (hVY : V_Y.IsOrthonormalCols) :
    ‖(V_Yᵀ).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  refine le_antisymm (norm_transpose_toEuclideanLin_le_one hVY) ?_
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  let e : κ → ℝ := Pi.single j₀ 1
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (V_Y *ᵥ e)
  have hVtV : V_Yᵀ * V_Y = 1 := Matrix.isOrthonormalCols_iff.mp hVY
  have hx_norm : ‖x‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [one_pow, EuclideanSpace.norm_sq_eq, sum_norm_sq_eq_dotProduct]; dsimp only [x]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hVtV,
      Matrix.one_mulVec, dotProduct, Finset.sum_eq_single j₀ (fun _ _ hb ↦ by
        simp [e, Pi.single_eq_of_ne hb]) fun h ↦ (h (Finset.mem_univ j₀)).elim]; simp [e])
  have hTx : (V_Yᵀ).toEuclideanLin.toContinuousLinearMap x = WithLp.toLp 2 e := by
    ext j; simp [x, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec]
  have hop := (V_Yᵀ).toEuclideanLin.toContinuousLinearMap.le_opNorm x
  rwa [hx_norm, mul_one, hTx, EuclideanSpace.norm_eq,
    show √(∑ i, ‖e i‖ ^ 2) = 1 by simp [e, Pi.single_apply]] at hop

/-- Appendix A Remark 2 (`KS_JSC.tex` lines 1825–1829):
`semiImplicitErrorBeta (hoDeimCoeff Φ p) (hoPodKronBasis V) = ‖\mathbb{P}‖_{2→2} ‖V_Yᵀ‖_{2→2}`,
and when `k m > 0` and each `V m` has orthonormal columns, it equals `hoDeimCoeff Φ p`. -/
theorem semiImplicitErrorBeta_hoDeimCoeff_eq {d : ℕ} {n k r : Fin d → ℕ}
    {V : (m : Fin d) → Matrix (Fin (n m)) (Fin (k m)) ℝ}
    {Φ : (m : Fin d) → Matrix (Fin (n m)) (Fin (r m)) ℝ}
    {p : (m : Fin d) → Fin (r m) → Fin (n m)}
    (hΦ : ∀ m, (Φ m).IsOrthonormalCols) (hp : ∀ m, Function.Injective (p m))
    (hInv : ∀ m, IsUnit ((Matrix.deimSelectionMatrix (p m))ᵀ * Φ m)) :
    semiImplicitErrorBeta (hoDeimCoeff Φ p) (hoPodKronBasis V) =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hoDeimKronProj Φ p)‖ *
          ‖(hoPodKronBasis V)ᵀ.toEuclideanLin.toContinuousLinearMap‖ ∧
      ((∀ m, NeZero (k m)) → (∀ m, (V m).IsOrthonormalCols) →
        semiImplicitErrorBeta (hoDeimCoeff Φ p) (hoPodKronBasis V) = hoDeimCoeff Φ p) :=
  ⟨by rw [semiImplicitErrorBeta_def, norm_toEuclideanCLM_hoDeimKronProj hΦ hp hInv],
    fun _ hV ↦ by
      have : Nonempty (TensorIdx d k) := ⟨fun m ↦ ⟨0, NeZero.pos (k m)⟩⟩
      rw [semiImplicitErrorBeta_def, norm_transpose_toEuclideanLin_eq_one
        (hoPodKronBasis_def V ▸ Matrix.IsOrthonormalCols.modeKronOp hV), mul_one]⟩

end Proposition4

end Papers.arxiv_2305_08803
