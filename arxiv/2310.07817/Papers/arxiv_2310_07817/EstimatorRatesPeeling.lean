module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satarupa Bhattacharjee, Bing Li, Lingzhou
   Xue, "Nonlinear global Fréchet regression for random objects via weak conditional
   expectation", arXiv:2310.07817, https://arxiv.org/abs/2310.07817, DOI:
   https://doi.org/10.1214/24-aos2457. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_07817/README.md.
-/

public import Papers.arxiv_2310_07817.EstimatorRates

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Repaired Linear $O_P(\alpha_n)$ Peeling Rate, Hilbert-Isometric Rates, and Tuning Corollaries

This module completes Section 5.2 (`\label{thm:rate}`, `draft3.tex` lines 782–794) of
Bhattacharjee, Li, and Xue, *Nonlinear global Fréchet regression for random objects via weak
conditional expectation*:

1. **Lipschitz Mercer source smoothness of increments** (`IsLipschitzMercerSourceSmooth`):
   the sharp difference-smoothness condition repairing Theorem 8 to the linear $O_P(\alpha_n)$ rate
   on general metric spaces under Assumptions 11–13 (`HasBoundedLocalDudleyEntropy` +
   `HasLocalCurvature ... 2`).
2. **Dyadic peeling theorem (`empFrechetEstimator_rate_linear_isTight`)**:
   implements van der Vaart & Wellner dyadic shell peeling using the local ball chaining bound
   `ProbabilityTheory.integral_iSup_norm_hilbertEmpiricalIncrement_ball_le` ($u = \delta\varepsilon$
   change of variables) to prove $d_Y(\hat{f}_\oplus(x), f_\oplus(x)) = O_P(\alpha_n)$.
3. **Hilbert-isometric source reduction (`isLipschitzMercerSourceSmooth_of_isometry`)**:
   verifies that on any bounded response space admitting an isometry $\rho : \Omega_Y \to H$,
   vector-valued source smoothness on $\rho \circ Y$ implies `IsLipschitzMercerSourceSmooth`
   (the unconditional $O_P(\alpha_n)$ convergence theorem without Assumption 12 is proved in
   `EstimatorRatesIsometry.lean`).
4. **Optimal Tikhonov tuning (`tikhonovRate_optimal_tuning`, `tikhonovRate_beta_one_eq`)**:
   balances bias $\epsilon_n^\beta$ and variance $\epsilon_n^{-1} n^{-1/2}$ at
   $\epsilon_n = n^{-1/(2(1+\beta))}$, giving $\alpha_n = 2 n^{-\beta/(2(1+\beta))}$ (and
   $O_P(n^{-1/4})$ at $\beta = 1$).

## Main declarations

* `IsLipschitzMercerSourceSmooth`, `isLipschitzMercerSourceSmooth_def`,
  `empFrechetEstimator_rate_linear_isTight`.
* `isLipschitzMercerSourceSmooth_of_isometry`.
* `tikhonovRate_optimal_tuning`, `tikhonovRate_beta_one_eq`.

## Source correspondence

In `draft3.tex`:
* Section 5.2 Theorem 8 (`\label{thm:rate}`, lines 782–792):
  `IsLipschitzMercerSourceSmooth`, `empFrechetEstimator_rate_linear_isTight`,
  `isLipschitzMercerSourceSmooth_of_isometry`, `tikhonovRate_optimal_tuning`,
  `tikhonovRate_beta_one_eq`.

## Formalization Notes

* Theorem 8 (`draft3.tex` lines 782–792): on general metric spaces, `IsLipschitzMercerSourceSmooth`
  supplies the missing increment-smoothness condition required for $O_P(\alpha_n)$ (cf.
  `exists_theorem8_rate_not_linear_counterexample` in `ErrataRates.lean`). Line 792 also prints
  $O_P(\alpha_n^{-1})$ where $O_P(\alpha_n)$ is intended. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2310_07817

/-! ### 1. Lipschitz Mercer Source Smoothness and Dyadic Shell Peeling -/

section PeelingRate

/-- **Lipschitz Mercer source smoothness of increments about `f_x`**:
in addition to `IsMercerSourceSmooth`, the centered cross-covariance Fourier coefficients of
increments `d_Y(Y_0, y)^2 - d_Y(Y_0, f_x)^2` satisfy
`|⟪b j, Σ_{XU(y)} 1 - Σ_{XU(f_x)} 1⟫_ℝ| ≤ L_s * dist y f_x * lam j ^ (2 + β)`. -/
def IsLipschitzMercerSourceSmooth {Ω Ω_X Ω_Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Ω_Y]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    (X_0 : Ω → Ω_X) (Y_0 : Ω → Ω_Y) (P : Measure Ω)
    (b : HilbertBasis ℕ ℝ M) (lam : ℕ → ℝ) (r : Ω_Y → M) (β : ℝ) (f_x : Ω_Y) : Prop :=
  IsMercerSourceSmooth M X_0 (fun y ω ↦ dist (Y_0 ω) y ^ 2) P b lam r β ∧
    ∃ L_s ≥ 0, ∀ j : ℕ, ∀ y : Ω_Y,
      |⟪b j, RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P 1 -
        RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) f_x ^ 2) P 1⟫_ℝ| ≤
          L_s * dist y f_x * lam j ^ (2 + β)

/-- Definitional unfolding of `IsLipschitzMercerSourceSmooth`. -/
theorem isLipschitzMercerSourceSmooth_def {Ω Ω_X Ω_Y : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Ω_Y] (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [CompleteSpace M] [RKHS ℝ M Ω_X ℝ] (X_0 : Ω → Ω_X) (Y_0 : Ω → Ω_Y) (P : Measure Ω)
    (b : HilbertBasis ℕ ℝ M) (lam : ℕ → ℝ) (r : Ω_Y → M) (β : ℝ) (f_x : Ω_Y) :
    IsLipschitzMercerSourceSmooth M X_0 Y_0 P b lam r β f_x =
      (IsMercerSourceSmooth M X_0 (fun y ω ↦ dist (Y_0 ω) y ^ 2) P b lam r β ∧
        ∃ L_s ≥ 0, ∀ j : ℕ, ∀ y : Ω_Y,
          |⟪b j, RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P 1 -
            RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) f_x ^ 2) P 1⟫_ℝ| ≤
              L_s * dist y f_x * lam j ^ (2 + β)) := by rfl

private lemma inner_eigenvector_apply'' {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    {T : M →L[ℝ] M} {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ}
    (heig : ∀ j, T (b j) = lam j • b j) (j : ℕ) (v : M) : ⟪b j, T v⟫_ℝ = lam j * b.repr v j := by
  have h2 : HasSum (fun i : ℕ ↦ ⟪b j, T (b.repr v i • b i)⟫_ℝ) ⟪b j, T v⟫_ℝ :=
    ((b.hasSum_repr v).mapL T).mapL (innerSL ℝ (b j))
  have hfun : (fun i : ℕ ↦ ⟪b j, T (b.repr v i • b i)⟫_ℝ) =
      fun i ↦ if i = j then lam j * b.repr v j else 0 := funext fun i ↦ by
    rw [T.map_smul, heig i, smul_smul, real_inner_smul_right]; split_ifs with hij
    · subst hij; rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
    · rw [b.orthonormal.2 (Ne.symm hij), mul_zero]
  rw [hfun] at h2; exact h2.unique (hasSum_ite_eq j _)

private lemma exists_diff_source_vec_of_lipschitz {Ω Ω_X Ω_Y : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Ω_Y] (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [CompleteSpace M] [RKHS ℝ M Ω_X ℝ] {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y} {P : Measure Ω}
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {r : Ω_Y → M} {β : ℝ} {f_x : Ω_Y}
    (hlip : IsLipschitzMercerSourceSmooth M X_0 Y_0 P b lam r β f_x) :
    ∃ (C_lip : ℝ) (w_diff : Ω_Y → M), 0 ≤ C_lip ∧
      ∀ y : Ω_Y, ‖w_diff y‖ ≤ C_lip * dist y f_x ∧
        ‖r y - r f_x‖ ≤ (√(∑' j, lam j ^ 2)) ^ β * (C_lip * dist y f_x) ∧
        ∀ j : ℕ, b.repr (r y - r f_x) j = lam j ^ β * b.repr (w_diff y) j := by
  rcases hlip with ⟨hsmooth, L_s, hLs_nn, hbd_diff⟩
  rcases (isMercerSourceSmooth_def M X_0 _ P b lam r β).mp hsmooth with
    ⟨hβ0, _, hlam, hlam_sum, heig, hcl, hsol, _⟩
  let C_lam : ℝ := √(∑' j : ℕ, lam j ^ 2)
  let c : Ω_Y → ℕ → ℝ := fun y j ↦ if lam j = 0 then 0 else b.repr (r y - r f_x) j / lam j ^ β
  have hc_abs : ∀ y j, |c y j| ≤ (L_s * dist y f_x) * lam j := fun y j ↦ by
    by_cases h0 : lam j = 0
    · simp only [c, h0, ↓reduceIte, abs_zero, mul_zero, le_refl]
    · have hj : 0 < lam j := lt_of_le_of_ne (hlam j) (Ne.symm h0)
      have hjb : 0 < lam j ^ β := Real.rpow_pos_of_pos hj β
      have hmul : lam j * |b.repr (r y - r f_x) j| ≤
          lam j * ((L_s * dist y f_x) * lam j ^ (1 + β)) := by
        calc lam j * |b.repr (r y - r f_x) j|
            = |⟪b j, RKHS.centeredCovOp M X_0 P (r y - r f_x)⟫_ℝ| := by
              rw [inner_eigenvector_apply'' heig j (r y - r f_x), abs_mul, abs_of_pos hj]
          _ = |⟪b j, RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P 1 -
                RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) f_x ^ 2) P 1⟫_ℝ| := by
              rw [map_sub, hsol y, hsol f_x]
          _ ≤ L_s * dist y f_x * lam j ^ (2 + β) := hbd_diff j y
          _ = lam j * ((L_s * dist y f_x) * lam j ^ (1 + β)) := by
              rw [show (2 + β : ℝ) = 1 + (1 + β) by ring, Real.rpow_add hj, Real.rpow_one]; ring
      simp only [c, h0, ↓reduceIte, abs_div, abs_of_pos hjb, div_le_iff₀ hjb]
      exact (le_of_mul_le_mul_left hmul hj).trans_eq (by
        rw [Real.rpow_add hj, Real.rpow_one]; ring)
  have hc_mem : ∀ y, Memℓp (c y) 2 := fun y ↦ (memℓp_gen_iff (by norm_num)).mpr <|
    (hlam_sum.mul_left ((L_s * dist y f_x) ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ by
      simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hc_abs y j) 2
  let w_diff : Ω_Y → M := fun y ↦ b.repr.symm ⟨c y, hc_mem y⟩
  have hrepr_eq : ∀ y j, b.repr (r y - r f_x) j = lam j ^ β * b.repr (w_diff y) j := fun y j ↦ by
    simp only [w_diff, LinearIsometryEquiv.apply_symm_apply]
    by_cases h0 : lam j = 0
    · simp only [c, h0, ↓reduceIte, mul_zero]
      have hcl_sub : r y - r f_x ∈
          (LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M)).topologicalClosure :=
        Submodule.sub_mem _ (hcl y) (hcl f_x)
      rw [b.repr_apply_apply]
      refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (abs_nonneg _))
      obtain ⟨_, ⟨u, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hcl_sub η hη
      calc |⟪b j, r y - r f_x⟫_ℝ| = |⟪b j, (r y - r f_x) - RKHS.centeredCovOp M X_0 P u⟫_ℝ| := by
            conv_rhs =>
              rw [inner_sub_right, inner_eigenvector_apply'' heig j u, h0, zero_mul, sub_zero]
        _ ≤ ‖b j‖ * ‖(r y - r f_x) - RKHS.centeredCovOp M X_0 P u‖ := abs_real_inner_le_norm _ _
        _ ≤ 0 + η := by
            rw [b.orthonormal.norm_eq_one j, one_mul, zero_add, ← dist_eq_norm]; exact hdist.le
    · simp only [c, h0, ↓reduceIte]
      exact (mul_div_cancel₀ _ (Real.rpow_pos_of_pos
        (lt_of_le_of_ne (hlam j) (Ne.symm h0)) β).ne').symm
  have hw_norm : ∀ y, ‖w_diff y‖ ≤ (L_s * C_lam) * dist y f_x := fun y ↦ by
    have hsq : ‖w_diff y‖ ^ 2 ≤ ((L_s * C_lam) * dist y f_x) ^ 2 := by
      have hparseval : ∑' j, (b.repr (w_diff y) j) ^ 2 = ‖w_diff y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner (w_diff y) (w_diff y)]
        exact tsum_congr fun j ↦ by rw [sq, b.repr_apply_apply, real_inner_comm]
      have hsum_w : Summable (fun j ↦ (b.repr (w_diff y) j) ^ 2) := by
        convert b.summable_inner_mul_inner (w_diff y) (w_diff y) with j
        rw [sq, b.repr_apply_apply, real_inner_comm]
      rw [← hparseval]
      refine (hsum_w.tsum_le_tsum (fun j ↦ ?_)
        (hlam_sum.mul_left ((L_s * dist y f_x) ^ 2))).trans_eq ?_
      · simp only [w_diff, b.repr.apply_symm_apply]
        exact (sq_abs _).symm.trans_le
          ((pow_le_pow_left₀ (abs_nonneg _) (hc_abs y j) 2).trans_eq (mul_pow _ _ 2))
      · rw [tsum_mul_left]
        have hC_sq : C_lam ^ 2 = ∑' j, lam j ^ 2 :=
          Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)
        rw [← hC_sq]; ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hr_norm : ∀ y, ‖r y - r f_x‖ ≤ C_lam ^ β * ((L_s * C_lam) * dist y f_x) := fun y ↦ by
    have hparseval_r : ∑' j, (b.repr (r y - r f_x) j) ^ 2 = ‖r y - r f_x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner (r y - r f_x) (r y - r f_x)]
      exact tsum_congr fun j ↦ by rw [sq, b.repr_apply_apply, real_inner_comm]
    have hparseval_w : ∑' j, (b.repr (w_diff y) j) ^ 2 = ‖w_diff y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner (w_diff y) (w_diff y)]
      exact tsum_congr fun j ↦ by rw [sq, b.repr_apply_apply, real_inner_comm]
    have hsum_r : Summable (fun j ↦ (b.repr (r y - r f_x) j) ^ 2) := by
      convert b.summable_inner_mul_inner (r y - r f_x) (r y - r f_x) with j
      rw [sq, b.repr_apply_apply, real_inner_comm]
    have hsum_w : Summable (fun j ↦ (b.repr (w_diff y) j) ^ 2) := by
      convert b.summable_inner_mul_inner (w_diff y) (w_diff y) with j
      rw [sq, b.repr_apply_apply, real_inner_comm]
    have hsq : ‖r y - r f_x‖ ^ 2 ≤ (C_lam ^ β * ‖w_diff y‖) ^ 2 := by
      rw [← hparseval_r, mul_pow, ← hparseval_w, ← tsum_mul_left]
      exact hsum_r.tsum_le_tsum (fun j ↦ by
        rw [hrepr_eq y j, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg (hlam j) β)
          (Real.rpow_le_rpow (hlam j) (Real.le_sqrt_of_sq_le
            (hlam_sum.le_tsum j fun _ _ ↦ sq_nonneg _)) hβ0.le) 2) (sq_nonneg _))
        (hsum_w.mul_left _)
    exact ((abs_le_of_sq_le_sq' hsq (by positivity)).2).trans
      (mul_le_mul_of_nonneg_left (hw_norm y) (Real.rpow_nonneg (Real.sqrt_nonneg _) β))
  exact ⟨L_s * C_lam, w_diff, mul_nonneg hLs_nn (Real.sqrt_nonneg _),
    fun y ↦ ⟨hw_norm y, hr_norm y, hrepr_eq y⟩⟩

private lemma empCrossCov_diff_split {Ω Ω_X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [CompleteSpace M] [RKHS ℝ M Ω_X ℝ] {X_0 : Ω → Ω_X}
    (hker : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X_0 ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1) P)
    {u₁ u₂ : Ω → ℝ} {B : ℝ} (hu₁ : ∀ ω, |u₁ ω| ≤ B) (hu₂ : ∀ ω, |u₂ ω| ≤ B)
    (hu₁m : AEStronglyMeasurable u₁ P) (hu₂m : AEStronglyMeasurable u₂ P)
    {n : ℕ} (hn : 0 < n) (X_emp : Fin n → Ω_X) (v₁ v₂ : Fin n → ℝ)
    {B_diff : ℝ} (hv_diff : ∀ i, |v₁ i - v₂ i| ≤ B_diff) :
    ‖(empCenteredCrossCovVec M X_emp v₁ - empCenteredCrossCovVec M X_emp v₂) -
        (RKHS.centeredCrossCovOp M X_0 u₁ P 1 - RKHS.centeredCrossCovOp M X_0 u₂ P 1)‖ ≤
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (v₁ i - v₂ i) • RKHS.kerFun M (X_emp i) 1 -
          ∫ ω, (u₁ ω - u₂ ω) • RKHS.kerFun M (X_0 ω) 1 ∂P‖ +
        ‖RKHS.featureMean M X_0 P‖ *
          ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (v₁ i - v₂ i) • (1 : ℝ) -
            ∫ ω, (u₁ ω - u₂ ω) • (1 : ℝ) ∂P‖ +
        B_diff * ‖empFeatureMean M X_emp - RKHS.featureMean M X_0 P‖ := by
  have hker_int := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hker hdiag
  have hcc (u : Ω → ℝ) (hb : ∀ ω, |u ω| ≤ B) (hm : AEStronglyMeasurable u P) :
      Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
        (RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P) (u ω)) P :=
    (((hker_int.sub (integrable_const _)).norm.const_mul B).mono'
      ((InnerProductSpace.rankOne ℝ (E := M) (F := ℝ)).aestronglyMeasurable_comp₂
        (hker.sub aestronglyMeasurable_const) hm)
      (Eventually.of_forall fun ω ↦ by
        rw [InnerProductSpace.norm_rankOne, Real.norm_eq_abs, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hb ω) (norm_nonneg _)))
  have hcc1 := hcc u₁ hu₁ hu₁m
  have hcc2 := hcc u₂ hu₂ hu₂m
  have hdu_bd : ∀ ω, |u₁ ω - u₂ ω| ≤ B + B := fun ω ↦
    (abs_sub _ _).trans (add_le_add (hu₁ ω) (hu₂ ω))
  have hdu_m : AEStronglyMeasurable (fun ω ↦ u₁ ω - u₂ ω) P := hu₁m.sub hu₂m
  have hdu_int : Integrable (fun ω ↦ u₁ ω - u₂ ω) P :=
    (integrable_const (B + B)).mono' hdu_m (Eventually.of_forall hdu_bd)
  have hduk_int : Integrable (fun ω ↦ (u₁ ω - u₂ ω) • RKHS.kerFun M (X_0 ω) 1) P :=
    (hker_int.norm.const_mul (B + B)).mono' (hdu_m.smul hker) (Eventually.of_forall fun ω ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hdu_bd ω) (norm_nonneg _))
  have hpop_sub : RKHS.centeredCrossCovOp M X_0 u₁ P 1 - RKHS.centeredCrossCovOp M X_0 u₂ P 1 =
      ∫ ω, (u₁ ω - u₂ ω) • RKHS.kerFun M (X_0 ω) 1 ∂P -
        (∫ ω, (u₁ ω - u₂ ω) • (1 : ℝ) ∂P) • RKHS.featureMean M X_0 P := by
    rw [RKHS.centeredCrossCovOp_real_apply_one M hker_int hcc1,
      RKHS.centeredCrossCovOp_real_apply_one M hker_int hcc2]
    have hi1 : Integrable (fun ω ↦ u₁ ω • (RKHS.kerFun M (X_0 ω) 1 -
        RKHS.featureMean M X_0 P)) P :=
      ((hker_int.sub (integrable_const _)).norm.const_mul B).mono'
        (hu₁m.smul (hker.sub aestronglyMeasurable_const)) (Eventually.of_forall fun ω ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hu₁ ω) (norm_nonneg _))
    have hi2 : Integrable (fun ω ↦ u₂ ω • (RKHS.kerFun M (X_0 ω) 1 -
        RKHS.featureMean M X_0 P)) P :=
      ((hker_int.sub (integrable_const _)).norm.const_mul B).mono'
        (hu₂m.smul (hker.sub aestronglyMeasurable_const)) (Eventually.of_forall fun ω ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hu₂ ω) (norm_nonneg _))
    rw [← integral_sub hi1 hi2]
    simp_rw [← sub_smul, smul_sub]
    rw [integral_sub hduk_int (hdu_int.smul_const _), integral_smul_const]
    simp only [smul_eq_mul, mul_one]
  have hemp_sub : empCenteredCrossCovVec M X_emp v₁ - empCenteredCrossCovVec M X_emp v₂ =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (v₁ i - v₂ i) • RKHS.kerFun M (X_emp i) 1 -
        ((n : ℝ)⁻¹ • ∑ i : Fin n, (v₁ i - v₂ i) • (1 : ℝ)) • empFeatureMean M X_emp := by
    rw [empCenteredCrossCovVec_def, empCenteredCrossCovVec_def, ← smul_sub,
      ← Finset.sum_sub_distrib]
    simp_rw [← sub_smul, empCenteredFeature_def, smul_sub, Finset.sum_sub_distrib, smul_sub,
      ← Finset.sum_smul, smul_smul, smul_eq_mul, mul_one]
  have hsplit : (empCenteredCrossCovVec M X_emp v₁ - empCenteredCrossCovVec M X_emp v₂) -
        (RKHS.centeredCrossCovOp M X_0 u₁ P 1 - RKHS.centeredCrossCovOp M X_0 u₂ P 1) =
      ((n : ℝ)⁻¹ • ∑ i : Fin n, (v₁ i - v₂ i) • RKHS.kerFun M (X_emp i) 1 -
          ∫ ω, (u₁ ω - u₂ ω) • RKHS.kerFun M (X_0 ω) 1 ∂P) -
        ((n : ℝ)⁻¹ • ∑ i : Fin n, (v₁ i - v₂ i) • (1 : ℝ) -
          ∫ ω, (u₁ ω - u₂ ω) • (1 : ℝ) ∂P) • RKHS.featureMean M X_0 P -
        ((n : ℝ)⁻¹ • ∑ i : Fin n, (v₁ i - v₂ i) • (1 : ℝ)) •
          (empFeatureMean M X_emp - RKHS.featureMean M X_0 P) := by
    rw [hemp_sub, hpop_sub, sub_smul, smul_sub]; abel
  have havg_bd : |(n : ℝ)⁻¹ • ∑ i : Fin n, (v₁ i - v₂ i) • (1 : ℝ)| ≤ B_diff := by
    simp only [smul_eq_mul, mul_one]
    rw [abs_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (s := Finset.univ)
      fun i (_ : i ∈ Finset.univ) ↦ hv_diff i).trans_eq (by simp [mul_comm]))
  rw [hsplit]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl
    (by rw [norm_smul, mul_comm]))) ?_)
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right havg_bd (norm_nonneg _)

private lemma measure_ge_le_ofReal_integral_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P) {a : ℝ} (ha : 0 < a) :
    P {ω | a ≤ f ω} ≤ ENNReal.ofReal ((∫ ω, f ω ∂P) / a) := by
  have hmarkov := MeasureTheory.mul_meas_ge_le_lintegral₀
    hf_int.aemeasurable.ennreal_ofReal (ENNReal.ofReal a)
  have hset : {ω | ENNReal.ofReal a ≤ ENNReal.ofReal (f ω)} = {ω | a ≤ f ω} := by
    ext ω; simp [ENNReal.ofReal_le_ofReal_iff (hf_nn ω)]
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn)] at hmarkov
  have ha_ne0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  calc P {ω | a ≤ f ω}
      ≤ ENNReal.ofReal (∫ ω, f ω ∂P) / ENNReal.ofReal a :=
        ENNReal.le_div_iff_mul_le (Or.inl ha_ne0) (Or.inl ENNReal.ofReal_ne_top) |>.mpr
          (by rwa [mul_comm])
    _ = ENNReal.ofReal ((∫ ω, f ω ∂P) / a) := (ENNReal.ofReal_div_of_pos ha).symm

private lemma sum_inv_two_pow_le_two (N : ℕ) :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ j)⁻¹ ≤ 2 := by
  have hgeom : ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) =
      ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) := geom_sum_eq (by norm_num) N
  have hcongr : ∑ j ∈ Finset.range N, ((2 : ℝ) ^ j)⁻¹ = ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [one_div, inv_pow]
  rw [hcongr, hgeom]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  have heq : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
  linarith

private lemma peeling_shell_decomp {Ω Ω_Y : Type*} [PseudoMetricSpace Ω_Y]
    {f_hat : Ω → Ω_Y} {f_x : Ω_Y} {M α δ_star : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hδ : 0 < δ_star) :
    ∃ N : ℕ, {ω | M * α < dist (f_hat ω) f_x ∧ dist (f_hat ω) f_x < δ_star} ⊆
      ⋃ j ∈ Finset.range N,
        {ω | (2 : ℝ) ^ j * (M * α) ≤ dist (f_hat ω) f_x ∧
          dist (f_hat ω) f_x < min δ_star ((2 : ℝ) ^ (j + 1) * (M * α))} := by
  obtain ⟨N, hN⟩ := exists_nat_gt (δ_star / (M * α))
  refine ⟨N, fun ω ⟨hlo, hhi⟩ ↦ ?_⟩
  have hMa : 0 < M * α := mul_pos hM hα
  have hN_pow : δ_star < (2 : ℝ) ^ N * (M * α) := by
    have hlt : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    calc δ_star = (δ_star / (M * α)) * (M * α) := by field_simp [hMa.ne']
      _ < (N : ℝ) * (M * α) := mul_lt_mul_of_pos_right hN hMa
      _ < (2 : ℝ) ^ N * (M * α) := mul_lt_mul_of_pos_right hlt hMa
  have hex : ∃ j : ℕ, dist (f_hat ω) f_x < (2 : ℝ) ^ (j + 1) * (M * α) :=
    ⟨N, hhi.trans (hN_pow.trans (mul_lt_mul_of_pos_right
      (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]) hMa))⟩
  let j := Nat.find hex
  have hj_lt : dist (f_hat ω) f_x < (2 : ℝ) ^ (j + 1) * (M * α) := Nat.find_spec hex
  have hj_ge : (2 : ℝ) ^ j * (M * α) ≤ dist (f_hat ω) f_x := by
    rcases eq_or_ne j 0 with hj0 | hj0
    · rw [hj0, pow_zero, one_mul]; exact hlo.le
    · have hprev : j - 1 < j := Nat.sub_lt (Nat.pos_of_ne_zero hj0) zero_lt_one
      have hnot := Nat.find_min hex hprev
      push Not at hnot
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] at hnot
  have hj_lt_N : j < N := by
    by_contra! hge
    have h2 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hge
    have hle : (2 : ℝ) ^ N * (M * α) ≤ dist (f_hat ω) f_x :=
      (mul_le_mul_of_nonneg_right h2 hMa.le).trans hj_ge
    linarith
  exact Set.mem_biUnion (Finset.mem_range.mpr hj_lt_N) ⟨hj_ge, lt_min hhi hj_lt⟩

/-- **Repaired Theorem 8 (`\label{thm:rate}`, `draft3.tex` lines 782–792) — Sharp $O_P(\alpha_n)$
Rate via Dyadic Shell Peeling**:
under Assumptions 1–13 (`\label{ass:exists}`–`\label{ass:curv}` with curvature $\gamma = 2$,
`HasBoundedLocalDudleyEntropy f_x`, and `IsLipschitzMercerSourceSmooth` of centered
cross-covariance increments), the empirical Tikhonov weak conditional Fréchet estimator achieves
the linear rate $d_Y(\hat{f}_n(x), f_\oplus(x)) = O_P(\alpha_n)$. -/
theorem empFrechetEstimator_rate_linear_isTight {Ω Ω_X Ω_Y : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω_X] [PseudoMetricSpace Ω_Y] [MeasurableSpace Ω_Y] [OpensMeasurableSpace Ω_Y]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
    [RKHS ℝ M Ω_X ℝ] {X_seq : ℕ → Ω → Ω_X} {Y_seq : ℕ → Ω → Ω_Y}
    {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y}
    (hker_meas : StronglyMeasurable (fun x : Ω_X ↦ RKHS.kerFun M x 1))
    (hXY_indep : iIndepFun (fun i ω ↦ (X_seq i ω, Y_seq i ω)) P)
    (hXY_ident : ∀ i : ℕ, IdentDistrib (fun ω ↦ (X_seq i ω, Y_seq i ω))
      (fun ω ↦ (X_0 ω, Y_0 ω)) P P)
    (hdiag2 : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1 ^ 2) P)
    (hdud : HasFiniteDudleyEntropy Ω_Y)
    (hself : IsSelfAdjoint (RKHS.centeredCovOp M X_0 P))
    (hran : ∀ y : Ω_Y,
      LinearMap.range (RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P : ℝ →ₗ[ℝ] M) ≤
        LinearMap.range (RKHS.centeredCovOp M X_0 P : M →ₗ[ℝ] M))
    {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {r : Ω_Y → M} {β : ℝ} {f_x : Ω_Y}
    (hlip : IsLipschitzMercerSourceSmooth M X_0 Y_0 P b lam r β f_x)
    (hloc_ent : HasBoundedLocalDudleyEntropy f_x)
    {ε : ℕ → ℝ} (hε : ∀ n : ℕ, 0 < ε n)
    (hα_tend : Tendsto (tikhonovRate β ε) atTop (𝓝 0))
    (x : Ω_X)
    (hsep : IsWellSeparatedMinimizer (weakFrechetObj M X_0 Y_0 P hself hran x) f_x)
    (hcurv : HasLocalCurvature (weakFrechetObj M X_0 Y_0 P hself hran x) f_x 2)
    {f_hat : ℕ → Ω → Ω_Y}
    (hf_min : ∀ n : ℕ, ∀ᵐ ω ∂P,
      IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
        (fun i : Fin n ↦ Y_seq i ω) (hε n) x) Set.univ (f_hat n ω)) :
    IsTightFamily P atTop (fun (n : ℕ) ω ↦
      (tikhonovRate β ε n)⁻¹ * dist (f_hat n ω) f_x) := by
  have hdud' := (hasFiniteDudleyEntropy_def Ω_Y).mp hdud
  have hsmooth := hlip.1
  have hsm' := (isMercerSourceSmooth_def M X_0 _ P b lam r β).mp hsmooth
  rcases hsm' with ⟨hβ0, hβ1, hlam, _, heig, hcl, hsol, _⟩
  obtain ⟨δ_ent, hδ_ent, C_ent, hCent_nn, hloc⟩ :=
    (hasBoundedLocalDudleyEntropy_def f_x).mp hloc_ent
  rcases (hasLocalCurvature_def _ f_x 2).mp hcurv with ⟨_, η_c, hη_c, C_c, hC_c, hcurv_bd⟩
  let δ_star : ℝ := min δ_ent η_c
  have hδ_star : 0 < δ_star := lt_min hδ_ent hη_c
  obtain ⟨C_d, hCd_nn⟩ := Metric.isBounded_iff.mp hdud'.1.isBounded
  have hCd_nonneg : 0 ≤ C_d :=
    (dist_self f_x).symm.trans_le (hCd_nn (Set.mem_univ _) (Set.mem_univ _))
  have hsq_bd : ∀ y z : Ω_Y, |dist z y ^ 2| ≤ C_d ^ 2 := fun y z ↦
    (abs_of_nonneg (sq_nonneg _)).trans_le
      (pow_le_pow_left₀ dist_nonneg (hCd_nn (Set.mem_univ z) (Set.mem_univ y)) 2)
  have hsq_lip : ∀ y₁ y₂ z : Ω_Y, |dist z y₁ ^ 2 - dist z y₂ ^ 2| ≤ (2 * C_d) * dist y₁ y₂ := by
    intro y₁ y₂ z
    have h1 : |dist z y₁ - dist z y₂| ≤ dist y₁ y₂ := by
      rw [dist_comm z y₁, dist_comm z y₂]; exact abs_dist_sub_le y₁ y₂ z
    rw [show dist z y₁ ^ 2 - dist z y₂ ^ 2 = (dist z y₁ - dist z y₂) * (dist z y₁ + dist z y₂)
        by ring, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    exact (mul_le_mul h1 (add_le_add (hCd_nn (Set.mem_univ _) (Set.mem_univ _))
      (hCd_nn (Set.mem_univ _) (Set.mem_univ _)))
      (add_nonneg dist_nonneg dist_nonneg) dist_nonneg).trans_eq (by ring)
  obtain ⟨C_lip, w_diff, hClip_nn, hw_diff⟩ := exists_diff_source_vec_of_lipschitz M hlip
  let C_lam : ℝ := √(∑' j : ℕ, lam j ^ 2)
  let C_r_lip : ℝ := C_lam ^ β * C_lip
  have hCr_lip_nn : 0 ≤ C_r_lip := by positivity
  have hX_id : ∀ i, IdentDistrib (X_seq i) X_0 P P := fun i ↦ (hXY_ident i).comp measurable_fst
  have hXY0_m := (hXY_ident 0).aemeasurable_snd
  have hdiag1 := integrable_kernel_diag_of_sq M hker_meas (hX_id 0).aemeasurable_snd hdiag2
  have hker_cm := hker_meas.aestronglyMeasurable.comp_aemeasurable (hX_id 0).aemeasurable_snd
  have hA_pos := RKHS.isPositive_centeredCovOp M
    (RKHS.integrable_rankOne_kerFun_centered_self M hker_cm hdiag1)
  have hr_eq : ∀ y : Ω_Y,
      r y = centeredRegOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P hself (hran y) 1 := fun y ↦
    eq_centeredRegOp_of_mem_closure_of_apply_eq M X_0 _ P hself (hran y) (hcl y) (hsol y)
  let μ := P.map (fun ω ↦ (X_0 ω, Y_0 ω))
  have hsm_ker : AEStronglyMeasurable (fun p : Ω_X × Ω_Y ↦ RKHS.kerFun M p.1 1) μ :=
    (hker_meas.comp_measurable measurable_fst).aestronglyMeasurable
  have hφ₁_lp : MemLp (fun p : Ω_X × Ω_Y ↦ RKHS.kerFun M p.1 1) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hsm_ker).mpr ((integrable_map_measure (hsm_ker.norm.pow 2)
      hXY0_m).mpr <| by
        simpa only [Pi.pow_apply, Function.comp_def, RKHS.norm_sq_kerFun_one] using hdiag1)
  have hg_m : ∀ y : Ω_Y, AEMeasurable (fun p : Ω_X × Ω_Y ↦ dist p.2 y ^ 2) μ := fun y ↦
    (((continuous_id.dist continuous_const).pow 2).measurable.comp measurable_snd).aemeasurable
  have hg_mP : ∀ y : Ω_Y, AEStronglyMeasurable (fun ω ↦ dist (Y_0 ω) y ^ 2) P := fun y ↦
    (((continuous_id.dist continuous_const).pow 2).measurable.comp_aemeasurable
      (measurable_snd.comp_aemeasurable hXY0_m)).aestronglyMeasurable
  have hcons := tendstoInMeasure_empFrechetEstimator M hker_meas hXY_indep hXY_ident hdiag2 hdud
    hself hran hsmooth hε hα_tend x hsep hf_min
  have hT_feat := empFeatureMean_norm_sub_isTight M hker_meas
    (hXY_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)) hX_id hdiag1
  have hT_cov := empCenteredCovOp_opNorm_sub_isTight M hker_meas
    (hXY_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)) hX_id hdiag2
  have hε_le : ∀ᶠ n in atTop, ε n ≤ 1 := by
    refine (hα_tend.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn ↦ ?_
    rw [tikhonovRate_def] at hn
    have hnn : 0 ≤ (ε n)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (inv_nonneg.mpr (hε n).le) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    by_contra! hgt; linarith [Real.one_le_rpow hgt.le hβ0.le]
  let v_pop : M := RKHS.kerFun M x 1 - RKHS.featureMean M X_0 P
  let S_ker : ℝ := √(∫ p : Ω_X × Ω_Y, ‖RKHS.kerFun M p.1 1‖ ^ 2 ∂μ)
  let S_one : ℝ := √(∫ _ : Ω_X × Ω_Y, ‖(1 : ℝ)‖ ^ 2 ∂μ)
  intro δ_prob hδ_prob
  obtain ⟨K_f, hKf_nn, hev_Kf⟩ := hT_feat (δ_prob / 6) (by positivity)
  obtain ⟨K_c, hKc_nn, hev_Kc⟩ := hT_cov (δ_prob / 6) (by positivity)
  have hev_cons := (ENNReal.tendsto_nhds_zero.mp ((tendstoInMeasure_iff_dist.mp hcons)
    (δ_star / 2) (half_pos hδ_star))) (ENNReal.ofReal (δ_prob / 6))
    (ENNReal.ofReal_pos.mpr (by positivity))
  -- Linear-term cap `L_det` on `{√n ‖μ̂_X - μ_X‖ ≤ K_f, √n ‖Σ̂_XX - Σ_XX‖ ≤ K_c}`:
  let V_bd : ℝ := ‖v_pop‖ + K_f
  let L_det : ℝ := C_r_lip * K_f + V_bd * (K_c * C_r_lip + C_lip + 2 * C_d * K_f)
  let K_emp : ℝ := (1 + V_bd * ‖RKHS.featureMean M X_0 P‖) * (36 * (2 * C_d) * S_one * C_ent) +
    V_bd * (36 * (2 * C_d) * S_ker * C_ent)
  have hV_nn : 0 ≤ V_bd := add_nonneg (norm_nonneg _) hKf_nn
  have hLdet_nn : 0 ≤ L_det := by positivity
  have hKemp_nn : 0 ≤ K_emp := by positivity
  let M_bd : ℝ := max (max 1 ((4 * L_det) / C_c + 1)) ((32 * (K_emp + 1)) / (C_c * δ_prob))
  have hM_pos : 0 < M_bd := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
  have hM_det : (4 * L_det) / C_c < M_bd :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_left _ _))
  have hM_emp : (32 * (K_emp + 1)) / (C_c * δ_prob) ≤ M_bd := le_max_right _ _
  refine ⟨M_bd, hM_pos.le,
    ((((hev_Kf.and hev_Kc).and hev_cons).and ((eventually_ge_atTop 1).and hε_le)).mono
      fun n ⟨⟨⟨hn_Kf, hn_Kc⟩, hn_cons⟩, ⟨hn1, hεn_le⟩⟩ ↦ ?_)⟩
  have hn_pos : 0 < n := Nat.succ_le_iff.mp hn1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  have hεn : 0 < ε n := hε n
  have hα_pos : 0 < tikhonovRate β ε n := by rw [tikhonovRate_def]; positivity
  have hinv_α_le_sqrt : (tikhonovRate β ε n)⁻¹ ≤ √(n : ℝ) := by
    rw [inv_le_comm₀ hα_pos hsqrt_pos, tikhonovRate_def]
    have h1 : (1 : ℝ) ≤ (ε n)⁻¹ := (one_le_inv₀ hεn).mpr hεn_le
    calc (√(n : ℝ))⁻¹ = 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [one_mul, Real.rpow_neg hnR.le, ← Real.sqrt_eq_rpow]
      _ ≤ (ε n)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnR.le _)
      _ ≤ ε n ^ β + (ε n)⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          le_add_of_nonneg_left (Real.rpow_nonneg hεn.le β)
  have hinv_eps_sqrt_le : (ε n)⁻¹ * (√(n : ℝ))⁻¹ ≤ tikhonovRate β ε n := by
    rw [tikhonovRate_def, Real.rpow_neg hnR.le, ← Real.sqrt_eq_rpow]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hεn.le β)
  have hinv_sqrt_le : (√(n : ℝ))⁻¹ ≤ tikhonovRate β ε n :=
    (inv_le_comm₀ hα_pos hsqrt_pos).mp hinv_α_le_sqrt
  have heps_pow_le : ε n ^ β ≤ tikhonovRate β ε n := by
    rw [tikhonovRate_def]; exact le_add_of_nonneg_right (by positivity)
  have hint_eq₁ : ∀ y : Ω_Y,
      ∫ p : Ω_X × Ω_Y, (dist p.2 y ^ 2 - dist p.2 f_x ^ 2) • RKHS.kerFun M p.1 1 ∂μ =
        ∫ ω', (dist (Y_0 ω') y ^ 2 - dist (Y_0 ω') f_x ^ 2) • RKHS.kerFun M (X_0 ω') 1 ∂P :=
    fun y ↦ integral_map hXY0_m (((hg_m y).sub (hg_m f_x)).aestronglyMeasurable.smul hsm_ker)
  have hint_eq₂ : ∀ y : Ω_Y,
      ∫ p : Ω_X × Ω_Y, (dist p.2 y ^ 2 - dist p.2 f_x ^ 2) • (1 : ℝ) ∂μ =
        ∫ ω', (dist (Y_0 ω') y ^ 2 - dist (Y_0 ω') f_x ^ 2) • (1 : ℝ) ∂P :=
    fun y ↦ integral_map hXY0_m
      (((hg_m y).sub (hg_m f_x)).aestronglyMeasurable.smul aestronglyMeasurable_const)
  let badMin : Set Ω := {ω | ¬ IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
    (fun i : Fin n ↦ Y_seq i ω) hεn x) Set.univ (f_hat n ω)}
  let badKf : Set Ω := {ω | K_f < ‖√(n : ℝ) • (empFeatureMean M (fun i : Fin n ↦ X_seq i ω) -
    RKHS.featureMean M X_0 P)‖}
  let badKc : Set Ω := {ω | K_c < ‖√(n : ℝ) • (empCenteredCovOp M (fun i : Fin n ↦ X_seq i ω) -
    RKHS.centeredCovOp M X_0 P)‖}
  let badCons : Set Ω := {ω | δ_star / 2 ≤ dist (f_hat n ω) f_x}
  obtain ⟨N_shell, hshell_sub⟩ := peeling_shell_decomp (f_hat := f_hat n) (f_x := f_x)
    hM_pos hα_pos hδ_star
  -- Shell-wise Markov probability bound for `j ∈ Finset.range N_shell`:
  have hshell_meas : ∀ j ∈ Finset.range N_shell,
      P ({ω | (2 : ℝ) ^ j * (M_bd * tikhonovRate β ε n) ≤ dist (f_hat n ω) f_x ∧
          dist (f_hat n ω) f_x < min δ_star ((2 : ℝ) ^ (j + 1) * (M_bd * tikhonovRate β ε n))} ∩
          (badMinᶜ ∩ badKfᶜ ∩ badKcᶜ)) ≤
        ENNReal.ofReal ((δ_prob / 4) * ((2 : ℝ) ^ j)⁻¹) := by
    intro j _
    let r_lo : ℝ := (2 : ℝ) ^ j * (M_bd * tikhonovRate β ε n)
    let r_hi : ℝ := min δ_star ((2 : ℝ) ^ (j + 1) * (M_bd * tikhonovRate β ε n))
    have hr_lo_pos : 0 < r_lo := by positivity
    have hr_hi_pos : 0 < r_hi := lt_min hδ_star (by positivity)
    have hr_hi_le_ent : r_hi ≤ δ_ent := (min_le_left _ _).trans (min_le_left _ _)
    have hr_hi_le_2lo : r_hi ≤ 2 * r_lo := (min_le_right _ _).trans_eq (by
      dsimp only [r_lo]; rw [pow_succ]; ring)
    obtain ⟨hball_tb, hball_int, hball_le⟩ := hloc r_hi hr_hi_pos hr_hi_le_ent
    let Z1 : Ω → ℝ := fun ω ↦ ⨆ t : Metric.ball f_x r_hi,
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (dist (Y_seq i ω) t.1 ^ 2 - dist (Y_seq i ω) f_x ^ 2) • (1 : ℝ) -
        ∫ p : Ω_X × Ω_Y, (dist p.2 t.1 ^ 2 - dist p.2 f_x ^ 2) • (1 : ℝ) ∂μ‖
    let Z2 : Ω → ℝ := fun ω ↦ ⨆ t : Metric.ball f_x r_hi,
      ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (dist (Y_seq i ω) t.1 ^ 2 - dist (Y_seq i ω) f_x ^ 2) •
          RKHS.kerFun M (X_seq i ω) 1 -
        ∫ p : Ω_X × Ω_Y, (dist p.2 t.1 ^ 2 - dist p.2 f_x ^ 2) • RKHS.kerFun M p.1 1 ∂μ‖
    have hZ1_int : Integrable Z1 P :=
      integrable_iSup_norm_hilbertEmpiricalProcess
        (P := P) (μ := μ) (S := Metric.ball f_x r_hi) (t₀ := f_x) (D := r_hi)
        (φ := fun _ : Ω_X ↦ (1 : ℝ))
        (g := fun y z ↦ dist z y ^ 2 - dist z f_x ^ 2) (B := 0) (L := 2 * C_d)
        hball_tb (Metric.mem_ball_self hr_hi_pos) (fun t ht ↦ (Metric.mem_ball.mp ht).le)
        hn_pos (fun i ↦ (hXY_ident i).aemeasurable_fst) (fun i ↦ (hXY_ident i).map_eq)
        (memLp_const (1 : ℝ)) (mul_nonneg zero_le_two hCd_nonneg)
        (fun t _ ↦ (hg_m t).sub (hg_m f_x))
        (fun z ↦ by rw [sub_self, abs_zero])
        (fun y₁ _ y₂ _ z ↦ by rw [sub_sub_sub_cancel_right]; exact hsq_lip y₁ y₂ z)
    have hZ2_int : Integrable Z2 P :=
      integrable_iSup_norm_hilbertEmpiricalProcess
        (P := P) (μ := μ) (S := Metric.ball f_x r_hi) (t₀ := f_x) (D := r_hi)
        (φ := fun x' : Ω_X ↦ RKHS.kerFun M x' 1)
        (g := fun y z ↦ dist z y ^ 2 - dist z f_x ^ 2) (B := 0) (L := 2 * C_d)
        hball_tb (Metric.mem_ball_self hr_hi_pos) (fun t ht ↦ (Metric.mem_ball.mp ht).le)
        hn_pos (fun i ↦ (hXY_ident i).aemeasurable_fst) (fun i ↦ (hXY_ident i).map_eq)
        hφ₁_lp (mul_nonneg zero_le_two hCd_nonneg)
        (fun t _ ↦ (hg_m t).sub (hg_m f_x))
        (fun z ↦ by rw [sub_self, abs_zero])
        (fun y₁ _ y₂ _ z ↦ by rw [sub_sub_sub_cancel_right]; exact hsq_lip y₁ y₂ z)
    have hZ1_bd : ∫ ω, Z1 ω ∂P ≤ (36 * (2 * C_d) * r_hi / √(n : ℝ)) * S_one * C_ent :=
      (integral_iSup_norm_hilbertEmpiricalIncrement_ball_le (P := P) (μ := μ)
        (φ := fun _ : Ω_X ↦ (1 : ℝ)) (g := fun y z ↦ dist z y ^ 2)
        hr_hi_pos hball_tb hball_int hn_pos
        (fun i ↦ (hXY_ident i).aemeasurable_fst) (hXY_indep.precomp Fin.val_injective)
        (fun i ↦ (hXY_ident i).map_eq) (memLp_const (1 : ℝ))
        (mul_nonneg zero_le_two hCd_nonneg)
        (fun t _ ↦ hg_m t) (fun y₁ _ y₂ _ z ↦ hsq_lip y₁ y₂ z)).trans
        (mul_le_mul_of_nonneg_left hball_le (by positivity))
    have hZ2_bd : ∫ ω, Z2 ω ∂P ≤ (36 * (2 * C_d) * r_hi / √(n : ℝ)) * S_ker * C_ent :=
      (integral_iSup_norm_hilbertEmpiricalIncrement_ball_le (P := P) (μ := μ)
        (φ := fun x' : Ω_X ↦ RKHS.kerFun M x' 1) (g := fun y z ↦ dist z y ^ 2)
        hr_hi_pos hball_tb hball_int hn_pos
        (fun i ↦ (hXY_ident i).aemeasurable_fst) (hXY_indep.precomp Fin.val_injective)
        (fun i ↦ (hXY_ident i).map_eq) hφ₁_lp
        (mul_nonneg zero_le_two hCd_nonneg)
        (fun t _ ↦ hg_m t) (fun y₁ _ y₂ _ z ↦ hsq_lip y₁ y₂ z)).trans
        (mul_le_mul_of_nonneg_left hball_le (by positivity))
    let Z_comb : Ω → ℝ := fun ω ↦
      (1 + V_bd * ‖RKHS.featureMean M X_0 P‖ * (ε n)⁻¹) * Z1 ω + V_bd * (ε n)⁻¹ * Z2 ω
    have hZ1_bdd : ∀ ω, BddAbove (Set.range fun t : Metric.ball f_x r_hi ↦
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (dist (Y_seq i ω) t.1 ^ 2 - dist (Y_seq i ω) f_x ^ 2) • (1 : ℝ) -
          ∫ p : Ω_X × Ω_Y, (dist p.2 t.1 ^ 2 - dist p.2 f_x ^ 2) • (1 : ℝ) ∂μ‖) := fun ω ↦ by
      refine ⟨2 * C_d * r_hi + 2 * C_d * r_hi, ?_⟩
      rintro _ ⟨t, rfl⟩; dsimp only; rw [hint_eq₂ t.1]
      simp only [smul_eq_mul, mul_one, Real.norm_eq_abs]
      have hdt : dist t.1 f_x ≤ r_hi := (Metric.mem_ball.mp t.2).le
      have h1 : |(n : ℝ)⁻¹ * ∑ i : Fin n, (dist (Y_seq i ω) t.1 ^ 2 - dist (Y_seq i ω) f_x ^ 2)| ≤
          2 * C_d * r_hi := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hnR), inv_mul_le_iff₀ hnR, mul_comm]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ ↦
            (hsq_lip t.1 f_x (Y_seq i ω)).trans
              (mul_le_mul_of_nonneg_left hdt (by positivity))).trans_eq (by simp [mul_comm]))
      have h2 : |∫ ω', (dist (Y_0 ω') t.1 ^ 2 - dist (Y_0 ω') f_x ^ 2) ∂P| ≤ 2 * C_d * r_hi := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans
          ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun ω' ↦ by
              dsimp only; rw [Real.norm_eq_abs]
              exact (hsq_lip t.1 f_x (Y_0 ω')).trans
                (mul_le_mul_of_nonneg_left hdt (by positivity)))).trans_eq
            (by rw [integral_const, probReal_univ, one_smul]))
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hZ2_bdd : ∀ ω, BddAbove (Set.range fun t : Metric.ball f_x r_hi ↦
        ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (dist (Y_seq i ω) t.1 ^ 2 - dist (Y_seq i ω) f_x ^ 2) •
            RKHS.kerFun M (X_seq i ω) 1 -
          ∫ p : Ω_X × Ω_Y, (dist p.2 t.1 ^ 2 - dist p.2 f_x ^ 2) •
            RKHS.kerFun M p.1 1 ∂μ‖) := fun ω ↦ by
      have hker_int := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hker_cm hdiag1
      refine ⟨2 * C_d * r_hi * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖RKHS.kerFun M (X_seq i ω) 1‖) +
          2 * C_d * r_hi * ∫ ω', ‖RKHS.kerFun M (X_0 ω') 1‖ ∂P, ?_⟩
      rintro _ ⟨t, rfl⟩; dsimp only; rw [hint_eq₁ t.1]
      have hdt : dist t.1 f_x ≤ r_hi := (Metric.mem_ball.mp t.2).le
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_left_comm, Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            ((hsq_lip t.1 f_x (Y_seq i ω)).trans (mul_le_mul_of_nonneg_left hdt (by positivity)))
            (norm_nonneg _))) (by positivity)
      · refine (norm_integral_le_integral_norm _).trans ?_
        have hdom : Integrable (fun ω' ↦ (2 * C_d * r_hi) * ‖RKHS.kerFun M (X_0 ω') 1‖) P :=
          hker_int.norm.const_mul _
        exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom
          (Eventually.of_forall fun ω' ↦ by
            dsimp only
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right ((hsq_lip t.1 f_x (Y_0 ω')).trans
              (mul_le_mul_of_nonneg_left hdt (by positivity))) (norm_nonneg _))).trans_eq
          (integral_const_mul _ _)
    have hZ1_nn : ∀ ω, 0 ≤ Z1 ω := fun ω ↦
      (norm_nonneg _).trans (le_ciSup (hZ1_bdd ω) ⟨f_x, Metric.mem_ball_self hr_hi_pos⟩)
    have hZ2_nn : ∀ ω, 0 ≤ Z2 ω := fun ω ↦
      (norm_nonneg _).trans (le_ciSup (hZ2_bdd ω) ⟨f_x, Metric.mem_ball_self hr_hi_pos⟩)
    have hZc_nn : ∀ ω, 0 ≤ Z_comb ω := fun ω ↦ by
      have := hZ1_nn ω; have := hZ2_nn ω; dsimp only [Z_comb]; positivity
    have hZc_int : Integrable Z_comb P :=
      (hZ1_int.const_mul _).add (hZ2_int.const_mul _)
    have hsub_Z : {ω | r_lo ≤ dist (f_hat n ω) f_x ∧ dist (f_hat n ω) f_x < r_hi} ∩
          (badMinᶜ ∩ badKfᶜ ∩ badKcᶜ) ⊆
        {ω | (C_c / 2) * r_lo ^ 2 ≤ Z_comb ω} := by
      intro ω ⟨⟨hge, hlt⟩, ⟨⟨hmin_c, hKf_c⟩, hKc_c⟩⟩
      have hmin : IsMinOn (empTikhonovObjective M (fun i : Fin n ↦ X_seq i ω)
          (fun i : Fin n ↦ Y_seq i ω) hεn x) Set.univ (f_hat n ω) :=
        not_not.mp hmin_c
      have hKf_ok : ‖√(n : ℝ) • (empFeatureMean M (fun i : Fin n ↦ X_seq i ω) -
          RKHS.featureMean M X_0 P)‖ ≤ K_f :=
        not_lt.mp hKf_c
      have hKc_ok : ‖√(n : ℝ) • (empCenteredCovOp M (fun i : Fin n ↦ X_seq i ω) -
          RKHS.centeredCovOp M X_0 P)‖ ≤ K_c :=
        not_lt.mp hKc_c
      let X_emp := fun i : Fin n ↦ X_seq i ω
      let Y_emp := fun i : Fin n ↦ Y_seq i ω
      let y := f_hat n ω
      have hy_ball : y ∈ Metric.ball f_x r_hi := Metric.mem_ball.mpr hlt
      have hy_η : dist y f_x < η_c :=
        lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_right _ _))
      have hcurv_y := hcurv_bd y hy_η
      have hopt_y := isMinOn_univ_iff.mp hmin f_x
      have hcurv_sq : C_c * dist y f_x ^ 2 ≤
          weakFrechetObj M X_0 Y_0 P hself hran x y -
            weakFrechetObj M X_0 Y_0 P hself hran x f_x := by
        simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hcurv_y
      have hdelta_ge : C_c * r_lo ^ 2 ≤
          |(empTikhonovObjective M X_emp Y_emp hεn x y -
              weakFrechetObj M X_0 Y_0 P hself hran x y) -
           (empTikhonovObjective M X_emp Y_emp hεn x f_x -
            weakFrechetObj M X_0 Y_0 P hself hran x f_x)| := by
        have h1 : C_c * r_lo ^ 2 ≤ C_c * dist y f_x ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_lo_pos.le hge 2) hC_c.le
        have h2 : weakFrechetObj M X_0 Y_0 P hself hran x y -
              weakFrechetObj M X_0 Y_0 P hself hran x f_x ≤
            -((empTikhonovObjective M X_emp Y_emp hεn x y -
                weakFrechetObj M X_0 Y_0 P hself hran x y) -
              (empTikhonovObjective M X_emp Y_emp hεn x f_x -
                weakFrechetObj M X_0 Y_0 P hself hran x f_x)) := by linarith
        exact (h1.trans (hcurv_sq.trans h2)).trans (neg_le_abs _)
      -- Bound `‖μ̂_X - μ_X‖ ≤ K_f / √n` and `‖Σ̂_XX - Σ_XX‖ ≤ K_c / √n`:
      have hfeat_le : ‖empFeatureMean M X_emp - RKHS.featureMean M X_0 P‖ ≤ K_f * (√(n : ℝ))⁻¹ := by
        rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le] at hKf_ok
        exact (le_mul_inv_iff₀ hsqrt_pos).mpr (by rwa [mul_comm])
      have hcov_le : ‖empCenteredCovOp M X_emp - RKHS.centeredCovOp M X_0 P‖ ≤
          K_c * (√(n : ℝ))⁻¹ := by
        rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le] at hKc_ok
        exact (le_mul_inv_iff₀ hsqrt_pos).mpr (by rwa [mul_comm])
      have hv_emp_le : ‖RKHS.kerFun M x 1 - empFeatureMean M X_emp‖ ≤ V_bd := by
        have h1 : RKHS.kerFun M x 1 - empFeatureMean M X_emp =
            v_pop - (empFeatureMean M X_emp - RKHS.featureMean M X_0 P) := by
          dsimp only [v_pop]; abel
        rw [h1]
        have hsq1 : (√(n : ℝ))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn1))
        exact (norm_sub_le _ _).trans (add_le_add_right
          (hfeat_le.trans (mul_le_of_le_one_right hKf_nn hsq1)) _)
      -- Decompose the increment `(J_n(y) - J(y)) - (J_n(f_x) - J(f_x))`:
      let R_op := (ContinuousLinearMap.posAddSmulEquiv (empCenteredCovOp M X_emp)
        (isPositive_empCenteredCovOp M X_emp) hεn).symm
      let u_diff : M := R_op (empCenteredCrossCovVec M X_emp (fun i ↦ dist (Y_emp i) y ^ 2) -
        empCenteredCrossCovVec M X_emp (fun i ↦ dist (Y_emp i) f_x ^ 2))
      have hmean_inc : |(n : ℝ)⁻¹ * ∑ i : Fin n, (dist (Y_emp i) y ^ 2 - dist (Y_emp i) f_x ^ 2) -
          ∫ ω', (dist (Y_0 ω') y ^ 2 - dist (Y_0 ω') f_x ^ 2) ∂P| ≤ Z1 ω := by
        have heq : |(n : ℝ)⁻¹ * ∑ i : Fin n, (dist (Y_emp i) y ^ 2 - dist (Y_emp i) f_x ^ 2) -
            ∫ ω', (dist (Y_0 ω') y ^ 2 - dist (Y_0 ω') f_x ^ 2) ∂P| =
            ‖(n : ℝ)⁻¹ • ∑ i : Fin n, (dist (Y_emp i) y ^ 2 - dist (Y_emp i) f_x ^ 2) • (1 : ℝ) -
              ∫ p : Ω_X × Ω_Y, (dist p.2 y ^ 2 - dist p.2 f_x ^ 2) • (1 : ℝ) ∂μ‖ := by
          rw [hint_eq₂ y]; simp only [smul_eq_mul, mul_one, Real.norm_eq_abs]
        exact heq.trans_le (le_ciSup (hZ1_bdd ω) ⟨y, hy_ball⟩)
      have hcross_inc : ‖(empCenteredCrossCovVec M X_emp (fun i ↦ dist (Y_emp i) y ^ 2) -
            empCenteredCrossCovVec M X_emp (fun i ↦ dist (Y_emp i) f_x ^ 2)) -
          RKHS.centeredCovOp M X_0 P (r y - r f_x)‖ ≤
          Z2 ω + ‖RKHS.featureMean M X_0 P‖ * Z1 ω + 2 * C_d * r_hi * (K_f * (√(n : ℝ))⁻¹) := by
        rw [map_sub, hsol y, hsol f_x]
        refine (empCrossCov_diff_split M hker_cm hdiag1 (fun ω' ↦ hsq_bd y (Y_0 ω'))
          (fun ω' ↦ hsq_bd f_x (Y_0 ω')) (hg_mP y)
          (hg_mP f_x) hn_pos X_emp (fun i ↦ dist (Y_emp i) y ^ 2) (fun i ↦ dist (Y_emp i) f_x ^ 2)
          (B_diff := 2 * C_d * r_hi) (fun i ↦ (hsq_lip y f_x (Y_emp i)).trans
            (mul_le_mul_of_nonneg_left hlt.le (by positivity)))).trans ?_
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact (le_of_eq (by rw [hint_eq₁ y])).trans (le_ciSup (hZ2_bdd ω) ⟨y, hy_ball⟩)
        · exact mul_le_mul_of_nonneg_left
            ((le_of_eq (by rw [hint_eq₂ y])).trans (le_ciSup (hZ1_bdd ω) ⟨y, hy_ball⟩))
            (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_left hfeat_le (by positivity)
      have hu_diff_le : ‖u_diff - (r y - r f_x)‖ ≤
          (ε n)⁻¹ * (Z2 ω + ‖RKHS.featureMean M X_0 P‖ * Z1 ω +
            2 * C_d * r_hi * (K_f * (√(n : ℝ))⁻¹)) +
          (ε n)⁻¹ * (K_c * (√(n : ℝ))⁻¹) * (C_r_lip * r_hi) +
          ε n ^ β * (C_lip * r_hi) := by
        have hbase := ContinuousLinearMap.norm_posAddSmulEquiv_symm_sub_le b hA_pos
          (isPositive_empCenteredCovOp M X_emp) hlam heig hεn hβ0 hβ1 (hw_diff y).2.2
          (empCenteredCrossCovVec M X_emp (fun i ↦ dist (Y_emp i) y ^ 2) -
            empCenteredCrossCovVec M X_emp (fun i ↦ dist (Y_emp i) f_x ^ 2))
        refine hbase.trans (add_le_add (add_le_add ?_ ?_) ?_)
        · exact mul_le_mul_of_nonneg_left hcross_inc (inv_nonneg.mpr hεn.le)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hcov_le (inv_nonneg.mpr hεn.le))
            (((hw_diff y).2.1.trans_eq (by dsimp only [C_r_lip, C_lam]; ring)).trans
              (mul_le_mul_of_nonneg_left hlt.le hCr_lip_nn))
            (norm_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_left
            ((hw_diff y).1.trans (mul_le_mul_of_nonneg_left hlt.le hClip_nn))
            (Real.rpow_nonneg hεn.le β)
      have htot_inc : |(empTikhonovObjective M X_emp Y_emp hεn x y -
            weakFrechetObj M X_0 Y_0 P hself hran x y) -
          (empTikhonovObjective M X_emp Y_emp hεn x f_x -
            weakFrechetObj M X_0 Y_0 P hself hran x f_x)| ≤
          Z_comb ω + L_det * tikhonovRate β ε n * r_hi := by
        have hint_sub : (∫ ω', dist (Y_0 ω') y ^ 2 ∂P) - ∫ ω', dist (Y_0 ω') f_x ^ 2 ∂P =
            ∫ ω', (dist (Y_0 ω') y ^ 2 - dist (Y_0 ω') f_x ^ 2) ∂P :=
          (integral_sub
            ((integrable_const (C_d ^ 2)).mono' (hg_mP y) (Eventually.of_forall fun ω' ↦ by
              rw [Real.norm_eq_abs]; exact hsq_bd y (Y_0 ω')))
            ((integrable_const (C_d ^ 2)).mono' (hg_mP f_x) (Eventually.of_forall fun ω' ↦ by
              rw [Real.norm_eq_abs]; exact hsq_bd f_x (Y_0 ω')))).symm
        have hobj_eq : (empTikhonovObjective M X_emp Y_emp hεn x y -
              weakFrechetObj M X_0 Y_0 P hself hran x y) -
            (empTikhonovObjective M X_emp Y_emp hεn x f_x -
              weakFrechetObj M X_0 Y_0 P hself hran x f_x) =
            ((n : ℝ)⁻¹ * ∑ i : Fin n, (dist (Y_emp i) y ^ 2 - dist (Y_emp i) f_x ^ 2) -
              ∫ ω', (dist (Y_0 ω') y ^ 2 - dist (Y_0 ω') f_x ^ 2) ∂P) +
            ⟪RKHS.kerFun M x 1 - empFeatureMean M X_emp, u_diff - (r y - r f_x)⟫_ℝ +
            ⟪RKHS.featureMean M X_0 P - empFeatureMean M X_emp, r y - r f_x⟫_ℝ := by
          rw [empTikhonovObjective_def, empTikhonovObjective_def, weakFrechetObj_def,
            weakFrechetObj_def, ← hr_eq y, ← hr_eq f_x]
          have hu_eq : u_diff =
              R_op (empCenteredCrossCovVec M X_emp (fun i ↦ dist (Y_emp i) y ^ 2)) -
              R_op (empCenteredCrossCovVec M X_emp (fun i ↦ dist (Y_emp i) f_x ^ 2)) :=
            map_sub R_op _ _
          have hsum_sub : (n : ℝ)⁻¹ * ∑ i : Fin n, dist (Y_emp i) y ^ 2 -
              (n : ℝ)⁻¹ * ∑ i : Fin n, dist (Y_emp i) f_x ^ 2 =
              (n : ℝ)⁻¹ * ∑ i : Fin n, (dist (Y_emp i) y ^ 2 - dist (Y_emp i) f_x ^ 2) := by
            rw [← mul_sub, ← Finset.sum_sub_distrib]
          have hinner_id :
              ⟪RKHS.kerFun M x 1 - empFeatureMean M X_emp,
                  R_op (empCenteredCrossCovVec M X_emp (fun i ↦ dist (Y_emp i) y ^ 2))⟫_ℝ -
                ⟪RKHS.kerFun M x 1 - empFeatureMean M X_emp,
                  R_op (empCenteredCrossCovVec M X_emp (fun i ↦ dist (Y_emp i) f_x ^ 2))⟫_ℝ -
                (⟪RKHS.kerFun M x 1 - RKHS.featureMean M X_0 P, r y⟫_ℝ -
                  ⟪RKHS.kerFun M x 1 - RKHS.featureMean M X_0 P, r f_x⟫_ℝ) =
              ⟪RKHS.kerFun M x 1 - empFeatureMean M X_emp, u_diff - (r y - r f_x)⟫_ℝ +
              ⟪RKHS.featureMean M X_0 P - empFeatureMean M X_emp, r y - r f_x⟫_ℝ := by
            rw [← inner_sub_right, ← hu_eq, ← inner_sub_right,
              inner_sub_right (RKHS.kerFun M x 1 - empFeatureMean M X_emp) u_diff (r y - r f_x)]
            have hv : (RKHS.kerFun M x 1 - empFeatureMean M X_emp) -
                (RKHS.kerFun M x 1 - RKHS.featureMean M X_0 P) =
                RKHS.featureMean M X_0 P - empFeatureMean M X_emp := by abel
            have hv_in : ⟪RKHS.featureMean M X_0 P - empFeatureMean M X_emp, r y - r f_x⟫_ℝ =
                ⟪RKHS.kerFun M x 1 - empFeatureMean M X_emp, r y - r f_x⟫_ℝ -
                ⟪RKHS.kerFun M x 1 - RKHS.featureMean M X_0 P, r y - r f_x⟫_ℝ := by
              rw [← hv, inner_sub_left]
            rw [hv_in]; ring
          dsimp only [R_op] at hinner_id ⊢
          linarith [hint_sub, hsum_sub, hinner_id]
        rw [hobj_eq]
        have htri : |_ + _ + _| ≤
            |(n : ℝ)⁻¹ * ∑ i : Fin n, (dist (Y_emp i) y ^ 2 - dist (Y_emp i) f_x ^ 2) -
              ∫ ω', (dist (Y_0 ω') y ^ 2 - dist (Y_0 ω') f_x ^ 2) ∂P| +
            |⟪RKHS.kerFun M x 1 - empFeatureMean M X_emp, u_diff - (r y - r f_x)⟫_ℝ| +
            |⟪RKHS.featureMean M X_0 P - empFeatureMean M X_emp, r y - r f_x⟫_ℝ| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        have hterm2 : |⟪RKHS.kerFun M x 1 - empFeatureMean M X_emp, u_diff - (r y - r f_x)⟫_ℝ| ≤
            V_bd * ((ε n)⁻¹ * (Z2 ω + ‖RKHS.featureMean M X_0 P‖ * Z1 ω +
                2 * C_d * r_hi * (K_f * (√(n : ℝ))⁻¹)) +
              (ε n)⁻¹ * (K_c * (√(n : ℝ))⁻¹) * (C_r_lip * r_hi) +
              ε n ^ β * (C_lip * r_hi)) :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul hv_emp_le hu_diff_le (norm_nonneg _) hV_nn)
        have hterm3 : |⟪RKHS.featureMean M X_0 P - empFeatureMean M X_emp, r y - r f_x⟫_ℝ| ≤
            (K_f * (√(n : ℝ))⁻¹) * (C_r_lip * r_hi) :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (by rw [norm_sub_rev]; exact hfeat_le)
              (((hw_diff y).2.1.trans_eq (by dsimp only [C_r_lip, C_lam]; ring)).trans
                (mul_le_mul_of_nonneg_left hlt.le hCr_lip_nn))
              (norm_nonneg _) (by positivity))
        have hdet_le : V_bd * ((ε n)⁻¹ * (2 * C_d * r_hi * (K_f * (√(n : ℝ))⁻¹)) +
              (ε n)⁻¹ * (K_c * (√(n : ℝ))⁻¹) * (C_r_lip * r_hi) + ε n ^ β * (C_lip * r_hi)) +
            (K_f * (√(n : ℝ))⁻¹) * (C_r_lip * r_hi) ≤
            L_det * tikhonovRate β ε n * r_hi := by
          dsimp only [L_det]
          have ha : (ε n)⁻¹ * (2 * C_d * r_hi * (K_f * (√(n : ℝ))⁻¹)) ≤
              (2 * C_d * K_f) * tikhonovRate β ε n * r_hi := by
            calc _ = (2 * C_d * K_f) * ((ε n)⁻¹ * (√(n : ℝ))⁻¹) * r_hi := by ring
              _ ≤ (2 * C_d * K_f) * tikhonovRate β ε n * r_hi :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hinv_eps_sqrt_le (by positivity)) hr_hi_pos.le
          have hb : (ε n)⁻¹ * (K_c * (√(n : ℝ))⁻¹) * (C_r_lip * r_hi) ≤
              (K_c * C_r_lip) * tikhonovRate β ε n * r_hi := by
            calc _ = (K_c * C_r_lip) * ((ε n)⁻¹ * (√(n : ℝ))⁻¹) * r_hi := by ring
              _ ≤ (K_c * C_r_lip) * tikhonovRate β ε n * r_hi :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hinv_eps_sqrt_le (by positivity)) hr_hi_pos.le
          have hc : ε n ^ β * (C_lip * r_hi) ≤ C_lip * tikhonovRate β ε n * r_hi := by
            calc _ = C_lip * (ε n ^ β) * r_hi := by ring
              _ ≤ C_lip * tikhonovRate β ε n * r_hi :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left heps_pow_le hClip_nn) hr_hi_pos.le
          have hd : (K_f * (√(n : ℝ))⁻¹) * (C_r_lip * r_hi) ≤
              (C_r_lip * K_f) * tikhonovRate β ε n * r_hi := by
            calc _ = (C_r_lip * K_f) * (√(n : ℝ))⁻¹ * r_hi := by ring
              _ ≤ (C_r_lip * K_f) * tikhonovRate β ε n * r_hi :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hinv_sqrt_le (by positivity)) hr_hi_pos.le
          have hv_sum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hc) hV_nn
          linarith
        dsimp only [Z_comb]
        linarith [htri, hmean_inc, hterm2, hterm3, hdet_le]
      -- Subtract deterministic linear piece `L_det * α_n * r_hi ≤ (C_c / 2) * r_lo ^ 2`:
      have hdet_half : L_det * tikhonovRate β ε n * r_hi ≤ (C_c / 2) * r_lo ^ 2 := by
        have hM4 : 4 * L_det ≤ C_c * M_bd :=
          ((div_lt_iff₀ hC_c).mp hM_det).le.trans_eq (mul_comm _ _)
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        calc L_det * tikhonovRate β ε n * r_hi
            ≤ L_det * tikhonovRate β ε n * (2 * r_lo) :=
              mul_le_mul_of_nonneg_left hr_hi_le_2lo (by positivity)
          _ = (2 * L_det) * tikhonovRate β ε n * r_lo := by ring
          _ ≤ ((C_c / 2) * M_bd) * tikhonovRate β ε n * r_lo := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hα_pos.le)
                hr_lo_pos.le
              linarith
          _ = (C_c / 2) * (1 * (M_bd * tikhonovRate β ε n)) * r_lo := by ring
          _ ≤ (C_c / 2) * ((2 : ℝ) ^ j * (M_bd * tikhonovRate β ε n)) * r_lo :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h2j (by positivity)) (by positivity)) hr_lo_pos.le
          _ = (C_c / 2) * r_lo ^ 2 := by dsimp only [r_lo]; ring
      change (C_c / 2) * r_lo ^ 2 ≤ Z_comb ω
      linarith [hdelta_ge, htot_inc, hdet_half]
    have hZc_exp : ∫ ω, Z_comb ω ∂P ≤ K_emp * tikhonovRate β ε n * r_hi := by
      have hadd : ∫ ω, Z_comb ω ∂P =
          (1 + V_bd * ‖RKHS.featureMean M X_0 P‖ * (ε n)⁻¹) * ∫ ω, Z1 ω ∂P +
          V_bd * (ε n)⁻¹ * ∫ ω, Z2 ω ∂P := by
        dsimp only [Z_comb]
        rw [integral_add (hZ1_int.const_mul _) (hZ2_int.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [hadd]
      have h1 : (1 + V_bd * ‖RKHS.featureMean M X_0 P‖ * (ε n)⁻¹) * (√(n : ℝ))⁻¹ ≤
          (1 + V_bd * ‖RKHS.featureMean M X_0 P‖) * tikhonovRate β ε n := by
        have ha : (√(n : ℝ))⁻¹ ≤ 1 * tikhonovRate β ε n := by rwa [one_mul]
        have hb : (V_bd * ‖RKHS.featureMean M X_0 P‖) * ((ε n)⁻¹ * (√(n : ℝ))⁻¹) ≤
            (V_bd * ‖RKHS.featureMean M X_0 P‖) * tikhonovRate β ε n :=
          mul_le_mul_of_nonneg_left hinv_eps_sqrt_le (by positivity)
        linarith
      have h2 : (V_bd * (ε n)⁻¹) * (√(n : ℝ))⁻¹ ≤ V_bd * tikhonovRate β ε n := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hinv_eps_sqrt_le hV_nn
      have hZ1' : (1 + V_bd * ‖RKHS.featureMean M X_0 P‖ * (ε n)⁻¹) * ∫ ω, Z1 ω ∂P ≤
          (1 + V_bd * ‖RKHS.featureMean M X_0 P‖) *
            (36 * (2 * C_d) * S_one * C_ent) * tikhonovRate β ε n * r_hi := by
        calc _ ≤ (1 + V_bd * ‖RKHS.featureMean M X_0 P‖ * (ε n)⁻¹) *
              ((36 * (2 * C_d) * r_hi / √(n : ℝ)) * S_one * C_ent) :=
            mul_le_mul_of_nonneg_left hZ1_bd (by positivity)
          _ = ((1 + V_bd * ‖RKHS.featureMean M X_0 P‖ * (ε n)⁻¹) * (√(n : ℝ))⁻¹) *
              (36 * (2 * C_d) * S_one * C_ent * r_hi) := by ring
          _ ≤ ((1 + V_bd * ‖RKHS.featureMean M X_0 P‖) * tikhonovRate β ε n) *
              (36 * (2 * C_d) * S_one * C_ent * r_hi) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = _ := by ring
      have hZ2' : V_bd * (ε n)⁻¹ * ∫ ω, Z2 ω ∂P ≤
          V_bd * (36 * (2 * C_d) * S_ker * C_ent) * tikhonovRate β ε n * r_hi := by
        calc _ ≤ (V_bd * (ε n)⁻¹) * ((36 * (2 * C_d) * r_hi / √(n : ℝ)) * S_ker * C_ent) :=
            mul_le_mul_of_nonneg_left hZ2_bd (by positivity)
          _ = ((V_bd * (ε n)⁻¹) * (√(n : ℝ))⁻¹) * (36 * (2 * C_d) * S_ker * C_ent * r_hi) := by
            ring
          _ ≤ (V_bd * tikhonovRate β ε n) * (36 * (2 * C_d) * S_ker * C_ent * r_hi) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by ring
      dsimp only [K_emp]; linarith
    have hmarkov := (measure_mono hsub_Z).trans
      (measure_ge_le_ofReal_integral_div hZc_nn hZc_int (a := (C_c / 2) * r_lo ^ 2) (by positivity))
    refine hmarkov.trans (ENNReal.ofReal_le_ofReal ?_)
    have hratio : (∫ ω, Z_comb ω ∂P) / ((C_c / 2) * r_lo ^ 2) ≤
        (δ_prob / 4) * ((2 : ℝ) ^ j)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      have hM_mul : 32 * (K_emp + 1) ≤ M_bd * (C_c * δ_prob) :=
        (div_le_iff₀ (mul_pos hC_c hδ_prob)).mp hM_emp
      have hnum : ∫ ω, Z_comb ω ∂P ≤ 2 * (K_emp + 1) * tikhonovRate β ε n * r_lo := by
        calc ∫ ω, Z_comb ω ∂P ≤ K_emp * tikhonovRate β ε n * r_hi := hZc_exp
          _ ≤ (K_emp + 1) * tikhonovRate β ε n * (2 * r_lo) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hα_pos.le)
              hr_hi_le_2lo hr_hi_pos.le (by positivity)
          _ = 2 * (K_emp + 1) * tikhonovRate β ε n * r_lo := by ring
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hrhs_eq : (δ_prob / 4) * ((2 : ℝ) ^ j)⁻¹ * ((C_c / 2) * r_lo ^ 2) =
          (M_bd * (C_c * δ_prob) / 8) * tikhonovRate β ε n * r_lo := by
        dsimp only [r_lo]; field_simp [h2j_pos.ne']; ring
      rw [hrhs_eq]
      refine hnum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hα_pos.le)
        hr_lo_pos.le)
      linarith
    exact hratio
  -- Combine shells with bad events (`badMin`, `badKf`, `badKc`, `badCons`):
  have hmain_sub : {ω | M_bd < ‖(tikhonovRate β ε n)⁻¹ * dist (f_hat n ω) f_x‖} ⊆
      badMin ∪ (badKf ∪ (badKc ∪ (badCons ∪
        (⋃ j ∈ Finset.range N_shell,
          {ω | (2 : ℝ) ^ j * (M_bd * tikhonovRate β ε n) ≤ dist (f_hat n ω) f_x ∧
            dist (f_hat n ω) f_x < min δ_star ((2 : ℝ) ^ (j + 1) * (M_bd * tikhonovRate β ε n))} ∩
            (badMinᶜ ∩ badKfᶜ ∩ badKcᶜ))))) := by
    intro ω hω
    by_cases h1 : ω ∈ badMin; · exact Or.inl h1
    by_cases h2 : ω ∈ badKf; · exact Or.inr (Or.inl h2)
    by_cases h3 : ω ∈ badKc; · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : ω ∈ badCons; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    right; right; right; right
    have hgt : M_bd * tikhonovRate β ε n < dist (f_hat n ω) f_x := by
      have hω_in : M_bd < ‖(tikhonovRate β ε n)⁻¹ * dist (f_hat n ω) f_x‖ := hω
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hα_pos.le) dist_nonneg)] at hω_in
      have hω'' := (lt_inv_mul_iff₀ hα_pos).mp hω_in
      linarith
    have hlt : dist (f_hat n ω) f_x < δ_star := by
      have h4' : ¬ δ_star / 2 ≤ dist (f_hat n ω) f_x := h4
      linarith
    obtain ⟨j, hj_mem, hj_in⟩ := Set.mem_iUnion₂.mp (hshell_sub ⟨hgt, hlt⟩)
    exact Set.mem_biUnion hj_mem ⟨hj_in, ⟨⟨h1, h2⟩, h3⟩⟩
  have hnull : P badMin = 0 := ae_iff.mp (hf_min n)
  have hshells_sum : P (⋃ j ∈ Finset.range N_shell,
        {ω | (2 : ℝ) ^ j * (M_bd * tikhonovRate β ε n) ≤ dist (f_hat n ω) f_x ∧
          dist (f_hat n ω) f_x < min δ_star ((2 : ℝ) ^ (j + 1) * (M_bd * tikhonovRate β ε n))} ∩
          (badMinᶜ ∩ badKfᶜ ∩ badKcᶜ)) ≤ ENNReal.ofReal (δ_prob / 2) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum hshell_meas).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (δ_prob / 4) * ∑ j ∈ Finset.range N_shell, ((2 : ℝ) ^ j)⁻¹
        ≤ (δ_prob / 4) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_two N_shell) (by positivity)
      _ = δ_prob / 2 := by ring
  have hKf_le : P badKf ≤ ENNReal.ofReal (δ_prob / 6) := hn_Kf
  have hKc_le : P badKc ≤ ENNReal.ofReal (δ_prob / 6) := hn_Kc
  calc P {ω | M_bd < ‖(tikhonovRate β ε n)⁻¹ * dist (f_hat n ω) f_x‖}
      ≤ P badMin + P (badKf ∪ (badKc ∪ (badCons ∪ _))) :=
        (measure_mono hmain_sub).trans (measure_union_le _ _)
    _ ≤ 0 + (P badKf + (P badKc + (P badCons + P (⋃ j ∈ Finset.range N_shell, _)))) := by
        rw [hnull]
        exact add_le_add_right ((measure_union_le _ _).trans (add_le_add_right
          ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)) _)) 0
    _ = P badKf + (P badKc + (P badCons + P (⋃ j ∈ Finset.range N_shell, _))) := zero_add _
    _ ≤ ENNReal.ofReal (δ_prob / 6) + (ENNReal.ofReal (δ_prob / 6) +
          (ENNReal.ofReal (δ_prob / 6) + ENNReal.ofReal (δ_prob / 2))) :=
        add_le_add hKf_le (add_le_add hKc_le (add_le_add hn_cons hshells_sum))
    _ = ENNReal.ofReal δ_prob := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end PeelingRate

/-! ### 2. Hilbert-Isometric Specialization (`O_P(α_n)` Without Assumption 12) -/

section HilbertIsometryRate

/-- On any bounded Hilbert-isometric response space `ρ : Ω_Y → H`, a vector-valued Mercer source
condition `|⟪b j, Σ_{X(ρ∘Y)} α⟫_ℝ| ≤ L_ρ * ‖α‖ * lam j ^ (2 + β)` automatically implies
`IsLipschitzMercerSourceSmooth` with `L_s = 2 * L_ρ`. -/
theorem isLipschitzMercerSourceSmooth_of_isometry {Ω Ω_X Ω_Y H : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [PseudoMetricSpace Ω_Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M] [RKHS ℝ M Ω_X ℝ]
    {X_0 : Ω → Ω_X} {Y_0 : Ω → Ω_Y} {b : HilbertBasis ℕ ℝ M} {lam : ℕ → ℝ} {r : Ω_Y → M} {β : ℝ}
    {f_x : Ω_Y} (hsmooth : IsMercerSourceSmooth M X_0 (fun y ω ↦ dist (Y_0 ω) y ^ 2) P b lam r β)
    (hmeas : AEStronglyMeasurable (fun ω ↦ RKHS.kerFun M (X_0 ω) 1) P)
    (hdiag : Integrable (fun ω ↦ RKHS.kernel M (X_0 ω) (X_0 ω) 1) P)
    {ρ : Ω_Y → H} (hρ : Isometry ρ) (hY2 : MemLp (fun ω ↦ ρ (Y_0 ω)) 2 P)
    (hcross₀ : Integrable (fun ω ↦ √(RKHS.kernel M (X_0 ω) (X_0 ω) 1) *
      dist (Y_0 ω) f_x ^ 2) P)
    {L_ρ : ℝ} (hLρ_nn : 0 ≤ L_ρ)
    (hρ_smooth : ∀ (j : ℕ) (α : H),
      |⟪b j, RKHS.centeredCrossCovOp M X_0 (fun ω ↦ ρ (Y_0 ω)) P α⟫_ℝ| ≤
        L_ρ * ‖α‖ * lam j ^ (2 + β)) :
    IsLipschitzMercerSourceSmooth M X_0 Y_0 P b lam r β f_x := by
  have hker := RKHS.integrable_kerFun_one_of_integrable_kernel_diag M hmeas hdiag
  refine ⟨hsmooth, 2 * L_ρ, by positivity, fun j y ↦ ?_⟩
  -- Express `Σ_{XU(y)} 1 - Σ_{XU(f_x)} 1 = -2 • Σ_{X(ρ∘Y)} (ρ y - ρ f_x)`:
  have hY_int : Integrable (fun ω ↦ ρ (Y_0 ω)) P := hY2.integrable one_le_two
  have hdist_f : Integrable (fun ω ↦ dist (Y_0 ω) f_x ^ 2) P := by
    have hsub := hY2.sub (memLp_const (ρ f_x))
    exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub |>.congr
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.sub_apply]; rw [← hρ.dist_eq (Y_0 ω) f_x, dist_eq_norm])
  have hdist_y : Integrable (fun ω ↦ dist (Y_0 ω) y ^ 2) P := by
    have hsub := hY2.sub (memLp_const (ρ y))
    exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub |>.congr
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.sub_apply]; rw [← hρ.dist_eq (Y_0 ω) y, dist_eq_norm])
  have hcross_ρ : Integrable (fun ω ↦ √(RKHS.kernel M (X_0 ω) (X_0 ω) 1) * ‖ρ (Y_0 ω)‖) P := by
    have hk_lp : MemLp (fun ω ↦ √(RKHS.kernel M (X_0 ω) (X_0 ω) 1)) 2 P :=
      (memLp_two_iff_integrable_sq_norm (hmeas.norm.congr (Eventually.of_forall fun ω ↦
        RKHS.norm_kerFun_one M (X_0 ω)))).mpr (hdiag.congr (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (RKHS.kernel_diag_one_nonneg M (X_0 ω))]))
    exact hk_lp.integrable_mul hY2.norm
  have hcross_y : Integrable (fun ω ↦ √(RKHS.kernel M (X_0 ω) (X_0 ω) 1) *
      dist (Y_0 ω) y ^ 2) P := by
    have hk1 : Integrable (fun ω ↦ √(RKHS.kernel M (X_0 ω) (X_0 ω) 1)) P := by
      have hm := hmeas.norm.congr (Eventually.of_forall fun ω ↦ RKHS.norm_kerFun_one M (X_0 ω))
      exact (hdiag.add (integrable_const (1 : ℝ))).mono' hm (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [sq_nonneg (√(RKHS.kernel M (X_0 ω) (X_0 ω) 1) - 1),
          Real.sq_sqrt (RKHS.kernel_diag_one_nonneg M (X_0 ω))])
    have hm := (hmeas.norm.congr (Eventually.of_forall fun ω ↦
      RKHS.norm_kerFun_one M (X_0 ω))).mul hdist_y.aestronglyMeasurable
    refine ((hcross₀.const_mul 2).add (hk1.const_mul (2 * dist f_x y ^ 2))).mono' hm
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply, Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
    have htri : dist (Y_0 ω) y ≤ dist (Y_0 ω) f_x + dist f_x y := dist_triangle _ _ _
    have hsq : dist (Y_0 ω) y ^ 2 ≤ 2 * dist (Y_0 ω) f_x ^ 2 + 2 * dist f_x y ^ 2 := by
      nlinarith [sq_nonneg (dist (Y_0 ω) f_x - dist f_x y), dist_nonneg (x := Y_0 ω) (y := y)]
    have := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg (RKHS.kernel M (X_0 ω) (X_0 ω) 1))
    linarith
  have hcc_real {W : Ω → ℝ} (hWm : AEStronglyMeasurable W P) (hW : Integrable W P)
      (hcr : Integrable (fun ω ↦ √(RKHS.kernel M (X_0 ω) (X_0 ω) 1) * ‖W ω‖) P) :
      Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
        (RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P) (W ω)) P :=
    (hcr.add (hW.norm.const_mul ‖RKHS.featureMean M X_0 P‖)).mono'
      ((InnerProductSpace.rankOne ℝ (E := M) (F := ℝ)).aestronglyMeasurable_comp₂
        (hmeas.sub aestronglyMeasurable_const) hWm) (Eventually.of_forall fun ω ↦ by
          rw [InnerProductSpace.norm_rankOne]
          have h1 : ‖RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P‖ ≤
              √(RKHS.kernel M (X_0 ω) (X_0 ω) 1) + ‖RKHS.featureMean M X_0 P‖ := by
            simpa [RKHS.norm_kerFun_one] using norm_sub_le (RKHS.kerFun M (X_0 ω) 1) _
          exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (add_mul _ _ _))
  have hcc_H {W : Ω → H} (hWm : AEStronglyMeasurable W P) (hW : Integrable W P)
      (hcr : Integrable (fun ω ↦ √(RKHS.kernel M (X_0 ω) (X_0 ω) 1) * ‖W ω‖) P) :
      Integrable (fun ω ↦ InnerProductSpace.rankOne ℝ
        (RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P) (W ω)) P :=
    (hcr.add (hW.norm.const_mul ‖RKHS.featureMean M X_0 P‖)).mono'
      ((InnerProductSpace.rankOne ℝ (E := M) (F := H)).aestronglyMeasurable_comp₂
        (hmeas.sub aestronglyMeasurable_const) hWm) (Eventually.of_forall fun ω ↦ by
          rw [InnerProductSpace.norm_rankOne]
          have h1 : ‖RKHS.kerFun M (X_0 ω) 1 - RKHS.featureMean M X_0 P‖ ≤
              √(RKHS.kernel M (X_0 ω) (X_0 ω) 1) + ‖RKHS.featureMean M X_0 P‖ := by
            simpa [RKHS.norm_kerFun_one] using norm_sub_le (RKHS.kerFun M (X_0 ω) 1) _
          exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (add_mul _ _ _))
  have hcc_y := hcc_real hdist_y.aestronglyMeasurable hdist_y
    (hcross_y.congr (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]))
  have hcc_f := hcc_real hdist_f.aestronglyMeasurable hdist_f
    (hcross₀.congr (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]))
  have hcc_ρ := hcc_H hY2.aestronglyMeasurable hY_int hcross_ρ
  set v : H := ρ y - ρ f_x
  set mX : M := RKHS.featureMean M X_0 P
  have hdiff_eq : RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P 1 -
        RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) f_x ^ 2) P 1 =
      -(2 : ℝ) • RKHS.centeredCrossCovOp M X_0 (fun ω ↦ ρ (Y_0 ω)) P v := by
    have h0 : Integrable (fun ω ↦ dist (Y_0 ω) f_x ^ 2 • (RKHS.kerFun M (X_0 ω) 1 - mX)) P :=
      ((apply ℝ M (1 : ℝ)).integrable_comp hcc_f).congr (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [apply_apply, rankOne_apply, RCLike.inner_apply, conj_trivial, one_mul])
    have h1 : Integrable (fun ω ↦ (2 * ⟪ρ (Y_0 ω), v⟫_ℝ) • (RKHS.kerFun M (X_0 ω) 1 - mX)) P :=
      (((apply ℝ M v).integrable_comp hcc_ρ).smul (2 : ℝ)).congr (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.smul_apply]; rw [apply_apply, rankOne_apply, smul_smul])
    let c : ℝ := 2 * ⟪ρ f_x, v⟫_ℝ + ‖v‖ ^ 2
    have h2 : Integrable (fun ω ↦ c • (RKHS.kerFun M (X_0 ω) 1 - mX)) P :=
      (hker.sub (integrable_const mX)).smul c
    have hz : ∫ ω, c • (RKHS.kerFun M (X_0 ω) 1 - mX) ∂P = 0 := by
      rw [integral_smul, integral_sub hker (integrable_const mX), integral_const, probReal_univ,
        one_smul]; dsimp only [mX]; rw [← RKHS.featureMean_def, sub_self, smul_zero]
    have hid (ω : Ω) : dist (Y_0 ω) y ^ 2 = (dist (Y_0 ω) f_x ^ 2 - 2 * ⟪ρ (Y_0 ω), v⟫_ℝ) + c := by
      rw [← hρ.dist_eq (Y_0 ω) y, ← hρ.dist_eq (Y_0 ω) f_x, dist_eq_norm, dist_eq_norm,
        show ρ (Y_0 ω) - ρ y = (ρ (Y_0 ω) - ρ f_x) - v by dsimp [v]; abel, norm_sub_sq_real,
        inner_sub_left]; dsimp only [c]; ring
    have heq_y : RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) y ^ 2) P 1 =
        RKHS.centeredCrossCovOp M X_0 (fun ω ↦ dist (Y_0 ω) f_x ^ 2) P 1 -
          (2 : ℝ) • RKHS.centeredCrossCovOp M X_0 (fun ω ↦ ρ (Y_0 ω)) P v := by
      rw [RKHS.centeredCrossCovOp_real_apply_one M hker hcc_y,
        RKHS.centeredCrossCovOp_real_apply_one M hker hcc_f,
        RKHS.centeredCrossCovOp_eq_uncentered_right M hker hcc_ρ,
        ContinuousLinearMap.integral_apply hcc_ρ v]
      change ∫ ω, dist (Y_0 ω) y ^ 2 • (RKHS.kerFun M (X_0 ω) 1 - mX) ∂P =
        (∫ ω, dist (Y_0 ω) f_x ^ 2 • (RKHS.kerFun M (X_0 ω) 1 - mX) ∂P) -
          (2 : ℝ) • ∫ ω, (InnerProductSpace.rankOne ℝ (RKHS.kerFun M (X_0 ω) 1 - mX)
            (ρ (Y_0 ω))) v ∂P
      simp_rw [hid, add_smul, sub_smul]
      have h01 : Integrable (fun ω ↦ dist (Y_0 ω) f_x ^ 2 • (RKHS.kerFun M (X_0 ω) 1 - mX) -
          (2 * ⟪ρ (Y_0 ω), v⟫_ℝ) • (RKHS.kerFun M (X_0 ω) 1 - mX)) P := h0.sub h1
      rw [integral_add h01 h2, integral_sub h0 h1, hz, add_zero]
      congr 1
      rw [← integral_smul (2 : ℝ)]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [rankOne_apply, smul_smul])
    rw [heq_y, sub_sub_cancel_left, neg_smul]
  rw [hdiff_eq, real_inner_smul_right, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
  have hv_norm : ‖v‖ = dist y f_x := by rw [← hρ.dist_eq y f_x, dist_eq_norm]
  calc 2 * |⟪b j, RKHS.centeredCrossCovOp M X_0 (fun ω ↦ ρ (Y_0 ω)) P v⟫_ℝ|
      ≤ 2 * (L_ρ * ‖v‖ * lam j ^ (2 + β)) := mul_le_mul_of_nonneg_left (hρ_smooth j v) zero_le_two
    _ = 2 * L_ρ * dist y f_x * lam j ^ (2 + β) := by rw [hv_norm]; ring

end HilbertIsometryRate

/-! ### 3. Sample-Size Optimal Tuning Corollaries (`draft3.tex` line 792) -/

section OptimalTuning

/-- **Optimal Tikhonov tuning rate (`draft3.tex` line 792)**:
setting $\epsilon_n = n^{-1/(2(1+\beta))}$ for $\beta > 0$ and $n \ge 1$ balances the Tikhonov bias
$\epsilon_n^\beta$ and variance $\epsilon_n^{-1} n^{-1/2}$ at
$\alpha_n = 2 n^{-\beta / (2(1+\beta))}$. -/
theorem tikhonovRate_optimal_tuning {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) :
    tikhonovRate β (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / (2 * (1 + β))))) n =
      2 * (n : ℝ) ^ (-(β / (2 * (1 + β)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1β : (0 : ℝ) < 1 + β := by linarith
  rw [tikhonovRate_def, ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le,
    ← Real.rpow_add hn_pos]
  have he1 : -(1 / (2 * (1 + β))) * β = -(β / (2 * (1 + β))) := by ring
  have he2 : -(-(1 / (2 * (1 + β)))) + -(1 / 2 : ℝ) = -(β / (2 * (1 + β))) := by
    field_simp [h1β.ne']; ring
  rw [he1, he2]; ring

/-- **Sample-size rate at $\beta = 1$ (`draft3.tex` line 792)**:
for $\epsilon_n = n^{-1/4}$ and $n \ge 1$, $\alpha_n = 2 n^{-1/4}$, matching the $O_P(n^{-1/4})$
rate of Li & Song (2017). -/
theorem tikhonovRate_beta_one_eq {n : ℕ} (hn : 1 ≤ n) :
    tikhonovRate 1 (fun k : ℕ ↦ (k : ℝ) ^ (-(1 / 4 : ℝ))) n =
      2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have h := tikhonovRate_optimal_tuning (β := 1) zero_lt_one hn
  norm_num at h ⊢
  exact h

end OptimalTuning

end Papers.arxiv_2310_07817
