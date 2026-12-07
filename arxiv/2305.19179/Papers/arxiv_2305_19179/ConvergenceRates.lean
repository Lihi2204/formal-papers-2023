module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Scieur, "Adaptive Quasi-Newton and
   Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates",
   arXiv:2305.19179 (v2), https://arxiv.org/abs/2305.19179. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19179.CubicSubproblem
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Convergence Rates for Deterministic Type I and Type II Backtracking Methods

Formalization under standard Lean axioms of the sublevel smoothness estimate, Type I and Type II
cubic subproblem coercivity and backtracking line-search termination guarantees, and deterministic
nonconvex and star-convex global convergence rates for Damien Scieur, *Adaptive Quasi-Newton and
Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates*
(`arXiv:2305.19179v2`).

## Main declarations

* `norm_gradient_sub_le_of_ball`, `apply_le_smoothness_of_sublevel`,
  `norm_hessianMatrix_sublevel_le`: sublevel Lipschitz-gradient and smoothness estimates
  (Eq. (13), `comparison_rates.tex:6-14`).
* `inner_type1Matrix_self`, `type1Model_mono_M`, `exists_isMinOn_type1Model`, `BacktrackAccept`,
  `minimal_decrease_of_accept`, `Type1BacktrackStep`, `exists_type1BacktrackStep`,
  `type1BacktrackStep_bound`, `IsType1Steps`, `IsType1BacktrackTrajectory`,
  `exists_isType1BacktrackTrajectory`, `minimal_decrease_M_bound`, `minimal_decrease_eval_count`:
  Type I subproblem attainment and backtracking line-search guarantees (Algorithm 4,
  Algorithm 3, Theorem 4).
* `type2Model_mono_M`, `exists_isMinOn_type2Model`, `Type2BacktrackAccept`,
  `Type2BacktrackStep`, `exists_type2BacktrackStep`, `type2BacktrackStep_bound`:
  Type II subproblem attainment and backtracking line-search termination (Algorithm 5).
* `nonconvexRateConst`, `rate_nonconvex`, `rate_nonconvex_of_backtrack`: global nonconvex
  stationarity rate (Theorem 5).
* `starConvexRateConst`, `rate_starconvex`, `rate_starconvex_of_backtrack`: global star-convex
  objective convergence rate (Theorem 6).

## Source notes

* `ms.tex:406` writes `2t + \log_2(M_0 / L)` for the backtracking evaluation bound, inverting the
  ratio when `M_0 < 2L`; `minimal_decrease_eval_count` proves `2t + \log_2(\max(2L, M_0) / M_0)`.
* `missingproofs.tex:875` omits a factor of `2` in front of `C_1` when splitting
  `a + b \leq \max(2a, 2b)`, and `ms.tex:412, 420` require `M_{i+1} \leq 2L` (which holds from
  backtracking only when `M_0 \leq 2L`); `rate_nonconvex` and `rate_starconvex` make
  `M (i + 1) ≤ 2 * L` explicit and `*_of_backtrack` deduce it from `M 0 ≤ 2 * L`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_19179

open Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

section SublevelSmoothness

variable {d : ℕ}

/-- Local gradient Lipschitz bound on a ball of radius `R` around `x` under `L`-Lipschitz
Hessian (`comparison_rates.tex:13`). -/
theorem norm_gradient_sub_le_of_ball {L R : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {x y : EuclideanSpace ℝ (Fin d)} (hxy : ‖y - x‖ ≤ R) :
    ‖gradient f y - gradient f x‖ ≤ (‖hessianMatrix f x‖ + L * R) * ‖y - x‖ := by
  have h1 := hf.norm_gradient_sub_sub_hessian_le x y
  have h2 : ‖TauCeti.hessianOperator f x (y - x)‖ ≤ ‖hessianMatrix f x‖ * ‖y - x‖ := by
    rw [l2_opNorm_hessianMatrix]; exact (TauCeti.hessianOperator f x).le_opNorm (y - x)
  have hL : 0 ≤ L := hf.nonneg
  have hhalf : (L / 2) * ‖y - x‖ ^ 2 ≤ (L * R) * ‖y - x‖ := by
    have h1' : (L / 2) * ‖y - x‖ ≤ L * R :=
      (mul_le_mul_of_nonneg_right (half_le_self hL) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hxy hL)
    simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right h1' (norm_nonneg (y - x))
  have htri : ‖gradient f y - gradient f x‖ ≤
      ‖gradient f y - gradient f x - TauCeti.hessianOperator f x (y - x)‖ +
        ‖TauCeti.hessianOperator f x (y - x)‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (gradient f y - gradient f x - TauCeti.hessianOperator f x (y - x))
      (TauCeti.hessianOperator f x (y - x))
  linarith only [htri, h1, h2, hhalf]

/-- Sublevel quadratic upper bound (Eq. (13),
`comparison_rates.tex:6-14`) on `{z | f z ≤ f x₀}` when `f` has `L`-Lipschitz Hessian and
sublevel radius `R` around `xStar`. -/
theorem apply_le_smoothness_of_sublevel {L R : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hf : TauCeti.HasLipschitzHessian L f)
    (hsub : HasBoundedSublevel f x₀ xStar R) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : f x ≤ f x₀) (hy : f y ≤ f x₀) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + ((‖hessianMatrix f x‖ + L * R) / 2) * ‖y - x‖ ^ 2 := by
  have hxy : ‖y - x‖ ≤ 2 * R := by
    calc ‖y - x‖ = ‖(y - xStar) - (x - xStar)‖ := by abel_nf
      _ ≤ ‖y - xStar‖ + ‖x - xStar‖ := norm_sub_le _ _
      _ ≤ 2 * R := by
        linarith only
          [(hasBoundedSublevel_iff.mp hsub).2 x hx, (hasBoundedSublevel_iff.mp hsub).2 y hy]
  have hcub := hf.apply_le_add_inner_add_half_hessian_add_cubic x y
  have hhess : ⟪TauCeti.hessianOperator f x (y - x), y - x⟫_ℝ ≤
      ‖hessianMatrix f x‖ * ‖y - x‖ ^ 2 := by
    rw [l2_opNorm_hessianMatrix]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right ((TauCeti.hessianOperator f x).le_opNorm _)
        (norm_nonneg _)).trans_eq (by ring)))
  have hrem : (L / 6) * ‖y - x‖ ^ 3 ≤ ((L * R) / 2) * ‖y - x‖ ^ 2 := by
    have hnn : 0 ≤ L * R := mul_nonneg hf.nonneg (hasBoundedSublevel_iff.mp hsub).1
    have h1 : (L / 6) * ‖y - x‖ ≤ (L * R) / 2 := by
      have hm := mul_le_mul_of_nonneg_left hxy (div_nonneg hf.nonneg (by norm_num : (0 : ℝ) ≤ 6))
      linarith only [hm, hnn]
    simpa [pow_succ, mul_assoc] using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖y - x‖)
  linarith only [hcub, hhess, hrem]

/-- Uniform Hessian operator-norm bound on the sublevel set `{x | f x ≤ f x₀}`. -/
theorem norm_hessianMatrix_sublevel_le {L R : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} (hf : TauCeti.HasLipschitzHessian L f)
    (hsub : HasBoundedSublevel f x₀ xStar R) {x : EuclideanSpace ℝ (Fin d)} (hx : f x ≤ f x₀) :
    ‖hessianMatrix f x‖ ≤ ‖hessianMatrix f xStar‖ + L * R := by
  have htri : ‖hessianMatrix f x‖ ≤
      ‖hessianMatrix f x - hessianMatrix f xStar‖ + ‖hessianMatrix f xStar‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (hessianMatrix f x - hessianMatrix f xStar) (hessianMatrix f xStar)
  linarith only [htri, hessianMatrix_sub_norm_le hf x xStar,
    mul_le_mul_of_nonneg_left ((hasBoundedSublevel_iff.mp hsub).2 x hx) hf.nonneg]

end SublevelSmoothness

section BacktrackingAndMinimalDecrease

variable {d N : ℕ}

/-- Quadratic form evaluation of `type1Matrix D G ε M`:
`⟪α, H α⟫ = ⟪D α, G α⟫ + (1 / 2) * (M * ‖D‖ * ‖ε‖) * ‖α‖ ^ 2`. -/
theorem inner_type1Matrix_self (D G : Matrix (Fin d) (Fin N) ℝ)
    (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ) (α : EuclideanSpace ℝ (Fin N)) :
    ⟪α, (type1Matrix D G ε M).toEuclideanLin α⟫_ℝ =
      ⟪D.toEuclideanLin α, G.toEuclideanLin α⟫_ℝ + ((1 : ℝ) / 2) * (M * ‖D‖ * ‖ε‖) * ‖α‖ ^ 2 := by
  rw [type1Matrix_def, ← subproblemMatrix_def, inner_subproblemMatrix_self, map_smul,
    LinearMap.smul_apply, toEuclideanLin_one_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq]; ring

/-- Monotonicity of `type1Model` in the regularization parameter `M`. -/
theorem type1Model_mono_M (f : EuclideanSpace ℝ (Fin d) → ℝ) (D G : Matrix (Fin d) (Fin N) ℝ)
    (ε : EuclideanSpace ℝ (Fin N)) {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂)
    (x : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) :
    type1Model f D G ε M₁ x α ≤ type1Model f D G ε M₂ x α := by
  rw [type1Model_def, type1Model_def, inner_type1Matrix_self, inner_type1Matrix_self]
  have ht1 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (M₁ * ‖D‖ * ‖ε‖) * ‖α‖ ^ 2) ≤
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (M₂ * ‖D‖ * ‖ε‖) * ‖α‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ ‖D‖ * ‖ε‖ * ‖α‖ ^ 2 / 4)
    linarith only [hmul]
  have ht2 : (M₁ / 6) * ‖D.toEuclideanLin α‖ ^ 3 ≤ (M₂ / 6) * ‖D.toEuclideanLin α‖ ^ 3 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM (by norm_num : (0 : ℝ) ≤ 6))
      (pow_nonneg (norm_nonneg _) 3)
  linarith only [ht1, ht2]

/-- Global attainment of a minimizer for `type1Model` when `Dᵀ * D` is invertible and `0 < M`. -/
theorem exists_isMinOn_type1Model {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D G : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D))
    (ε : EuclideanSpace ℝ (Fin N)) {M : ℝ} (hM : 0 < M) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ α : EuclideanSpace ℝ (Fin N), IsMinOn (type1Model f D G ε M x) Set.univ α := by
  let m : EuclideanSpace ℝ (Fin N) → ℝ := type1Model f D G ε M x
  by_cases hDdag : ‖pseudoInvLeft D‖ = 0
  · refine ⟨0, fun β _ ↦ ?_⟩
    have hβ : ‖β‖ ≤ 0 := by simpa [hDdag] using norm_le_opNorm_pseudoInvLeft_mul hD β
    have hβ0 : β = 0 := norm_eq_zero.mp (le_antisymm hβ (norm_nonneg β))
    rw [hβ0]; exact le_rfl
  · have hDdag_pos : 0 < ‖pseudoInvLeft D‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hDdag)
    let A : ℝ := ‖gradient f x‖
    let B : ℝ := (1 / 2) * ‖type1Matrix D G ε M‖ * ‖pseudoInvLeft D‖ ^ 2
    let R₁ : ℝ := max 1 ((6 / M) * (A + B + 1))
    let R₀ : ℝ := ‖pseudoInvLeft D‖ * R₁
    have hR₁_ge1 : 1 ≤ R₁ := le_max_left _ _
    have hR₀_nn : 0 ≤ R₀ := mul_nonneg hDdag_pos.le (zero_le_one.trans hR₁_ge1)
    have hcont : Continuous m := by
      have hlinD : Continuous (D.toEuclideanLin : EuclideanSpace ℝ (Fin N) → _) :=
        LinearMap.continuous_of_finiteDimensional _
      have hlinH : Continuous ((type1Matrix D G ε M).toEuclideanLin :
          EuclideanSpace ℝ (Fin N) → _) := LinearMap.continuous_of_finiteDimensional _
      have hfun : m = fun α ↦ f x + ⟪gradient f x, D.toEuclideanLin α⟫_ℝ +
          ((1 : ℝ) / 2) * ⟪α, (type1Matrix D G ε M).toEuclideanLin α⟫_ℝ +
          (M / 6) * ‖D.toEuclideanLin α‖ ^ 3 := funext fun α ↦ type1Model_def f D G ε M x α
      rw [hfun]; fun_prop
    have hm0 : m 0 = f x := by simp [m, type1Model_def]
    have houtside : ∀ α : EuclideanSpace ℝ (Fin N), R₀ < ‖α‖ → m 0 < m α := fun α hα ↦ by
      have hDα_gt : R₁ < ‖D.toEuclideanLin α‖ := lt_of_mul_lt_mul_left
        (lt_of_lt_of_le hα (norm_le_opNorm_pseudoInvLeft_mul hD α)) hDdag_pos.le
      let r : ℝ := ‖D.toEuclideanLin α‖
      have hr1 : 1 ≤ r := hR₁_ge1.trans hDα_gt.le
      have hlin_b : -⟪gradient f x, D.toEuclideanLin α⟫_ℝ ≤ A * r :=
        neg_le.mp (abs_le.mp (abs_real_inner_le_norm _ _)).1
      have hquad_b : -(((1 : ℝ) / 2) * ⟪α, (type1Matrix D G ε M).toEuclideanLin α⟫_ℝ) ≤
          B * r ^ 2 := by
        have habs : |⟪α, (type1Matrix D G ε M).toEuclideanLin α⟫_ℝ| ≤
            ‖type1Matrix D G ε M‖ * ‖α‖ ^ 2 :=
          (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
            (norm_toEuclideanLin_le _ _) (norm_nonneg _)).trans_eq (by ring))
        have hsq : ‖α‖ ^ 2 ≤ ‖pseudoInvLeft D‖ ^ 2 * r ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (norm_le_opNorm_pseudoInvLeft_mul hD α) 2).trans_eq
            (by ring)
        have hmul : (1 / 2) * ‖type1Matrix D G ε M‖ * ‖α‖ ^ 2 ≤ B * r ^ 2 :=
          (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by dsimp [B]; ring)
        linarith only [(abs_le.mp habs).1, hmul]
      have hpoly1 : A + B + 1 ≤ (M / 6) * r := by
        have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hDα_gt.le)
          (by positivity : 0 ≤ M / 6)
        have hcancel : (M / 6) * ((6 / M) * (A + B + 1)) = A + B + 1 := by field_simp [hM.ne']
        linarith only [hmul, hcancel]
      have hpoly3 : A * r + B * r ^ 2 + 1 ≤ (M / 6) * r ^ 3 := by
        have hr_sq : r ≤ r ^ 2 := by simpa [sq] using mul_le_mul_of_nonneg_left hr1 (by positivity)
        have h1_sq : 1 ≤ r ^ 2 := one_le_pow₀ hr1
        calc A * r + B * r ^ 2 + 1 ≤ A * r ^ 2 + B * r ^ 2 + r ^ 2 :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr_sq (norm_nonneg _)) le_rfl) h1_sq
          _ = (A + B + 1) * r ^ 2 := by ring
          _ ≤ ((M / 6) * r) * r ^ 2 := mul_le_mul_of_nonneg_right hpoly1 (sq_nonneg r)
          _ = (M / 6) * r ^ 3 := by ring
      rw [hm0, show m α = type1Model f D G ε M x α from rfl, type1Model_def]
      linarith only [hlin_b, hquad_b, hpoly3]
    obtain ⟨αStar, _, hmin⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀).exists_isMinOn
        ⟨0, Metric.mem_closedBall_self hR₀_nn⟩ hcont.continuousOn
    refine ⟨αStar, fun β _ ↦ ?_⟩
    by_cases hmem : β ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀
    · exact hmin hmem
    · have hgt : R₀ < ‖β‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
      exact (hmin (Metric.mem_closedBall_self hR₀_nn)).trans (houtside β hgt).le

/-- Acceptance condition for a Type I backtracking step at smoothness `M`: `x_plus = x + D α`,
`α` globally minimizes `type1Model f D G ε M x`, and `f x_plus ≤ type1Model f D G ε M x α`. -/
@[expose]
def BacktrackAccept (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (M : ℝ) (α : EuclideanSpace ℝ (Fin N)) (x_plus : EuclideanSpace ℝ (Fin d)) : Prop :=
  x_plus = x + (dirMatrix y z).toEuclideanLin α ∧
    IsMinOn (type1Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x)
      Set.univ α ∧
    f x_plus ≤ type1Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x α

theorem backtrackAccept_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (M : ℝ) (α : EuclideanSpace ℝ (Fin N)) (x_plus : EuclideanSpace ℝ (Fin d)) :
    BacktrackAccept f y z x M α x_plus =
      (x_plus = x + (dirMatrix y z).toEuclideanLin α ∧
        IsMinOn (type1Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x)
          Set.univ α ∧
        f x_plus ≤
          type1Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x α) := by
  with_unfolding_all rfl

@[simp, grind =]
theorem backtrackAccept_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {y z : Fin N → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {α : EuclideanSpace ℝ (Fin N)} {x_plus : EuclideanSpace ℝ (Fin d)} :
    BacktrackAccept f y z x M α x_plus ↔
      x_plus = x + (dirMatrix y z).toEuclideanLin α ∧
        IsMinOn (type1Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x)
          Set.univ α ∧
        f x_plus ≤
          type1Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x α := by
  with_unfolding_all exact Iff.rfl

/-- Sufficient decrease (Theorem 4, `missingproofs.tex:832-853`): any
accepted Type I step with `0 ≤ M` satisfies `f x_plus ≤ f x - (M / 12) * ‖x_plus - x‖ ^ 3`. -/
theorem minimal_decrease_of_accept {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {y z : Fin N → EuclideanSpace ℝ (Fin d)} {x x_plus : EuclideanSpace ℝ (Fin d)}
    {M : ℝ} (hM : 0 ≤ M) {α : EuclideanSpace ℝ (Fin N)}
    (hacc : BacktrackAccept f y z x M α x_plus) :
    f x_plus ≤ f x - (M / 12) * ‖x_plus - x‖ ^ 3 := by
  obtain ⟨hx_eq, hmin, hle⟩ := backtrackAccept_iff.mp hacc
  set D := dirMatrix y z; set G := gradDiffMatrix f y z
  set ε := errorVector y z x; set H := type1Matrix D G ε M
  have hfo_α := congrArg (fun v ↦ ⟪v, α⟫_ℝ) (type1Model_first_order hmin)
  have h1 : ⟪Dᵀ.toEuclideanLin (gradient f x), α⟫_ℝ = ⟪gradient f x, D.toEuclideanLin α⟫_ℝ := by
    rw [inner_toEuclideanLin_left, Matrix.transpose_transpose]
  have h2 : ⟪(Dᵀ * D).toEuclideanLin α, α⟫_ℝ = ‖D.toEuclideanLin α‖ ^ 2 := by
    rw [← toEuclideanLin_mul_apply, inner_toEuclideanLin_left, Matrix.transpose_transpose,
      real_inner_self_eq_norm_sq]
  have hpow : ((M / 2) * ‖D.toEuclideanLin α‖) * ‖D.toEuclideanLin α‖ ^ 2 =
      (M / 2) * ‖D.toEuclideanLin α‖ ^ 3 := by ring
  rw [inner_zero_left, inner_add_left, inner_add_left, real_inner_smul_left, h1, h2, hpow] at hfo_α
  have hso := type1Model_second_order hM hmin α
  have hH_symm : ⟪H.toEuclideanLin α, α⟫_ℝ = ⟪α, H.toEuclideanLin α⟫_ℝ := real_inner_comm _ _
  have hstep : type1Model f D G ε M x α ≤ f x - (M / 12) * ‖D.toEuclideanLin α‖ ^ 3 := by
    rw [type1Model_def]; linarith only [hfo_α, hso, hH_symm, hpow]
  rw [show x_plus - x = D.toEuclideanLin α by rw [hx_eq, add_sub_cancel_left]]
  exact hle.trans hstep

/-- Nonincreasing objective value along any accepted Type I step with `0 ≤ M`. -/
theorem apply_le_of_backtrackAccept {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {y z : Fin N → EuclideanSpace ℝ (Fin d)} {x x_plus : EuclideanSpace ℝ (Fin d)}
    {M : ℝ} (hM : 0 ≤ M) {α : EuclideanSpace ℝ (Fin N)}
    (hacc : BacktrackAccept f y z x M α x_plus) : f x_plus ≤ f x := by
  have hdec := minimal_decrease_of_accept hM hacc
  linarith only [hdec, show 0 ≤ (M / 12) * ‖x_plus - x‖ ^ 3 by positivity]

/-- Strict backtracking doubling step (Algorithm 4, `ms.tex:347-359`): performs `k ≥ 1`
evaluations `2^0 * M_in, ..., 2^(k-1) * M_in = M_out`, stopping at the least index where
`BacktrackAccept` holds. -/
@[expose]
def Type1BacktrackStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (M_in : ℝ) (k : ℕ) (M_out : ℝ) (α : EuclideanSpace ℝ (Fin N))
    (x_plus : EuclideanSpace ℝ (Fin d)) : Prop :=
  1 ≤ k ∧ M_out = (2 : ℝ) ^ (k - 1) * M_in ∧ BacktrackAccept f y z x M_out α x_plus ∧
    ∀ j : ℕ, j < k - 1 → ¬ ∃ β x', BacktrackAccept f y z x ((2 : ℝ) ^ j * M_in) β x'

theorem type1BacktrackStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (M_in : ℝ) (k : ℕ) (M_out : ℝ) (α : EuclideanSpace ℝ (Fin N))
    (x_plus : EuclideanSpace ℝ (Fin d)) :
    Type1BacktrackStep f y z x M_in k M_out α x_plus =
      (1 ≤ k ∧ M_out = (2 : ℝ) ^ (k - 1) * M_in ∧ BacktrackAccept f y z x M_out α x_plus ∧
        ∀ j : ℕ, j < k - 1 → ¬ ∃ β x', BacktrackAccept f y z x ((2 : ℝ) ^ j * M_in) β x') := by
  with_unfolding_all rfl

@[simp, grind =]
theorem type1BacktrackStep_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {y z : Fin N → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    {M_in : ℝ} {k : ℕ} {M_out : ℝ} {α : EuclideanSpace ℝ (Fin N)}
    {x_plus : EuclideanSpace ℝ (Fin d)} :
    Type1BacktrackStep f y z x M_in k M_out α x_plus ↔
      1 ≤ k ∧ M_out = (2 : ℝ) ^ (k - 1) * M_in ∧ BacktrackAccept f y z x M_out α x_plus ∧
        ∀ j : ℕ, j < k - 1 → ¬ ∃ β x', BacktrackAccept f y z x ((2 : ℝ) ^ j * M_in) β x' := by
  with_unfolding_all exact Iff.rfl

private lemma exists_backtrackAccept_of_le {L M : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (x : EuclideanSpace ℝ (Fin d))
    (hM_pos : 0 < M) (hLM : L ≤ M) :
    ∃ β x', BacktrackAccept f y z x M β x' := by
  obtain ⟨β, hmin⟩ := exists_isMinOn_type1Model hD (errorVector y z x) hM_pos x
  have hup := (type1_upper_bound hf y z x β).trans
    (type1Model_mono_M f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) hLM x β)
  exact ⟨β, x + (dirMatrix y z).toEuclideanLin β, rfl, hmin, hup⟩

/-- Termination of `Type1BacktrackStep` whenever `f` has `L`-Lipschitz Hessian, `Dᵀ * D` is
invertible, and `0 < M_in`. -/
theorem exists_type1BacktrackStep {L M_in : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (x : EuclideanSpace ℝ (Fin d))
    (hM_in : 0 < M_in) :
    ∃ k M_out α x_plus, Type1BacktrackStep f y z x M_in k M_out α x_plus := by
  classical
  let P : ℕ → Prop := fun j ↦ ∃ β x', BacktrackAccept f y z x ((2 : ℝ) ^ j * M_in) β x'
  obtain ⟨n, hn⟩ := exists_nat_gt (L / M_in)
  have hL_le : L ≤ (2 : ℝ) ^ n * M_in :=
    ((div_lt_iff₀ hM_in).mp (hn.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le))).le
  have hPn : P n := exists_backtrackAccept_of_le hf hD x (by positivity) hL_le
  let j₀ := Nat.find ⟨n, hPn⟩
  obtain ⟨α, x_plus, hacc⟩ := Nat.find_spec ⟨n, hPn⟩
  refine ⟨j₀ + 1, (2 : ℝ) ^ j₀ * M_in, α, x_plus, Nat.succ_pos j₀, rfl, hacc, fun j hj ↦ ?_⟩
  exact Nat.find_min ⟨n, hPn⟩ (Nat.lt_of_lt_of_le hj (by simp [j₀]))

/-- Whenever backtracking performs `2 ≤ k` trials, `M_out < 2 * L`. -/
theorem type1BacktrackStep_lt_two_mul_of_two_le {L M_in : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) {x x_plus : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {M_out : ℝ} {α : EuclideanSpace ℝ (Fin N)}
    (hM_in : 0 < M_in) (hk : 2 ≤ k) (hstep : Type1BacktrackStep f y z x M_in k M_out α x_plus) :
    M_out < 2 * L := by
  obtain ⟨-, hM_eq, -, hfail⟩ := type1BacktrackStep_iff.mp hstep
  have hlt : (2 : ℝ) ^ (k - 2) * M_in < L := by
    by_contra hge
    exact hfail (k - 2) (by omega)
      (exists_backtrackAccept_of_le hf hD x (by positivity) (not_lt.mp hge))
  rw [hM_eq, show k - 1 = (k - 2) + 1 by omega, pow_succ']; linarith only [hlt]

/-- Single-step backtracking smoothness bound: `M_out < max (2 * L) (2 * M_in)`. -/
theorem type1BacktrackStep_bound {L M_in : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) {x x_plus : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {M_out : ℝ} {α : EuclideanSpace ℝ (Fin N)}
    (hM_in : 0 < M_in) (hstep : Type1BacktrackStep f y z x M_in k M_out α x_plus) :
    M_out < max (2 * L) (2 * M_in) := by
  by_cases hk : k = 1
  · obtain ⟨-, hM_eq, -⟩ := type1BacktrackStep_iff.mp hstep
    rw [hM_eq, hk, Nat.sub_self, pow_zero, one_mul]
    exact lt_of_lt_of_le (by linarith only [hM_in]) (le_max_right _ _)
  · have hk2 : 2 ≤ k := by have hk1 := (type1BacktrackStep_iff.mp hstep).1; omega
    exact lt_of_lt_of_le (type1BacktrackStep_lt_two_mul_of_two_le hf hD hM_in hk2 hstep)
      (le_max_left _ _)

/-- Accepted Type I trajectory predicate: `t` outer iterations satisfying `BacktrackAccept`. -/
@[expose]
def IsType1Steps (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (M : ℕ → ℝ) (α : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) : Prop :=
  ∀ i : ℕ, i < t → BacktrackAccept f (y i) (z i) (x i) (M (i + 1)) (α i) (x (i + 1))

theorem isType1Steps_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (M : ℕ → ℝ) (α : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    IsType1Steps f x y z M α t =
      (∀ i : ℕ, i < t → BacktrackAccept f (y i) (z i) (x i) (M (i + 1)) (α i) (x (i + 1))) := by
  with_unfolding_all rfl

@[simp, grind =]
theorem isType1Steps_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {α : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ} :
    IsType1Steps f x y z M α t ↔
      ∀ i : ℕ, i < t → BacktrackAccept f (y i) (z i) (x i) (M (i + 1)) (α i) (x (i + 1)) := by
  with_unfolding_all exact Iff.rfl

/-- Backtracking Type I trajectory (Algorithm 3, `ms.tex:335-345`) with initial
trial smoothness `M i / 2` at outer step `i`. -/
@[expose]
def IsType1BacktrackTrajectory (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (M : ℕ → ℝ) (k : ℕ → ℕ) (α : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) : Prop :=
  ∀ i : ℕ, i < t →
    Type1BacktrackStep f (y i) (z i) (x i) (M i / 2) (k i) (M (i + 1)) (α i) (x (i + 1))

theorem isType1BacktrackTrajectory_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (M : ℕ → ℝ) (k : ℕ → ℕ) (α : ℕ → EuclideanSpace ℝ (Fin N)) (t : ℕ) :
    IsType1BacktrackTrajectory f x y z M k α t =
      (∀ i : ℕ, i < t →
        Type1BacktrackStep f (y i) (z i) (x i) (M i / 2) (k i) (M (i + 1)) (α i) (x (i + 1))) := by
  with_unfolding_all rfl

@[simp, grind =]
theorem isType1BacktrackTrajectory_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {k : ℕ → ℕ} {α : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ} :
    IsType1BacktrackTrajectory f x y z M k α t ↔
      ∀ i : ℕ, i < t →
        Type1BacktrackStep f (y i) (z i) (x i) (M i / 2) (k i) (M (i + 1)) (α i) (x (i + 1)) := by
  with_unfolding_all exact Iff.rfl

theorem IsType1BacktrackTrajectory.isType1Steps {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {k : ℕ → ℕ} {α : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ}
    (htraj : IsType1BacktrackTrajectory f x y z M k α t) : IsType1Steps f x y z M α t :=
  fun i hi ↦ (htraj i hi).2.2.1

theorem IsType1BacktrackTrajectory.pos_M {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {k : ℕ → ℕ} {α : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ}
    (hM0 : 0 < M 0) (htraj : IsType1BacktrackTrajectory f x y z M k α t) :
    ∀ i ≤ t, 0 < M i := fun i hi ↦ by
  induction i with
  | zero => exact hM0
  | succ i ih =>
    rw [(htraj i (Nat.lt_of_succ_le hi)).2.1]
    have hMi := ih (Nat.le_of_succ_le hi); positivity

private noncomputable def type1LoopState {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f)
    (dirPair : ℕ → EuclideanSpace ℝ (Fin d) →
      (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
    (hdir : ∀ i x, IsUnit ((dirMatrix (dirPair i x).1 (dirPair i x).2)ᵀ *
      dirMatrix (dirPair i x).1 (dirPair i x).2))
    (x₀ : EuclideanSpace ℝ (Fin d)) {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ℕ → Σ' (_ : EuclideanSpace ℝ (Fin d)) (M : ℝ), 0 < M
  | 0 => ⟨x₀, M₀, hM₀⟩
  | i + 1 =>
    let st := type1LoopState hf dirPair hdir x₀ hM₀ i
    let ex := exists_type1BacktrackStep hf (hdir i st.1) st.1 (half_pos st.2.2)
    ⟨ex.choose_spec.choose_spec.choose_spec.choose, ex.choose_spec.choose, by
      have hspec := ex.choose_spec.choose_spec.choose_spec.choose_spec
      rw [hspec.2.1]
      exact mul_pos (pow_pos (by norm_num) _) (half_pos st.2.2)⟩

/-- Existence of a full Type I backtracking trajectory (Algorithm 3,
`ms.tex:335-345`) for any direction update oracle keeping `D_tᵀ * D_t` invertible. -/
theorem exists_isType1BacktrackTrajectory {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f)
    (dirPair : ℕ → EuclideanSpace ℝ (Fin d) →
      (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)))
    (hdir : ∀ i x, IsUnit ((dirMatrix (dirPair i x).1 (dirPair i x).2)ᵀ *
      dirMatrix (dirPair i x).1 (dirPair i x).2))
    (x₀ : EuclideanSpace ℝ (Fin d)) {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin d)) (y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d))
      (M : ℕ → ℝ) (k : ℕ → ℕ) (α : ℕ → EuclideanSpace ℝ (Fin N)),
      x 0 = x₀ ∧ M 0 = M₀ ∧
      (∀ i, y i = (dirPair i (x i)).1 ∧ z i = (dirPair i (x i)).2) ∧
      ∀ t, IsType1BacktrackTrajectory f x y z M k α t := by
  let st := type1LoopState hf dirPair hdir x₀ hM₀
  let x : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦ (st i).1
  let M : ℕ → ℝ := fun i ↦ (st i).2.1
  let y : ℕ → Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ (dirPair i (x i)).1
  let z : ℕ → Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ (dirPair i (x i)).2
  let k : ℕ → ℕ := fun i ↦
    (exists_type1BacktrackStep hf (hdir i (x i)) (x i) (half_pos (st i).2.2)).choose
  let α : ℕ → EuclideanSpace ℝ (Fin N) := fun i ↦
    (exists_type1BacktrackStep hf (hdir i (x i)) (x i)
      (half_pos (st i).2.2)).choose_spec.choose_spec.choose
  refine ⟨x, y, z, M, k, α, rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩, fun t i _ ↦ ?_⟩
  exact (exists_type1BacktrackStep hf (hdir i (x i)) (x i)
    (half_pos (st i).2.2)).choose_spec.choose_spec.choose_spec.choose_spec

theorem apply_le_init_of_isType1Steps {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {α : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ}
    (hM : ∀ i < t, 0 ≤ M (i + 1)) (hsteps : IsType1Steps f x y z M α t) :
    ∀ i ≤ t, f (x i) ≤ f (x 0) := fun i hi ↦ by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have hlt := Nat.lt_of_succ_le hi
    exact (apply_le_of_backtrackAccept (hM i hlt) (hsteps i hlt)).trans (ih (Nat.le_of_succ_le hi))

/-- Dichotomy along a backtracking Type I trajectory (Theorem 4,
`ms.tex:404`): for each `i < t`, either `M (i + 1) < 2 * L` or `M (i + 1) = M 0 / 2 ^ (i + 1)`. -/
theorem backtrack_M_dichotomy {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {k : ℕ → ℕ} {α : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ}
    (hM0 : 0 < M 0) (hD : ∀ i < t, IsUnit ((dirMatrix (y i) (z i))ᵀ * dirMatrix (y i) (z i)))
    (htraj : IsType1BacktrackTrajectory f x y z M k α t) :
    ∀ i < t, M (i + 1) < 2 * L ∨ M (i + 1) = M 0 / (2 : ℝ) ^ (i + 1) := fun i hi ↦ by
  induction i with
  | zero =>
    have hstep := htraj 0 hi
    by_cases hk : k 0 = 1
    · right; rw [hstep.2.1, hk, Nat.sub_self, pow_zero, one_mul, pow_one]
    · have hk2 : 2 ≤ k 0 := by have := hstep.1; omega
      exact Or.inl (type1BacktrackStep_lt_two_mul_of_two_le hf (hD 0 hi) (by positivity) hk2 hstep)
  | succ i ih =>
    have hi' : i < t := Nat.lt_trans (Nat.lt_succ_self i) hi
    have hstep := htraj (i + 1) hi
    have hMi : 0 < M (i + 1) := htraj.pos_M hM0 (i + 1) hi'
    by_cases hk : k (i + 1) = 1
    · have hhalf : M (i + 1 + 1) = M (i + 1) / 2 := by
        rw [hstep.2.1, hk, Nat.sub_self, pow_zero, one_mul]
      rcases ih hi' with hlt | heq
      · exact Or.inl (by rw [hhalf]; linarith only [hlt, hMi])
      · right; rw [hhalf, heq, pow_succ]; ring
    · have hk2 : 2 ≤ k (i + 1) := by have := hstep.1; omega
      exact Or.inl
        (type1BacktrackStep_lt_two_mul_of_two_le hf (hD (i + 1) hi) (by positivity) hk2 hstep)

/-- Smoothness parameter bound (Theorem 4, `ms.tex:404`): along a
backtracking trajectory of length `t + 1` with `0 < M 0`, `M (t + 1) < max (2 * L) (M 0 / 2 ^ t)`.
-/
theorem minimal_decrease_M_bound {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {k : ℕ → ℕ} {α : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ}
    (hM0 : 0 < M 0)
    (hD : ∀ i < t + 1, IsUnit ((dirMatrix (y i) (z i))ᵀ * dirMatrix (y i) (z i)))
    (htraj : IsType1BacktrackTrajectory f x y z M k α (t + 1)) :
    M (t + 1) < max (2 * L) (M 0 / (2 : ℝ) ^ t) := by
  rcases backtrack_M_dichotomy hf hM0 hD htraj t (Nat.lt_succ_self t) with hlt | heq
  · exact lt_of_lt_of_le hlt (le_max_left _ _)
  · have hpos : 0 < M 0 / (2 : ℝ) ^ t := by positivity
    have hstrict : M 0 / (2 : ℝ) ^ (t + 1) < M 0 / (2 : ℝ) ^ t := by
      rw [pow_succ, show M 0 / ((2 : ℝ) ^ t * 2) = (M 0 / (2 : ℝ) ^ t) / 2 by ring]
      linarith only [hpos]
    exact heq ▸ lt_of_lt_of_le hstrict (le_max_right _ _)

/-- Corollary: when `M 0 ≤ 2 * L`, every backtracking parameter satisfies `M (i + 1) < 2 * L`. -/
theorem IsType1BacktrackTrajectory.M_lt_two_mul_of_init_le {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {k : ℕ → ℕ} {α : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ}
    (hM0 : 0 < M 0) (hM0_le : M 0 ≤ 2 * L)
    (hD : ∀ i < t, IsUnit ((dirMatrix (y i) (z i))ᵀ * dirMatrix (y i) (z i)))
    (htraj : IsType1BacktrackTrajectory f x y z M k α t) :
    ∀ i < t, M (i + 1) < 2 * L := fun i hi ↦ by
  rcases backtrack_M_dichotomy hf hM0 hD htraj i hi with hlt | heq
  · exact hlt
  · have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos i)
    have h1 : M 0 / (2 : ℝ) ^ (i + 1) ≤ M 0 / 2 := by gcongr
    linarith only [heq, h1, show M 0 / 2 < M 0 by linarith only [hM0], hM0_le]

/-- Exact telescoping identity for cumulative backtracking evaluations:
`∑ i ∈ Finset.range t, (k i : ℝ) = 2 * t + Real.logb 2 (M t / M 0)`. -/
theorem sum_backtrack_steps_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {k : ℕ → ℕ} {α : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ}
    (hM0 : 0 < M 0) (htraj : IsType1BacktrackTrajectory f x y z M k α t) :
    (∑ i ∈ Finset.range t, (k i : ℝ)) = 2 * (t : ℝ) + Real.logb 2 (M t / M 0) := by
  have hterm : ∀ i ∈ Finset.range t,
      (k i : ℝ) = 2 + (Real.logb 2 (M (i + 1)) - Real.logb 2 (M i)) := fun i hi ↦ by
    have hi' : i < t := Finset.mem_range.mp hi
    have hstep := htraj i hi'
    have hMi : 0 < M i := htraj.pos_M hM0 i hi'.le
    have hMi1 : 0 < M (i + 1) := htraj.pos_M hM0 (i + 1) hi'
    have hpow_eq : (2 : ℝ) ^ k i = 4 * (M (i + 1) / M i) := by
      have hk1 : k i = (k i - 1) + 1 := (Nat.sub_add_cancel hstep.1).symm
      calc (2 : ℝ) ^ k i = (2 : ℝ) ^ ((k i - 1) + 1) := by conv_lhs => rw [hk1]
        _ = 2 * (2 : ℝ) ^ (k i - 1) := pow_succ' 2 (k i - 1)
        _ = 4 * (((2 : ℝ) ^ (k i - 1) * (M i / 2)) / M i) := by field_simp [hMi.ne']; ring
        _ = 4 * (M (i + 1) / M i) := by rw [← hstep.2.1]
    have hlog : (k i : ℝ) = Real.logb 2 ((2 : ℝ) ^ k i) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [hlog, hpow_eq, Real.logb_mul (by norm_num) (div_pos hMi1 hMi).ne',
      Real.logb_div hMi1.ne' hMi.ne', show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_range_sub (fun i ↦ Real.logb 2 (M i)),
    Real.logb_div (htraj.pos_M hM0 t le_rfl).ne' hM0.ne']; ring

/-- Repaired cumulative backtracking evaluation bound (Theorem 4,
`ms.tex:406`): `∑ i ∈ Finset.range t, (k i : ℝ) ≤ 2 * t + Real.logb 2 (max (2 * L) (M 0) / M 0)`.
-/
theorem minimal_decrease_eval_count {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {k : ℕ → ℕ} {α : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ}
    (hM0 : 0 < M 0) (hD : ∀ i < t, IsUnit ((dirMatrix (y i) (z i))ᵀ * dirMatrix (y i) (z i)))
    (htraj : IsType1BacktrackTrajectory f x y z M k α t) :
    (∑ i ∈ Finset.range t, (k i : ℝ)) ≤
      2 * (t : ℝ) + Real.logb 2 (max (2 * L) (M 0) / M 0) := by
  rw [sum_backtrack_steps_eq hM0 htraj]
  have hMt_le : M t ≤ max (2 * L) (M 0) := by
    cases t with
    | zero => exact le_max_right _ _
    | succ t' =>
      have hbd := minimal_decrease_M_bound hf hM0 hD htraj
      have hpow : M 0 / (2 : ℝ) ^ t' ≤ M 0 :=
        div_le_self hM0.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      exact hbd.le.trans (max_le (le_max_left _ _) (hpow.trans (le_max_right _ _)))
  have hlog : Real.logb 2 (M t / M 0) ≤ Real.logb 2 (max (2 * L) (M 0) / M 0) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos (htraj.pos_M hM0 t le_rfl) hM0)
      (div_le_div_of_nonneg_right hMt_le hM0.le)
  linarith only [hlog]

/-- Monotonicity of `type2Model` in the regularization parameter `M` when `0 ≤ ε i` for all `i`. -/
theorem type2Model_mono_M (f : EuclideanSpace ℝ (Fin d) → ℝ) (D G : Matrix (Fin d) (Fin N) ℝ)
    {ε : EuclideanSpace ℝ (Fin N)} (hε : ∀ i, 0 ≤ ε i) {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂)
    (x : EuclideanSpace ℝ (Fin d)) (α : EuclideanSpace ℝ (Fin N)) :
    type2Model f D G ε M₁ x α ≤ type2Model f D G ε M₂ x α := by
  rw [type2Model_def, type2Model_def]
  have hnn : 0 ≤ (∑ i : Fin N, |α i| * ε i) + ‖D.toEuclideanLin α‖ ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hε i)) (sq_nonneg _)
  have hdiv : M₁ / 2 ≤ M₂ / 2 := div_le_div_of_nonneg_right hM zero_le_two
  linarith only [mul_le_mul_of_nonneg_right hdiv hnn]

/-- Global attainment of a minimizer for `type2Model` when `Dᵀ * D` is invertible and `0 < M`. -/
theorem exists_isMinOn_type2Model {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {D G : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D))
    (ε : EuclideanSpace ℝ (Fin N)) {M : ℝ} (hM : 0 < M) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ α : EuclideanSpace ℝ (Fin N), IsMinOn (type2Model f D G ε M x) Set.univ α := by
  let m : EuclideanSpace ℝ (Fin N) → ℝ := type2Model f D G ε M x
  by_cases hDdag : ‖pseudoInvLeft D‖ = 0
  · refine ⟨0, fun β _ ↦ ?_⟩
    have hβ : ‖β‖ ≤ 0 := by simpa [hDdag] using norm_le_opNorm_pseudoInvLeft_mul hD β
    have hβ0 : β = 0 := norm_eq_zero.mp (le_antisymm hβ (norm_nonneg β))
    rw [hβ0]; exact le_rfl
  · have hDdag_pos : 0 < ‖pseudoInvLeft D‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hDdag)
    let C : ℝ := ‖pseudoInvLeft D‖ * ‖ε‖
    let R₁ : ℝ := max 1 (C + (2 / M) * (‖gradient f x‖ + 1))
    let R₀ : ℝ := ‖pseudoInvLeft D‖ * R₁
    have hR₁_ge1 : 1 ≤ R₁ := le_max_left _ _
    have hR₀_nn : 0 ≤ R₀ := mul_nonneg hDdag_pos.le (zero_le_one.trans hR₁_ge1)
    have hcont : Continuous m := by
      have hlinD : Continuous (D.toEuclideanLin : EuclideanSpace ℝ (Fin N) → _) :=
        LinearMap.continuous_of_finiteDimensional _
      have hlinG : Continuous (G.toEuclideanLin : EuclideanSpace ℝ (Fin N) → _) :=
        LinearMap.continuous_of_finiteDimensional _
      have hfun : m = fun α ↦ ‖gradient f x + G.toEuclideanLin α‖ +
          (M / 2) * ((∑ i : Fin N, |α i| * ε i) + ‖D.toEuclideanLin α‖ ^ 2) :=
        funext fun α ↦ type2Model_def f D G ε M x α
      rw [hfun]; fun_prop
    have hm0 : m 0 = ‖gradient f x‖ := by simp [m, type2Model_def]
    have houtside : ∀ α : EuclideanSpace ℝ (Fin N), R₀ < ‖α‖ → m 0 < m α := fun α hα ↦ by
      have hDα_gt : R₁ < ‖D.toEuclideanLin α‖ := lt_of_mul_lt_mul_left
        (lt_of_lt_of_le hα (norm_le_opNorm_pseudoInvLeft_mul hD α)) hDdag_pos.le
      let r : ℝ := ‖D.toEuclideanLin α‖
      have hr_pos : 0 < r := (zero_lt_one.trans_le hR₁_ge1).trans hDα_gt
      have hsum_lb : -(C * r) ≤ ∑ i : Fin N, |α i| * ε i := by
        have h1 : |∑ i : Fin N, |α i| * ε i| ≤ ∑ i : Fin N, |α i| * |ε i| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [abs_mul, abs_abs]
        have h2 : ∑ i : Fin N, |α i| * |ε i| ≤ ‖α‖ * ‖ε‖ := by
          have := sum_abs_mul_le_norm_mul_norm α (WithLp.toLp 2 fun i ↦ |ε i|)
          simpa [EuclideanSpace.norm_eq] using this
        have h3 : ‖α‖ * ‖ε‖ ≤ C * r := by
          have := mul_le_mul_of_nonneg_right (norm_le_opNorm_pseudoInvLeft_mul hD α) (norm_nonneg ε)
          exact this.trans_eq (by dsimp [C, r]; ring)
        linarith only [(abs_le.mp (h1.trans (h2.trans h3))).1]
      have hquad_gt : ‖gradient f x‖ + 1 < (M / 2) * (r ^ 2 - C * r) := by
        have hdiff : (2 / M) * (‖gradient f x‖ + 1) < r - C := by
          linarith only [le_max_right (1 : ℝ) (C + (2 / M) * (‖gradient f x‖ + 1)), hDα_gt]
        have hmul1 := mul_lt_mul_of_pos_left hdiff (by positivity : 0 < (M / 2) * r)
        have hid : ((M / 2) * r) * ((2 / M) * (‖gradient f x‖ + 1)) =
            (‖gradient f x‖ + 1) * r := by field_simp [hM.ne']
        have h1_lt : ‖gradient f x‖ + 1 ≤ (‖gradient f x‖ + 1) * r := by
          simpa using mul_le_mul_of_nonneg_left (hR₁_ge1.trans hDα_gt.le) (by positivity)
        have hr_eq : ((M / 2) * r) * (r - C) = (M / 2) * (r ^ 2 - C * r) := by ring
        linarith only [hmul1, hid, h1_lt, hr_eq]
      have hmul_lb := mul_le_mul_of_nonneg_left hsum_lb (by positivity : 0 ≤ M / 2)
      rw [hm0, show m α = type2Model f D G ε M x α from rfl, type2Model_def]
      linarith only [norm_nonneg (gradient f x + G.toEuclideanLin α), hmul_lb, hquad_gt]
    obtain ⟨αStar, _, hmin⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀).exists_isMinOn
        ⟨0, Metric.mem_closedBall_self hR₀_nn⟩ hcont.continuousOn
    refine ⟨αStar, fun β _ ↦ ?_⟩
    by_cases hmem : β ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀
    · exact hmin hmem
    · have hgt : R₀ < ‖β‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
      exact (hmin (Metric.mem_closedBall_self hR₀_nn)).trans (houtside β hgt).le

/-- Acceptance condition for a Type II backtracking step (Algorithm 5, `ms.tex:360-365`)
at smoothness `M`: `x_plus = x + D α`, `α` globally minimizes `type2Model f D G ε M x`, and
`‖∇f x_plus‖ ≤ type2Model f D G ε M x α`. -/
@[expose]
def Type2BacktrackAccept (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (M : ℝ) (α : EuclideanSpace ℝ (Fin N)) (x_plus : EuclideanSpace ℝ (Fin d)) : Prop :=
  x_plus = x + (dirMatrix y z).toEuclideanLin α ∧
    IsMinOn (type2Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x)
      Set.univ α ∧
    ‖gradient f x_plus‖ ≤
      type2Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x α

theorem type2BacktrackAccept_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (M : ℝ) (α : EuclideanSpace ℝ (Fin N)) (x_plus : EuclideanSpace ℝ (Fin d)) :
    Type2BacktrackAccept f y z x M α x_plus =
      (x_plus = x + (dirMatrix y z).toEuclideanLin α ∧
        IsMinOn (type2Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x)
          Set.univ α ∧
        ‖gradient f x_plus‖ ≤
          type2Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x α) := by
  with_unfolding_all rfl

@[simp, grind =]
theorem type2BacktrackAccept_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {y z : Fin N → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    {M : ℝ} {α : EuclideanSpace ℝ (Fin N)} {x_plus : EuclideanSpace ℝ (Fin d)} :
    Type2BacktrackAccept f y z x M α x_plus ↔
      x_plus = x + (dirMatrix y z).toEuclideanLin α ∧
        IsMinOn (type2Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x)
          Set.univ α ∧
        ‖gradient f x_plus‖ ≤
          type2Model f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) M x α := by
  with_unfolding_all exact Iff.rfl

/-- Strict backtracking doubling step for the Type II subroutine (Algorithm 5,
`ms.tex:360-365`): performs `k ≥ 1` evaluations `2^0 * M_in, ..., 2^(k-1) * M_in = M_out`,
stopping at the least index where `Type2BacktrackAccept` holds. -/
@[expose]
def Type2BacktrackStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (M_in : ℝ) (k : ℕ) (M_out : ℝ) (α : EuclideanSpace ℝ (Fin N))
    (x_plus : EuclideanSpace ℝ (Fin d)) : Prop :=
  1 ≤ k ∧ M_out = (2 : ℝ) ^ (k - 1) * M_in ∧ Type2BacktrackAccept f y z x M_out α x_plus ∧
    ∀ j : ℕ, j < k - 1 → ¬ ∃ β x', Type2BacktrackAccept f y z x ((2 : ℝ) ^ j * M_in) β x'

theorem type2BacktrackStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (M_in : ℝ) (k : ℕ) (M_out : ℝ) (α : EuclideanSpace ℝ (Fin N))
    (x_plus : EuclideanSpace ℝ (Fin d)) :
    Type2BacktrackStep f y z x M_in k M_out α x_plus =
      (1 ≤ k ∧ M_out = (2 : ℝ) ^ (k - 1) * M_in ∧
        Type2BacktrackAccept f y z x M_out α x_plus ∧
        ∀ j : ℕ, j < k - 1 →
          ¬ ∃ β x', Type2BacktrackAccept f y z x ((2 : ℝ) ^ j * M_in) β x') := by
  with_unfolding_all rfl

@[simp, grind =]
theorem type2BacktrackStep_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {y z : Fin N → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    {M_in : ℝ} {k : ℕ} {M_out : ℝ} {α : EuclideanSpace ℝ (Fin N)}
    {x_plus : EuclideanSpace ℝ (Fin d)} :
    Type2BacktrackStep f y z x M_in k M_out α x_plus ↔
      1 ≤ k ∧ M_out = (2 : ℝ) ^ (k - 1) * M_in ∧
        Type2BacktrackAccept f y z x M_out α x_plus ∧
        ∀ j : ℕ, j < k - 1 →
          ¬ ∃ β x', Type2BacktrackAccept f y z x ((2 : ℝ) ^ j * M_in) β x' := by
  with_unfolding_all exact Iff.rfl

private lemma exists_type2BacktrackAccept_of_le {L M : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (x : EuclideanSpace ℝ (Fin d))
    (hM_pos : 0 < M) (hLM : L ≤ M) :
    ∃ β x', Type2BacktrackAccept f y z x M β x' := by
  obtain ⟨β, hmin⟩ := exists_isMinOn_type2Model hD (errorVector y z x) hM_pos x
  have hup := (type2_upper_bound hf y z x β).trans
    (type2Model_mono_M f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector_nonneg y z x) hLM x β)
  exact ⟨β, x + (dirMatrix y z).toEuclideanLin β, rfl, hmin, hup⟩

/-- Termination of `Type2BacktrackStep` (Algorithm 5) whenever `f` has `L`-Lipschitz
Hessian, `Dᵀ * D` is invertible, and `0 < M_in`. -/
theorem exists_type2BacktrackStep {L M_in : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) (x : EuclideanSpace ℝ (Fin d))
    (hM_in : 0 < M_in) :
    ∃ k M_out α x_plus, Type2BacktrackStep f y z x M_in k M_out α x_plus := by
  classical
  let P : ℕ → Prop := fun j ↦ ∃ β x', Type2BacktrackAccept f y z x ((2 : ℝ) ^ j * M_in) β x'
  obtain ⟨n, hn⟩ := exists_nat_gt (L / M_in)
  have hL_le : L ≤ (2 : ℝ) ^ n * M_in :=
    ((div_lt_iff₀ hM_in).mp (hn.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le))).le
  have hPn : P n := exists_type2BacktrackAccept_of_le hf hD x (by positivity) hL_le
  let j₀ := Nat.find ⟨n, hPn⟩
  obtain ⟨α, x_plus, hacc⟩ := Nat.find_spec ⟨n, hPn⟩
  refine ⟨j₀ + 1, (2 : ℝ) ^ j₀ * M_in, α, x_plus, Nat.succ_pos j₀, rfl, hacc, fun j hj ↦ ?_⟩
  exact Nat.find_min ⟨n, hPn⟩ (Nat.lt_of_lt_of_le hj (by simp [j₀]))

/-- Whenever Type II backtracking performs `2 ≤ k` trials, `M_out < 2 * L`. -/
theorem type2BacktrackStep_lt_two_mul_of_two_le {L M_in : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) {x x_plus : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {M_out : ℝ} {α : EuclideanSpace ℝ (Fin N)}
    (hM_in : 0 < M_in) (hk : 2 ≤ k)
    (hstep : Type2BacktrackStep f y z x M_in k M_out α x_plus) :
    M_out < 2 * L := by
  obtain ⟨-, hM_eq, -, hfail⟩ := type2BacktrackStep_iff.mp hstep
  have hlt : (2 : ℝ) ^ (k - 2) * M_in < L := by
    by_contra hge
    exact hfail (k - 2) (by omega)
      (exists_type2BacktrackAccept_of_le hf hD x (by positivity) (not_lt.mp hge))
  rw [hM_eq, show k - 1 = (k - 2) + 1 by omega, pow_succ']; linarith only [hlt]

/-- Single-step Type II backtracking smoothness bound: `M_out < max (2 * L) (2 * M_in)`. -/
theorem type2BacktrackStep_bound {L M_in : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) {y z : Fin N → EuclideanSpace ℝ (Fin d)}
    (hD : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z)) {x x_plus : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {M_out : ℝ} {α : EuclideanSpace ℝ (Fin N)}
    (hM_in : 0 < M_in) (hstep : Type2BacktrackStep f y z x M_in k M_out α x_plus) :
    M_out < max (2 * L) (2 * M_in) := by
  by_cases hk : k = 1
  · obtain ⟨-, hM_eq, -⟩ := type2BacktrackStep_iff.mp hstep
    rw [hM_eq, hk, Nat.sub_self, pow_zero, one_mul]
    exact lt_of_lt_of_le (by linarith only [hM_in]) (le_max_right _ _)
  · have hk2 : 2 ≤ k := by have hk1 := (type2BacktrackStep_iff.mp hstep).1; omega
    exact lt_of_lt_of_le (type2BacktrackStep_lt_two_mul_of_two_le hf hD hM_in hk2 hstep)
      (le_max_left _ _)

end BacktrackingAndMinimalDecrease

section NonconvexConvergenceRate

variable {d N : ℕ}

/-- Constant `C₁` in Theorem 5 (`ms.tex:417`). -/
def nonconvexRateConst (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (L δ κ : ℝ) (t : ℕ) : ℝ :=
  δ * L * ((κ + 2 * κ ^ 2) / 2) +
    Finset.sup' (Finset.range (t + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
      fun i ↦ ‖(1 - gramProj (dirMatrix (y i) (z i))) * hessianMatrix f (x i) *
        gramProj (dirMatrix (y i) (z i))‖

theorem nonconvexRateConst_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (L δ κ : ℝ) (t : ℕ) :
    nonconvexRateConst f y z x L δ κ t =
      δ * L * ((κ + 2 * κ ^ 2) / 2) +
        Finset.sup' (Finset.range (t + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
          fun i ↦ ‖(1 - gramProj (dirMatrix (y i) (z i))) * hessianMatrix f (x i) *
            gramProj (dirMatrix (y i) (z i))‖ := by with_unfolding_all rfl

theorem nonconvexRateConst_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d))
    {L δ κ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (t : ℕ) :
    0 ≤ nonconvexRateConst f y z x L δ κ t := by
  rw [nonconvexRateConst_def]
  have hsup := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun i ↦ ‖(1 - gramProj (dirMatrix (y i) (z i))) * hessianMatrix f (x i) *
      gramProj (dirMatrix (y i) (z i))‖) (Finset.mem_range.mpr (Nat.succ_pos t)))
  exact add_nonneg (by positivity) hsup

/-- **Nonconvex convergence rate** (Theorem 5, `ms.tex:411-418`,
`missingproofs.tex:858-910`), with `2 * C₁` from `a + b ≤ max (2a) (2b)` and `M (i + 1) ≤ 2 * L`.
-/
theorem rate_nonconvex {L M_min δ κ f_star : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hL : 0 < L)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {α : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ}
    (ht : 1 ≤ t) (hN : 0 < N) (hM_min : 0 < M_min)
    (hM_low : ∀ i < t, M_min ≤ M (i + 1)) (hM_upp : ∀ i < t, M (i + 1) ≤ 2 * L)
    (hsteps : IsType1Steps f x y z M α t)
    (hP : ∀ i < t, ReqProjectorGrad f (dirMatrix (y i) (z i)) (x i))
    (hε : ∀ i < t, ReqBoundedEpsilon (dirMatrix (y i) (z i)) (errorVector (y i) (z i) (x i)) δ)
    (hκ : ∀ i < t, ReqBoundedCond (dirMatrix (y i) (z i)) κ)
    (hlow : ∀ i ≤ t, f_star ≤ f (x i)) :
    let C₁ := nonconvexRateConst f y z x L δ κ t
    Finset.inf' (Finset.Icc 1 t) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
        (fun i ↦ ‖gradient f (x i)‖) ≤
      max ((3 * L / (t : ℝ) ^ ((2 : ℝ) / 3)) *
          (12 * (f (x 0) - f_star) / M_min) ^ ((2 : ℝ) / 3))
        (((2 * C₁) / (t : ℝ) ^ ((1 : ℝ) / 3)) *
          (12 * (f (x 0) - f_star) / M_min) ^ ((1 : ℝ) / 3)) := by
  intro C₁
  set g_min := Finset.inf' (Finset.Icc 1 t) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
    (fun i ↦ ‖gradient f (x i)‖)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have h0_lt : 0 < t := Nat.lt_of_lt_of_le Nat.zero_lt_one ht
  have hδ : 0 ≤ δ := (reqBoundedEpsilon_iff.mp (hε 0 h0_lt)).1
  have hκ_nn : 0 ≤ κ := (condNumber_nonneg _).trans (reqBoundedCond_iff.mp (hκ 0 h0_lt)).2
  have hC₁_nn : 0 ≤ C₁ := nonconvexRateConst_nonneg f y z x hL.le hδ hκ_nn t
  have hdec_all : ∀ i < t, 0 ≤ M (i + 1) := fun i hi ↦ hM_min.le.trans (hM_low i hi)
  have hΔ_nn : 0 ≤ f (x 0) - f_star :=
    sub_nonneg.mpr ((hlow t le_rfl).trans (apply_le_init_of_isType1Steps hdec_all hsteps t le_rfl))
  by_cases hg0 : g_min = 0
  · rw [hg0]; exact le_max_of_le_left (by positivity)
  · have hg_pos : 0 < g_min :=
      lt_of_le_of_ne (Finset.le_inf' _ _ fun i _ ↦ norm_nonneg _) (Ne.symm hg0)
    have hstep_grad : ∀ i < t,
        g_min ≤ ((3 * L) / 2) * ‖x (i + 1) - x i‖ ^ 2 + C₁ * ‖x (i + 1) - x i‖ := fun i hi ↦ by
      have hacc := hsteps i hi
      have hMi1 : 0 ≤ M (i + 1) := hdec_all i hi
      have hD_unit := (reqBoundedCond_iff.mp (hκ i hi)).1
      have hgrad := cor_bound_depend_gamma_grad_next hf hN hD_unit hMi1 (hP i hi)
        (type1Model_first_order hacc.2.1)
      dsimp only at hgrad
      have hdiff : x (i + 1) - x i = (dirMatrix (y i) (z i)).toEuclideanLin (α i) := by
        rw [hacc.1, add_sub_cancel_left]
      rw [← hacc.1, ← hdiff] at hgrad
      have hg_le : g_min ≤ ‖gradient f (x (i + 1))‖ :=
        Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨Nat.succ_pos i, hi⟩)
      have hD_pos : 0 < ‖dirMatrix (y i) (z i)‖ := lt_of_le_of_ne (norm_nonneg _)
        (l2_opNorm_ne_zero_of_isUnit_transpose_mul_self hN hD_unit).symm
      have hC_term1 : (‖errorVector (y i) (z i) (x i)‖ / ‖dirMatrix (y i) (z i)‖) *
            ((L + M (i + 1) * condNumber (dirMatrix (y i) (z i))) / 2) *
            condNumber (dirMatrix (y i) (z i)) ≤ δ * L * ((κ + 2 * κ ^ 2) / 2) := by
        have hmk : M (i + 1) * condNumber (dirMatrix (y i) (z i)) ≤ (2 * L) * κ :=
          mul_le_mul (hM_upp i hi) (reqBoundedCond_iff.mp (hκ i hi)).2
            (condNumber_nonneg _) (by linarith only [hL])
        have hinner : (L + M (i + 1) * condNumber (dirMatrix (y i) (z i))) / 2 ≤
            (L + (2 * L) * κ) / 2 := by linarith only [hmk]
        have hinner_nn : 0 ≤ (L + M (i + 1) * condNumber (dirMatrix (y i) (z i))) / 2 :=
          div_nonneg (add_nonneg hL.le (mul_nonneg hMi1 (condNumber_nonneg _))) zero_le_two
        have hκ_prod_nn : 0 ≤ (‖errorVector (y i) (z i) (x i)‖ / ‖dirMatrix (y i) (z i)‖) *
            ((L + M (i + 1) * condNumber (dirMatrix (y i) (z i))) / 2) :=
          mul_nonneg (div_nonneg (norm_nonneg _) hD_pos.le) hinner_nn
        have h1 := mul_le_mul
          ((div_le_iff₀ hD_pos).mpr (reqBoundedEpsilon_iff.mp (hε i hi)).2)
          hinner hinner_nn hδ
        have h2 := mul_le_mul h1 (reqBoundedCond_iff.mp (hκ i hi)).2
          (condNumber_nonneg _) (by positivity)
        exact h2.trans_eq (by ring)
      have hC_term2 := Finset.le_sup' (fun j ↦ ‖(1 - gramProj (dirMatrix (y j) (z j))) *
          hessianMatrix f (x j) * gramProj (dirMatrix (y j) (z j))‖)
        (Finset.mem_range.mpr (Nat.lt_trans hi (Nat.lt_succ_self t)))
      have hC_le : (‖errorVector (y i) (z i) (x i)‖ / ‖dirMatrix (y i) (z i)‖) *
            ((L + M (i + 1) * condNumber (dirMatrix (y i) (z i))) / 2) *
            condNumber (dirMatrix (y i) (z i)) +
          ‖(1 - gramProj (dirMatrix (y i) (z i))) * hessianMatrix f (x i) *
            gramProj (dirMatrix (y i) (z i))‖ ≤ C₁ := by
        dsimp only [C₁]; rw [nonconvexRateConst_def]; exact add_le_add hC_term1 hC_term2
      have hb1 : ((L + M (i + 1)) / 2) * ‖x (i + 1) - x i‖ ^ 2 ≤
          ((3 * L) / 2) * ‖x (i + 1) - x i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hM_upp i hi]) (sq_nonneg _)
      have hb2 := mul_le_mul_of_nonneg_left hC_le (norm_nonneg (x (i + 1) - x i))
      linarith only [hg_le, hgrad, hb1, hb2]
    let m : ℝ := if C₁ = 0 then (g_min / (3 * L)) ^ ((3 : ℝ) / 2) else
      min ((g_min / (3 * L)) ^ ((3 : ℝ) / 2)) ((g_min / (2 * C₁)) ^ 3)
    have hm_le : ∀ i < t, m ≤ ‖x (i + 1) - x i‖ ^ 3 := fun i hi ↦ by
      have hs := hstep_grad i hi
      have hmax : g_min ≤ max (3 * L * ‖x (i + 1) - x i‖ ^ 2) (2 * C₁ * ‖x (i + 1) - x i‖) := by
        rcases le_total (((3 * L) / 2) * ‖x (i + 1) - x i‖ ^ 2)
            (C₁ * ‖x (i + 1) - x i‖) with hle | hle
        · exact le_max_of_le_right (by linarith only [hs, hle])
        · exact le_max_of_le_left (by linarith only [hs, hle])
      have hcase1 : g_min ≤ 3 * L * ‖x (i + 1) - x i‖ ^ 2 →
          (g_min / (3 * L)) ^ ((3 : ℝ) / 2) ≤ ‖x (i + 1) - x i‖ ^ 3 := fun h1 ↦ by
        have hrpow := Real.rpow_le_rpow (by positivity)
          ((div_le_iff₀' (by positivity : 0 < 3 * L)).mpr h1) (by norm_num : (0 : ℝ) ≤ 3 / 2)
        refine hrpow.trans_eq ?_
        rw [← Real.rpow_natCast ‖x (i + 1) - x i‖ 2, ← Real.rpow_mul (norm_nonneg _),
          show (2 : ℕ) * ((3 : ℝ) / 2) = 3 by norm_num, ← Real.rpow_natCast _ 3]; norm_num
      by_cases hC0 : C₁ = 0
      · simp only [m, hC0, ↓reduceIte]; rw [hC0, mul_zero, zero_mul] at hmax
        rcases le_max_iff.mp hmax with ha | hb
        · exact hcase1 ha
        · exact False.elim (hg_pos.not_ge hb)
      · simp only [m, hC0, ↓reduceIte]
        have hC_pos : 0 < C₁ := lt_of_le_of_ne hC₁_nn (Ne.symm hC0)
        rcases le_max_iff.mp hmax with h1 | h2
        · exact (min_le_left _ _).trans (hcase1 h1)
        · exact (min_le_right _ _).trans (pow_le_pow_left₀ (by positivity)
            ((div_le_iff₀' (by positivity : 0 < 2 * C₁)).mpr h2) 3)
    have hsum_step : ∀ i ∈ Finset.range t, (M_min / 12) * m ≤ f (x i) - f (x (i + 1)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hMi1 : 0 ≤ M (i + 1) := hdec_all i hi'
      have hdec := minimal_decrease_of_accept hMi1 (hsteps i hi')
      have hm_nn : 0 ≤ m := by dsimp only [m]; split_ifs <;> positivity
      have hmul := mul_le_mul
        (div_le_div_of_nonneg_right (hM_low i hi') (by norm_num : (0 : ℝ) ≤ 12))
        (hm_le i hi') hm_nn (by positivity)
      linarith only [hdec, hmul]
    have htel := Finset.sum_le_sum hsum_step
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub'] at htel
    have hm_bound : m ≤ (12 * (f (x 0) - f_star)) / ((t : ℝ) * M_min) := by
      rw [le_div_iff₀ (mul_pos ht_pos hM_min)]; linarith only [htel, hlow t le_rfl]
    have hbranch1 : (g_min / (3 * L)) ^ ((3 : ℝ) / 2) ≤
          (12 * (f (x 0) - f_star)) / ((t : ℝ) * M_min) →
        g_min ≤ (3 * L / (t : ℝ) ^ ((2 : ℝ) / 3)) *
          (12 * (f (x 0) - f_star) / M_min) ^ ((2 : ℝ) / 3) := fun hm1 ↦ by
      have hr := Real.rpow_le_rpow (by positivity) hm1 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hlhs : ((g_min / (3 * L)) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = g_min / (3 * L) := by
        rw [← Real.rpow_mul (by positivity), show ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 by norm_num,
          Real.rpow_one]
      have hrhs : ((12 * (f (x 0) - f_star)) / ((t : ℝ) * M_min)) ^ ((2 : ℝ) / 3) =
          (12 * (f (x 0) - f_star) / M_min) ^ ((2 : ℝ) / 3) / (t : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [show (12 * (f (x 0) - f_star)) / ((t : ℝ) * M_min) =
            (12 * (f (x 0) - f_star) / M_min) / (t : ℝ) by ring,
          Real.div_rpow (by positivity) ht_pos.le]
      rw [hlhs, hrhs] at hr
      exact ((div_le_iff₀ (by positivity : 0 < 3 * L)).mp hr).trans_eq (by ring)
    by_cases hC0 : C₁ = 0
    · simp only [m, hC0, ↓reduceIte] at hm_bound; exact le_max_of_le_left (hbranch1 hm_bound)
    · simp only [m, hC0, ↓reduceIte] at hm_bound
      have hC_pos : 0 < C₁ := lt_of_le_of_ne hC₁_nn (Ne.symm hC0)
      rcases le_or_gt ((g_min / (3 * L)) ^ ((3 : ℝ) / 2)) ((g_min / (2 * C₁)) ^ 3) with hle | hgt
      · rw [min_eq_left hle] at hm_bound; exact le_max_of_le_left (hbranch1 hm_bound)
      · rw [min_eq_right hgt.le, ← Real.rpow_natCast _ 3] at hm_bound
        have hr := Real.rpow_le_rpow (by positivity) hm_bound (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have hlhs : ((g_min / (2 * C₁)) ^ ((3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 3) = g_min / (2 * C₁) := by
          rw [← Real.rpow_mul (by positivity), show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num,
            Real.rpow_one]
        have hrhs : ((12 * (f (x 0) - f_star)) / ((t : ℝ) * M_min)) ^ ((1 : ℝ) / 3) =
            (12 * (f (x 0) - f_star) / M_min) ^ ((1 : ℝ) / 3) / (t : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [show (12 * (f (x 0) - f_star)) / ((t : ℝ) * M_min) =
              (12 * (f (x 0) - f_star) / M_min) / (t : ℝ) by ring,
            Real.div_rpow (by positivity) ht_pos.le]
        rw [hlhs, hrhs] at hr
        exact le_max_of_le_right
          (((div_le_iff₀ (by positivity : 0 < 2 * C₁)).mp hr).trans_eq (by ring))

/-- Nonconvex convergence rate corollary along a backtracking Type I trajectory with
`0 < M 0 ≤ 2 * L`. -/
theorem rate_nonconvex_of_backtrack {L M_min δ κ f_star : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (hL : 0 < L)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {k : ℕ → ℕ} {α : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ}
    (ht : 1 ≤ t) (hN : 0 < N) (hM0 : 0 < M 0) (hM0_le : M 0 ≤ 2 * L)
    (hM_min : 0 < M_min) (hM_low : ∀ i < t, M_min ≤ M (i + 1))
    (htraj : IsType1BacktrackTrajectory f x y z M k α t)
    (hP : ∀ i < t, ReqProjectorGrad f (dirMatrix (y i) (z i)) (x i))
    (hε : ∀ i < t, ReqBoundedEpsilon (dirMatrix (y i) (z i)) (errorVector (y i) (z i) (x i)) δ)
    (hκ : ∀ i < t, ReqBoundedCond (dirMatrix (y i) (z i)) κ)
    (hlow : ∀ i ≤ t, f_star ≤ f (x i)) :
    let C₁ := nonconvexRateConst f y z x L δ κ t
    Finset.inf' (Finset.Icc 1 t) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
        (fun i ↦ ‖gradient f (x i)‖) ≤
      max ((3 * L / (t : ℝ) ^ ((2 : ℝ) / 3)) *
          (12 * (f (x 0) - f_star) / M_min) ^ ((2 : ℝ) / 3))
        (((2 * C₁) / (t : ℝ) ^ ((1 : ℝ) / 3)) *
          (12 * (f (x 0) - f_star) / M_min) ^ ((1 : ℝ) / 3)) :=
  rate_nonconvex hf hL ht hN hM_min hM_low
    (fun i hi ↦ (htraj.M_lt_two_mul_of_init_le hf hM0 hM0_le
      (fun j hj ↦ (reqBoundedCond_iff.mp (hκ j hj)).1) i hi).le)
    htraj.isType1Steps hP hε hκ hlow

end NonconvexConvergenceRate

section StarConvexConvergenceRate

variable {d N : ℕ}

private lemma sum_range_add_one (t : ℕ) :
    ∑ i ∈ Finset.range t, ((i : ℝ) + 1) = (t : ℝ) * ((t : ℝ) + 1) / 2 := by
  induction t with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Constant `C₂` in Theorem 6 (`ms.tex:425`). -/
def starConvexRateConst (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (L δ κ : ℝ) (t : ℕ) : ℝ :=
  δ * L * ((κ + 2 * κ ^ 2) / 2) +
    Finset.sup' (Finset.range (t + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
      fun i ↦ ‖hessianMatrix f (x i) -
        gramProj (dirMatrix (y i) (z i)) * hessianMatrix f (x i) *
          gramProj (dirMatrix (y i) (z i))‖

theorem starConvexRateConst_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (L δ κ : ℝ) (t : ℕ) :
    starConvexRateConst f y z x L δ κ t =
      δ * L * ((κ + 2 * κ ^ 2) / 2) +
        Finset.sup' (Finset.range (t + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos t)⟩
          fun i ↦ ‖hessianMatrix f (x i) -
            gramProj (dirMatrix (y i) (z i)) * hessianMatrix f (x i) *
              gramProj (dirMatrix (y i) (z i))‖ := by with_unfolding_all rfl

theorem starConvexRateConst_nonneg (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d))
    {L δ κ : ℝ} (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (t : ℕ) :
    0 ≤ starConvexRateConst f y z x L δ κ t := by
  rw [starConvexRateConst_def]
  have hsup := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun i ↦ ‖hessianMatrix f (x i) -
      gramProj (dirMatrix (y i) (z i)) * hessianMatrix f (x i) *
        gramProj (dirMatrix (y i) (z i))‖) (Finset.mem_range.mpr (Nat.succ_pos t)))
  exact add_nonneg (by positivity) hsup

private lemma starconvex_b_ratio_bounds (i : ℕ) :
    let B := fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) / 6
    let b := fun j : ℕ ↦ (j : ℝ) * ((j : ℝ) + 1) / 2
    b (i + 1) ^ 3 / B (i + 1) ^ 2 ≤ 9 / 2 ∧
      b (i + 1) ^ 2 / B (i + 1) ≤ (3 / 2) * ((i : ℝ) + 1) := by
  intro B b
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hi2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
  have hi3 : (0 : ℝ) < (i : ℝ) + 3 := by positivity
  refine ⟨?_, ?_⟩
  · have hfrac : b (i + 1) ^ 3 / B (i + 1) ^ 2 =
        (9 / 2) * (((i : ℝ) + 1) * ((i : ℝ) + 2) / ((i : ℝ) + 3) ^ 2) := by
      dsimp [b, B]; push_cast; field_simp [hi1.ne', hi2.ne', hi3.ne']; ring
    rw [hfrac]
    have hle : ((i : ℝ) + 1) * ((i : ℝ) + 2) ≤ ((i : ℝ) + 3) ^ 2 := by
      have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i; nlinarith only [hi_nn]
    simpa using mul_le_mul_of_nonneg_left ((div_le_one (sq_pos_of_pos hi3)).mpr hle)
      (by norm_num : (0 : ℝ) ≤ 9 / 2)
  · have hfrac : b (i + 1) ^ 2 / B (i + 1) =
        ((3 / 2) * ((i : ℝ) + 1)) * (((i : ℝ) + 2) / ((i : ℝ) + 3)) := by
      dsimp [b, B]; push_cast; field_simp [hi1.ne', hi2.ne', hi3.ne']; ring
    rw [hfrac]
    simpa using mul_le_mul_of_nonneg_left ((div_le_one hi3).mpr (by linarith only)) (by positivity)

/-- **Star-convex convergence rate** (Theorem 6, `ms.tex:419-426`,
`missingproofs.tex:912-979`), with explicit bound `M (i + 1) ≤ 2 * L`. -/
theorem rate_starconvex {L R δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : TauCeti.HasLipschitzHessian L f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {α : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ}
    (ht : 1 ≤ t) (hsub : HasBoundedSublevel f (x 0) xStar R) (hstar : IsStarConvexAt f xStar)
    (hM_nn : ∀ i < t, 0 ≤ M (i + 1)) (hM_upp : ∀ i < t, M (i + 1) ≤ 2 * L)
    (hsteps : IsType1Steps f x y z M α t)
    (hP : ∀ i < t, ReqProjectorGrad f (dirMatrix (y i) (z i)) (x i))
    (hε : ∀ i < t, ReqBoundedEpsilon (dirMatrix (y i) (z i)) (errorVector (y i) (z i) (x i)) δ)
    (hκ : ∀ i < t, ReqBoundedCond (dirMatrix (y i) (z i)) κ) :
    let C₂ := starConvexRateConst f y z x L δ κ t
    f (x t) - f xStar ≤
      6 * (f (x 0) - f xStar) / ((t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) +
        (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) * (L * (3 * R) ^ 3 / 2) +
        (1 / ((t : ℝ) + 2)) * (C₂ * (3 * R) ^ 2 / 4) := by
  intro C₂
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
  have h0_lt : 0 < t := Nat.lt_of_lt_of_le Nat.zero_lt_one ht
  have hL : 0 ≤ L := hf.nonneg
  have hR : 0 ≤ R := (hasBoundedSublevel_iff.mp hsub).1
  have hδ : 0 ≤ δ := (reqBoundedEpsilon_iff.mp (hε 0 h0_lt)).1
  have hκ_nn : 0 ≤ κ := (condNumber_nonneg _).trans (reqBoundedCond_iff.mp (hκ 0 h0_lt)).2
  have hC₂_nn : 0 ≤ C₂ := starConvexRateConst_nonneg f y z x hL hδ hκ_nn t
  have hmono : ∀ i ≤ t, f (x i) ≤ f (x 0) := apply_le_init_of_isType1Steps hM_nn hsteps
  by_cases hf0 : f (x 0) < f xStar
  · have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hden : (6 : ℝ) ≤ (t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2) :=
      (by norm_num : (6 : ℝ) = 1 * (1 + 1) * (1 + 2)).symm ▸ (by gcongr)
    have hfrac : 6 / ((t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) ≤ 1 :=
      (div_le_one (by positivity)).mpr hden
    have hneg : f (x 0) - f xStar < 0 := sub_neg.mpr hf0
    have h2 : f (x 0) - f xStar ≤
        6 * (f (x 0) - f xStar) / ((t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) :=
      (show f (x 0) - f xStar ≤ (6 / ((t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2))) *
        (f (x 0) - f xStar) by nlinarith only [hfrac, hneg]).trans_eq (by ring)
    have hdiff_le : f (x t) - f xStar ≤
        6 * (f (x 0) - f xStar) / ((t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
      linarith only [hmono t le_rfl, h2]
    have hnn1 : 0 ≤ (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) * (L * (3 * R) ^ 3 / 2) := by positivity
    have hnn2 : 0 ≤ (1 / ((t : ℝ) + 2)) * (C₂ * (3 * R) ^ 2 / 4) := by positivity
    linarith only [hdiff_le, hnn1, hnn2]
  · let B : ℕ → ℝ := fun i ↦ (i : ℝ) * ((i : ℝ) + 1) * ((i : ℝ) + 2) / 6
    let b : ℕ → ℝ := fun i ↦ (i : ℝ) * ((i : ℝ) + 1) / 2
    have hB_pos : ∀ i : ℕ, 0 < B (i + 1) := fun i ↦ by dsimp [B]; positivity
    have hB_sub : ∀ i : ℕ, B (i + 1) - B i = b (i + 1) := fun i ↦ by
      dsimp [B, b]; push_cast; ring
    have hstep_tel : ∀ i ∈ Finset.range t,
        B (i + 1) * (f (x (i + 1)) - f xStar) - B i * (f (x i) - f xStar) ≤
          (b (i + 1) ^ 3 / B (i + 1) ^ 2) * (L * R ^ 3 / 2) +
            (b (i + 1) ^ 2 / B (i + 1)) * (C₂ * R ^ 2 / 2) := fun i hi ↦ by
      have hi' := Finset.mem_range.mp hi
      have hacc := hsteps i hi'
      have hMi1 : 0 ≤ M (i + 1) := hM_nn i hi'
      let β : ℝ := b (i + 1) / B (i + 1)
      have hβ_nn : 0 ≤ β := div_nonneg (by dsimp [b]; positivity) (hB_pos i).le
      have hβ_le : β ≤ 1 := by
        refine (div_le_one (hB_pos i)).mpr ?_; dsimp [b, B]; push_cast
        have h3 : (3 : ℝ) ≤ (i : ℝ) + 1 + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) i]
        calc ((i : ℝ) + 1) * ((i : ℝ) + 1 + 1) / 2
            = ((i : ℝ) + 1) * ((i : ℝ) + 1 + 1) * 3 / 6 := by ring
          _ ≤ ((i : ℝ) + 1) * ((i : ℝ) + 1 + 1) * ((i : ℝ) + 1 + 2) / 6 := by gcongr
      have hBi1 : B (i + 1) ≠ 0 := (hB_pos i).ne'
      have h1sub : 1 - β = B i / B (i + 1) := by
        rw [show β = b (i + 1) / B (i + 1) from rfl, ← hB_sub i]; field_simp [hBi1]; ring
      let w : EuclideanSpace ℝ (Fin d) := (1 - β) • x i + β • xStar
      have hnorm_w : ‖w - x i‖ ≤ β * R := by
        rw [show w - x i = β • (xStar - x i) by dsimp [w]; module, norm_smul,
          Real.norm_of_nonneg hβ_nn, norm_sub_rev]
        exact mul_le_mul_of_nonneg_left
          ((hasBoundedSublevel_iff.mp hsub).2 (x i) (hmono i hi'.le)) hβ_nn
      have hglb := global_lower_bound_xplus hf (hP i hi') (hε i hi') (hκ i hi') hMi1
        hacc.2.2 hacc.2.1 w
      dsimp only at hglb
      have hf_w : f w - f xStar ≤ (1 - β) * (f (x i) - f xStar) := by
        linarith only [isStarConvexAt_iff.mp hstar (x i) β ⟨hβ_nn, hβ_le⟩]
      have hC_step : ‖hessianMatrix f (x i) - gramProj (dirMatrix (y i) (z i)) *
            hessianMatrix f (x i) * gramProj (dirMatrix (y i) (z i))‖ +
          δ * ((L * κ + M (i + 1) * κ ^ 2) / 2) ≤ C₂ := by
        have hmk := mul_le_mul_of_nonneg_right (hM_upp i hi') (sq_nonneg κ)
        have hpoly : (L * κ + M (i + 1) * κ ^ 2) / 2 ≤ L * ((κ + 2 * κ ^ 2) / 2) := by
          linarith only [hmk]
        have h1 : δ * ((L * κ + M (i + 1) * κ ^ 2) / 2) ≤ δ * L * ((κ + 2 * κ ^ 2) / 2) :=
          (mul_le_mul_of_nonneg_left hpoly hδ).trans_eq (by ring)
        have h2 := Finset.le_sup' (fun j ↦ ‖hessianMatrix f (x j) -
            gramProj (dirMatrix (y j) (z j)) * hessianMatrix f (x j) *
              gramProj (dirMatrix (y j) (z j))‖)
          (Finset.mem_range.mpr (Nat.lt_trans hi' (Nat.lt_succ_self t)))
        dsimp only [C₂]; rw [starConvexRateConst_def]; linarith only [h1, h2]
      have hcube_le : ((M (i + 1) + L) / 6) * ‖w - x i‖ ^ 3 ≤ β ^ 3 * (L * R ^ 3 / 2) := by
        have hcoeff_nn : 0 ≤ (M (i + 1) + L) / 6 := div_nonneg (add_nonneg hMi1 hL) (by norm_num)
        have hcoeff_le : (M (i + 1) + L) / 6 ≤ L / 2 := by linarith only [hM_upp i hi']
        have hpow_le : ‖w - x i‖ ^ 3 ≤ (β * R) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hnorm_w 3
        exact (mul_le_mul hcoeff_le hpow_le (pow_nonneg (norm_nonneg _) 3)
          (div_nonneg hL zero_le_two)).trans_eq (by ring)
      have hsq_le : (‖w - x i‖ ^ 2 / 2) *
            (‖hessianMatrix f (x i) - gramProj (dirMatrix (y i) (z i)) *
              hessianMatrix f (x i) * gramProj (dirMatrix (y i) (z i))‖ +
            δ * ((L * κ + M (i + 1) * κ ^ 2) / 2)) ≤ β ^ 2 * (C₂ * R ^ 2 / 2) := by
        have hsq1 : ‖w - x i‖ ^ 2 / 2 ≤ (β * R) ^ 2 / 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm_w 2) zero_le_two
        have h_nn1 : 0 ≤ ‖hessianMatrix f (x i) - gramProj (dirMatrix (y i) (z i)) *
            hessianMatrix f (x i) * gramProj (dirMatrix (y i) (z i))‖ +
            δ * ((L * κ + M (i + 1) * κ ^ 2) / 2) := by
          have hk1 : 0 ≤ δ * ((L * κ + M (i + 1) * κ ^ 2) / 2) :=
            mul_nonneg hδ (div_nonneg (add_nonneg (mul_nonneg hL hκ_nn)
              (mul_nonneg hMi1 (sq_nonneg κ))) zero_le_two)
          exact add_nonneg (norm_nonneg _) hk1
        exact (mul_le_mul hsq1 hC_step h_nn1 (by positivity)).trans_eq (by ring)
      have hrec : f (x (i + 1)) - f xStar ≤ (B i / B (i + 1)) * (f (x i) - f xStar) +
          β ^ 3 * (L * R ^ 3 / 2) + β ^ 2 * (C₂ * R ^ 2 / 2) := by
        rw [← h1sub]; linarith only [hglb, hf_w, hcube_le, hsq_le]
      have hmul := mul_le_mul_of_nonneg_left hrec (hB_pos i).le
      have hid1 : B (i + 1) * ((B i / B (i + 1)) * (f (x i) - f xStar)) =
          B i * (f (x i) - f xStar) := by field_simp [hBi1]
      have hid2 : B (i + 1) * (β ^ 3 * (L * R ^ 3 / 2)) =
          (b (i + 1) ^ 3 / B (i + 1) ^ 2) * (L * R ^ 3 / 2) := by dsimp [β]; field_simp [hBi1]
      have hid3 : B (i + 1) * (β ^ 2 * (C₂ * R ^ 2 / 2)) =
          (b (i + 1) ^ 2 / B (i + 1)) * (C₂ * R ^ 2 / 2) := by dsimp [β]; field_simp [hBi1]
      linarith only [hmul, hid1, hid2, hid3]
    have hsum_b3 : ∑ i ∈ Finset.range t, b (i + 1) ^ 3 / B (i + 1) ^ 2 ≤ (9 / 2) * (t : ℝ) := by
      calc ∑ i ∈ Finset.range t, b (i + 1) ^ 3 / B (i + 1) ^ 2
          ≤ ∑ _i ∈ Finset.range t, (9 / 2 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ (starconvex_b_ratio_bounds i).1
        _ = (9 / 2) * (t : ℝ) := by simp [nsmul_eq_mul]; ring
    have hsum_b2 : ∑ i ∈ Finset.range t, b (i + 1) ^ 2 / B (i + 1) ≤
        (3 / 4) * (t : ℝ) * ((t : ℝ) + 1) := by
      calc ∑ i ∈ Finset.range t, b (i + 1) ^ 2 / B (i + 1)
          ≤ ∑ i ∈ Finset.range t, (3 / 2) * ((i : ℝ) + 1) :=
            Finset.sum_le_sum fun i _ ↦ (starconvex_b_ratio_bounds i).2
        _ = (3 / 2) * ∑ i ∈ Finset.range t, ((i : ℝ) + 1) := (Finset.mul_sum _ _ _).symm
        _ = (3 / 4) * (t : ℝ) * ((t : ℝ) + 1) := by rw [sum_range_add_one t]; ring
    have htel_sum := Finset.sum_le_sum hstep_tel
    rw [Finset.sum_range_sub (fun i ↦ B i * (f (x i) - f xStar)), Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, show B 0 = 0 by simp [B], zero_mul, sub_zero] at htel_sum
    have hBt_pos : 0 < B t := by dsimp [B]; positivity
    have hm1 := mul_le_mul_of_nonneg_right hsum_b3 (by positivity : 0 ≤ L * R ^ 3 / 2)
    have hm2 := mul_le_mul_of_nonneg_right hsum_b2 (by positivity : 0 ≤ C₂ * R ^ 2 / 2)
    have hdiv : f (x t) - f xStar ≤ (((9 / 2) * (t : ℝ)) * (L * R ^ 3 / 2) +
          ((3 / 4) * (t : ℝ) * ((t : ℝ) + 1)) * (C₂ * R ^ 2 / 2)) / B t :=
      (le_div_iff₀' hBt_pos).mpr (by linarith only [htel_sum, hm1, hm2])
    have hid_main : (((9 / 2) * (t : ℝ)) * (L * R ^ 3 / 2) +
          ((3 / 4) * (t : ℝ) * ((t : ℝ) + 1)) * (C₂ * R ^ 2 / 2)) / B t =
        (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) * (L * (3 * R) ^ 3 / 2) +
          (1 / ((t : ℝ) + 2)) * (C₂ * (3 * R) ^ 2 / 4) := by
      dsimp [B]; field_simp [ht_pos.ne']; ring
    have hΔ_nn : 0 ≤ f (x 0) - f xStar := sub_nonneg.mpr (not_lt.mp hf0)
    have hfirst_nn : 0 ≤ 6 * (f (x 0) - f xStar) / ((t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
      positivity
    linarith only [hdiv, hid_main, hfirst_nn]

/-- Star-convex convergence rate corollary along a backtracking Type I trajectory with
`0 < M 0 ≤ 2 * L`. -/
theorem rate_starconvex_of_backtrack {L R δ κ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} (hf : TauCeti.HasLipschitzHessian L f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y z : ℕ → Fin N → EuclideanSpace ℝ (Fin d)}
    {M : ℕ → ℝ} {k : ℕ → ℕ} {α : ℕ → EuclideanSpace ℝ (Fin N)} {t : ℕ}
    (ht : 1 ≤ t) (hM0 : 0 < M 0) (hM0_le : M 0 ≤ 2 * L)
    (hsub : HasBoundedSublevel f (x 0) xStar R) (hstar : IsStarConvexAt f xStar)
    (htraj : IsType1BacktrackTrajectory f x y z M k α t)
    (hP : ∀ i < t, ReqProjectorGrad f (dirMatrix (y i) (z i)) (x i))
    (hε : ∀ i < t, ReqBoundedEpsilon (dirMatrix (y i) (z i)) (errorVector (y i) (z i) (x i)) δ)
    (hκ : ∀ i < t, ReqBoundedCond (dirMatrix (y i) (z i)) κ) :
    let C₂ := starConvexRateConst f y z x L δ κ t
    f (x t) - f xStar ≤
      6 * (f (x 0) - f xStar) / ((t : ℝ) * ((t : ℝ) + 1) * ((t : ℝ) + 2)) +
        (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) * (L * (3 * R) ^ 3 / 2) +
        (1 / ((t : ℝ) + 2)) * (C₂ * (3 * R) ^ 2 / 4) :=
  rate_starconvex hf ht hsub hstar (fun i hi ↦ (htraj.pos_M hM0 (i + 1) hi).le)
    (fun i hi ↦ (htraj.M_lt_two_mul_of_init_le hf hM0 hM0_le
      (fun j hj ↦ (reqBoundedCond_iff.mp (hκ j hj)).1) i hi).le)
    htraj.isType1Steps hP hε hκ

end StarConvexConvergenceRate

end Papers.arxiv_2305_19179
