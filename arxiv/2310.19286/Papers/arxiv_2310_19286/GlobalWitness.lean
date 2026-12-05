module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang, Cosmin G. Petra, "Local
   convergence of a sequential quadratic programming method for a class of nonsmooth nonconvex
   objectives", arXiv:2310.19286, https://arxiv.org/abs/2310.19286. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19286.GlobalConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Joint Non-Vacuity Witness for Global SQP Convergence (`arXiv:2310.19286`)

Constructs an explicit non-degenerate SQP program on `EuclideanSpace ℝ (Fin 2)` with a genuinely
nonsmooth (`¬ DifferentiableAt ℝ P.obj 0`) upper-`C²` objective, Lipschitz constraint gradients,
bounded coercive iterates, both `HasPaperPenaltyUpdate` and `HasHysteresisPenaltyUpdate`, MFCQ,
and non-stationary iterates converging to a nonsmooth KKT point.
-/

namespace Papers.arxiv_2310_19286

@[expose] public section

open Filter Set Optimization VariationalAnalysis
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

section NonVacuityWitness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def witnessProgram : NonlinearProgram E2 (Fin 1) (Fin 2) where
  obj x := -|x 1| + (1 / 2 : ℝ) * ‖x‖ ^ 2
  eqCon _ x := x 1
  ineqCon j x := if j = 0 then x 0 + 1 else 1 - x 0

private lemma witnessProgram_eq0 :
    witnessProgram.eqCon 0 = fun z : E2 ↦ ⟪WithLp.toLp 2 ![0, (1 : ℝ)], z⟫_ℝ := funext fun z ↦ by
  dsimp [witnessProgram]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [inner]

private lemma witnessProgram_ineq0 :
    witnessProgram.ineqCon 0 = fun z : E2 ↦ ⟪WithLp.toLp 2 ![(1 : ℝ), 0], z⟫_ℝ + 1 :=
  funext fun z ↦ by
    dsimp [witnessProgram]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [inner]

private lemma witnessProgram_ineq1 :
    witnessProgram.ineqCon 1 = fun z : E2 ↦ ⟪-(WithLp.toLp 2 ![(1 : ℝ), 0]), z⟫_ℝ + 1 :=
  funext fun z ↦ by
    dsimp [witnessProgram]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [inner]; ring

private noncomputable def witness_hasUpperC2Objective :
    HasUpperC2Objective witnessProgram Set.univ (Metric.closedBall (0 : E2) 2) :=
  let D : Set E2 := Metric.closedBall (0 : E2) 2
  have hD_ne : D.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  have hD_conv : Convex ℝ D := convex_closedBall 0 2
  have hD_comp : IsCompact D := isCompact_closedBall 0 2
  have hreg_conv : ConvexOn ℝ Set.univ
      (fun x : E2 ↦ -witnessProgram.obj x + (2 / 2 : ℝ) * ‖x‖ ^ 2) := by
    have hid : (fun x : E2 ↦ -witnessProgram.obj x + (2 / 2 : ℝ) * ‖x‖ ^ 2) =
        fun x : E2 ↦ |x 1| + (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
      ext x; dsimp [witnessProgram]; ring
    rw [hid]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have h1 : |(a • x + b • y) 1| ≤ a * |x 1| + b * |y 1| := by
      change |a * x 1 + b * y 1| ≤ _
      calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
        _ = a * |x 1| + b * |y 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (a • x + b • y)]) hnorm
    have hquad : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
          = a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
            rw [hab, mul_one, mul_one]
        _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  have hlip : ∀ x : E2, IsLocallyLipschitzAt witnessProgram.obj x := fun x ↦ by
    have h1 : IsLocallyLipschitzAt (fun z : E2 ↦ -|z 1|) x :=
      ⟨1, zero_le_one, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
        change |(-|y 1|) - (-|z 1|)| ≤ 1 * ‖y - z‖
        rw [one_mul, show (-|y 1|) - (-|z 1|) = |z 1| - |y 1| by ring]
        calc |(|z 1| - |y 1|)| ≤ |z 1 - y 1| := abs_abs_sub_abs_le_abs_sub _ _
          _ = |y 1 - z 1| := abs_sub_comm _ _
          _ ≤ ‖y - z‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) 1⟩
    have h2 : IsLocallyLipschitzAt (fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x := by
      have hs : HasStrictFDerivAt (fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ x) x := by
        convert (hasStrictFDerivAt_norm_sq x).const_mul (1 / 2 : ℝ) using 1
        ext v; simp
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hs.isLittleO.bound zero_lt_one)
      refine ⟨‖x‖ + 1, by positivity, Metric.ball x r, Metric.ball_mem_nhds x hr,
        fun y hy z hz ↦ ?_⟩
      have hmem : (y, z) ∈ Metric.ball (x, x) r := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (Metric.mem_ball.1 hy) (Metric.mem_ball.1 hz)
      have hrem : |(1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2 - ⟪x, y - z⟫_ℝ| ≤ ‖y - z‖ := by
        simpa [one_mul, Real.norm_eq_abs] using hball hmem
      have hcs : |⟪x, y - z⟫_ℝ| ≤ ‖x‖ * ‖y - z‖ := abs_real_inner_le_norm x (y - z)
      have htri : |(1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤
          |(1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2 - ⟪x, y - z⟫_ℝ| + |⟪x, y - z⟫_ℝ| := by
        have hsplit : (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2 =
            ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2 - ⟪x, y - z⟫_ℝ) + ⟪x, y - z⟫_ℝ := by
          ring
        conv_lhs => rw [hsplit]
        exact abs_add_le _ _
      linarith
    exact h1.add h2
  { isOpen_O := isOpen_univ
    nonempty_D := hD_ne
    isConvex_D := hD_conv
    isCompact_D := hD_comp
    D_subset_O := Set.subset_univ _
    locallyLipschitz_obj := fun x _ ↦ hlip x
    upperC2_obj := fun x _ ↦ ⟨Set.univ, Filter.univ_mem, convex_univ, 2, by norm_num, hreg_conv⟩
    U := Set.univ
    isOpen_U := isOpen_univ
    isConvex_U := convex_univ
    D_subset_U := Set.subset_univ _
    U_subset_O := Set.subset_univ _
    rho := 2
    rho_pos := by norm_num
    convexOn_reg := hreg_conv }

private noncomputable def witness_hasLipschitzConstraintGradients :
    HasLipschitzConstraintGradients witnessProgram :=
  let e₀ : E2 := WithLp.toLp 2 ![1, 0]
  let e₁ : E2 := WithLp.toLp 2 ![0, 1]
  have hgrad_eq : ∀ i x, ∇ (witnessProgram.eqCon i) x = e₁ := fun i x ↦ by
    fin_cases i
    change (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (witnessProgram.eqCon 0) x) = e₁
    rw [witnessProgram_eq0]
    change (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (innerSL ℝ e₁) x) = e₁
    rw [((innerSL ℝ e₁).hasFDerivAt).fderiv]
    exact (InnerProductSpace.toDual ℝ E2).symm_apply_apply e₁
  have hgrad_ineq : ∀ j x, ∇ (witnessProgram.ineqCon j) x = if j = 0 then e₀ else -e₀ :=
    fun j x ↦ by
      fin_cases j
      · change (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (witnessProgram.ineqCon 0) x) = e₀
        rw [witnessProgram_ineq0]
        change (InnerProductSpace.toDual ℝ E2).symm
          (fderiv ℝ (fun z : E2 ↦ innerSL ℝ e₀ z + 1) x) = e₀
        rw [(((innerSL ℝ e₀).hasFDerivAt).add_const 1).fderiv]
        exact (InnerProductSpace.toDual ℝ E2).symm_apply_apply e₀
      · change (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (witnessProgram.ineqCon 1) x) = -e₀
        rw [witnessProgram_ineq1]
        change (InnerProductSpace.toDual ℝ E2).symm
          (fderiv ℝ (fun z : E2 ↦ innerSL ℝ (-e₀) z + 1) x) = -e₀
        rw [(((innerSL ℝ (-e₀)).hasFDerivAt).add_const 1).fderiv]
        exact (InnerProductSpace.toDual ℝ E2).symm_apply_apply (-e₀)
  { eqCon_c1 := fun i ↦ by
      fin_cases i
      change ContDiff ℝ 1 (witnessProgram.eqCon 0)
      rw [witnessProgram_eq0]
      exact (innerSL ℝ e₁).contDiff
    ineqCon_c1 := fun j ↦ by
      fin_cases j
      · change ContDiff ℝ 1 (witnessProgram.ineqCon 0)
        rw [witnessProgram_ineq0]
        exact (innerSL ℝ e₀).contDiff.add contDiff_const
      · change ContDiff ℝ 1 (witnessProgram.ineqCon 1)
        rw [witnessProgram_ineq1]
        exact (innerSL ℝ (-e₀)).contDiff.add contDiff_const
    H := 0
    H_nonneg := le_rfl
    eqCon_grad_lip := fun i x y ↦ by rw [hgrad_eq i x, hgrad_eq i y, sub_self, norm_zero, zero_mul]
    ineqCon_grad_lip := fun j x y ↦ by
      rw [hgrad_ineq j x, hgrad_ineq j y, sub_self, norm_zero, zero_mul] }

private noncomputable def witnessSQP : SQPIteration witnessProgram where
  x k := WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0]
  g k := WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0]
  B _ := (2 : ℝ) • ContinuousLinearMap.id ℝ E2
  theta _ := 2
  d k := WithLp.toLp 2 ![-(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), 0]
  v _ _ := 0
  w _ _ := 0
  t _ _ := 0
  lamEq _ _ := 0
  lamIneq _ _ := 0
  p _ _ := 2
  q _ _ := 2
  r _ _ := 2
  alpha _ := 1
  eta := 1 / 2
  tauAlpha := 1 / 2
  gamma := 1
  eta_mem := by constructor <;> norm_num
  tauAlpha_mem := by constructor <;> norm_num
  gamma_pos := zero_lt_one
  theta_pos _ := two_pos
  g_mem k := by
    let xk : E2 := WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0]
    have hmax : IsLocalMax (fun z : E2 ↦ -|z 1|) xk := Filter.Eventually.of_forall fun z ↦ by
      change -|z 1| ≤ -|xk 1|
      have hxk1 : xk 1 = 0 := rfl
      rw [hxk1, abs_zero, neg_zero]
      exact neg_nonpos.2 (abs_nonneg _)
    have h0 : (0 : E2) ∈ clarkeGradSubdiff (fun z : E2 ↦ -|z 1|) xk :=
      zero_mem_clarkeGradSubdiff_of_isLocalMax hmax
    have hstrict : HasStrictFDerivAt (fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ xk) xk := by
      convert (hasStrictFDerivAt_norm_sq xk).const_mul (1 / 2 : ℝ) using 1
      ext v; simp
    have heq : witnessProgram.obj =
        (fun z : E2 ↦ -|z 1|) + (fun z : E2 ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := rfl
    rw [heq, clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hstrict]
    refine Set.mem_add.2 ⟨0, h0, xk, rfl, zero_add xk⟩
  kkt k := by
    let e₀ : E2 := WithLp.toLp 2 ![1, 0]
    let e₁ : E2 := WithLp.toLp 2 ![0, 1]
    let xk : E2 := WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0]
    let dk : E2 := WithLp.toLp 2 ![-(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), 0]
    have hgrad_eq : ∇ (witnessProgram.eqCon 0) xk = e₁ := by
      change (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (witnessProgram.eqCon 0) xk) = e₁
      rw [witnessProgram_eq0]
      change (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (innerSL ℝ e₁) xk) = e₁
      rw [((innerSL ℝ e₁).hasFDerivAt).fderiv]
      exact (InnerProductSpace.toDual ℝ E2).symm_apply_apply e₁
    have hgrad_i0 : ∇ (witnessProgram.ineqCon 0) xk = e₀ := by
      change (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (witnessProgram.ineqCon 0) xk) = e₀
      rw [witnessProgram_ineq0]
      change (InnerProductSpace.toDual ℝ E2).symm
        (fderiv ℝ (fun z : E2 ↦ innerSL ℝ e₀ z + 1) xk) = e₀
      rw [(((innerSL ℝ e₀).hasFDerivAt).add_const 1).fderiv]
      exact (InnerProductSpace.toDual ℝ E2).symm_apply_apply e₀
    have hgrad_i1 : ∇ (witnessProgram.ineqCon 1) xk = -e₀ := by
      change (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (witnessProgram.ineqCon 1) xk) = -e₀
      rw [witnessProgram_ineq1]
      change (InnerProductSpace.toDual ℝ E2).symm
        (fderiv ℝ (fun z : E2 ↦ innerSL ℝ (-e₀) z + 1) xk) = -e₀
      rw [(((innerSL ℝ (-e₀)).hasFDerivAt).add_const 1).fderiv]
      exact (InnerProductSpace.toDual ℝ E2).symm_apply_apply (-e₀)
    have hstat : xk + ((2 : ℝ) • ContinuousLinearMap.id ℝ E2) dk = 0 := by
      ext i; fin_cases i
      · change (2 : ℝ) ^ (-(k : ℤ)) + 2 * -(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = 0
        rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring,
          zpow_sub₀ two_ne_zero, zpow_one]
        ring
      · change (0 : ℝ) + 2 * 0 = 0; ring
    have hd_e1 : ⟪e₁, dk⟫_ℝ = 0 := by
      dsimp [e₁, dk]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [inner]
    have hd_e0 : ⟪e₀, dk⟫_ℝ = -(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      dsimp [e₀, dk]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [inner]
    have hd_ne0 : ⟪-e₀, dk⟫_ℝ = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      rw [inner_neg_left, hd_e0, neg_neg]
    have hpow_le : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ one_le_two (by omega)
    refine ⟨?_, fun i ↦ ?_, fun j ↦ by simp, fun j ↦ ⟨le_rfl, ?_⟩, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
    · simpa only [zero_smul, Finset.sum_const_zero, sub_zero] using hstat
    · fin_cases i
      change witnessProgram.eqCon 0 xk + ⟪∇ (witnessProgram.eqCon 0) xk, dk⟫_ℝ - 0 + 0 = 0
      rw [hgrad_eq, hd_e1]; simp [witnessProgram, xk]
    · fin_cases j
      · change 0 ≤ witnessProgram.ineqCon 0 xk +
          ⟪∇ (witnessProgram.ineqCon 0) xk, dk⟫_ℝ + 0
        rw [hgrad_i0, hd_e0, add_zero]
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
        change 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) + 1 - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
        linarith
      · change 0 ≤ witnessProgram.ineqCon 1 xk +
          ⟪∇ (witnessProgram.ineqCon 1) xk, dk⟫_ℝ + 0
        rw [hgrad_i1, hd_ne0, add_zero]
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by positivity
        have hpow_k : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
        change 0 ≤ 1 - (2 : ℝ) ^ (-(k : ℤ)) + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
        linarith
  step_exp _ := 0
  alpha_eq _ := by norm_num
  lineSearch_ok k := by
    have hx_feas : witnessProgram.IsFeasible (WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0]) := by
      refine ⟨fun i ↦ by fin_cases i; rfl, fun j ↦ ?_⟩
      fin_cases j
      · change 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) + 1; positivity
      · have hk1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
        change 0 ≤ 1 - (2 : ℝ) ^ (-(k : ℤ)); linarith
    have hx1_eq : WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0] +
        (1 : ℝ) • WithLp.toLp 2 ![-(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), 0] =
        WithLp.toLp 2 ![(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), 0] := by
      ext i; fin_cases i
      · change (2 : ℝ) ^ (-(k : ℤ)) + 1 * -(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
        rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring,
          zpow_sub₀ two_ne_zero, zpow_one]
        ring
      · simp
    have hx1_feas : witnessProgram.IsFeasible
        (WithLp.toLp 2 ![(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), 0]) := by
      refine ⟨fun i ↦ by fin_cases i; rfl, fun j ↦ ?_⟩
      fin_cases j
      · change 0 ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) + 1; positivity
      · have hk1 : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ 1 :=
          zpow_le_one_of_nonpos₀ one_le_two (by omega)
        change 0 ≤ 1 - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)); linarith
    have hv0 : constraintViolation witnessProgram (WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0]) = 0 :=
      (constraintViolation_eq_zero_iff _ _).2 hx_feas
    have hv1 : constraintViolation witnessProgram
        (WithLp.toLp 2 ![(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), 0]) = 0 :=
      (constraintViolation_eq_zero_iff _ _).2 hx1_feas
    change (1 / 2 : ℝ) * 1 * (1 / 2) *
        ⟪WithLp.toLp 2 ![-(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), 0],
          ((2 : ℝ) • ContinuousLinearMap.id ℝ E2)
            (WithLp.toLp 2 ![-(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), 0])⟫_ℝ ≤
        meritFun witnessProgram (WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0]) 2 -
          meritFun witnessProgram
            (WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0] +
              (1 : ℝ) • WithLp.toLp 2 ![-(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), 0]) 2
    rw [hx1_eq, meritFun_def, meritFun_def, hv0, hv1, mul_zero, add_zero]
    have hnorm_x : ‖WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0]‖ ^ 2 =
        ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
    have hnorm_d : ‖WithLp.toLp 2 ![-(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), 0]‖ ^ 2 =
        ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
    have hinner_d : ⟪WithLp.toLp 2 ![-(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), 0],
        ((2 : ℝ) • ContinuousLinearMap.id ℝ E2)
          (WithLp.toLp 2 ![-(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), 0])⟫_ℝ =
        2 * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ 2 := by
      rw [smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
        real_inner_self_eq_norm_sq, hnorm_d]
    have hx_val : witnessProgram.obj (WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0]) =
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 := by
      dsimp [witnessProgram]; rw [hnorm_x]; simp
    have hx1_val : witnessProgram.obj (WithLp.toLp 2 ![(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), 0]) =
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ 2 := by
      dsimp [witnessProgram]; rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
    rw [hinner_d, hx_val, hx1_val]
    have h2 : (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring,
        zpow_sub₀ two_ne_zero, zpow_one]
      ring
    rw [h2]
    nlinarith [sq_nonneg ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))]
  lineSearch_min _ m hm := absurd hm (Nat.not_lt_zero m)
  x_succ k := by
    ext i; fin_cases i
    · change (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(k : ℤ)) + 1 * -(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
      rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring,
        zpow_sub₀ two_ne_zero, zpow_one]
      ring
    · simp

private noncomputable def witness_hasBoundedSQPIterates :
    HasBoundedSQPIterates witnessProgram (Metric.closedBall (0 : E2) 2) witnessSQP :=
  { feasible_subset := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ 4 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have hx1 : x 1 = 0 := hx.1 (0 : Fin 1)
        have h0 : -1 ≤ x 0 := by
          have hi0 := hx.2 (0 : Fin 2)
          dsimp [witnessProgram] at hi0
          linarith
        have h1 : x 0 ≤ 1 := by
          have hi1 := hx.2 (1 : Fin 2)
          dsimp [witnessProgram] at hi1
          linarith
        rw [hx1, norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs, sq_abs]
        nlinarith
      nlinarith [norm_nonneg x]
    x_mem := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖witnessSQP.x k‖ ^ 2 ≤ 4 := by
        dsimp [witnessSQP]
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs,
          sq_abs]
        have hk : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
        have hpos : 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
        nlinarith
      nlinarith [norm_nonneg (witnessSQP.x k)]
    x_add_d_mem := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have heq : witnessSQP.x k + witnessSQP.d k = witnessSQP.x (k + 1) := by
        simpa [one_smul, witnessSQP] using (witnessSQP.x_succ k).symm
      rw [heq]
      have hsq : ‖witnessSQP.x (k + 1)‖ ^ 2 ≤ 4 := by
        dsimp [witnessSQP]
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs,
          sq_abs]
        have hk : (2 : ℝ) ^ (-((k : ℤ) + 1)) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by omega)
        have hpos : 0 ≤ (2 : ℝ) ^ (-((k : ℤ) + 1)) := by positivity
        nlinarith
      nlinarith [norm_nonneg (witnessSQP.x (k + 1))]
    B_symm := fun _ u v ↦ by
      dsimp [witnessSQP]
      rw [smul_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_left, real_inner_smul_right]
    b := 2
    b_pos := two_pos
    B_coercive := fun _ d ↦ by
      simp only [witnessSQP, smul_apply, ContinuousLinearMap.id_apply,
        inner_smul_right, real_inner_self_eq_norm_sq, le_rfl]
    M_B := 2
    M_B_nonneg := by norm_num
    B_bounded := fun _ ↦ by
      simp only [witnessSQP, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_of_le_one_right (by norm_num) (ContinuousLinearMap.norm_id_le) }

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: exhibits a genuinely nonsmooth
(`¬ DifferentiableAt ℝ P.obj 0`) upper-`C²` program, `HasUpperC2Objective`,
`HasLipschitzConstraintGradients`, `HasBoundedSQPIterates`, both `HasPaperPenaltyUpdate` and
`HasHysteresisPenaltyUpdate`, accumulation-point feasibility and `HasMFCQ`, non-stationary iterates
(`S.d k ≠ 0`), and a nonsmooth KKT limit point `0`. -/
theorem globalConvergence_nonvacuity_witness :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 2))
      (O D : Set (EuclideanSpace ℝ (Fin 2))) (S : SQPIteration P)
      (_ : HasUpperC2Objective P O D) (_ : HasLipschitzConstraintGradients P)
      (_ : HasBoundedSQPIterates P D S),
      HasPaperPenaltyUpdate S ∧ HasHysteresisPenaltyUpdate S ∧
      (∀ xBar, MapClusterPt xBar atTop S.x → P.IsFeasible xBar) ∧
      (∀ xBar, MapClusterPt xBar atTop S.x → P.HasMFCQ xBar) ∧
      (∀ k, S.d k ≠ 0) ∧ ¬ DifferentiableAt ℝ P.obj 0 ∧
      MapClusterPt (0 : EuclideanSpace ℝ (Fin 2)) atTop S.x ∧ IsNonsmoothKKTPoint P 0 0 0 := by
  have hx_lim : Tendsto witnessSQP.x atTop (𝓝 (0 : E2)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ k : ℕ, ‖witnessSQP.x k‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by
      dsimp [witnessSQP]
      have hpos : 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
      have hsq : ‖WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0]‖ ^ 2 = ((2 : ℝ) ^ (-(k : ℤ))) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
      have habs : ‖WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0]‖ = (2 : ℝ) ^ (-(k : ℤ)) := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(2 : ℝ) ^ (-(k : ℤ)), 0])]
      rw [habs, zpow_neg, zpow_natCast, one_div, inv_pow]
    simp_rw [hnorm]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hclus0 : MapClusterPt (0 : E2) atTop witnessSQP.x :=
    mapClusterPt_of_tendsto_strictMono strictMono_id hx_lim
  have hAccumFeas : ∀ xBar, MapClusterPt xBar atTop witnessSQP.x →
      witnessProgram.IsFeasible xBar := fun xBar hclus ↦ by
    obtain ⟨φ, _, hx_φ⟩ := hclus.tendsto_subseq
    have hx_eq : xBar = 0 := tendsto_nhds_unique hx_φ (hx_lim.comp (StrictMono.tendsto_atTop
      ‹_›))
    rw [hx_eq]
    refine ⟨fun i ↦ by fin_cases i; rfl, fun j ↦ ?_⟩
    fin_cases j <;> simp [witnessProgram]
  have hMFCQ : ∀ xBar, MapClusterPt xBar atTop witnessSQP.x → witnessProgram.HasMFCQ xBar := by
    let e₁ : E2 := WithLp.toLp 2 ![0, 1]
    intro xBar hclus
    obtain ⟨φ, hφ_s, hx_φ⟩ := hclus.tendsto_subseq
    have hx_eq : xBar = 0 := tendsto_nhds_unique hx_φ (hx_lim.comp hφ_s.tendsto_atTop)
    rw [hx_eq, witnessProgram.hasMFCQ_iff_gradient]
    have hgrad_eq : ∀ i : Fin 1, ∇ (witnessProgram.eqCon i) 0 = e₁ := fun i ↦ by
      fin_cases i
      change (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (witnessProgram.eqCon 0) 0) = e₁
      rw [witnessProgram_eq0]
      change (InnerProductSpace.toDual ℝ E2).symm (fderiv ℝ (innerSL ℝ e₁) 0) = e₁
      rw [((innerSL ℝ e₁).hasFDerivAt).fderiv]
      exact (InnerProductSpace.toDual ℝ E2).symm_apply_apply e₁
    have he₁_ne : e₁ ≠ 0 := fun h ↦ by
      have h1 := congrArg (fun v : E2 ↦ v 1) h; simp [e₁] at h1
    refine ⟨Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_, 0, fun i ↦ by simp, fun j hj ↦ ?_⟩
    · fin_cases i
      have h1 : c 0 • e₁ = 0 := by simpa [hgrad_eq] using hc
      exact (smul_eq_zero.1 h1).resolve_right he₁_ne
    · exfalso
      rw [witnessProgram.mem_activeSet_iff] at hj
      fin_cases j
      · change witnessProgram.ineqCon 0 0 = 0 at hj; norm_num [witnessProgram] at hj
      · change witnessProgram.ineqCon 1 0 = 0 at hj; norm_num [witnessProgram] at hj
  have hd_ne : ∀ k, witnessSQP.d k ≠ 0 := fun k h ↦ by
    have h0 := congrArg (fun z : E2 ↦ z 0) h
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by positivity
    change -(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = 0 at h0
    linarith
  have hnot_diff : ¬ DifferentiableAt ℝ witnessProgram.obj 0 := fun hdiff ↦ by
    let e₁ : E2 := WithLp.toLp 2 ![0, 1]
    have hdiff' : DifferentiableAt ℝ witnessProgram.obj ((0 : ℝ) • e₁) := by
      rwa [zero_smul]
    have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ witnessProgram.obj (t • e₁)) 0 :=
      hdiff'.comp (0 : ℝ) (differentiableAt_id.smul_const e₁)
    have heq : (fun t : ℝ ↦ |t|) = fun t : ℝ ↦ -witnessProgram.obj (t • e₁) + (1 / 2 : ℝ) * t ^ 2 :=
      funext fun t ↦ by
        dsimp [witnessProgram, e₁]
        have hnorm : ‖t • WithLp.toLp 2 ![0, (1 : ℝ)]‖ ^ 2 = t ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
        rw [hnorm]; simp
    have habs_diff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      change DifferentiableAt ℝ (fun t : ℝ ↦ |t|) 0
      rw [heq]; exact hcomp.neg.add (by fun_prop)
    exact not_differentiableAt_abs_zero habs_diff
  have hmult : ∀ k, multSupNorm (witnessSQP.lamEq k) (witnessSQP.lamIneq k) = 0 := fun k ↦ by
    dsimp [witnessSQP]
    rw [multSupNorm_def]
    simp
  have hpaper : HasPaperPenaltyUpdate witnessSQP := fun k ↦ by
    rw [hmult k]; simp [witnessSQP]
  have hhyst : HasHysteresisPenaltyUpdate witnessSQP := fun k ↦ by
    rw [hmult k]; simp [witnessSQP]
  obtain ⟨φ, lamEqBar, lamIneqBar, _, _, hlamEq_lim, hlamIneq_lim, hkkt0⟩ :=
    simp_KKT witness_hasUpperC2Objective witness_hasLipschitzConstraintGradients
      witness_hasBoundedSQPIterates hpaper hAccumFeas hMFCQ hclus0
  have hlamEq0 : lamEqBar = 0 :=
    tendsto_nhds_unique hlamEq_lim (tendsto_const_nhds (x := (0 : Fin 1 → ℝ)))
  have hlamIneq0 : lamIneqBar = 0 :=
    tendsto_nhds_unique hlamIneq_lim (tendsto_const_nhds (x := (0 : Fin 2 → ℝ)))
  have hkkt_zero : IsNonsmoothKKTPoint witnessProgram 0 0 0 := by
    rwa [hlamEq0, hlamIneq0] at hkkt0
  exact ⟨witnessProgram, Set.univ, Metric.closedBall 0 2, witnessSQP,
    witness_hasUpperC2Objective, witness_hasLipschitzConstraintGradients,
    witness_hasBoundedSQPIterates, hpaper, hhyst,
    hAccumFeas, hMFCQ, hd_ne, hnot_diff, hclus0, hkkt_zero⟩

end NonVacuityWitness

end

end Papers.arxiv_2310_19286
