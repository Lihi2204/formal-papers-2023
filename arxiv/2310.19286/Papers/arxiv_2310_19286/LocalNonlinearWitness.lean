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

public import Papers.arxiv_2310_19286.LocalNonlinear
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import PaperLib.Optimization.VariationalAnalysis.PolynomiallyBoundedKL
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Joint Non-Vacuity Witness for Nonlinear-Constrained SQP (`arXiv:2310.19286`)

Constructs a concrete nonsmooth nonconvex optimization problem (`f(x) = -|x₁| + (1/2)‖x‖²`) with
equality constraint `x₁ = 0` and genuinely nonlinear `C²` inequality constraint
`1 - (1/2)‖x‖² ≥ 0` (`H = 1 > 0`) on `EuclideanSpace ℝ (Fin 2)`, together with a non-stationary
SQP trajectory (`x_k = (1/4)(7/8)^k e₀ → 0`) jointly satisfying all hypotheses of `local_KL`,
`local_KL_of_hysteresisPenaltyUpdate`, `local_rate_2`, and
`local_rate_2_of_hysteresisPenaltyUpdate`.
-/

namespace Papers.arxiv_2310_19286

@[expose] public section

open Filter Set Optimization VariationalAnalysis VariationalAnalysis.OMinimalDefinable
  Real.OMinimalStructure
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

private noncomputable def lpFst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (E × E) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap

private noncomputable def lpSnd (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (E × E) →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).toContinuousLinearMap

private noncomputable def potFst (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    PotentialSpace E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E (WithLp 2 (E × E))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E (WithLp 2 (E × E))).toContinuousLinearMap

private noncomputable def potSnd1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    PotentialSpace E →L[ℝ] E :=
  (lpFst E).comp ((ContinuousLinearMap.snd ℝ E (WithLp 2 (E × E))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E (WithLp 2 (E × E))).toContinuousLinearMap)

private noncomputable def potSnd2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    PotentialSpace E →L[ℝ] E :=
  (lpSnd E).comp ((ContinuousLinearMap.snd ℝ E (WithLp 2 (E × E))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E (WithLp 2 (E × E))).toContinuousLinearMap)

section NonVacuityWitness

private noncomputable def nlWitnessP :
    NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1) :=
  { obj := fun x ↦ -|x 1| + (1 / 2) * ‖x‖ ^ 2
    eqCon := fun _ x ↦ x 1
    ineqCon := fun _ x ↦ 1 - (1 / 2) * ‖x‖ ^ 2 }

private noncomputable def nlWitnessXSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 4 : ℝ) * (7 / 8 : ℝ) ^ k) • EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def nlWitnessDSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (-(1 / 8 : ℝ)) • nlWitnessXSeq k

private noncomputable def nlWitnessB0 :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (8 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

private lemma eucl2_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply]; simp [Fin.sum_univ_two, mul_comm]

private lemma eucl2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, eucl2_inner]; ring

private lemma nlWitness_x_add_d (k : ℕ) :
    nlWitnessXSeq k + nlWitnessDSeq k = nlWitnessXSeq (k + 1) := by
  dsimp [nlWitnessXSeq, nlWitnessDSeq]; rw [smul_smul, ← add_smul, pow_succ]; congr 1; ring

private lemma nlWitness_norm_sq (k : ℕ) :
    ‖nlWitnessXSeq k‖ ^ 2 = ((1 / 4 : ℝ) * (7 / 8 : ℝ) ^ k) ^ 2 := by
  rw [eucl2_norm_sq]; simp [nlWitnessXSeq]

private lemma nlWitness_norm_sq_le (k : ℕ) : ‖nlWitnessXSeq k‖ ^ 2 ≤ 1 / 16 := by
  rw [nlWitness_norm_sq]
  have h0 : 0 ≤ (7 / 8 : ℝ) ^ k := pow_nonneg (by norm_num) k
  have h1 : (7 / 8 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

private lemma nlWitness_eqCon_contDiff {n : WithTop ℕ∞} (i : Fin 1) :
    ContDiff ℝ n (nlWitnessP.eqCon i) := by
  have heq : nlWitnessP.eqCon i =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (innerSL ℝ (EuclideanSpace.single 1 (1 : ℝ))) x :=
    funext fun x ↦ by rw [innerSL_apply_apply, eucl2_inner]; simp [nlWitnessP]
  rw [heq]; exact (innerSL ℝ _).contDiff

private lemma nlWitness_ineqCon_contDiff {n : WithTop ℕ∞} (j : Fin 1) :
    ContDiff ℝ n (nlWitnessP.ineqCon j) := by
  have heq : nlWitnessP.ineqCon j =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - (1 / 2 : ℝ) * ⟪x, x⟫_ℝ :=
    funext fun x ↦ by dsimp [nlWitnessP]; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact contDiff_const.sub (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id))

private lemma nlWitness_grads (w : EuclideanSpace ℝ (Fin 2)) :
    ∇ (nlWitnessP.eqCon 0) w = EuclideanSpace.single 1 1 ∧
      ∇ (nlWitnessP.ineqCon 0) w = -w := by
  let E := EuclideanSpace ℝ (Fin 2)
  refine ⟨?_, ?_⟩
  · have hfd : HasFDerivAt (nlWitnessP.eqCon 0)
        (innerSL ℝ (EuclideanSpace.single 1 (1 : ℝ))) w := by
      have heq : nlWitnessP.eqCon 0 =
          fun x : E ↦ ⟪EuclideanSpace.single 1 (1 : ℝ), x⟫_ℝ :=
        funext fun x ↦ by rw [eucl2_inner]; simp [nlWitnessP]
      rw [heq]; exact (innerSL ℝ _).hasFDerivAt
    have hdual : (InnerProductSpace.toDual ℝ E) (EuclideanSpace.single 1 1) =
        innerSL ℝ (EuclideanSpace.single 1 1) := by ext v; rfl
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (nlWitnessP.eqCon 0) w) = _
    rw [hfd.fderiv, ← hdual, LinearIsometryEquiv.symm_apply_apply]
  · have hhalf : HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (innerSL ℝ w) w := by
      convert (hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1
      ext v; simp [smul_eq_mul]
    have hfd : HasFDerivAt (nlWitnessP.ineqCon 0) (innerSL ℝ (-w)) w := by
      change HasFDerivAt (fun x : E ↦ 1 - (1 / 2 : ℝ) * ‖x‖ ^ 2) _ w
      convert (hasFDerivAt_const (1 : ℝ) w).sub hhalf using 1
      ext v; simp
    have hdual : (InnerProductSpace.toDual ℝ E) (-w) = innerSL ℝ (-w) := by ext v; rfl
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (nlWitnessP.ineqCon 0) w) = -w
    rw [hfd.fderiv, ← hdual, LinearIsometryEquiv.symm_apply_apply]

private lemma nlWitness_linCon (a b : EuclideanSpace ℝ (Fin 2)) :
    linearApproxCon (nlWitnessP.eqCon 0) a b = a 1 ∧
      linearApproxCon (nlWitnessP.ineqCon 0) a b = 1 + (1 / 2) * ‖b‖ ^ 2 - ⟪b, a⟫_ℝ := by
  obtain ⟨he, hi⟩ := nlWitness_grads b
  refine ⟨by rw [linearApproxCon_apply, he, eucl2_inner]; simp [nlWitnessP], ?_⟩
  rw [linearApproxCon_apply, hi, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]
  dsimp [nlWitnessP]; ring

private lemma nlWitness_conv_abs :
    ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 1|) :=
  ⟨convex_univ, fun _ _ _ _ a b ha hb _ ↦ by
    dsimp only; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    exact (abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; simp only [smul_eq_mul])⟩

private noncomputable def nlWitness_hobj :
    HasUpperC2Objective nlWitnessP Set.univ (Metric.closedBall 0 2) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hlip : ∀ x ∈ (Set.univ : Set E), IsLocallyLipschitzAt nlWitnessP.obj x := fun x _ ↦
    ⟨1 + (‖x‖ + 1), by positivity, Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
      fun y hy z hz ↦ by
        have hb w (hw : w ∈ Metric.ball x 1) : ‖w‖ ≤ ‖x‖ + 1 := by
          linarith [norm_sub_norm_le w x, dist_eq_norm w x ▸ Metric.mem_ball.1 hw]
        have habs : |(-|y 1|) - (-|z 1|)| ≤ ‖y - z‖ := by
          rw [neg_sub_neg, abs_sub_comm]; exact (abs_abs_sub_abs_le_abs_sub (y 1) (z 1)).trans
            (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - z) 1)
        have hsq : |(1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤ (‖x‖ + 1) * ‖y - z‖ := by
          rw [show (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2 =
            (1 / 2 : ℝ) * (‖y‖ + ‖z‖) * (‖y‖ - ‖z‖) by ring, abs_mul, abs_mul,
            abs_of_nonneg (by norm_num), abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg z))]
          exact mul_le_mul (by linarith [hb y hy, hb z hz]) (abs_norm_sub_norm_le y z)
            (abs_nonneg _) (by positivity)
        rw [show nlWitnessP.obj y - nlWitnessP.obj z = (-|y 1| - -|z 1|) +
          ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2) by dsimp [nlWitnessP]; ring]
        linarith [abs_add_le (-|y 1| - -|z 1|) ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2)]⟩
  have hconv_reg : ConvexOn ℝ Set.univ (fun x : E ↦ -nlWitnessP.obj x + (2 / 2 : ℝ) * ‖x‖ ^ 2) := by
    rw [show (fun x : E ↦ -nlWitnessP.obj x + (2 / 2 : ℝ) * ‖x‖ ^ 2) =
      fun x ↦ |x 1| + (1 / 2 : ℝ) * ‖x‖ ^ 2 from funext fun x ↦ by dsimp [nlWitnessP]; ring]
    refine nlWitness_conv_abs.add ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq := sq_le_sq' (by linarith [norm_nonneg (a • x + b • y)]) hnorm
    have hquad : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      rw [show a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 =
        a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 by rw [hab, mul_one, mul_one]]; ring
    simp only [smul_eq_mul]; nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  exact
    { isOpen_O := isOpen_univ, nonempty_D := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
      isConvex_D := convex_closedBall 0 2, isCompact_D := isCompact_closedBall 0 2
      D_subset_O := Set.subset_univ _, locallyLipschitz_obj := hlip
      upperC2_obj := fun _ _ ↦ ⟨Set.univ, Filter.univ_mem, convex_univ, 2, two_pos, hconv_reg⟩
      U := Set.univ, isOpen_U := isOpen_univ, isConvex_U := convex_univ
      D_subset_U := Set.subset_univ _, U_subset_O := Set.subset_univ _, rho := 2
      rho_pos := two_pos, convexOn_reg := hconv_reg }

private noncomputable def nlWitness_hc : HasLipschitzConstraintGradients nlWitnessP :=
  { eqCon_c1 := nlWitness_eqCon_contDiff
    ineqCon_c1 := nlWitness_ineqCon_contDiff
    H := 1
    H_nonneg := zero_le_one
    eqCon_grad_lip := fun i x y ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [(nlWitness_grads x).1, (nlWitness_grads y).1, sub_self, norm_zero, one_mul]
      exact norm_nonneg _
    ineqCon_grad_lip := fun j x y ↦ by
      obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [(nlWitness_grads x).2, (nlWitness_grads y).2, show -x - -y = -(x - y) by abel,
        norm_neg, one_mul] }

private lemma nlWitness_x_mem (k : ℕ) :
    nlWitnessXSeq k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num)]
  linarith [nlWitness_norm_sq_le k]

private lemma nlWitness_g_mem_of_snd_zero (x : EuclideanSpace ℝ (Fin 2)) (hx : x 1 = 0) :
    x ∈ clarkeGradSubdiff nlWitnessP.obj x := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hneg : (0 : E) ∈ clarkeGradSubdiff (fun z : E ↦ -|z 1|) x := by
    change (0 : E) ∈ clarkeGradSubdiff (-(fun z : E ↦ |z 1|)) x
    rw [clarkeGradSubdiff_neg, Set.mem_neg, neg_zero,
      clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn nlWitness_conv_abs
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).abs.continuousAt]
    intro y; simp [hx, abs_nonneg]
  have hstrict : HasStrictFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ x) x := by
    convert (hasStrictFDerivAt_norm_sq x).const_mul (1 / 2 : ℝ) using 1; ext v; simp [smul_eq_mul]
  rw [show nlWitnessP.obj = (fun z : E ↦ -|z 1|) + fun z : E ↦ (1 / 2) * ‖z‖ ^ 2 from rfl,
    clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt (f := fun z : E ↦ -|z 1|) hstrict]
  exact ⟨0, hneg, x, rfl, zero_add _⟩

private noncomputable def nlWitnessS : SQPIteration nlWitnessP where
  x := nlWitnessXSeq; g := nlWitnessXSeq; B _ := nlWitnessB0; theta _ := 1; d := nlWitnessDSeq
  v _ _ := 0; w _ _ := 0; t _ _ := 0; lamEq _ _ := 0; lamIneq _ _ := 0; p _ _ := 1
  q _ _ := 1; r _ _ := 1; alpha _ := 1; eta := 1 / 4; tauAlpha := 1 / 2; gamma := 1 / 2
  eta_mem := ⟨by norm_num, by norm_num⟩; tauAlpha_mem := ⟨by norm_num, by norm_num⟩
  theta_pos _ := one_pos; gamma_pos := by norm_num
  g_mem k := nlWitness_g_mem_of_snd_zero (nlWitnessXSeq k) (by simp [nlWitnessXSeq])
  kkt k := by
    obtain ⟨hg_e, hg_i⟩ := nlWitness_grads (nlWitnessXSeq k)
    refine ⟨?_, ?_, fun _ ↦ by simp, fun j ↦ ⟨le_rfl, ?_⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun _ ↦ by norm_num, fun _ ↦ ⟨mul_zero _, mul_zero _⟩, fun _ ↦ mul_zero _,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
    · simp only [nlWitnessB0, smul_apply, ContinuousLinearMap.id_apply, zero_smul,
        Finset.sum_const_zero, sub_zero, nlWitnessDSeq]; module
    · intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [hg_e, eucl2_inner]; simp [nlWitnessP, nlWitnessXSeq, nlWitnessDSeq]
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [hg_i, inner_neg_left, show nlWitnessDSeq k = (-(1 / 8 : ℝ)) • nlWitnessXSeq k from rfl,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp [nlWitnessP]
      linarith [nlWitness_norm_sq_le k]
  step_exp _ := 0; alpha_eq _ := (pow_zero _).symm
  lineSearch_ok k := by
    rw [lineSearchCondAt_def, meritFun_def, meritFun_def]
    have hv0 m : constraintViolation nlWitnessP (nlWitnessXSeq m) = 0 := by
      rw [constraintViolation_eq_zero_iff]
      refine ⟨fun i ↦ by
          obtain rfl : i = 0 := Subsingleton.elim i 0
          simp [nlWitnessP, nlWitnessXSeq],
        fun j ↦ ?_⟩
      obtain rfl : j = 0 := Subsingleton.elim j 0
      dsimp [nlWitnessP]
      linarith [nlWitness_norm_sq_le m]
    have hnx1 : ‖nlWitnessXSeq (k + 1)‖ ^ 2 = (49 / 64 : ℝ) * ‖nlWitnessXSeq k‖ ^ 2 := by
      rw [nlWitness_norm_sq (k + 1), nlWitness_norm_sq k, pow_succ]; ring
    have hnd : ‖nlWitnessDSeq k‖ ^ 2 = (1 / 64 : ℝ) * ‖nlWitnessXSeq k‖ ^ 2 := by
      simp [nlWitnessDSeq, norm_smul]; ring
    have hB : ⟪nlWitnessDSeq k, nlWitnessB0 (nlWitnessDSeq k)⟫_ℝ = 8 * ‖nlWitnessDSeq k‖ ^ 2 := by
      simp [nlWitnessB0, real_inner_smul_right]
    rw [one_smul, nlWitness_x_add_d k, hv0 k, hv0 (k + 1), mul_zero, add_zero, add_zero, hB,
      show nlWitnessP.obj (nlWitnessXSeq k) = (1 / 2 : ℝ) * ‖nlWitnessXSeq k‖ ^ 2 by
        simp [nlWitnessP, nlWitnessXSeq],
      show nlWitnessP.obj (nlWitnessXSeq (k + 1)) = (1 / 2 : ℝ) * ‖nlWitnessXSeq (k + 1)‖ ^ 2 by
        simp [nlWitnessP, nlWitnessXSeq], hnx1, hnd]
    nlinarith [sq_nonneg ‖nlWitnessXSeq k‖]
  lineSearch_min _ m hm := absurd hm (Nat.not_lt_zero m)
  x_succ k := by rw [one_smul]; exact (nlWitness_x_add_d k).symm

private noncomputable def nlWitness_hb :
    HasBoundedSQPIterates nlWitnessP (Metric.closedBall 0 2) nlWitnessS :=
  { feasible_subset := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num)]
      have hx0 := hx.2 0; dsimp [nlWitnessP] at hx0; linarith
    x_mem := nlWitness_x_mem
    x_add_d_mem := fun k ↦ by
      change nlWitnessXSeq k + nlWitnessDSeq k ∈ _
      rw [nlWitness_x_add_d]; exact nlWitness_x_mem (k + 1)
    B_symm := fun _ u v ↦ by
      change ⟪(8 : ℝ) • u, v⟫_ℝ = ⟪u, (8 : ℝ) • v⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_right]
    b := 8, b_pos := by norm_num
    B_coercive := fun _ d ↦ by
      change 8 * ‖d‖ ^ 2 ≤ ⟪d, (8 : ℝ) • d⟫_ℝ
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    M_B := 8, M_B_nonneg := by norm_num
    B_bounded := fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
      change ‖(8 : ℝ) • v‖ ≤ 8 * ‖v‖; rw [norm_smul, Real.norm_of_nonneg (by norm_num)] }

private noncomputable def nlWitness_hBkC :
    AsspBkC nlWitnessP (Metric.closedBall 0 2) nlWitnessS nlWitness_hc nlWitness_hb 1 :=
  { c_b := 1 / 2
    c_b_mem := ⟨by norm_num, by norm_num⟩
    k_stabilize := 0
    theta_eq := fun _ _ ↦ rfl
    c_b_bound := by norm_num [nlWitness_hc, nlWitness_hb] }

private lemma nlWitness_isSubdiffKLFun :
    IsSubdiffKLFun (upperC2Potential nlWitnessP (Metric.closedBall 0 2) 2 6) := by
  let E := EuclideanSpace ℝ (Fin 2); let D : Set E := Metric.closedBall 0 2
  let D_om := Real.semialgebraicOMinimalStructure
  let e2 : (Fin 2 → ℝ) ≃L[ℝ] E := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let σ₀ : Fin 2 → Fin 6 := ![0, 1]; let σ₁ : Fin 2 → Fin 6 := ![2, 3]
  let σ₂ : Fin 2 → Fin 6 := ![4, 5]
  have hmk : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : E}, a₁ = a₂ → b₁ = b₂ → c₁ = c₂ →
      mkPotential a₁ b₁ c₁ = mkPotential a₂ b₂ c₂ := by rintro a _ b _ c _ rfl rfl rfl; rfl
  let e₁ := WithLp.prodContinuousLinearEquiv 2 ℝ E (WithLp 2 (E × E))
  let e₂ := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  have hcp (s : Fin 2 → Fin 6) : Continuous fun v : Fin 6 → ℝ ↦ e2 (v ∘ s) :=
    e2.continuous.comp (continuous_pi fun i ↦ continuous_apply (s i))
  have hcz (p : PotentialSpace E →L[ℝ] E) j : Continuous fun z ↦ p z j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp p.continuous
  let e6 : (Fin 6 → ℝ) ≃L[ℝ] PotentialSpace E :=
    { toFun := fun v ↦ mkPotential (e2 (v ∘ σ₀)) (e2 (v ∘ σ₁)) (e2 (v ∘ σ₂))
      invFun := fun z ↦ ![z.fst 0, z.fst 1, z.snd.fst 0, z.snd.fst 1, z.snd.snd 0, z.snd.snd 1]
      map_add' := fun _ _ ↦ hmk (map_add e2 _ _) (map_add e2 _ _) (map_add e2 _ _)
      map_smul' := fun _ _ ↦ hmk (map_smul e2 _ _) (map_smul e2 _ _) (map_smul e2 _ _)
      left_inv := fun _ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ hmk (by ext i; fin_cases i <;> rfl)
        (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
      continuous_toFun := e₁.symm.continuous.comp
        ((hcp σ₀).prodMk (e₂.symm.continuous.comp ((hcp σ₁).prodMk (hcp σ₂))))
      continuous_invFun := continuous_pi fun i ↦ by
        fin_cases i <;> dsimp <;> [exact hcz (potFst E) 0; exact hcz (potFst E) 1;
          exact hcz (potSnd1 E) 0; exact hcz (potSnd1 E) 1;
          exact hcz (potSnd2 E) 0; exact hcz (potSnd2 E) 1] }
  have hn2 (x : Fin 2 → ℝ) : ‖e2 x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by rw [eucl2_norm_sq]; rfl
  let S2 : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 ≤ 4}
  have hS2 : D_om.IsDefinable S2 := (Real.OMinimalStructure.IsDefinable.poly_le D_om
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) (MvPolynomial.C 4)).of_eq
    (Set.ext fun _ ↦ by simp [S2])
  let F2 : (Fin 2 → ℝ) → EReal := fun x ↦
    if x ∈ S2 then ((|x 1| + (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) : ℝ) : EReal) else ⊤
  have hF2 (x : Fin 2 → ℝ) : F2 x = upperC2ConvReg nlWitnessP.obj D 2 (e2 x) := by
    have hm : e2 x ∈ D ↔ x ∈ S2 := by
      change dist (e2 x) 0 ≤ 2 ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 4
      rw [dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), hn2 x]; norm_num
    by_cases hx : x ∈ S2
    · rw [upperC2ConvReg_of_mem (hm.2 hx)]
      simp only [F2, hx, ↓reduceIte, EReal.coe_eq_coe_iff, nlWitnessP, hn2 x]
      change |x 1| + (1 / 2) * (x 0 ^ 2 + x 1 ^ 2) =
        -(-|x 1| + (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)) + (2 / 2) * (x 0 ^ 2 + x 1 ^ 2); ring
    · rw [upperC2ConvReg_of_notMem (fun h ↦ hx (hm.1 h))]; simp [F2, hx]
  have hF2_def : IsDefinableEReal D_om F2 := isDefinableEReal_coeOn <|
    (Real.OMinimalStructure.IsDefinableFun.proj hS2 1).abs.add <|
      (Real.OMinimalStructure.IsDefinableFun.of_mvPolynomial D_om hS2
        (MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2))).congr
        fun _ _ ↦ by simp
  have hFstar6_def : IsDefinableEReal D_om (fun v : Fin 6 → ℝ ↦
      TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg nlWitnessP.obj D 2) (e6 v).snd.fst) := by
    have hFeq : (fun y : Fin 2 → ℝ ↦
        TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg nlWitnessP.obj D 2) (e2 y)) =
        fun y ↦ ⨆ x : Fin 2 → ℝ, ((∑ i : Fin 2, x i * y i : ℝ) : EReal) - F2 x := by
      ext y; rw [TauCeti.fenchelConjugate_apply, ← Equiv.iSup_comp e2.toEquiv]
      refine iSup_congr fun x ↦ ?_
      have hin : ((innerₗ E) (e2 x)) (e2 y) = ∑ i : Fin 2, x i * y i := by
        change ⟪e2 x, e2 y⟫_ℝ = _; rw [eucl2_inner, Fin.sum_univ_two]; rfl
      change (((((innerₗ E) (e2 x)) (e2 y) : ℝ) : EReal)) -
        upperC2ConvReg nlWitnessP.obj D 2 (e2 x) = _; rw [hin, hF2]
    exact isDefinableEReal_preimage_coord
      (hFeq ▸ isDefinableEReal_fenchelConjugate hF2_def ⟨0, by simp [F2, S2]⟩) σ₁
  let qp : MvPolynomial (Fin 6) ℝ :=
    -(MvPolynomial.X 2 * MvPolynomial.X 0 + MvPolynomial.X 3 * MvPolynomial.X 1) +
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) + MvPolynomial.C (6 / 2 : ℝ) *
        ((MvPolynomial.X 0 - MvPolynomial.X 4) ^ 2 + (MvPolynomial.X 1 - MvPolynomial.X 5) ^ 2)
  have hq6_def : IsDefinableEReal D_om (fun v : Fin 6 → ℝ ↦
      ((-⟪(e6 v).snd.fst, (e6 v).fst⟫_ℝ + (2 / 2 : ℝ) * ‖(e6 v).fst‖ ^ 2 +
        (6 / 2 : ℝ) * ‖(e6 v).fst - (e6 v).snd.snd‖ ^ 2 : ℝ) : EReal)) := by
    refine isDefinableEReal_coe <| (Real.OMinimalStructure.IsDefinableFun.of_mvPolynomial D_om
      (Real.OMinimalStructure.IsDefinable.univ D_om 6) qp).congr fun v _ ↦ ?_
    have h1 : ⟪(e6 v).snd.fst, (e6 v).fst⟫_ℝ = v 2 * v 0 + v 3 * v 1 := by rw [eucl2_inner]; rfl
    have h2 : ‖(e6 v).fst‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      change ‖e2 (v ∘ σ₀)‖ ^ 2 = _; rw [hn2]; rfl
    have h3 : ‖(e6 v).fst - (e6 v).snd.snd‖ ^ 2 = (v 0 - v 4) ^ 2 + (v 1 - v 5) ^ 2 := by
      have hs : (e6 v).fst - (e6 v).snd.snd = e2 (v ∘ σ₀ - v ∘ σ₂) := by ext i; fin_cases i <;> rfl
      rw [hs, hn2]; rfl
    simp only [qp, map_add, map_neg, map_mul, map_sub, map_pow, MvPolynomial.eval_X,
      MvPolynomial.eval_C, h1, h2, h3]; ring
  let p_lhs : MvPolynomial (Fin 6) ℝ :=
    MvPolynomial.X 4 * MvPolynomial.X 0 + MvPolynomial.X 5 * MvPolynomial.X 1
  let p_rhs : MvPolynomial (Fin 6) ℝ :=
    MvPolynomial.C 1 + MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X 4 ^ 2 + MvPolynomial.X 5 ^ 2)
  let S6 : Set (Fin 6 → ℝ) :=
    {v | v 1 = 0} ∩ {v | v 4 * v 0 + v 5 * v 1 ≤ 1 + (1 / 2 : ℝ) * (v 4 ^ 2 + v 5 ^ 2)}
  have hS6 : D_om.IsDefinable S6 :=
    ((Real.OMinimalStructure.IsDefinable.poly_zero D_om (MvPolynomial.X 1)).of_eq
      (Set.ext fun _ ↦ by simp)).inter
      ((Real.OMinimalStructure.IsDefinable.poly_le D_om p_lhs p_rhs).of_eq
        (Set.ext fun _ ↦ by simp [p_lhs, p_rhs]))
  have hlin_iff (v : Fin 6 → ℝ) :
      WithLp.toLp 2 ((e6 v).fst, (e6 v).snd.snd) ∈ linearApproxSet nlWitnessP ↔ v ∈ S6 := by
    obtain ⟨he, hi⟩ := nlWitness_linCon (e6 v).fst (e6 v).snd.snd
    have he1 : (e6 v).fst 1 = v 1 := rfl
    have hnb : ‖(e6 v).snd.snd‖ ^ 2 = v 4 ^ 2 + v 5 ^ 2 := by
      change ‖e2 (v ∘ σ₂)‖ ^ 2 = _; rw [hn2]; rfl
    have hin : ⟪(e6 v).snd.snd, (e6 v).fst⟫_ℝ = v 4 * v 0 + v 5 * v 1 := by
      rw [eucl2_inner]; rfl
    rw [mem_linearApproxSet_iff]; simp only [S6, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun ⟨hv1, hv2⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · have ha0 : linearApproxCon (nlWitnessP.eqCon 0) (e6 v).fst (e6 v).snd.snd = 0 := ha 0
      have hb0 : 0 ≤ linearApproxCon (nlWitnessP.ineqCon 0) (e6 v).fst (e6 v).snd.snd := hb 0
      rw [he, he1] at ha0; rw [hi, hnb, hin] at hb0
      exact ⟨ha0, by linarith⟩
    · fin_cases i; exact he.trans (he1.trans hv1)
    · fin_cases j
      change 0 ≤ linearApproxCon (nlWitnessP.ineqCon 0) (e6 v).fst (e6 v).snd.snd
      rw [hi, hnb, hin]; linarith
  have hchar6_def : IsDefinableEReal D_om (fun v : Fin 6 → ℝ ↦
      charIndicator (linearApproxSet nlWitnessP) (WithLp.toLp 2 ((e6 v).fst, (e6 v).snd.snd))) := by
    rw [show (fun v : Fin 6 → ℝ ↦ charIndicator (linearApproxSet nlWitnessP)
        (WithLp.toLp 2 ((e6 v).fst, (e6 v).snd.snd))) = charIndicator S6 from funext fun v ↦ by
      by_cases hv : v ∈ S6
      · rw [charIndicator_of_mem hv, charIndicator_of_mem ((hlin_iff v).2 hv)]
      · rw [charIndicator_of_notMem hv, charIndicator_of_notMem (fun h ↦ hv ((hlin_iff v).1 h))]]
    exact isDefinableEReal_charIndicator hS6
  refine isSubdiffKLFun_of_isDefinableEReal_comp (D := D_om) e6 ?_
  change IsDefinableEReal D_om (fun v ↦ upperC2Potential nlWitnessP D 2 6 (e6 v))
  simp only [upperC2Potential_def]
  exact isDefinableEReal_add (isDefinableEReal_add hq6_def hFstar6_def) hchar6_def

private lemma nlWitness_asspKL : AsspKL nlWitnessP (Metric.closedBall 0 2) 2 6 :=
  { potential_KL := nlWitness_isSubdiffKLFun
    eqCon_c2 := nlWitness_eqCon_contDiff
    ineqCon_c2 := nlWitness_ineqCon_contDiff }

private lemma nlWitness_hasSubdiffLojasiewiczAt :
    HasSubdiffLojasiewiczAt (upperC2Potential nlWitnessP (Metric.closedBall 0 2) 2 6)
      (mkPotential 0 0 0) (1 / 2) := by
  let E := EuclideanSpace ℝ (Fin 2); let D : Set E := Metric.closedBall (0 : E) 2
  let L := upperC2Potential nlWitnessP D 2 6; let z₀ : PotentialSpace E := mkPotential 0 0 0
  have hF_mem x (hx : x ∈ D) : upperC2ConvReg nlWitnessP.obj D 2 x =
      ((|x 1| + (1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal) := by
    rw [upperC2ConvReg_of_mem hx, EReal.coe_eq_coe_iff]; dsimp [nlWitnessP]; ring
  have hFstar_ball (y : E) (hy : ‖y‖ < 1 / 2) :
      TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg nlWitnessP.obj D 2) y =
        (((1 / 2 : ℝ) * (y 0) ^ 2 : ℝ) : EReal) := by
    have hyi (i : Fin 2) : |y i| ≤ ‖y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    rw [TauCeti.fenchelConjugate_apply]; refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · by_cases hx : x ∈ D
      · change ((⟪x, y⟫_ℝ : ℝ) : EReal) - upperC2ConvReg nlWitnessP.obj D 2 x ≤ _
        rw [hF_mem x hx, ← EReal.coe_sub, EReal.coe_le_coe_iff, eucl2_inner, eucl2_norm_sq]
        have habs1 : x 1 * y 1 ≤ |x 1| := (le_abs_self _).trans <| by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [hyi 1])
        nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1)]
      · rw [upperC2ConvReg_of_notMem hx, EReal.sub_top]; exact bot_le
    · let xy : E := EuclideanSpace.single 0 (y 0)
      have hxy2 : ‖xy‖ ^ 2 = (y 0) ^ 2 := by rw [eucl2_norm_sq]; simp [xy]
      have hxy_D : xy ∈ D := by
        rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), hxy2]
        nlinarith [abs_le.1 ((hyi 0).trans hy.le)]
      refine le_trans (le_of_eq ?_) (le_iSup _ xy)
      change _ = ((⟪xy, y⟫_ℝ : ℝ) : EReal) - upperC2ConvReg nlWitnessP.obj D 2 xy
      rw [hF_mem xy hxy_D, ← EReal.coe_sub, EReal.coe_eq_coe_iff, eucl2_inner, hxy2]; simp [xy]
      ring
  let p₁ := potFst E; let p₂ := potSnd1 E; let p₃ := potSnd2 E
  let c₀ : PotentialSpace E →L[ℝ] ℝ := (innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))).comp p₂
  have hc₀_val (z : PotentialSpace E) : c₀ z = z.snd.fst 0 := by
    change ⟪EuclideanSpace.single 0 1, z.snd.fst⟫_ℝ = z.snd.fst 0; rw [eucl2_inner]; simp
  let Q : PotentialSpace E → ℝ := fun z ↦ -⟪p₂ z, p₁ z⟫_ℝ + ⟪p₁ z, p₁ z⟫_ℝ +
    (6 / 2 : ℝ) * ⟪p₁ z - p₃ z, p₁ z - p₃ z⟫_ℝ + (1 / 2 : ℝ) * (c₀ z * c₀ z)
  have hQ_cd (z) : ContDiffAt ℝ 1 Q z :=
    ((((p₂.contDiff.inner ℝ p₁.contDiff).neg.add (p₁.contDiff.inner ℝ p₁.contDiff)).add
      (contDiff_const.mul ((p₁ - p₃).contDiff.inner ℝ (p₁ - p₃).contDiff))).add
      (contDiff_const.mul (c₀.contDiff.mul c₀.contDiff))).contDiffAt
  have hQ_fd (z v : PotentialSpace E) :
      fderiv ℝ Q z v = -(⟪p₂ z, p₁ v⟫_ℝ + ⟪p₂ v, p₁ z⟫_ℝ) + 2 * ⟪p₁ z, p₁ v⟫_ℝ +
        6 * ⟪p₁ z - p₃ z, p₁ v - p₃ v⟫_ℝ + z.snd.fst 0 * v.snd.fst 0 := by
    have hd : HasFDerivAt Q _ z := (((p₂.hasFDerivAt.inner ℝ p₁.hasFDerivAt).neg.add
      (p₁.hasFDerivAt.inner ℝ p₁.hasFDerivAt)).add (((p₁.hasFDerivAt.sub p₃.hasFDerivAt).inner ℝ
        (p₁.hasFDerivAt.sub p₃.hasFDerivAt)).const_mul (6 / 2 : ℝ))).add
      ((c₀.hasFDerivAt.mul c₀.hasFDerivAt).const_mul (1 / 2 : ℝ))
    rw [hd.fderiv]; simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      sub_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul, hc₀_val,
      show (⇑p₁ - ⇑p₃) z = p₁ z - p₃ z from rfl]
    simp only [real_inner_comm (p₁ v), real_inner_comm (p₁ v - p₃ v)]; ring
  let S_line : Set (PotentialSpace E) := {z | z.fst 1 = 0}
  have hS_conv : Convex ℝ S_line := fun x hx y hy a _ _ _ _ ↦ by
    change a * x.fst 1 + _ * y.fst 1 = 0
    rw [show x.fst 1 = 0 from hx, show y.fst 1 = 0 from hy]; ring
  let L_loc : PotentialSpace E → EReal := fun z ↦ charIndicator S_line z + (Q z : EReal)
  have heq_ball z (hz : z ∈ Metric.ball z₀ (1 / 2)) : L z = L_loc z := by
    rw [Metric.mem_ball, show z₀ = 0 from rfl, dist_zero_right] at hz
    have hz1 : ‖z.fst‖ < 1 / 2 := z.norm_fst_le.trans_lt hz
    have hz2 : ‖z.snd.fst‖ < 1 / 2 := (z.snd.norm_fst_le.trans z.norm_snd_le).trans_lt hz
    have hz3 : ‖z.snd.snd‖ < 1 / 2 := (z.snd.norm_snd_le.trans z.norm_snd_le).trans_lt hz
    have hlin_iff : WithLp.toLp 2 (z.fst, z.snd.snd) ∈ linearApproxSet nlWitnessP ↔ z ∈ S_line := by
      obtain ⟨he, hi⟩ := nlWitness_linCon z.fst z.snd.snd
      rw [mem_linearApproxSet_iff]
      refine ⟨fun ⟨ha, _⟩ ↦ by
          change z.fst 1 = 0
          have h00 : linearApproxCon (nlWitnessP.eqCon 0) z.fst z.snd.snd = 0 := ha 0
          rw [← he]; exact h00,
        fun ha ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
      · fin_cases i; exact he.trans ha
      · fin_cases j
        change 0 ≤ linearApproxCon (nlWitnessP.ineqCon 0) z.fst z.snd.snd
        have hin_le : ⟪z.snd.snd, z.fst⟫_ℝ ≤ 1 / 4 :=
          (le_abs_self _).trans <| (abs_real_inner_le_norm _ _).trans <| by
            nlinarith [norm_nonneg z.snd.snd, norm_nonneg z.fst]
        rw [hi]; nlinarith [sq_nonneg ‖z.snd.snd‖]
    have hchar_eq : charIndicator (linearApproxSet nlWitnessP) (WithLp.toLp 2 (z.fst, z.snd.snd)) =
        charIndicator S_line z := by
      by_cases h : z ∈ S_line
      · rw [charIndicator_of_mem h, charIndicator_of_mem (hlin_iff.2 h)]
      · rw [charIndicator_of_notMem h, charIndicator_of_notMem (fun hm ↦ h (hlin_iff.1 hm))]
    have hq_split : ((-⟪z.snd.fst, z.fst⟫_ℝ + (2 / 2 : ℝ) * ‖z.fst‖ ^ 2 +
        (6 / 2 : ℝ) * ‖z.fst - z.snd.snd‖ ^ 2 : ℝ) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg nlWitnessP.obj D 2) z.snd.fst =
        (Q z : EReal) := by
      rw [hFstar_ball z.snd.fst hz2, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      have hp1 : p₁ z = z.fst := rfl; have hp2 : p₂ z = z.snd.fst := rfl
      have hp3 : p₃ z = z.snd.snd := rfl
      simp only [Q, hc₀_val, real_inner_self_eq_norm_sq, hp1, hp2, hp3]; ring
    simp only [L, upperC2Potential_def, L_loc]; rw [hq_split, hchar_eq, add_comm]
  have hL0 : L_loc z₀ = 0 := by
    simp [L_loc, charIndicator_of_mem (by simp [S_line, z₀] : z₀ ∈ S_line),
      Q, p₁, p₂, p₃, potFst, potSnd1, potSnd2, lpFst, lpSnd, hc₀_val, z₀]
  rw [show (mkPotential (0 : E) 0 0) = z₀ from rfl, hasSubdiffLojasiewiczAt_congr_nhds
    (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds z₀ (by norm_num)) heq_ball),
    hasSubdiffLojasiewiczAt_iff_exists_rpow_le_norm]
  refine ⟨by norm_num, by rw [hL0]; exact EReal.coe_ne_bot 0, by rw [hL0]; exact EReal.coe_ne_top 0,
    Set.univ, Filter.univ_mem, 1, by norm_num, 1 / 3, by norm_num, fun z _ _ htop hval ξ hξ ↦ ?_⟩
  rw [hL0, EReal.toReal_zero] at hval ⊢; rw [sub_zero]
  have hz_S : z ∈ S_line := by
    by_contra hnot; exact htop (by simp [L_loc, charIndicator_of_notMem hnot])
  have hξ_S v (hv : v ∈ S_line) : ξ v = fderiv ℝ Q z v := by
    have h1 : ξ ∈ limitingSubdiff (fun w ↦ charIndicator S_line w + (Q w : EReal)) z := hξ
    rw [mem_limitingSubdiff_add_coe_iff_of_contDiffAt (hQ_cd z),
      mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hz_S,
      limitingNormalCone_eq_frechetNormalCone_of_convex hS_conv hz_S] at h1
    have hmem := (mem_frechetNormalCone_iff_of_convex hS_conv hz_S).1 h1
    have hp : z + v ∈ S_line := by change z.fst 1 + v.fst 1 = 0; rw [hz_S, hv, add_zero]
    have hm : z - v ∈ S_line := by change z.fst 1 - v.fst 1 = 0; rw [hz_S, hv, sub_zero]
    linarith [show (ξ - fderiv ℝ Q z) v ≤ 0 by simpa [add_sub_cancel_left] using hmem (z + v) hp,
      show -(ξ - fderiv ℝ Q z) v ≤ 0 by simpa [sub_sub_cancel_left] using hmem (z - v) hm,
      show (ξ - fderiv ℝ Q z) v = ξ v - fderiv ℝ Q z v from rfl]
  let eE0 : E := EuclideanSpace.single 0 1; let eE1 : E := EuclideanSpace.single 1 1
  let v1 := mkPotential eE0 0 0; let v2 := mkPotential 0 eE0 0
  let v4 := mkPotential 0 0 eE0; let v5 := mkPotential 0 0 eE1
  have hle_mk (a b c : E) (h1 : ‖a‖ ^ 2 + (‖b‖ ^ 2 + ‖c‖ ^ 2) = 1) :
      |ξ (mkPotential a b c)| ≤ ‖ξ‖ :=
    (ξ.le_opNorm _).trans <| mul_le_of_le_one_right (norm_nonneg _) <| by
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2, mkPotential_fst,
        mkPotential_snd_fst, mkPotential_snd_snd, Real.sq_sqrt (by positivity), h1, Real.sqrt_one]
  have he0_2 : ‖eE0‖ ^ 2 = 1 := by rw [eucl2_norm_sq]; simp [eE0]
  have he1_2 : ‖eE1‖ ^ 2 = 1 := by rw [eucl2_norm_sq]; simp [eE1]
  have hξ_eval (a b c : E) (ha : a 1 = 0) :
      ξ (mkPotential a b c) = -(z.snd.fst 0 * a 0 + b 0 * z.fst 0) + 2 * (z.fst 0 * a 0) +
        6 * ((z.fst 0 - z.snd.snd 0) * (a 0 - c 0) + z.snd.snd 1 * c 1) + z.snd.fst 0 * b 0 := by
    rw [hξ_S _ ha, hQ_fd z _, inner_sub_left, inner_sub_right, inner_sub_right]
    change -(⟪z.snd.fst, a⟫_ℝ + ⟪b, z.fst⟫_ℝ) + 2 * ⟪z.fst, a⟫_ℝ +
      6 * ((⟪z.fst, a⟫_ℝ - ⟪z.fst, c⟫_ℝ) - (⟪z.snd.snd, a⟫_ℝ - ⟪z.snd.snd, c⟫_ℝ)) +
      z.snd.fst 0 * b 0 = _
    have hz10 : z.fst 1 = 0 := hz_S; repeat rw [eucl2_inner]
    rw [ha, hz10]; ring
  have ha_eq : ξ v1 = -z.snd.fst 0 + 2 * z.fst 0 + 6 * (z.fst 0 - z.snd.snd 0) := by
    rw [hξ_eval _ _ _ (by simp [eE0])]; simp [eE0]
  have hb_eq : ξ v2 = -z.fst 0 + z.snd.fst 0 := by rw [hξ_eval _ _ _ (by simp)]; simp [eE0]
  have hc_eq : ξ v4 = -6 * (z.fst 0 - z.snd.snd 0) := by
    rw [hξ_eval _ _ _ (by simp)]; simp [eE0]; ring
  have hd_eq : ξ v5 = 6 * z.snd.snd 1 := by rw [hξ_eval _ _ _ (by simp)]; simp [eE1]
  have hLz_val : (L_loc z).toReal = (1 / 2 : ℝ) * (ξ v1 + ξ v2 + ξ v4) ^ 2 +
      (1 / 2 : ℝ) * (ξ v2) ^ 2 + (1 / 12 : ℝ) * (ξ v4) ^ 2 + (1 / 12 : ℝ) * (ξ v5) ^ 2 := by
    rw [show L_loc z = (Q z : EReal) by simp [L_loc, charIndicator_of_mem hz_S], EReal.toReal_coe]
    have hz10 : z.fst 1 = 0 := hz_S
    have hsub_in : ⟪z.fst - z.snd.snd, z.fst - z.snd.snd⟫_ℝ =
        (z.fst 0 - z.snd.snd 0) ^ 2 + (z.snd.snd 1) ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; repeat rw [eucl2_inner]
      rw [hz10]; ring
    have hp1 : p₁ z = z.fst := rfl; have hp2 : p₂ z = z.snd.fst := rfl
    have hp3 : p₃ z = z.snd.snd := rfl
    dsimp only [Q]; rw [hc₀_val, hp1, hp2, hp3, hsub_in]; repeat rw [eucl2_inner]
    rw [hz10, ha_eq, hb_eq, hc_eq, hd_eq]; ring
  have hsq_le : (L_loc z).toReal ≤ (3 * ‖ξ‖) ^ 2 := by
    have ha_le := hle_mk eE0 0 0 (by simp [he0_2])
    have hb_le := hle_mk 0 eE0 0 (by simp [he0_2])
    have hc_le := hle_mk 0 0 eE0 (by simp [he0_2])
    have hd_le := hle_mk 0 0 eE1 (by simp [he1_2])
    have hsum3 : |ξ v1 + ξ v2 + ξ v4| ≤ 3 * ‖ξ‖ :=
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    nlinarith [sq_nonneg ‖ξ‖, sq_le_sq' (by linarith [abs_le.1 hsum3]) (abs_le.1 hsum3).2,
      sq_le_sq' (abs_le.1 hb_le).1 (abs_le.1 hb_le).2,
      sq_le_sq' (abs_le.1 hc_le).1 (abs_le.1 hc_le).2,
      sq_le_sq' (abs_le.1 hd_le).1 (abs_le.1 hd_le).2]
  have hrpow : (L_loc z).toReal ^ (1 / 2 : ℝ) ≤ 3 * ‖ξ‖ := by
    rw [← Real.sqrt_eq_rpow]; exact (Real.sqrt_le_sqrt hsq_le).trans_eq
      (Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _)))
  linarith

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` inhabiting every hypothesis of
`local_KL`, `local_KL_of_hysteresisPenaltyUpdate`, `local_rate_2`, and
`local_rate_2_of_hysteresisPenaltyUpdate`: nonsmooth nonconvex upper-`C²` objective
`f(x) = -|x₁| + (1/2)‖x‖²` (`¬ DifferentiableAt ℝ f xBar`, `ρ = 2`), equality constraint `x₁ = 0`,
genuinely nonlinear `C²` inequality constraint `1 - (1/2)‖x‖² ≥ 0` (`H = 1 > 0`, not affine),
non-stationary iterate trajectory `x_k = (1/4)(7/8)^k e₀`, `B_k = 8 • id` (`b = 8, σ = 2, l = 6,
c_b = 1 / 2, θ̄ = 1, η = 1 / 4`), `HasHysteresisPenaltyUpdate`, MFCQ, `AsspKL`, `AsspBkC`, and
Łojasiewicz exponent `1 / 2` at accumulation points. -/
theorem localNonlinear_nonvacuity_witness :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
      (O D : Set (EuclideanSpace ℝ (Fin 2))) (_hobj : HasUpperC2Objective P O D)
      (hc : HasLipschitzConstraintGradients P) (S : SQPIteration P)
      (hb : HasBoundedSQPIterates P D S)
      (_hKL : AsspKL P D 2 6) (_hBkC : AsspBkC P D S hc hb 1)
      (xBar : EuclideanSpace ℝ (Fin 2)) (lamEqBar : Fin 1 → ℝ) (lamIneqBar : Fin 1 → ℝ),
      P.obj = (fun x ↦ -|x 1| + (1 / 2) * ‖x‖ ^ 2) ∧
      ¬ DifferentiableAt ℝ P.obj xBar ∧
      0 < hc.H ∧
      (¬ ∃ (a : EuclideanSpace ℝ (Fin 2)) (β : ℝ), ∀ x, P.ineqCon 0 x = ⟪a, x⟫_ℝ + β) ∧
      (∀ k, S.x (k + 1) ≠ S.x k) ∧
      Tendsto S.x atTop (𝓝 xBar) ∧
      IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar ∧
      Optimization.ConvergesRLinearlyTo S.x xBar := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hupd : HasHysteresisPenaltyUpdate nlWitnessS := by
    rw [hasHysteresisPenaltyUpdate_iff]; intro k; simp [multSupNorm_def, nlWitnessS]
  have hx_lim0 : Tendsto nlWitnessS.x atTop (𝓝 (0 : E)) := by
    have hp := ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7 / 8 : ℝ)) (by norm_num) (by norm_num))).smul
      (tendsto_const_nhds (x := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    have hzero : ((1 / 4 : ℝ) * 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 := by simp
    rw [hzero] at hp; exact hp
  have hx_cl xBar (hclus : MapClusterPt xBar atTop nlWitnessS.x) : xBar = 0 :=
    let ⟨_, hφ, hxφ⟩ := hclus.tendsto_subseq
    tendsto_nhds_unique hxφ (hx_lim0.comp hφ.tendsto_atTop)
  have hAccumFeas xBar (hclus : MapClusterPt xBar atTop nlWitnessS.x) :
      nlWitnessP.IsFeasible xBar := by
    rw [hx_cl xBar hclus]
    exact ⟨fun i ↦ by fin_cases i; simp [nlWitnessP], fun j ↦ by fin_cases j; simp [nlWitnessP]⟩
  have hMFCQ xBar (hclus : MapClusterPt xBar atTop nlWitnessS.x) : nlWitnessP.HasMFCQ xBar := by
    rw [hx_cl xBar hclus, nlWitnessP.hasMFCQ_iff_gradient]
    obtain ⟨hg_e, _⟩ := nlWitness_grads (0 : E)
    refine ⟨Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_, 0, fun _ ↦ by simp, fun j hj ↦ ?_⟩
    · fin_cases i; rw [Fin.sum_univ_one, hg_e] at hc
      simpa using congr_arg (fun v : E ↦ v 1) hc
    · rw [NonlinearProgram.activeSet_def] at hj; fin_cases j; simp [nlWitnessP] at hj
  have hZ_lim0 : Tendsto (potentialTraj nlWitnessS 2) atTop (𝓝 (mkPotential (0 : E) 0 0)) := by
    have hcont : Continuous
        fun p : E × E × E ↦ mkPotential p.1 (-p.2.2 + (2 : ℝ) • p.2.1) p.2.1 :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E (WithLp 2 (E × E))).symm.continuous.comp
        (continuous_fst.prodMk ((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.continuous.comp
          (((continuous_snd.comp continuous_snd).neg.add
            ((continuous_fst.comp continuous_snd).const_smul (2 : ℝ))).prodMk
            (continuous_fst.comp continuous_snd))))
    have h0 := (hcont.tendsto ((0 : E), 0, 0)).comp
      ((hx_lim0.comp (tendsto_add_atTop_nat 1)).prodMk_nhds (hx_lim0.prodMk_nhds hx_lim0))
    simpa only [neg_zero, smul_zero, add_zero] using
      h0.congr fun k ↦ by rw [potentialTraj_def]; dsimp [nlWitnessS]
  have hloj zBar (hzBar : MapClusterPt zBar atTop (potentialTraj nlWitnessS 2)) :
      HasSubdiffLojasiewiczAt
        (upperC2Potential nlWitnessP (Metric.closedBall 0 2) 2 6) zBar (1 / 2) :=
    let ⟨_, hφ, hzφ⟩ := hzBar.tendsto_subseq
    (tendsto_nhds_unique hzφ (hZ_lim0.comp hφ.tendsto_atTop)) ▸ nlWitness_hasSubdiffLojasiewiczAt
  have htail : ∀ k ≥ 0,
      nlWitnessS.theta k = 1 ∧ nlWitnessS.v k = 0 ∧ nlWitnessS.w k = 0 ∧ nlWitnessS.t k = 0 :=
    fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨xBar₁, _, _, hx_tendsto₁, _⟩ :=
    local_KL nlWitness_hobj nlWitness_hc nlWitness_hb nlWitness_asspKL nlWitness_hBkC
      (by norm_num [nlWitness_hb]) (by norm_num [nlWitness_hb, nlWitness_hBkC])
      (by norm_num [nlWitness_hb]) (by norm_num [nlWitness_hobj])
      (by norm_num [nlWitnessS, nlWitness_hBkC]) htail
  obtain ⟨xBar, lamEqBar, lamIneqBar, hkkt_res, hrate⟩ :=
    local_rate_2_of_hysteresisPenaltyUpdate nlWitness_hobj nlWitness_hc nlWitness_hb hupd
      hAccumFeas hMFCQ nlWitness_asspKL (c_b := 1 / 2) ⟨by norm_num, by norm_num⟩
      (Eventually.of_forall fun _ ↦ by norm_num [nlWitnessS, nlWitness_hc, nlWitness_hb])
      (by norm_num [nlWitness_hb]) (by norm_num [nlWitness_hb]) (by norm_num [nlWitness_hb])
      (by norm_num [nlWitness_hobj]) (by norm_num [nlWitnessS]) ⟨by norm_num, le_rfl⟩ hloj
  have hxBar_eq0 : xBar = 0 :=
    tendsto_nhds_unique hrate.tendsto hx_lim0
  have hxBar1_eq : xBar₁ = xBar :=
    (tendsto_nhds_unique hx_tendsto₁ hx_lim0).trans hxBar_eq0.symm
  have hnot_diff : ¬ DifferentiableAt ℝ nlWitnessP.obj xBar := by
    rw [hxBar_eq0]; intro hdiff
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hcomp : DifferentiableAt ℝ (fun t : ℝ ↦ nlWitnessP.obj (t • e₁)) 0 :=
      (show DifferentiableAt ℝ nlWitnessP.obj ((0 : ℝ) • e₁) by rwa [zero_smul]).comp
        0 (differentiableAt_id.smul_const e₁)
    have heq : (fun t : ℝ ↦ |t|) =
        fun t : ℝ ↦ -nlWitnessP.obj (t • e₁) + (1 / 2 : ℝ) * t ^ 2 := funext fun t ↦ by
      have hnorm : ‖t • e₁‖ ^ 2 = t ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [e₁]
      dsimp [nlWitnessP]; rw [hnorm]; simp [e₁]
    exact not_differentiableAt_abs_zero (by
      change DifferentiableAt ℝ (fun t ↦ |t|) 0; rw [heq]; exact hcomp.neg.add (by fun_prop))
  have hnot_aff : ¬ ∃ (a : E) (β : ℝ), ∀ x, nlWitnessP.ineqCon 0 x = ⟪a, x⟫_ℝ + β := by
    rintro ⟨a, β, h⟩
    let e₀ : E := EuclideanSpace.single 0 1
    have h0 := h 0; have hp := h e₀; have hn := h (-e₀)
    have hn_e0 : ‖e₀‖ ^ 2 = 1 := by rw [eucl2_norm_sq]; simp [e₀]
    simp only [nlWitnessP, inner_zero_right, norm_zero, inner_neg_right, norm_neg,
      hn_e0] at h0 hp hn
    linarith
  have hne_step (k : ℕ) : nlWitnessS.x (k + 1) ≠ nlWitnessS.x k := by
    intro heq
    have h0 := congr_arg (fun v : E ↦ v 0) heq
    simp only [nlWitnessS, nlWitnessXSeq, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      ↓reduceIte, mul_one, pow_succ] at h0
    have hpos : 0 < (7 / 8 : ℝ) ^ k := pow_pos (by norm_num) k
    linarith
  exact ⟨nlWitnessP, Set.univ, Metric.closedBall 0 2, nlWitness_hobj, nlWitness_hc, nlWitnessS,
    nlWitness_hb, nlWitness_asspKL, nlWitness_hBkC, xBar, lamEqBar, lamIneqBar, rfl, hnot_diff,
    by norm_num [nlWitness_hc], hnot_aff, hne_step, hxBar1_eq ▸ hx_tendsto₁, hkkt_res, hrate⟩

end NonVacuityWitness

end

end Papers.arxiv_2310_19286
