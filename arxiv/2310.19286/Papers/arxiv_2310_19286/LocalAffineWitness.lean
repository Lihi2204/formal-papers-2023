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

public import Papers.arxiv_2310_19286.LocalAffine
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import PaperLib.Optimization.VariationalAnalysis.PolynomiallyBoundedKL
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Joint Non-Vacuity Witness for Affine-Constrained SQP (`arXiv:2310.19286`)

Constructs a concrete nonsmooth nonconvex optimization problem (`f(x) = -|x₁| + (1/2)‖x‖²`) with
affine equality and inequality constraints on `EuclideanSpace ℝ (Fin 2)` and a nontrivial SQP
trajectory (`x_k = 2^{-(k+2)} e₀ → 0`) jointly satisfying all hypotheses of
`local_affine_KL_of_hysteresisPenaltyUpdate` and `local_affine_KL_2_of_hysteresisPenaltyUpdate`.
-/

namespace Papers.arxiv_2310_19286

@[expose] public section

open Filter Set Optimization VariationalAnalysis VariationalAnalysis.OMinimalDefinable
  Real.OMinimalStructure
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

section AffineCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasFDerivAt_of_affine {c : E → ℝ} {a : E} {β : ℝ}
    (hc : ∀ x : E, c x = ⟪a, x⟫_ℝ + β) (x : E) : HasFDerivAt c (innerSL ℝ a) x := by
  rw [show c = fun y ↦ ⟪a, y⟫_ℝ + β from funext hc]
  exact (innerSL ℝ a).hasFDerivAt.add_const β

private lemma fderiv_of_affine {c : E → ℝ} {a : E} {β : ℝ}
    (hc : ∀ x : E, c x = ⟪a, x⟫_ℝ + β) (x : E) : fderiv ℝ c x = innerSL ℝ a :=
  (hasFDerivAt_of_affine hc x).fderiv

private lemma gradient_of_affine [CompleteSpace E] {c : E → ℝ} {a : E} {β : ℝ}
    (hc : ∀ x : E, c x = ⟪a, x⟫_ℝ + β) (x : E) : ∇ c x = a := by
  have hdual : (InnerProductSpace.toDual ℝ E) a = innerSL ℝ a := by ext v; rfl
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ c x) = a
  rw [fderiv_of_affine hc x, ← hdual, LinearIsometryEquiv.symm_apply_apply]


private lemma contDiff_of_affine {c : E → ℝ} {a : E} {β : ℝ}
    (hc : ∀ x : E, c x = ⟪a, x⟫_ℝ + β) {n : WithTop ℕ∞} : ContDiff ℝ n c := by
  rw [show c = fun y ↦ (innerSL ℝ a) y + β from funext hc]
  exact (innerSL ℝ a).contDiff.add contDiff_const

end AffineCalculus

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

private noncomputable def witnessP :
    NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 2) :=
  { obj := fun x ↦ -|x 1| + (1 / 2) * ‖x‖ ^ 2, eqCon := fun _ x ↦ x 1
    ineqCon := fun j x ↦ if j = 0 then 1 - x 0 else 1 + x 0 }

private noncomputable def witnessXSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 2 : ℝ) ^ (k + 2)) • EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def witnessDSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (-(1 / 2 : ℝ)) • witnessXSeq k

private noncomputable def witnessB0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

private lemma eucl2_inner (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply]; simp [Fin.sum_univ_two, mul_comm]

private lemma eucl2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, eucl2_inner]; ring

private lemma witness_x_add_d (k : ℕ) : witnessXSeq k + witnessDSeq k = witnessXSeq (k + 1) := by
  dsimp [witnessXSeq, witnessDSeq]; rw [smul_smul, ← add_smul]; congr 1; ring

private lemma pow_inv_le_one (m : ℕ) : (2 ^ (m + 2) : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

private lemma witness_grads (w : EuclideanSpace ℝ (Fin 2)) :
    ∇ (witnessP.eqCon 0) w = EuclideanSpace.single 1 1 ∧
      ∇ (witnessP.ineqCon 0) w = -EuclideanSpace.single 0 1 ∧
      ∇ (witnessP.ineqCon 1) w = EuclideanSpace.single 0 1 :=
  ⟨gradient_of_affine (a := EuclideanSpace.single 1 1) (β := 0)
      (fun x ↦ by rw [eucl2_inner]; simp [witnessP]) w,
    gradient_of_affine (a := -EuclideanSpace.single 0 1) (β := 1)
      (fun x ↦ by rw [inner_neg_left, eucl2_inner]; simp [witnessP]; ring) w,
    gradient_of_affine (a := EuclideanSpace.single 0 1) (β := 1)
      (fun x ↦ by rw [eucl2_inner]; simp [witnessP]; ring) w⟩

private lemma witness_linCon (a b : EuclideanSpace ℝ (Fin 2)) :
    linearApproxCon (witnessP.eqCon 0) a b = a 1 ∧
      linearApproxCon (witnessP.ineqCon 0) a b = 1 - a 0 ∧
      linearApproxCon (witnessP.ineqCon 1) a b = 1 + a 0 :=
  let ⟨he, h0, h1⟩ := witness_grads b
  ⟨by rw [linearApproxCon_apply, he, eucl2_inner]; simp [witnessP],
    by rw [linearApproxCon_apply, h0, inner_neg_left, eucl2_inner]; simp [witnessP],
    by rw [linearApproxCon_apply, h1, eucl2_inner]; simp [witnessP]⟩

private lemma witness_eqAff : ∀ i : Fin 1, ∃ (a : EuclideanSpace ℝ (Fin 2)) (β : ℝ),
    ∀ x : EuclideanSpace ℝ (Fin 2), witnessP.eqCon i x = ⟪a, x⟫_ℝ + β :=
  fun _ ↦ ⟨EuclideanSpace.single 1 1, 0, fun x ↦ by rw [eucl2_inner]; simp [witnessP]⟩

private lemma witness_ineqAff : ∀ j : Fin 2, ∃ (a : EuclideanSpace ℝ (Fin 2)) (β : ℝ),
    ∀ x : EuclideanSpace ℝ (Fin 2), witnessP.ineqCon j x = ⟪a, x⟫_ℝ + β := fun j ↦ by
  fin_cases j <;> [exact ⟨-EuclideanSpace.single 0 1, 1,
    fun x ↦ by rw [inner_neg_left, eucl2_inner]; simp [witnessP]; ring⟩;
    exact ⟨EuclideanSpace.single 0 1, 1, fun x ↦ by rw [eucl2_inner]; simp [witnessP]; ring⟩]

private lemma witness_conv_abs : ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 1|) :=
  ⟨convex_univ, fun _ _ _ _ a b ha hb _ ↦ by
    dsimp only; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    exact (abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; simp only [smul_eq_mul])⟩

private noncomputable def witness_hobj :
    HasUpperC2Objective witnessP Set.univ (Metric.closedBall 0 2) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hlip : ∀ x ∈ (Set.univ : Set E), IsLocallyLipschitzAt witnessP.obj x := fun x _ ↦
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
        rw [show witnessP.obj y - witnessP.obj z = (-|y 1| - -|z 1|) +
          ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2) by dsimp [witnessP]; ring]
        linarith [abs_add_le (-|y 1| - -|z 1|) ((1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖z‖ ^ 2)]⟩
  have hconv_reg : ConvexOn ℝ Set.univ (fun x : E ↦ -witnessP.obj x + (2 / 2 : ℝ) * ‖x‖ ^ 2) := by
    rw [show (fun x : E ↦ -witnessP.obj x + (2 / 2 : ℝ) * ‖x‖ ^ 2) =
      fun x ↦ |x 1| + (1 / 2 : ℝ) * ‖x‖ ^ 2 from funext fun x ↦ by dsimp [witnessP]; ring]
    refine witness_conv_abs.add ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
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

private noncomputable def witness_hc : HasLipschitzConstraintGradients witnessP :=
  { eqCon_c1 := fun i ↦ contDiff_of_affine (witness_eqAff i).choose_spec.choose_spec
    ineqCon_c1 := fun j ↦ contDiff_of_affine (witness_ineqAff j).choose_spec.choose_spec
    H := 0, H_nonneg := le_rfl
    eqCon_grad_lip := fun i _ _ ↦ by
      obtain ⟨_, _, h⟩ := witness_eqAff i; simp [gradient_of_affine h]
    ineqCon_grad_lip := fun j _ _ ↦ by
      obtain ⟨_, _, h⟩ := witness_ineqAff j; simp [gradient_of_affine h] }

private lemma witness_x_mem (k : ℕ) :
    witnessXSeq k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
    eucl2_norm_sq]
  have hpow : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simp only [witnessXSeq, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue,
    ↓reduceIte, mul_one, one_ne_zero, mul_zero]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 2)]

private lemma witness_g_mem_of_snd_zero (x : EuclideanSpace ℝ (Fin 2)) (hx : x 1 = 0) :
    x ∈ clarkeGradSubdiff witnessP.obj x := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hneg : (0 : E) ∈ clarkeGradSubdiff (fun z : E ↦ -|z 1|) x := by
    change (0 : E) ∈ clarkeGradSubdiff (-(fun z : E ↦ |z 1|)) x
    rw [clarkeGradSubdiff_neg, Set.mem_neg, neg_zero,
      clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn witness_conv_abs
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).abs.continuousAt]
    intro y; simp [hx, abs_nonneg]
  have hstrict : HasStrictFDerivAt (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ x) x := by
    convert (hasStrictFDerivAt_norm_sq x).const_mul (1 / 2 : ℝ) using 1; ext v; simp [smul_eq_mul]
  rw [show witnessP.obj = (fun z : E ↦ -|z 1|) + fun z : E ↦ (1 / 2) * ‖z‖ ^ 2 from rfl,
    clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt (f := fun z : E ↦ -|z 1|) hstrict]
  exact ⟨0, hneg, x, rfl, zero_add _⟩

private noncomputable def witnessS : SQPIteration witnessP where
  x := witnessXSeq; g := witnessXSeq; B _ := witnessB0; theta _ := 2; d := witnessDSeq
  v _ _ := 0; w _ _ := 0; t _ _ := 0; lamEq _ _ := 0; lamIneq _ _ := 0; p _ _ := 2
  q _ _ := 2; r _ _ := 2; alpha _ := 1; eta := 1 / 2; tauAlpha := 1 / 2; gamma := 1
  eta_mem := ⟨by norm_num, by norm_num⟩; tauAlpha_mem := ⟨by norm_num, by norm_num⟩
  gamma_pos := one_pos; theta_pos _ := two_pos
  g_mem k := witness_g_mem_of_snd_zero (witnessXSeq k) (by simp [witnessXSeq])
  kkt k := by
    obtain ⟨hg_e, hg_0, hg_1⟩ := witness_grads (witnessXSeq k)
    refine ⟨?_, ?_, fun _ ↦ by simp, fun j ↦ ⟨le_rfl, ?_⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩,
      fun _ ↦ by norm_num, fun _ ↦ ⟨mul_zero _, mul_zero _⟩, fun _ ↦ mul_zero _,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
    · simp only [witnessB0, smul_apply, ContinuousLinearMap.id_apply, zero_smul,
        Finset.sum_const_zero, sub_zero, witnessDSeq]; module
    · intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [hg_e, eucl2_inner]; simp [witnessP, witnessXSeq, witnessDSeq]
    · have hpow := pow_inv_le_one k; have hpos : (0 : ℝ) ≤ (2 ^ (k + 2))⁻¹ := by positivity
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · rw [hg_0, inner_neg_left, eucl2_inner]; simp [witnessP, witnessDSeq, witnessXSeq]; linarith
      · rw [hg_1, eucl2_inner]; simp [witnessP, witnessDSeq, witnessXSeq]; linarith
  step_exp _ := 0; alpha_eq _ := (pow_zero _).symm
  lineSearch_ok k := by
    rw [lineSearchCondAt_def, meritFun_def, meritFun_def]
    have hv0 m : constraintViolation witnessP (witnessXSeq m) = 0 := by
      rw [constraintViolation_eq_zero_iff]
      refine ⟨fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; simp [witnessP, witnessXSeq],
        fun j ↦ ?_⟩
      have h1 := pow_inv_le_one m; have h2 : (0 : ℝ) ≤ (2 ^ (m + 2) : ℝ)⁻¹ := by positivity
      fin_cases j <;> simp [witnessP, witnessXSeq] <;> linarith
    have hnx : ‖witnessXSeq k‖ ^ 2 = ((1 / 2 : ℝ) ^ (k + 2)) ^ 2 := by
      rw [eucl2_norm_sq]; simp [witnessXSeq]
    have hnx1 : ‖witnessXSeq (k + 1)‖ ^ 2 = (1 / 4 : ℝ) * ‖witnessXSeq k‖ ^ 2 := by
      rw [eucl2_norm_sq, hnx]; simp [witnessXSeq]; ring
    have hnd : ‖witnessDSeq k‖ ^ 2 = (1 / 4 : ℝ) * ‖witnessXSeq k‖ ^ 2 := by
      simp [witnessDSeq, norm_smul]; ring
    have hB : ⟪witnessDSeq k, witnessB0 (witnessDSeq k)⟫_ℝ = 2 * ‖witnessDSeq k‖ ^ 2 := by
      simp [witnessB0, real_inner_smul_right]
    rw [one_smul, witness_x_add_d k, hv0 k, hv0 (k + 1), mul_zero, add_zero, add_zero, hB,
      show witnessP.obj (witnessXSeq k) = (1 / 2 : ℝ) * ‖witnessXSeq k‖ ^ 2 by
        simp [witnessP, witnessXSeq],
      show witnessP.obj (witnessXSeq (k + 1)) = (1 / 2 : ℝ) * ‖witnessXSeq (k + 1)‖ ^ 2 by
        simp [witnessP, witnessXSeq], hnx1, hnd]
    nlinarith [sq_nonneg ‖witnessXSeq k‖]
  lineSearch_min _ m hm := absurd hm (Nat.not_lt_zero m)
  x_succ k := by rw [one_smul]; exact (witness_x_add_d k).symm

private noncomputable def witness_hb :
    HasBoundedSQPIterates witnessP (Metric.closedBall 0 2) witnessS :=
  { feasible_subset := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
        eucl2_norm_sq]
      have hx0 := hx.2 0; have hx1 := hx.2 1; have hxe := hx.1 0
      simp only [witnessP] at hx0 hx1 hxe; simp at hx0 hx1; rw [hxe]; nlinarith
    x_mem := witness_x_mem, x_add_d_mem := fun k ↦ by
      change witnessXSeq k + witnessDSeq k ∈ _; rw [witness_x_add_d]; exact witness_x_mem (k + 1)
    B_symm := fun _ u v ↦ by
      change ⟪(2 : ℝ) • u, v⟫_ℝ = ⟪u, (2 : ℝ) • v⟫_ℝ
      rw [real_inner_smul_left, real_inner_smul_right]
    b := 2, b_pos := two_pos, B_coercive := fun _ d ↦ by
      change 2 * ‖d‖ ^ 2 ≤ ⟪d, (2 : ℝ) • d⟫_ℝ
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    M_B := 2, M_B_nonneg := by norm_num
    B_bounded := fun _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
      change ‖(2 : ℝ) • v‖ ≤ 2 * ‖v‖; rw [norm_smul, Real.norm_of_nonneg (by norm_num)] }

private lemma witness_isSubdiffKLFun :
    IsSubdiffKLFun (upperC2Potential witnessP (Metric.closedBall 0 2) 2 1) := by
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
  have hF2 (x : Fin 2 → ℝ) : F2 x = upperC2ConvReg witnessP.obj D 2 (e2 x) := by
    have hm : e2 x ∈ D ↔ x ∈ S2 := by
      change dist (e2 x) 0 ≤ 2 ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 4
      rw [dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), hn2 x]; norm_num
    by_cases hx : x ∈ S2
    · rw [upperC2ConvReg_of_mem (hm.2 hx)]
      simp only [F2, hx, ↓reduceIte, EReal.coe_eq_coe_iff, witnessP, hn2 x]
      change |x 1| + (1 / 2) * (x 0 ^ 2 + x 1 ^ 2) =
        -(-|x 1| + (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)) + (2 / 2) * (x 0 ^ 2 + x 1 ^ 2); ring
    · rw [upperC2ConvReg_of_notMem (fun h ↦ hx (hm.1 h))]; simp [F2, hx]
  have hF2_def : IsDefinableEReal D_om F2 := isDefinableEReal_coeOn <|
    (Real.OMinimalStructure.IsDefinableFun.proj hS2 1).abs.add <|
      (Real.OMinimalStructure.IsDefinableFun.of_mvPolynomial D_om hS2
        (MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2))).congr
        fun _ _ ↦ by simp
  have hFstar6_def : IsDefinableEReal D_om (fun v : Fin 6 → ℝ ↦
      TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg witnessP.obj D 2) (e6 v).snd.fst) := by
    have hFeq : (fun y : Fin 2 → ℝ ↦
        TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg witnessP.obj D 2) (e2 y)) =
        fun y ↦ ⨆ x : Fin 2 → ℝ, ((∑ i : Fin 2, x i * y i : ℝ) : EReal) - F2 x := by
      ext y; rw [TauCeti.fenchelConjugate_apply, ← Equiv.iSup_comp e2.toEquiv]
      refine iSup_congr fun x ↦ ?_
      have hin : ((innerₗ E) (e2 x)) (e2 y) = ∑ i : Fin 2, x i * y i := by
        change ⟪e2 x, e2 y⟫_ℝ = _; rw [eucl2_inner, Fin.sum_univ_two]; rfl
      change (((((innerₗ E) (e2 x)) (e2 y) : ℝ) : EReal)) -
        upperC2ConvReg witnessP.obj D 2 (e2 x) = _; rw [hin, hF2]
    exact isDefinableEReal_preimage_coord
      (hFeq ▸ isDefinableEReal_fenchelConjugate hF2_def ⟨0, by simp [F2, S2]⟩) σ₁
  let qp : MvPolynomial (Fin 6) ℝ :=
    -(MvPolynomial.X 2 * MvPolynomial.X 0 + MvPolynomial.X 3 * MvPolynomial.X 1) +
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) + MvPolynomial.C (1 / 2 : ℝ) *
        ((MvPolynomial.X 0 - MvPolynomial.X 4) ^ 2 + (MvPolynomial.X 1 - MvPolynomial.X 5) ^ 2)
  have hq6_def : IsDefinableEReal D_om (fun v : Fin 6 → ℝ ↦
      ((-⟪(e6 v).snd.fst, (e6 v).fst⟫_ℝ + (2 / 2 : ℝ) * ‖(e6 v).fst‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(e6 v).fst - (e6 v).snd.snd‖ ^ 2 : ℝ) : EReal)) := by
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
  let S6 : Set (Fin 6 → ℝ) := {v | v 1 = 0} ∩ {v | v 0 ≤ 1} ∩ {v | -1 ≤ v 0}
  have hS6 : D_om.IsDefinable S6 :=
    ((Real.OMinimalStructure.IsDefinable.poly_zero D_om (MvPolynomial.X 1)).of_eq
      (Set.ext fun _ ↦ by simp)).inter (Real.OMinimalStructure.IsDefinable.coord_le_const D_om 0 1)
      |>.inter (Real.OMinimalStructure.IsDefinable.const_le_coord D_om (-1) 0)
  have hlin_iff (v : Fin 6 → ℝ) :
      WithLp.toLp 2 ((e6 v).fst, (e6 v).snd.snd) ∈ linearApproxSet witnessP ↔ v ∈ S6 := by
    obtain ⟨he, h0, h1⟩ := witness_linCon (e6 v).fst (e6 v).snd.snd
    have he0 : (e6 v).fst 0 = v 0 := rfl; have he1 : (e6 v).fst 1 = v 1 := rfl
    rw [mem_linearApproxSet_iff]; simp only [S6, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun ⟨⟨h0v, ha⟩, hb⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · have ha0 : linearApproxCon (witnessP.eqCon 0) (e6 v).fst (e6 v).snd.snd = 0 := ha 0
      have hb0 : 0 ≤ linearApproxCon (witnessP.ineqCon 0) (e6 v).fst (e6 v).snd.snd := hb 0
      have hb1 : 0 ≤ linearApproxCon (witnessP.ineqCon 1) (e6 v).fst (e6 v).snd.snd := hb 1
      rw [he, he1] at ha0; rw [h0, he0] at hb0; rw [h1, he0] at hb1
      exact ⟨⟨ha0, by linarith⟩, by linarith⟩
    · fin_cases i; exact he.trans (he1.trans h0v)
    · fin_cases j <;> [exact h0 ▸ (he0 ▸ by linarith); exact h1 ▸ (he0 ▸ by linarith)]
  have hchar6_def : IsDefinableEReal D_om (fun v : Fin 6 → ℝ ↦
      charIndicator (linearApproxSet witnessP) (WithLp.toLp 2 ((e6 v).fst, (e6 v).snd.snd))) := by
    rw [show (fun v : Fin 6 → ℝ ↦ charIndicator (linearApproxSet witnessP)
        (WithLp.toLp 2 ((e6 v).fst, (e6 v).snd.snd))) = charIndicator S6 from funext fun v ↦ by
      by_cases hv : v ∈ S6
      · rw [charIndicator_of_mem hv, charIndicator_of_mem ((hlin_iff v).2 hv)]
      · rw [charIndicator_of_notMem hv, charIndicator_of_notMem (fun h ↦ hv ((hlin_iff v).1 h))]]
    exact isDefinableEReal_charIndicator hS6
  refine isSubdiffKLFun_of_isDefinableEReal_comp (D := D_om) e6 ?_
  change IsDefinableEReal D_om (fun v ↦ upperC2Potential witnessP D 2 1 (e6 v))
  simp only [upperC2Potential_def]
  exact isDefinableEReal_add (isDefinableEReal_add hq6_def hFstar6_def) hchar6_def

private lemma witness_hasSubdiffLojasiewiczAt :
    HasSubdiffLojasiewiczAt (upperC2Potential witnessP (Metric.closedBall 0 2) 2 1)
      (mkPotential 0 0 0) (1 / 2) := by
  let E := EuclideanSpace ℝ (Fin 2); let D : Set E := Metric.closedBall (0 : E) 2
  let L := upperC2Potential witnessP D 2 1; let z₀ : PotentialSpace E := mkPotential 0 0 0
  have hF_mem x (hx : x ∈ D) : upperC2ConvReg witnessP.obj D 2 x =
      ((|x 1| + (1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal) := by
    rw [upperC2ConvReg_of_mem hx, EReal.coe_eq_coe_iff]; dsimp [witnessP]; ring
  have hFstar_ball (y : E) (hy : ‖y‖ < 1 / 2) :
      TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg witnessP.obj D 2) y =
        (((1 / 2 : ℝ) * (y 0) ^ 2 : ℝ) : EReal) := by
    have hyi (i : Fin 2) : |y i| ≤ ‖y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
    rw [TauCeti.fenchelConjugate_apply]; refine le_antisymm (iSup_le fun x ↦ ?_) ?_
    · by_cases hx : x ∈ D
      · change ((⟪x, y⟫_ℝ : ℝ) : EReal) - upperC2ConvReg witnessP.obj D 2 x ≤ _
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
      change _ = ((⟪xy, y⟫_ℝ : ℝ) : EReal) - upperC2ConvReg witnessP.obj D 2 xy
      rw [hF_mem xy hxy_D, ← EReal.coe_sub, EReal.coe_eq_coe_iff, eucl2_inner, hxy2]; simp [xy]
      ring
  let p₁ := potFst E; let p₂ := potSnd1 E; let p₃ := potSnd2 E
  let c₀ : PotentialSpace E →L[ℝ] ℝ := (innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))).comp p₂
  have hc₀_val (z : PotentialSpace E) : c₀ z = z.snd.fst 0 := by
    change ⟪EuclideanSpace.single 0 1, z.snd.fst⟫_ℝ = z.snd.fst 0; rw [eucl2_inner]; simp
  let Q : PotentialSpace E → ℝ := fun z ↦ -⟪p₂ z, p₁ z⟫_ℝ + ⟪p₁ z, p₁ z⟫_ℝ +
    (1 / 2 : ℝ) * ⟪p₁ z - p₃ z, p₁ z - p₃ z⟫_ℝ + (1 / 2 : ℝ) * (c₀ z * c₀ z)
  have hQ_cd (z) : ContDiffAt ℝ 1 Q z :=
    ((((p₂.contDiff.inner ℝ p₁.contDiff).neg.add (p₁.contDiff.inner ℝ p₁.contDiff)).add
      (contDiff_const.mul ((p₁ - p₃).contDiff.inner ℝ (p₁ - p₃).contDiff))).add
      (contDiff_const.mul (c₀.contDiff.mul c₀.contDiff))).contDiffAt
  have hQ_fd (z v : PotentialSpace E) :
      fderiv ℝ Q z v = -(⟪p₂ z, p₁ v⟫_ℝ + ⟪p₂ v, p₁ z⟫_ℝ) + 2 * ⟪p₁ z, p₁ v⟫_ℝ +
        ⟪p₁ z - p₃ z, p₁ v - p₃ v⟫_ℝ + z.snd.fst 0 * v.snd.fst 0 := by
    have hd : HasFDerivAt Q _ z := (((p₂.hasFDerivAt.inner ℝ p₁.hasFDerivAt).neg.add
      (p₁.hasFDerivAt.inner ℝ p₁.hasFDerivAt)).add (((p₁.hasFDerivAt.sub p₃.hasFDerivAt).inner ℝ
        (p₁.hasFDerivAt.sub p₃.hasFDerivAt)).const_mul (1 / 2 : ℝ))).add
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
    have hlin_iff : WithLp.toLp 2 (z.fst, z.snd.snd) ∈ linearApproxSet witnessP ↔ z ∈ S_line := by
      obtain ⟨he, h0, h1⟩ := witness_linCon z.fst z.snd.snd
      have hz0 : |z.fst 0| < 1 / 2 :=
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.fst 0 : |z.fst 0| ≤ _).trans_lt hz1
      rw [mem_linearApproxSet_iff]
      refine ⟨fun ⟨ha, _⟩ ↦ by
          change z.fst 1 = 0
          have h00 : linearApproxCon (witnessP.eqCon 0) z.fst z.snd.snd = 0 := ha 0
          rw [← he]; exact h00,
        fun ha ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
      · fin_cases i; exact he.trans ha
      · fin_cases j <;> [change 0 ≤ linearApproxCon (witnessP.ineqCon 0) z.fst z.snd.snd;
          change 0 ≤ linearApproxCon (witnessP.ineqCon 1) z.fst z.snd.snd]
        · rw [h0]; linarith [(abs_lt.1 hz0).2]
        · rw [h1]; linarith [(abs_lt.1 hz0).1]
    have hchar_eq : charIndicator (linearApproxSet witnessP) (WithLp.toLp 2 (z.fst, z.snd.snd)) =
        charIndicator S_line z := by
      by_cases h : z ∈ S_line
      · rw [charIndicator_of_mem h, charIndicator_of_mem (hlin_iff.2 h)]
      · rw [charIndicator_of_notMem h, charIndicator_of_notMem (fun hm ↦ h (hlin_iff.1 hm))]
    have hq_split : ((-⟪z.snd.fst, z.fst⟫_ℝ + (2 / 2 : ℝ) * ‖z.fst‖ ^ 2 +
        (1 / 2 : ℝ) * ‖z.fst - z.snd.snd‖ ^ 2 : ℝ) : EReal) +
        TauCeti.fenchelConjugate (innerₗ E) (upperC2ConvReg witnessP.obj D 2) z.snd.fst =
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
        ((z.fst 0 - z.snd.snd 0) * (a 0 - c 0) + z.snd.snd 1 * c 1) + z.snd.fst 0 * b 0 := by
    rw [hξ_S _ ha, hQ_fd z _, inner_sub_left, inner_sub_right, inner_sub_right]
    change -(⟪z.snd.fst, a⟫_ℝ + ⟪b, z.fst⟫_ℝ) + 2 * ⟪z.fst, a⟫_ℝ +
      ((⟪z.fst, a⟫_ℝ - ⟪z.fst, c⟫_ℝ) - (⟪z.snd.snd, a⟫_ℝ - ⟪z.snd.snd, c⟫_ℝ)) +
      z.snd.fst 0 * b 0 = _
    have hz10 : z.fst 1 = 0 := hz_S; repeat rw [eucl2_inner]
    rw [ha, hz10]; ring
  have ha_eq : ξ v1 = -z.snd.fst 0 + 2 * z.fst 0 + (z.fst 0 - z.snd.snd 0) := by
    rw [hξ_eval _ _ _ (by simp [eE0])]; simp [eE0]
  have hb_eq : ξ v2 = -z.fst 0 + z.snd.fst 0 := by rw [hξ_eval _ _ _ (by simp)]; simp [eE0]
  have hc_eq : ξ v4 = -(z.fst 0 - z.snd.snd 0) := by rw [hξ_eval _ _ _ (by simp)]; simp [eE0]
  have hd_eq : ξ v5 = z.snd.snd 1 := by rw [hξ_eval _ _ _ (by simp)]; simp [eE1]
  have hLz_val : (L_loc z).toReal = (1 / 2 : ℝ) * ((ξ v1 + ξ v2 + ξ v4) ^ 2 + (ξ v2) ^ 2 +
      (ξ v4) ^ 2 + (ξ v5) ^ 2) := by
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
`local_affine_KL_2_of_hysteresisPenaltyUpdate`: nonsmooth nonconvex upper-`C²` objective
`f(x) = -|x₁| + (1/2)‖x‖²` (`ρ = 2`), affine constraints `c_eq(x) = x₁` and box `-1 ≤ x₀ ≤ 1`,
`B_k = 2 • id` (`b = 2, σ = 2, l = 1`), `HasHysteresisPenaltyUpdate`, MFCQ, `AsspAffine`, and
Łojasiewicz exponent `1 / 2` at accumulation points. -/
theorem localAffine_nonvacuity_witness :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 2))
      (O D : Set (EuclideanSpace ℝ (Fin 2))) (_hobj : HasUpperC2Objective P O D)
      (_hc : HasLipschitzConstraintGradients P) (S : SQPIteration P)
      (_hb : HasBoundedSQPIterates P D S)
      (xBar : EuclideanSpace ℝ (Fin 2)) (lamEqBar : Fin 1 → ℝ) (lamIneqBar : Fin 2 → ℝ),
      P.obj = (fun x ↦ -|x 1| + (1 / 2) * ‖x‖ ^ 2) ∧
      (∀ k, S.x k = EuclideanSpace.single 0 ((1 / 2 : ℝ) ^ (k + 2))) ∧
      IsNonsmoothKKTPoint P xBar lamEqBar lamIneqBar ∧
      Optimization.ConvergesRLinearlyTo S.x xBar := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hupd : HasHysteresisPenaltyUpdate witnessS := by
    rw [hasHysteresisPenaltyUpdate_iff]; intro k; simp [multSupNorm_def, witnessS]
  have hx_lim0 : Tendsto witnessS.x atTop (𝓝 (0 : E)) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 2)
    simpa using (hp.smul
      (tendsto_const_nhds (x := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))).congr
      fun k ↦ by simp [witnessS, witnessXSeq]
  have hx_cl xBar (hclus : MapClusterPt xBar atTop witnessS.x) : xBar = 0 :=
    let ⟨_, hφ, hxφ⟩ := hclus.tendsto_subseq
    tendsto_nhds_unique hxφ (hx_lim0.comp hφ.tendsto_atTop)
  have hAccumFeas xBar (hclus : MapClusterPt xBar atTop witnessS.x) : witnessP.IsFeasible xBar := by
    rw [hx_cl xBar hclus]
    exact ⟨fun i ↦ by fin_cases i; simp [witnessP], fun j ↦ by fin_cases j <;> simp [witnessP]⟩
  have hMFCQ xBar (hclus : MapClusterPt xBar atTop witnessS.x) : witnessP.HasMFCQ xBar := by
    rw [hx_cl xBar hclus, witnessP.hasMFCQ_iff_gradient]
    obtain ⟨hg_e, _, _⟩ := witness_grads (0 : E)
    refine ⟨Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_, 0, fun _ ↦ by simp, fun j hj ↦ ?_⟩
    · fin_cases i; rw [Fin.sum_univ_one, hg_e] at hc
      simpa using congr_arg (fun v : E ↦ v 1) hc
    · rw [NonlinearProgram.activeSet_def] at hj; fin_cases j <;> simp [witnessP] at hj
  have hZ_lim0 : Tendsto (potentialTraj witnessS 2) atTop (𝓝 (mkPotential (0 : E) 0 0)) := by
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
      h0.congr fun k ↦ by rw [potentialTraj_def]; dsimp [witnessS]
  have hloj zBar (hzBar : MapClusterPt zBar atTop (potentialTraj witnessS 2)) :
      HasSubdiffLojasiewiczAt
        (upperC2Potential witnessP (Metric.closedBall 0 2) 2 1) zBar (1 / 2) :=
    let ⟨_, hφ, hzφ⟩ := hzBar.tendsto_subseq
    (tendsto_nhds_unique hzφ (hZ_lim0.comp hφ.tendsto_atTop)) ▸ witness_hasSubdiffLojasiewiczAt
  obtain ⟨xBar, lamEqBar, lamIneqBar, hkkt_res, hrate⟩ :=
    local_affine_KL_2_of_hysteresisPenaltyUpdate witness_hobj witness_hc witness_hb hupd
      hAccumFeas hMFCQ one_pos (by norm_num [witness_hb]) (by norm_num [witness_hb])
      (by norm_num [witness_hobj]) ⟨witness_eqAff, witness_ineqAff, witness_isSubdiffKLFun⟩
      ⟨by norm_num, le_rfl⟩ hloj
  refine ⟨witnessP, Set.univ, Metric.closedBall 0 2, witness_hobj, witness_hc, witnessS,
    witness_hb, xBar, lamEqBar, lamIneqBar, rfl, fun k ↦ ?_, hkkt_res, hrate⟩
  ext i; fin_cases i <;> simp [witnessS, witnessXSeq]

end NonVacuityWitness

end

end Papers.arxiv_2310_19286
